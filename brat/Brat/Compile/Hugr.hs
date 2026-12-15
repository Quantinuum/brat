-- TODO: Remove DFG children of case nodes. Case nodes have inputs and outputs, so they *are* the DFG
-- possibly we need to be smart about compiling DFGs for this
-- they're getting the boxes as arguments

{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DuplicateRecordFields #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TypeSynonymInstances #-}

module Brat.Compile.Hugr (compileKernel, makeIO, makeCS, CompilationState(..), addEdge, addNode, Container(..), onHugr) where

import Brat.Constructors.Patterns (pattern CFalse, pattern CTrue, pattern CBit,
                                   pattern CNil, pattern CCons, pattern CSnoc,
                                   pattern CConcatEqEven, pattern CConcatEqOdd,
                                   pattern CRiffle, pattern CVec)

import Brat.Checker.Monad (track, trackM, CheckingSig(..))
import Brat.Checker.Helpers (binderToValue)
import Brat.Checker.Types (EndType(..), Store(..))
import Brat.Eval (eval, evalCTy, kindType)
import Brat.Graph hiding (lookupNode)
import Brat.Naming
import Brat.QualName
import Brat.Syntax.Port
import Brat.Syntax.Common
import Brat.Syntax.Simple (SimpleTerm)
import Brat.Syntax.Value
import Bwd
import Control.Monad.Freer
import Data.Hugr
import Data.Hugr.Extension.List (listOp)
import qualified Data.Hugr.Extension.List as ListOp
import Data.HugrGraph (HugrGraph(..), NodeId, registerNoOutputs)
import qualified Data.HugrGraph as H
import Hasochism

import Control.Monad (unless, when)
import Control.Monad.Reader
import Control.Monad.State
import Data.Bifunctor (second)
import Data.Foldable (traverse_, for_)
import Data.Functor ((<&>))
import qualified Data.Map as M
import Data.Maybe (catMaybes, fromJust)
import Data.Traversable (for)
import Data.List.NonEmpty (NonEmpty(..), nonEmpty)

{-
For each top level function definition or value in BRAT: we should have a FuncDef node in
hugr, whose child graph is the body of the function
-}

type TypedPort = (PortId NodeId, HugrType)

data CompilationState = CompilationState
 { bratGraph :: Graph -- the input BRAT Graph; should not be written
 , nameSupply :: Namespace
 , hugr :: HugrGraph NodeId
 , compiled :: M.Map Name NodeId  -- Mapping from Brat nodes to Hugr nodes
 -- When lambda lifting, captured variables become extra function inputs.
 -- This maps from the captured value (in the BRAT graph, perhaps outside the current func/lambda)
 -- to the Hugr port capturing it in the current context.
 , liftedOutPorts :: M.Map OutPort (PortId NodeId)
 , holes :: Bwd (NodeId, OutPort) -- where to splice in result of another Brat computation
 , store :: Store -- Kinds and values of global variables, for compiling types
 }

type Compile = State CompilationState

onHugr :: State (HugrGraph NodeId) a -> Compile a
onHugr f = get >>= \s -> let (r, h') = runState f (hugr s) in put (s {hugr=h'}) >> pure r

data Container = Ctr {
  parent :: NodeId,
  input :: NodeId,
  output :: NodeId
}

runReaderCompile :: Reader r a -> (CompilationState -> r) -> Compile a
runReaderCompile m f = gets f <&> \st -> runReader m st

makeCS :: (Graph, Namespace, Store) -> HugrGraph NodeId -> CompilationState
makeCS (g, ns, store) hugr =
  CompilationState
    { bratGraph = g
    , nameSupply = ns
    , hugr = hugr
    , compiled = M.empty
    , holes = B0
    , liftedOutPorts = M.empty
    , store = store
    }

freshNode :: String -> NodeId -> Compile NodeId
freshNode name parent = do
  s <- get
  let (r, (h', ns')) = runState (H.freshNode parent name) (hugr s, nameSupply s)
  put (s {hugr=h', nameSupply=ns'})
  pure r

makeIO :: String -> NodeId -> Compile Container
makeIO name parent = do
  input <- freshNode (name ++ "_Input") parent
  output <- freshNode (name ++ "_Output") parent
  onHugr $ H.setFirstChildren parent [input, output]
  pure $ Ctr {parent, input, output}

freshNodeWithIO :: String -> NodeId -> Compile Container
freshNodeWithIO name parent = freshNode name parent >>= makeIO name

addEdge :: (PortId NodeId, PortId NodeId) -> Compile ()
addEdge e = onHugr (H.addEdge e)

addNode :: String -> (NodeId, HugrOp) -> Compile NodeId
addNode nam (parent, op) = do
  name <- freshNode nam parent
  setOp name (addMetadata [("id", show name)] op)
  pure name

-- Add a hole, record that it should be filled from the specified OutPort
addHole :: NodeId -> FunctionType -> OutPort -> Compile NodeId
addHole parent sig outPort = do
  -- hole index is not important now, we identify holes by NodeId
  hole <- gets (length . holes) -- but anyway
  h <- addNode ("hole " ++ show hole) (parent, OpCustom (holeOp hole sig))
  st <- get
  put (st { holes = holes st :< (h, outPort)})
  pure h

filePrefix :: [String] -> Name -> Maybe Name
filePrefix prefixes (MkName (("checking",_):_filename:ns)) =
  hasPrefix ("globals" : prefixes) (MkName ns)

runCheckingInCompile :: Free CheckingSig t -> Compile t
runCheckingInCompile (Ret t) = pure t
runCheckingInCompile (Req (ELup e) k) = do
  emap <- gets (valueMap . store)
  runCheckingInCompile (k (M.lookup e emap))
runCheckingInCompile (Req _ _) = error "Compile monad found a command it can't handle"

-- To be called on top-level signatures which are already Inx-closed, but not
-- necessarily normalised.
compileSig :: Modey m -> CTy m Z -> Compile ([HugrType], [HugrType])
compileSig my cty = do
  (ss :->> ts) <- runCheckingInCompile (evalCTy S0 my cty)
  (,) <$> runReaderCompile (compileRo ss) store <*> runReaderCompile (compileRo ts) store

compileCTy :: CTy m n -> Reader Store PolyFuncType
compileCTy (ss :->> ts) = do
  ss <- compileRo ss
  ts <- compileRo ts
  pure (PolyFuncType [] (FunctionType ss ts bratExts))

compileRo :: Ro m i j -- The Ro that we're processing
          -> Reader Store [HugrType] -- The hugr type of the row
compileRo R0 = pure []
compileRo (RPr (_, ty) ro) = (:) <$> compileType ty <*> compileRo ro
compileRo (REx (_, k) ro) = (:) <$> compileType (kindType k) <*> compileRo ro

-- Val Z should already be eval'd at this point
compileType :: Val n -> Reader Store HugrType
compileType TQ = pure HTQubit
compileType TMoney = pure HTUnit
compileType TBit = pure (HTSum (SU (UnitSum 2)))
compileType TBool = pure (HTSum (SU (UnitSum 2)))
compileType TInt = pure hugrInt
compileType TNat = pure HTUSize
compileType TFloat = pure hugrFloat
compileType ty@(TCons _ _) = HTTuple <$> tuple ty
 where
  tuple :: Val n -> Reader Store [HugrType]
  tuple (TCons hd rest) = (:) <$> compileType hd <*> tuple rest
  tuple TNil = pure []
  tuple ty = error $ "Found " ++ show ty  ++ " in supposed tuple type"
compileType TNil = pure (HTTuple [])
compileType (TVec el _) = htList <$> compileType el
compileType (TList el)  = htList <$> compileType el
-- All variables are of kind `TypeFor m xs`, we already checked in `kindCheckRow`
-- But what do we do if we have a type arg?
compileType (VApp (VPar e) B0) = do
  Store tymap vmap <- ask
  case M.lookup e vmap of
    Nothing -> case M.lookup e tymap of
      Nothing -> error "wobba wobba"
      Just (EndType Kerny ty, _) -> compileType ty
      Just (EndType Braty (Right ty), _) -> compileType ty
      Just (EndType Braty (Left Nat), _) -> pure HTUSize
      Just (EndType Braty (Left (TypeFor Kernel [])), _) -> pure HTUnit
    Just v -> compileType v
    --Just (EndType Braty (Left _), _) -> pure (htTuple [])
-- VFun is already evaluated here, so we don't need to call `compileSig`
compileType (VFun _ cty) = HTFunc <$> compileCTy cty
compileType ty = error $ "todo: compile type " ++ show ty

compileGraphTypes :: Traversable t => t (Val Z) -> Compile (t HugrType)
compileGraphTypes = traverse $ \v -> do
  ty <- runCheckingInCompile (eval S0 v)
  runReaderCompile (compileType ty) store

-- Compile a list of types from the inputs or outputs of a node in the BRAT graph
compilePorts :: [(a, Val Z)] -> Compile [HugrType]
compilePorts = compileGraphTypes . fmap snd

setOp :: NodeId -> HugrOp -> Compile ()
setOp name op | track ("addOp " ++ show op ++ show name) False = undefined
setOp name op = onHugr (H.setOp name op)

registerCompiled :: Name -> NodeId -> Compile ()
registerCompiled from to | track (show from ++ " |-> " ++ show to) False = undefined
registerCompiled from to = do
  st <- get
  let new_compiled = M.alter (\Nothing -> Just to) from (compiled st)
  put (st { compiled = new_compiled })

compileConst :: NodeId -> SimpleTerm -> HugrType -> Compile NodeId
compileConst parent tm ty = do
  constId <- addNode "Const" (parent, OpConst (ConstOp (valFromSimple tm)))
  loadId <- case ty of
    HTFunc poly@(PolyFuncType [] _) ->
      addNode "LoadFunction" (parent, OpLoadFunction (LoadFunctionOp poly [] (FunctionType [] [HTFunc poly] [])))
    HTFunc (PolyFuncType _ _) -> error "Trying to compile function with type args"
    _ -> addNode "LoadConst" (parent, OpLoadConstant (LoadConstantOp ty))
  addEdge (Port constId 0, Port loadId 0)
  pure loadId

compileClauses :: NodeId -> [TypedPort] -> NonEmpty (TestMatchData m, Name) -> Compile [TypedPort]
compileClauses parent ins ((matchData, rhs) :| clauses) = do
  (ns, _) <- gets bratGraph
  -- RHS has to be a box, so it must have a function type
  outTys <- case nodeOuts <$> M.lookup rhs ns of
    Just [(_, VFun my cty)] -> compileSig my cty >>= (\(_, outs) -> pure outs)
    Just _ -> error "Expected 1 kernel function type from rhs"
    Nothing -> error "clause not found"

  -- Compile the match: testResult is the port holding the dynamic match result
  -- with the type `sumTy`
  let TestMatchData my matchSeq = matchData
  matchSeq <- compileGraphTypes (fmap (binderToValue my) matchSeq)

  let portTbl = zip (fst <$> matchInputs matchSeq) ins
  testResult <- compileMatchSequence parent portTbl matchSeq

  -- Feed the test result into a conditional
  makeConditional ("clause of " ++ show rhs) parent testResult [] [("didntMatch", didntMatch outTys)
                                                                  ,("didMatch", didMatch outTys)
                                                                  ]
 where
  didntMatch :: [HugrType] -> NodeId -> [TypedPort] -> Compile [TypedPort]
  didntMatch outTys parent ins = case nonEmpty clauses of
    Just clauses -> compileClauses parent ins clauses
    -- If there are no more clauses left to test, then the Hugr panics
    Nothing -> panic parent "no match!" ins outTys

  didMatch :: [HugrType] -> NodeId -> [TypedPort] -> Compile [TypedPort]
  didMatch outTys parent ins = gets bratGraph >>= \(ns,_) -> case M.lookup rhs ns of
    Just (BratNode (Box src tgt) _ _) -> do
      ctr@Ctr {parent=dfgId} <- freshNodeWithIO "DidMatch" parent
      setOp dfgId (OpDFG (DFG (FunctionType (snd <$> ins) outTys bratExts) []))
      compileBox ctr (src, tgt)
      for_ (zip (fst <$> ins) (Port dfgId <$> [0..])) addEdge
      pure $ zip (Port dfgId <$> [0..]) outTys
    Just _ -> error "RHS should be a box node"
    Nothing -> error " hingmy not found"

panic :: NodeId -> String -> [TypedPort] -> [HugrType] -> Compile [TypedPort]
panic parent msg ins outTys = do
  let sig = FunctionType (HTError : (snd <$> ins)) outTys ["BRAT"]
  signalConst <- addNodeWithInputs "ErrorSigConst"
                 (parent, OpConst (ConstOp (HVUSize 1))) [] [HTUSize]
  errSignal <- addNodeWithInputs "ErrorSigLoad"
               (parent, OpLoadConstant (LoadConstantOp HTUSize)) signalConst [HTUSize]

  msgConst <- addNodeWithInputs "ErrorStringConst"
              (parent, OpConst (ConstOp (HVString msg))) [] [HTString]
  errStr <- addNodeWithInputs "ErrorStringLoad"
            (parent, OpLoadConstant (LoadConstantOp HTString)) msgConst [HTString]
  errs <- addNodeWithInputs "MakeError"
          (parent, OpCustom (CustomOp "prelude" "MakeError"
                             (FunctionType
                              [HTUSize, HTString]
                              [HTOpaque "prelude" "error" [] TBAny]
                              []) [] [("source", "panic")]))
          (errSignal ++ errStr)
          [HTString]
  case errs of
    [err] -> let inRow = TASequence (TAType . snd <$> ins)
                 outRow = TASequence (TAType <$> outTys)
                 op = CustomOp "prelude" "panic" sig [inRow, outRow] [("source", "panic")]
             in addNodeWithInputs "Panic" (parent, OpCustom op) (err:ins) outTys
    _ -> error "wtf?"

data BoxInfo = BratBox () | KernBox

compileBox :: Container  -> (Name, Name) -> Compile BoxInfo
-- note: we used to compile only KernelNode's here, this may not be right
compileBox (Ctr parent srcN tgtN) (src, tgt) = do
  -- Compile Source
  map <- gets (fst . bratGraph)
  let node = map M.! src
  trackM ("compileSource (" ++ show parent ++ ") " ++ show src ++ " " ++ show node)
  let (kind, src_outs) = case node of
        (BratNode Source [] outs) -> (Brat, outs)
        (KernelNode Source [] outs) -> (Kernel, outs)
  srcTys <- compilePorts src_outs
  setOp srcN (OpIn (InputNode srcTys [("source", "Source"), ("parent", show parent)]))
  registerCompiled src srcN
  compileTarget parent tgtN tgt
  case kind of
    Brat -> pure $ BratBox ()
    Kernel -> pure KernBox

compileTarget :: NodeId -> NodeId -> Name -> Compile ()
compileTarget parent tgtN tgt = do
  node <- gets (fst . bratGraph) >>= \ns -> case M.lookup tgt ns of
    Just node -> pure node
    Nothing -> error "sad but true :("
  trackM ("compileTarget (" ++ show parent ++ ") " ++ show tgt ++ " " ++ show node)
  let tgt_ins = case node of
               (BratNode Target ins []) -> ins
               (KernelNode Target ins []) -> ins
  tgtTys <- compilePorts tgt_ins
  setOp tgtN (OpOut (OutputNode tgtTys [("source", "Target")]))
  edges <- compileInEdges parent tgt
  -- registerCompiled tgt tgtN -- really shouldn't be necessary, not reachable
  for_ edges (\(src, tgtPort) -> addEdge (src, Port tgtN tgtPort))

inEdges :: Name -> Compile [((OutPort, Val Z), Int)]
inEdges name = gets bratGraph <&> \(_, es) -> [((src, ty), portNum) | (src, ty, In edgTgt portNum) <- es, edgTgt == name]

compileInEdges :: NodeId -> Name -> Compile [(PortId NodeId, Int)]
compileInEdges parent name = do
  inEdges <- inEdges name
  catMaybes <$> for inEdges (\((src, _), tgtPort) -> getOutPort parent src <&> fmap (, tgtPort))

compileWithInputs :: NodeId -> Name -> Compile (Maybe NodeId)
compileWithInputs parent name = gets (M.lookup name . compiled) >>= \case
  Just nid -> pure (Just nid)
  Nothing -> do
    compileNode >>= \case
      Nothing -> pure Nothing
      Just (tgtNodeId, edges) -> do
        registerCompiled name tgtNodeId
        () <- for_ edges (\(src, tgtPort) -> addEdge (src, Port tgtNodeId tgtPort))
        pure $ Just tgtNodeId
 where
  -- If we only care about the node for typechecking, then drop it and return `Nothing`.
  -- Otherwise, NodeId of compiled node, and list of Hugr in-edges (source and target-port)
  compileNode :: Compile (Maybe (NodeId, [(PortId NodeId, Int)]))
  compileNode = case filePrefix ["decl"] name of
    Just _ -> error "Kernel contained call to global; should have been a splice"
    _ -> do
      (ns, _) <- gets bratGraph
      let node = case M.lookup name ns of
            Just node -> node
            Nothing -> error "AEewafoihwefh;"
      trackM ("compileNode (" ++ show parent ++ ") " ++ show name ++ " " ++ show node)
      nod_edge_info <- case node of
        (BratNode {}) -> error "Can't compile classical Brat"
        (KernelNode thing ins outs) -> compileNode' thing ins outs
      case nod_edge_info of
        Nothing -> pure Nothing
        Just (node, tgtOffset, extra_edges) -> do
          trans_edges <- compileInEdges parent name <&> map (second (+tgtOffset))
          pure $ Just (node, extra_edges ++ trans_edges)

  default_edges :: NodeId -> Maybe (NodeId, Int, [(PortId NodeId, Int)])
  default_edges nid = Just (nid, 0, [])

  compileNode' :: NodeType Kernel -> [(PortName, Val Z)] -> [(PortName, Val Z)]
                  -- Result is nodeid, port offset, *extra* edges
               -> Compile (Maybe (NodeId, Int, [(PortId NodeId, Int)]))
  compileNode' thing ins outs = case thing of
    Const tm -> default_edges <$> (compilePorts outs >>= (compileConst parent tm . head))
    Splice outPort@(Ex outNode _) -> do
      ins <- compilePorts ins
      outs <- compilePorts outs
      let sig = FunctionType ins outs bratExts
      case filePrefix ["prim"] outNode of
        -- If we're evaling a Prim, we add it directly into the kernel graph
        Just suffix -> do
          (ns, _) <- gets bratGraph
          case M.lookup outNode ns of
            Just (BratNode (Prim (ext,op)) _ [(_, VFun Kerny _)]) -> do
              default_edges
              <$>
              addNode (show suffix) (parent, OpCustom (CustomOp ext op sig [] []))
            x -> error $ "Expected a Prim kernel node but got " ++ show x
        -- All other evaled things are turned into holes to be substituted later

        Nothing -> default_edges <$> addHole parent sig outPort

    Source -> error "Source found outside of compileBox"

    Target -> error "Target found outside of compileBox"

    Id | Nothing <- filePrefix ["decl"] name -> default_edges <$> do
      -- not a top-level decl, just compile it as an Id (TLDs handled in compileNode)
      let [(_,ty)] = ins -- fail if more than one input
      ty <- runReaderCompile (compileType ty) store
      addNode "Id" (parent, OpNoop (NoopOp ty))

    Constructor c -> default_edges <$> do
      ins <- compilePorts ins
      case outs of
        [(_, VCon tycon args)] -> do
          outs <- compilePorts outs
          compileConstructor parent (tycon, args) c (FunctionType ins outs ["BRAT"])
    PatternMatch cs -> default_edges <$> do
      ins <- compilePorts ins
      outs <- compilePorts outs
      (Ctr dfgId inputNode outputNode) <- freshNodeWithIO "PatternMatch" parent
      setOp dfgId (OpDFG (DFG (FunctionType ins outs bratExts) []))
      setOp inputNode (OpIn (InputNode ins [("source", "PatternMatch"), ("parent", show dfgId)]))
      ccOuts <- compileClauses dfgId (zip (Port inputNode <$> [0..]) ins) cs
      setOp outputNode (OpOut (OutputNode (snd <$> ccOuts)  [("source", "PatternMatch"), ("parent", show dfgId)]))
      for_ (zip (fst <$> ccOuts) (Port outputNode <$> [0..])) addEdge
      pure dfgId
    Selector (PrefixName [] "cons") -> default_edges <$> do
      ins <- compilePorts ins
      outs <- compilePorts outs
      case (ins, outs) of
        ([HTList elemTy _], [_, _]) ->
          addNode "select_cons" (parent, OpCustom (CustomOp "builtin" "uncons" (FunctionType ins outs [])  [TAType elemTy] [("source", "selector")]))
    Selector _c -> error "Todo: selector"
    x -> error $ show x ++ " should have been compiled outside of compileNode"
compileConstructor :: NodeId -> (QualName, [Val Z]) -> QualName -> FunctionType -> Compile NodeId
-- TODO: Make a custom value for empty list, but something that can just be picked
-- up by the hugr model output... maybe? or better as JSON? not sure??
compileConstructor parent (CVec, [ty, _]) CNil _ = do
  elemTy <- runReaderCompile (compileType ty) store
  addNode "new_empty" (parent, OpCustom (listOp ListOp.New elemTy))
compileConstructor parent (tycon, _) con sig
  | Just b <- isBool con = do
      -- A boolean value is a tag which takes no inputs and produces an empty tuple
      -- This is the same thing that happens in Brat.Checker.Clauses to make the
      -- discriminator (makeRowTag)
      addNode "bool.tag" (parent, OpTag (TagOp (if b then 1 else 0) [[], []] [("hint", "bool")]))
  | otherwise = let name = "Constructor " ++ show tycon ++ "::" ++ show con in
                  addNode name (parent, constructorOp tycon con sig)
 where
  isBool :: QualName -> Maybe Bool
  isBool CFalse = Just False
  isBool CTrue = Just True
  isBool _ = Nothing


getOutPort :: NodeId -> OutPort -> Compile (Maybe (PortId NodeId))
getOutPort parent p@(Ex srcNode srcPort) = do
    -- Check if we should actually be using a different port because we're
    -- inside a lambda-lifted function and src comes in from the outside?
    lifted <- gets liftedOutPorts
    trackM $ show lifted
    case M.lookup p lifted of
      Just intercept -> pure $ Just intercept
      Nothing -> compileWithInputs parent srcNode <&> (\maybe -> maybe <&> flip Port srcPort)

-- We get a bunch of TypedPorts which are associated with Srcs in the BRAT graph.
-- Then, we'll perform a sequence of matches on those ports
-- Return a sum whose first component is the types we started with in the order
-- specified by the portTable argument.
--
-- In the happy path we return wires in the order of `matchOutputs`
-- otherwise, the order is the same as how they came in via the portTable
compileMatchSequence :: NodeId -- The parent node
                     -> [(Src  -- Things we've matched or passed through, coming from an Input node
                         ,TypedPort)] -- This portTable and `matchInputs` should be in the same order
                     -> MatchSequence HugrType
                     -> Compile TypedPort
compileMatchSequence parent portTable (MatchSequence {..}) = do
  unless
    ((second snd <$> portTable) == matchInputs)
    (error "compileMatchSequence assert failed")
  let sumTy = SoR [snd <$> matchInputs, snd <$> matchOutputs]
  case matchTests of
    (src, primTest):tests -> do
      -- Pick the port corresponding to the source we want to test
      let ((_, typedPort), (left, right)) = head $ filter ((src ==) . fst . fst) (foci portTable)
      let others = left <>> right
      -- Compile the primitive test, giving us a single `testResult` port with a
      -- sum type (either the thing we looked at or it's pieces) and a bunch of
      -- other inputs
      testResult <- compilePrimTest parent typedPort primTest
      let testIx = length left
      let remainingMatchTests = MatchSequence (primTestOuts primTest ++ (second snd <$> others)) tests matchOutputs
      ports <- makeConditional ("matching " ++ show (src, primTest)) parent testResult (snd <$> others)
               [("didNotMatch", didNotMatchCase testIx sumTy)
               ,("didMatch",    didMatchCase testIx (primTest, snd typedPort) remainingMatchTests sumTy)]
      case ports of
        (port:_) -> pure port
        _ -> error $ "Expected at least one output port from makeConditional: got\n  " ++ show ports

    [] -> do
      -- Reorder into `matchOutputs` order
      let ins = reorderPortTbl portTable (fst <$> matchOutputs)
      -- Need to pack inputs into a tuple before feeding them into a tag node
      ports <- makeRowTag "Success" parent 1 sumTy ins
      case ports of
        [port] -> pure port
        _ -> error "Expected one port out of tag node"
 where
  reorderPortTbl :: [(Src, TypedPort)] -> [Src] -> [TypedPort]
  reorderPortTbl portTbl = fmap (fromJust . flip lookup portTbl)

  didMatchCase :: Int -- The index to put the rebuilt thing back in the wires in case of failure
               -> (PrimTest HugrType  -- The test that just matched, for book keeping
                  ,HugrType) -- and the type of the thing it was done on,
               -> MatchSequence HugrType -- The remaining tests for further matching
               -> SumOfRows
               -> NodeId
               -> [TypedPort]
               -> Compile [TypedPort]
  didMatchCase ix (prevTest, oldTy) ms@(MatchSequence{..}) sumTy parent ins = do
    -- Remember which port a src corresponds to
    let portTable = zip (fst <$> matchInputs) ins
    didAllTestsSucceed <- compileMatchSequence parent portTable ms
    makeConditional ("all matched (" ++ show ix ++ ")") parent didAllTestsSucceed []
      [("Undo", undo)
      ,("AllMatched", allMatched)
      ]
   where
    -- All of the results from tests will be at the front of `ins`.
    undo :: NodeId
         -> [TypedPort]
         -> Compile [TypedPort]
    undo parent ins = do
      -- Test results, and the rest of the inputs
      let (refined, other) = splitAt (length (primTestOuts prevTest)) ins
      undoPort <- undoPrimTest parent refined oldTy prevTest
      -- Put it back in the right place
      let (as, bs) = splitAt ix other
      let ins = as ++ undoPort : bs
      makeRowTag "Fail_Undo" parent 0 sumTy ins

    allMatched :: NodeId -> [TypedPort] -> Compile [TypedPort]
    allMatched parent = makeRowTag "AllMatched" parent 1 sumTy

  didNotMatchCase :: Int -- The index at which to put the thing we inspected in outputs
                  -> SumOfRows
                  -> NodeId
                  -> [TypedPort]
                  -> Compile [TypedPort]
  didNotMatchCase _ _ _ [] = error "No scrutinee input in didNotMatchCase"
  didNotMatchCase ix sumTy parent (scrutinee:ins) = do
    let (as, bs) = splitAt ix ins
    -- We need to wire inputs to a `Tag0`, but bringing the tested src back to
    -- the original position
    let ins = as ++ scrutinee:bs
    makeRowTag "DidNotMatch" parent 0 sumTy ins

makeHugrBool :: String -> NodeId -> Bool -> Compile [TypedPort]
makeHugrBool hint parent b =
  let tag = if b then 1 else 0 in
    addNodeWithInputs (hint ++ "_bool") (parent, OpTag (TagOp tag [[],[]] [])) [] [boolTy]
 where
  boolTy = HTSum (SU (UnitSum 2))

makeRowTag :: String -> NodeId -> Int -> SumOfRows -> [TypedPort] -> Compile [TypedPort]
makeRowTag hint parent tag sor@(SoR sumRows) ins =
  if sumRows !! tag == (snd <$> ins)
  then addNodeWithInputs (hint ++ "_Tag") (parent, OpTag (TagOp tag sumRows [("hint", hint), ("tag", show tag), ("row", show (sumRows!!tag))])) ins [compileSumOfRows sor]
  else error $ "In makeRowTag " ++ hint ++ ", Elements " ++ show (snd <$> ins) ++ " do not match tag " ++ show tag ++ " of " ++ show sumRows

getSumVariants :: HugrType -> [[HugrType]]
getSumVariants (HTSum (SU (UnitSum n))) = replicate n []
getSumVariants (HTSum (SG (GeneralSum rows))) = rows
getSumVariants ty = error $ "Expected a sum type, got " ++ show ty


-- This should only be called by the logic which creates conditionals, because
-- wires that exist in the brat graph are already going to be added at the end.
addNodeWithInputs :: String -> (NodeId, HugrOp)
                  -> [TypedPort] -- Inputs
                  -> [HugrType] -- The types of the outputs
                  -> Compile [TypedPort] -- The output wires
addNodeWithInputs name op inWires outTys = do
  nodeId <- addNode name op
  for_ (zip (fst <$> inWires) (Port nodeId <$> [0..])) addEdge
  pure $ zip (Port nodeId <$> [0..]) outTys

makeConditional :: String    -- Label
                -> NodeId    -- Parent node id
                -> TypedPort -- The discriminator
                -> [TypedPort] -- Other inputs
                -> [(String, NodeId -> [TypedPort] -> Compile [TypedPort])] -- Must be ordered
                -> Compile [TypedPort]
makeConditional lbl parent discrim otherInputs cases = do
  condId <- freshNode "Conditional" parent
  let rows = getSumVariants (snd discrim)
  outTyss_cases <- for (zip (zip [0..] cases) rows) (\((ix, (name, f)), row) -> makeCase condId name ix (row ++ (snd <$> otherInputs)) f)
  let outTys = if allRowsEqual (fst <$> outTyss_cases)
               then fst (head outTyss_cases)
               else error $ "Conditional output types didn't match: " ++ show (fst <$> outTyss_cases)
  let condOp = OpConditional (Conditional rows (snd <$> otherInputs) outTys [("label", lbl)])
  setOp condId condOp
  onHugr $ H.setFirstChildren condId (snd <$> outTyss_cases)
  addEdge (fst discrim, Port condId 0)
  traverse_ addEdge (zip (fst <$> otherInputs) (Port condId <$> [1..]))
  pure $ zip (Port condId <$> [0..]) outTys
 where
  makeCase :: NodeId
           -> String
           -> Int
           -> [HugrType]
           -> (NodeId -> [TypedPort] -> Compile [TypedPort])
           -> Compile ([HugrType], NodeId)
  makeCase parent name ix tys f = do
    (Ctr caseId inpId outId) <- freshNodeWithIO name parent
    setOp inpId (OpIn (InputNode tys [("source", "makeCase." ++ show ix), ("context", lbl ++ "/" ++ name), ("parent", show parent)]))
    outs <- f caseId (zipWith (\offset ty -> (Port inpId offset, ty)) [0..] tys)
    let outTys = snd <$> outs
    setOp outId (OpOut (OutputNode outTys [("source", "makeCase")]))
    for_ (zip (fst <$> outs) (Port outId <$> [0..])) addEdge
    setOp caseId (OpCase (Case (FunctionType tys outTys bratExts) [("name",lbl ++ "/" ++ name)]))
    pure (outTys, caseId)

  allRowsEqual :: [[HugrType]] -> Bool
  allRowsEqual [] = True
  allRowsEqual [_] = True
  allRowsEqual (x:xs) = all (x==) xs

assertOne :: Show a => [a] -> Compile a
assertOne [a] = pure a
assertOne xs = error $ "assertOne failed: got " ++ show xs

-- For the sake of undoing tests, we have to return the original scrutinee if
-- the test fails. So we return a sum type with the original type on the left
-- and the refined values on the right.
compilePrimTest :: NodeId
                -> TypedPort -- The thing that we're testing
                -> PrimTest HugrType -- The test to run
                -> Compile TypedPort
compilePrimTest parentId port@(_, ty@(HTSum (SU (UnitSum 2)))) (PrimCtorTest con CBit _ [])
 | Just cases <- casesFor con = do
  makeConditional "bool_discrim" parentId port [port] cases >>= \case
    [condOut] -> pure condOut
    _ -> error "Invalid"
 where
  casesFor CTrue = Just [("lift", left), ("success", constUnit)]
  casesFor CFalse = Just [("success", constUnit), ("lift", left)]
  casesFor _  = Nothing

  left :: NodeId
       -> [TypedPort]
       -> Compile [TypedPort]
  left parentId [inp] = makeRowTag "lift_bool" parentId 0 (SoR [[ty],[]]) [inp]

  constUnit :: NodeId -> [TypedPort] -> Compile [TypedPort]
  constUnit parentId [_] = makeRowTag "unit" parentId 1 (SoR [[ty], []]) []

-- This can only succeed, so we don't need to bother with a conditional!
compilePrimTest parentId (_, HTUnit) (PrimCtorTest CNil CNil _ []) =
  makeRowTag "right" parentId 1 (SoR [[HTUnit], []]) [] >>= assertOne
-- I'm doing something stupid here, but haven't worked out how...
compilePrimTest parentId (_, HTUnit) (PrimCtorTest CCons CCons _ _) =
  makeRowTag "left" parentId 0 (SoR [[HTUnit], []]) [] >>= assertOne
compilePrimTest parentId port@(_, tup@(HTTuple (hd:tls))) (PrimCtorTest CCons CCons _ _) = do
  outs <- addNodeWithInputs "tuple::uncons" (parentId, OpUnpackTuple (UnpackTupleOp (hd:tls))) [port] (hd:tls)
  case outs of
    (hdWire:tlWires) -> do
      tlTup <- assertOne =<< addNodeWithInputs "tuple::cons" (parentId, OpMakeTuple (MakeTupleOp tls)) tlWires [HTTuple tls]
      makeRowTag "right" parentId 1 (SoR [[tup], [hd, HTTuple tls]]) [hdWire, tlTup] >>= assertOne


--  makeRowTag "true" parentId 1 (SoR [[HTUnit]]) [] >>= assertOne

--compilePrimTest _parentId port@(_, HTUnit) (PrimCtorTest CNil CNil _ []) = pure port
{-
                                                                               do
  let sig = FunctionType [HTUnit] [] []
      op = OpCustom (CustomOp "builtin" "delete_unit" sig [] [("source", "compilePrimTest")])
  -- Don't know if it's linear or not, so we have to discard?
  discardNode <- addNode "discard_empty" (parentId, op)
  addEdge (fst port, Port discardNode 0)
  onHugr (registerNoOutputs discardNode)
  pure ()
  makeRowTag "true" parentId 1 (SoR [[listTy], []]) [] >>= assertOne
-}

compilePrimTest parentId port@(_, listTy@(HTList elemTy bound)) (PrimCtorTest con CVec _ outs) = case (con,outs) of
  (CNil, []) -> do
    when (bound == TBAny) $ do
      -- TODO: janky AF?
      discardNode <- addNode "discard_empty" (parentId, OpCustom (listOp ListOp.Discard elemTy))
      addEdge (fst port, Port discardNode 0)
      onHugr (registerNoOutputs discardNode)
      pure ()
    makeRowTag "true" parentId 1 (SoR [[listTy], []]) [] >>= assertOne
  (CCons, [_,_]) ->
    addNodeWithInputs "unconsPT" (parentId, addMetadata [("Source", "unconsPT")] $ OpCustom (listOp ListOp.Pop elemTy)) [port] [listTy, HTOption [elemTy]] >>= \case
      [tl, hd_option] -> do
        let sumTy = SoR [[listTy], [elemTy,listTy]]
        outs <- makeConditional "option_unwrap" parentId hd_option [tl]
          [("panic_if_none", \cond [tl] -> do
              outs <- panic cond "unwrapped none" [tl] [snd tl]
              makeRowTag "panic" cond 0 sumTy outs)
          ,("unpack", \cond [hd,tl] -> makeRowTag "pure" cond 1 sumTy [hd,tl])
          ]
        assertOne outs
      _ -> error "impossible"
  (CSnoc, [_tl,_hd]) -> error "todo"
  (CConcatEqEven, [_l,_r]) -> error "todo"
  (CConcatEqOdd, [_l,_m,_r]) -> error "todo"
  (CRiffle, [_odds,_evens]) -> error "todo"
  _ -> error "Bad constructor for vec"

compilePrimTest parent (port, ty) (PrimCtorTest c tycon unpackingNode outputs) = do
  let sumOut = HTSum (SG (GeneralSum [[ty], snd <$> outputs]))
  let sig = FunctionType [ty] [sumOut] ["BRAT"]
  testId <- addNode ("PrimCtorTest " ++ show c)
            (parent
            ,OpCustom (CustomOp
                       "BRAT"
                       ("PrimCtorTest::" ++ show tycon ++ "::" ++ show c)
                       sig
                       []
                       [("source", "compilePrimTest")]))
  addEdge (port, Port testId 0)
  registerCompiled unpackingNode testId
  pure (Port testId 0, sumOut)
compilePrimTest parent port@(_, ty) (PrimLitTest tm) = do
  -- Make a Const node that holds the value we test against
  constId <- addNode "LitConst" (parent, OpConst (ConstOp (valFromSimple tm)))
  loadPort <- head <$> addNodeWithInputs "LitLoad" (parent, OpLoadConstant (LoadConstantOp ty))
                       [(Port constId 0, ty)] [ty]
  -- Connect to a test node
  let sumOut = HTSum (SG (GeneralSum [[ty], []]))
  let sig = FunctionType [ty, ty] [sumOut] ["BRAT"]
  head <$> addNodeWithInputs ("PrimLitTest " ++ show tm)
           (parent, OpCustom (CustomOp "BRAT" ("PrimLitTest::" ++ show ty) sig [] []))
           [port, loadPort]
           [sumOut]

-- Shouldn't be used for bool constructors
constructorOp :: QualName -> QualName -> FunctionType -> HugrOp
--constructorOp CBit CTrue (FunctionType [] [HTSum (SU (UnitSum 2))] _) = makeRowTag "constructorOp"
constructorOp CVec CCons sig@(FunctionType [elemTy, _] _ _)
 = OpCustom (CustomOp "builtin" "Vec::cons" sig [TAType elemTy] [("source", "constructorOp")])
constructorOp CVec CSnoc sig@(FunctionType [_, elemTy] _ _)
 = OpCustom (CustomOp "builtin" "Vec::snoc" sig [TAType elemTy] [("source", "constructorOp")])
-- TODO: N.B. We have planned to delete this constructor and replace it with an
-- `Entuple` node in the BRAT graph that takes all of the elements at once,
-- rather than make cons-lists piecemeal. Hence, the ineffiency here can be ignored.
constructorOp CCons CCons sig@(FunctionType [hd,tl] [_out] _)
 = OpCustom (CustomOp "builtin" "Tuple::cons" sig [TAType hd, TAType tl] [])
-- OpMakeTuple (MakeTupleOp tupleContents)
constructorOp CNil CNil (FunctionType {}) = OpMakeTuple (MakeTupleOp [])

undoPrimTest :: NodeId
             -> [TypedPort] -- The inputs we have to put back together
             -> HugrType -- The type of the thing we're making
             -> PrimTest HugrType -- The test to undo
             -> Compile TypedPort
undoPrimTest parent [] (HTSum (SU (UnitSum 2))) (PrimCtorTest con CBit _ _)
 | Just b <- isBool con
 = makeHugrBool "undoPrimTest" parent b >>= \case
     [bool] -> pure bool
     _ -> error "invalid thing"
 where
  isBool CFalse = Just False
  isBool CTrue = Just True
  isBool _ = Nothing
undoPrimTest parent [] ty@(HTList elemTy _) (PrimCtorTest CNil CVec _ _) = do
  -- Copied from compileConstructor out of laziness
  emptyList <- addNode "new_empty" (parent, OpCustom (listOp ListOp.New elemTy))
  pure (Port emptyList 0, ty)
undoPrimTest parent inPorts outTy (PrimCtorTest c tycon _ _) = do
  let sig = FunctionType (snd <$> inPorts) [outTy] ["BRAT"]
  head <$> addNodeWithInputs
           ("UndoCtorTest " ++ show c)
           (parent, constructorOp tycon c sig)
           inPorts
           [outTy]
undoPrimTest parent inPorts outTy (PrimLitTest tm) = do
  unless (null inPorts) $ error "Unexpected inPorts"
  constId <- addNode "LitConst" (parent, OpConst (ConstOp (valFromSimple tm)))
  head <$> addNodeWithInputs "LitLoad" (parent, OpLoadConstant (LoadConstantOp outTy))
           [(Port constId 0, outTy)] [outTy]

{-
vectoriseKernel :: (Namespace, Store, Graph)
                -> String -> Name
                -> (HugrGraph NodeId, [(NodeId, OutPort)])
vectoriseKernel = undefined
-}

compileKernel :: (Namespace, Store, Graph)
              -> String -> Name
              -> (HugrGraph NodeId, [(NodeId, OutPort)])
compileKernel (nsp, store, g@(ns, _)) desc name = (hgr, holelist) where
  (src_tgt, outs) = case M.lookup name ns of
      -- All top-level functions are compiled into Box-es, which should look like this:
    Just (BratNode (Box src tgt) [] outs) -> ((src, tgt), outs)
    Just nt -> error $ "Can only compile Box nodes, not " ++ show nt ++ " (for " ++ show name ++ ")"
    Nothing -> error "Kernel not found"
  cty = case outs of
    [(_, VFun Kerny cty)] -> cty
  (startHugr, nsp') = runState (H.new desc (OpDFG $ DFG (FunctionType hInTys hOutTys bratExts) [])) nsp
  (hgr, holelist) = flip evalState (makeCS (g, nsp', store) startHugr) $ do
    ctr <- makeIO desc (H.getRoot startHugr)
    compileBox ctr src_tgt >>= \case
      BratBox () -> error "Not a kernel box?"
      KernBox -> do
        hugr <- gets hugr
        hs <- gets holes
        trackM ("HOLES\n" ++ show hs)
        pure (hugr, hs <>> [])

  -- For some reason, we have [] -> [] coming back from here
  (hInTys, hOutTys) = case runLocalChecking (evalCTy S0 Kerny cty) of
    ss :->> ts -> (runReader (compileRo ss) store, runReader (compileRo ts) store)

  runLocalChecking :: Free CheckingSig t -> t
  runLocalChecking (Ret t) = t
  runLocalChecking (Req (ELup e) k) = runLocalChecking (k (M.lookup e (valueMap store)))
  runLocalChecking (Req _ _) = error "Compile monad found a command it can't handle"
