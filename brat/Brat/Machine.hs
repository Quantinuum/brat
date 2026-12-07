module Brat.Machine (interpretGraph) where

import Brat.Checker.Monad (CaptureSets)
import Brat.Checker.Types (Store, initStore)
import Brat.Compile.Hugr (Container(..)
                         ,addEdge, addNode
                         ,compileKernel, hugr
                         ,makeCS, makeIO, onHugr
                         )
import Brat.Constructors.Patterns
import Brat.Load (VMod)
import Brat.Naming (Name, Namespace, split)
import Brat.Graph (Graph, NodeType (..), Node (BratNode), wiresTo, MatchSequence (..), PrimTest (..), TestMatchData (..), emptyGraph)
import Brat.QualName (QualName(..), plain)
import Brat.Syntax.Simple (SimpleTerm(..))
import Brat.Syntax.Common
import Brat.Syntax.Value

import Data.Hugr
import qualified Data.HugrGraph as HG
import Hasochism

import Control.Monad.State (execState, gets, evalState)
import Data.Foldable (for_)
import qualified Data.Text.Lazy as T
import Data.Maybe (fromMaybe, fromJust, isNothing)
import Data.List (intercalate, uncons)
import Data.List.NonEmpty (NonEmpty(..))
import qualified Data.Map as M
import qualified Data.Set as S
import Bwd
import Util (mapLup, zipSameLength)

import Debug.Trace

type GraphInfo = (Graph, Store, Namespace, CaptureSets)

interpretGraph :: (Namespace, VMod) -> String -> Either T.Text (HG.HugrGraph HG.NodeId)
interpretGraph (root, (declEnv, _, st, outerGraph, capSets)) runFunc = do
    let venv = M.map fst declEnv
    --print (show outerGraph)
    let outPorts = [op | (NamedPort op _, _ty) <- venv M.! plain runFunc]
    let outTask = evalPorts (outerGraph, st, root, capSets) (B0 :< BratValues M.empty) B0 outPorts
    -- we hope outTask is a Finished. Or a Suspend.
    case outTask of
      Finished [KernelV hugr] -> Right hugr
      Finished vals -> Left $ T.pack $ "Finished with: " ++ showSpaced vals
      _ -> Left $ T.pack $ show outTask

showSpaced :: [Value] -> String
showSpaced = intercalate ", " . fmap show

data Frame where
    BratValues :: EvalEnv -> Frame
    -- In process of evaluating a list of OutPorts: (values computed, ports still needed)
    -- (excluding the one that's in process of being evaluated)
    EvalPorts :: Bwd Value -> [OutPort] -> Frame
    -- We're waiting for a task to deliver us all of the inputs for this node,
    -- goal is to deliver the single requested OutPort (after evaluating the node)
    AwaitNodeInputs :: OutPort -> Frame
    -- Waiting for a task to deliver us all of the outputs for a node,
    -- goal is to deliver the single requested OutPort.
    SelectFromNodeOutputs :: OutPort -> Frame
    -- have arguments to function, waiting for the function:
    CallWith :: [Value] -> Frame
    ReturnTo :: Bwd Frame -> Frame
    Alternatives :: [(TestMatchData Brat, Name)] -> [Value] -> Frame
    PerformMatchTests :: [(Src, PrimTest (BinderType Brat))] -> [(Src, BinderType Brat)] -> Name -> Frame
    DoSplices :: HG.HugrGraph HG.NodeId -> HG.NodeId -> [(HG.NodeId, OutPort)] -> Frame
    -- Remaining thunks with their inputs, and rows output by prior thunks
    VectorisedFuncs :: [(BratThunk, [Value])] -> Bwd [Value] -> Frame

divider = replicate 78 '-'

instance Show Frame where
  show f = unlines $
   [""
   ,divider
   ] ++ showFrame f

showFrame :: Frame -> [String]
showFrame (BratValues env) = ["BratValues", show env]
showFrame (EvalPorts vz ports) = ["EvalPorts", show vz, "<-- You are here -->", show ports]
showFrame (AwaitNodeInputs out) = ["AwaitNodeInputs", show out ++ "<-- You are here"]
showFrame (SelectFromNodeOutputs out) = ["SelectFromNodeOutputs", show out]
showFrame (CallWith vz) = ["CallWith", show vz]
showFrame (ReturnTo fz) = "ReturnTo" : (("> " ++) <$> showFrames fz)
showFrame (Alternatives matches vz) = ["Alternatives", show matches, show vz]
showFrame (PerformMatchTests tests srcs node) = ["PerformMatchTests", show tests, show srcs, show node] -- TODO
showFrame (DoSplices hg src hugrs) = ["DoSplices", show hg, show src, show hugrs]
showFrame (VectorisedFuncs ths outs) = ["VectorisedFuncs", "remaining " ++ show (length ths) ++ " thunks", show outs]
showFrames :: Bwd Frame -> [String]
showFrames = foldMap (\f -> divider : showFrame f)

data Task where
    Suspend :: [Frame] -> Task -> Task
    -- A single Outport value is ready; searches for EvalPorts or DoSplices to use it.
    Use :: Value -> Task
    -- Finished computing a list of values (all outputs of one node);
    -- searches for SelectFromNodeOutputs to use one, or is final result (of interpretGraph or ReturnTo).
    Finished :: [Value] -> Task
    -- Try the next clause in an Alternatives
    TryNextMatch :: Task
    -- No clause in an Alternatives matched
    NoMatch :: Task
    StuckOnNode :: Name -> Node -> Task
  deriving Show

lookupOutport :: Bwd Frame -> OutPort -> Maybe Value
lookupOutport B0 _ = Nothing
-- TODO: Might we need to look beyond the most local cache?
-- Believe "CaptureSets" are computed to ensure we don't need to.
lookupOutport (_ :< BratValues env) p = M.lookup p env
--lookupOutport (_ :< BratValues env) p | Just v <- M.lookup p env = Just v
lookupOutport (fz :< _) p = lookupOutport fz p

evalPorts :: GraphInfo -> Bwd Frame -> Bwd Value -> [OutPort] -> Task
-- EvalPorts is "missing" one input (between valz and ports), i.e. the one that's the current Task
-- (whereas evalPorts has them all)
evalPorts g fz valz (p:ps) = evalPort g (fz :< EvalPorts valz ps) p
evalPorts g fz valz [] = run g fz (Finished (valz <>> []))

-- Evaluates a port (or retrieves value from cache)
evalPort :: GraphInfo -> Bwd Frame -> OutPort -> Task
evalPort gi fz p@(Ex name _) = case lookupOutport fz p of
    Just v -> run gi fz (Use v)
    Nothing -> evalNodeInputs gi (fz :< AwaitNodeInputs p) name

getNodeInputs :: GraphInfo -> Name -> [OutPort]
getNodeInputs (g, _, _, _) name = M.elems (M.fromList [(tgtPort, src) | (src, _, In _ tgtPort) <- wiresTo name g])

evalNodeInputs :: GraphInfo -> Bwd Frame -> Name -> Task
evalNodeInputs gi fz name =
    -- might be good to check M.keys == [0,1,....] here
    evalPorts gi fz B0 (getNodeInputs gi name)

updateCache (fz :< BratValues env) port_vals = fz :< BratValues (foldr (uncurry M.insert) env port_vals)
updateCache (fz :< f) pvs = updateCache fz pvs :< f
-- updateCache B0 pvs = B0 :< (M.fromList pvs)

evalSplices :: GraphInfo -> Bwd Frame -> HG.HugrGraph HG.NodeId -> [(HG.NodeId, OutPort)] -> Task
evalSplices gi fz hugr [] = run gi fz (Finished [KernelV hugr])
evalSplices gi fz hugr ((nid, outport):rest) =
    evalPort gi (fz :< DoSplices hugr nid rest) outport

runVectorisedThunks :: GraphInfo -> Bwd Frame -> [(BratThunk, [Value])] -> Bwd [Value] -> Task
runVectorisedThunks gi fz [] outs = run gi fz (Finished $ transposeRows2V $ outs <>> [])
 where
  -- outs accumulates a [Value] from each thunk, being a row.
  -- assemble corresponding elements from each row into a VecV,
  -- being that element of the output row of the vectorised thunk.
  transposeRows2V :: [[Value]] -> [Value]
  transposeRows2V rows = let rows' = map uncons rows
    in if all isNothing rows'
       then []
       else let (hds, tls) = unzip (map fromJust rows') in VecV hds : transposeRows2V tls
runVectorisedThunks gi fz ((th, inputs):ths) outs =
    runThunk gi (fz :< VectorisedFuncs ths outs) th inputs

run :: GraphInfo -> Bwd Frame -> Task -> Task
--run g fz t | trace ("RUN: " ++ show fz ++ "\n" ++ show t) False = undefined

runThunk :: GraphInfo -> Bwd Frame -> BratThunk -> [Value] -> Task
runThunk gi fz (BratClosure env src tgt) inputs =
    let env_with_args = foldr (uncurry M.insert) env [(Ex src off, val) | (off, val) <- zip [0..] inputs]
    in evalNodeInputs gi (fz :< BratValues env_with_args) tgt
runThunk (g,st,ns,cs) fz (BratPrim ext op _cty) inputs
 | (hugrNS,newRoot) <- split "hugr" ns, Just outs <- runPrim hugrNS (ext,op) inputs = run (g,st,newRoot,cs) fz (Finished outs)
runThunk gi fz (VectorisedThunks ths) inputs =
  runVectorisedThunks gi fz (fromJust $ zipSameLength ths $ transposeV2Rows inputs) B0
 where
  -- inputs to the vectorised thunk are a row of vectors;
  -- we run thunk#1 on the row formed from element#1 of each vector, and so on.
  transposeV2Rows :: [Value] -> [[Value]]
  transposeV2Rows vs
    | all isEmptyVecV vs = []
    | otherwise = let (hds, tls) = unzip $ map (\(VecV (hd:tl)) -> (hd, VecV tl)) vs in hds : transposeV2Rows tls
  isEmptyVecV :: Value -> Bool
  isEmptyVecV (VecV []) = True
  isEmptyVecV _ = False
runThunk _ _ bth vs = error (unwords ["runThunkE",show bth,show vs])

-- Evaluate a node given its inputs (graph edges, excluding e.g. func to Eval)
evalNode :: GraphInfo -> Bwd Frame -> Name -> [Value] -> Task
evalNode gi@(g@(nodes, _), st, root, cs) fz n ins = case mapLup "evalNode" nodes n of
  --nw | trace ("EVALNODE " ++ show nw) False -> undefined
  (BratNode (Const st) _ _) -> run gi fz (Finished [evalSimpleTerm st])
  (BratNode (ArithNode op) _ _) -> run gi fz (Finished [evalArith op ins])
  (BratNode Id _ _) -> run gi fz (Finished ins)
  (BratNode (Eval func) _ _) -> evalPort gi (fz :< CallWith ins) func
  (BratNode (Box _ _) [] [(_, VFun Kerny _)]) ->
      let (sub, newRoot) = split "box" root
          (hugr, splices) = compileKernel (sub, st, g) "box" n
      in evalSplices (g, st, newRoot, cs) fz hugr splices
  (BratNode (Box src tgt) _ _) ->
      let captureSet = fromMaybe M.empty (M.lookup n cs)
          capturedSrcs = S.fromList [src | (NamedPort src _name, _ty) <- concat (M.elems captureSet)]
      in run gi fz (Finished [ThunkV $ BratClosure (captureEnv fz capturedSrcs) src tgt])
  (BratNode (PatternMatch (c:|cs)) _ _) -> run gi (fz :< Alternatives (c:cs) ins) TryNextMatch
  (BratNode (Constructor c) _ [(_,ty)]) -> run gi fz (Finished [evalConstructor ty c ins])
  (BratNode (Dummy _) _ _) -> run gi fz (Finished [DummyV])
  (BratNode (Prim (ext, op)) [] [(_, VFun Braty cty)]) -> run gi fz (Finished [ThunkV (BratPrim ext op cty)])
  (BratNode (Selector stor) [(_,VCon tycon _)] _)
   | [in_] <- ins
   , Just vs <- testCtor tycon stor in_
   = run gi fz (Finished vs)
  (BratNode Replicate _ _) -> case ins of
    [IntV n, elem] -> run gi fz (Finished [VecV (replicate n elem)])
  (BratNode MapFun _ _) -> case ins of
    -- We have a vector (or vec of vecs, n-dimensions) of functions
    [IntV len, VecV funs] -> case dig len funs of
      Left _hg -> undefined
      Right thunk -> run gi fz (Finished [thunk])
  nw -> run gi fz (StuckOnNode n nw)
 where
   -- Assuming a tree of VecV's whose leaf values are ThunkV's,
   -- Convert the bottom level of VecV's to VectorisedFuncs.
   -- We assume the tree is of uniform height (and arity at each *level*,
   -- perhaps varying between levels), this should be guaranteed by the checker.
   -- (TODO: consider encoding the expected levels/arities in the MapFun?)
  dig :: Int -> [Value] -> Either (HG.HugrGraph HG.NodeId) Value
  dig n vals | trace ("dig " ++ show n ++ "\n" ++ unlines (("  " ++).show <$> vals) ++ "----------------------------------------") False = undefined
  dig n vals
   | Just vecs <- traverse getVecs vals = case traverse id vecs of
     Right vs -> Right (VecV vs)
     Left _ -> undefined
   | Just ths <- mapM getThunks vals
   , n == length vals = case homogenous ths of
     Just (Right ths) -> Right . ThunkV . VectorisedThunks $ ths
   where
    homogenous :: [Either a b] -> Maybe (Either [a] [b])
    homogenous [] = Just (Right [])
    homogenous (x:xs) = ((x,) <$> homogenous xs) >>= \case
      (Right x, Right xs) -> Just $ Right (x:xs)
      (Left x,  Left xs) -> Just $ Left (x:xs)
      (_, _) -> Nothing

    getVecs :: Value -> Maybe (Either (HG.HugrGraph HG.NodeId) Value)
    getVecs (VecV x) = Just (dig n x)
    getVecs _ = Nothing

    getThunks :: Value -> Maybe (Either (HG.HugrGraph HG.NodeId) BratThunk)
    getThunks (ThunkV th) = Just (Right th)
    getThunks (KernelV th) = Just (Left th)
    getThunks _ = Nothing


-- Tasks that unwind the stack looking for what to do with the result
----Suspend
run gi (fz :< f) (Suspend fs t) = run gi fz (Suspend (f:fs) t)
run _ B0 t@(Suspend _ _) = t
---- Use (single value)
run gi (fz :< EvalPorts valz rem) (Use v) = evalPorts gi fz (valz :< v) rem
run gi (fz :< DoSplices hugr nid rest) (Use v) =
    let (KernelV sub_hugr) = v
        hugr' = execState (HG.splicePrepend nid sub_hugr) hugr
    in evalSplices gi fz hugr' rest
run gi (fz :< CallWith inputs) (Use (ThunkV th)) = runThunk gi (B0 :< ReturnTo fz) th inputs

---- Finished (list of values)
run gi (fz :< AwaitNodeInputs req@(Ex name _)) (Finished inputs) =
    evalNode gi (fz :< SelectFromNodeOutputs req) name inputs
run gi (fz :< SelectFromNodeOutputs (Ex name offset)) (Finished outputs) =
    run gi (updateCache fz [(Ex name i, val) | (i, val) <- zip [0..] outputs]) (Use (outputs !! offset))
run gi (B0 :< ReturnTo fz) (Finished vals) = run gi fz (Finished vals)

-- TryNextMatch
run gi (fz :< Alternatives [] _) TryNextMatch = run gi fz NoMatch
run gi (fz :< Alternatives ((TestMatchData _ ms, box):cs) ins) TryNextMatch =
    let MatchSequence matchInputs matchTests matchOutputs = ms
        testInputs = M.fromList (fromJust $ zipSameLength [src | (NamedPort src _,_ty) <- matchInputs] ins)
        outEnv = doAllTests testInputs matchTests
    in case {-trace ("outEnv: " ++ show outEnv ++ "\nmatchOutputs: " ++ show matchOutputs)-} outEnv of
        Nothing -> run gi (fz :< Alternatives cs ins) TryNextMatch
        Just env ->
            let vals = [miniEval gi env src | (NamedPort src _, _) <- matchOutputs]
            in evalPort gi (fz :< CallWith vals) $ Ex box 0

-- Next element of VectorisedFuncs
run gi (fz :< VectorisedFuncs th_inps outs) (Finished vals) =
  runVectorisedThunks gi fz th_inps (outs :< vals)

run gi (fz :< BratValues _) t = run gi fz t
run _ B0 t = t
run gi fz t = run gi fz (Suspend [] t)

runPrim :: Namespace -> (String, String) -> [Value] -> Maybe [Value]
runPrim _ ("arith","i2f") [IntV v] = Just [FloatV (fromIntegral v)]
runPrim ns ("builtin", op) [FloatV th] | op `elem` ["Rx", "Ry", "Rz"] = Just [KernelV (makeParametrisedGateHugr ns op th 1)]
runPrim ns ("builtin", op) [FloatV th] | op `elem` ["CRx", "CRy", "CRz"] = Just [KernelV (makeParametrisedGateHugr ns op th 2)]
runPrim _ _ _ = Nothing

makeParametrisedGateHugr :: Namespace -> {- Op name: -} String -> {- angle arg: -} Double -> Int -> HG.HugrGraph HG.NodeId
makeParametrisedGateHugr ns op th nqubits =
  let (ns', newRoot) = split "" ns in
   hugr $ flip execState (makeCS (emptyGraph, newRoot, initStore) (dfgHugr ns')) $ do
     parent <- gets (HG.getRoot . hugr)
     Ctr {parent,input,output} <- makeIO "" parent
     onHugr $ HG.setOp input (OpIn (InputNode io_qubits []))
     onHugr $ HG.setOp output (OpOut (OutputNode io_qubits []))
     -- TODO: Make this a rotation (using hvRotation) when we use the actual TKET
     -- ops, we're just targeting dummy ops in the BRAT extension for the sake of
     -- getting things going until hugr is updated.
     constTh <- addNode "k_th" (parent, OpConst (ConstOp (HVFloat th)))
     thFloat <- addNode "th" (parent, OpLoadConstant (LoadConstantOp hugrFloat))
     thRot <- addNode "th" (parent, OpCustom float2RotOp)
     gate <- addNode "gate" (parent, addMetadata [("Our","Gate")] $ OpCustom gateOp)
     -- Might be 1 or 2 inputs to the gate
     for_ [0..nqubits-1] (\offset -> addEdge (Port input offset, Port gate offset))
     addEdge (Port constTh 0, Port thFloat 0)
     addEdge (Port thFloat 0, Port thRot 0)
     addEdge (Port thRot 0, Port gate nqubits)
     -- Might be 1 or 2 wires to the output
     for_ [0..nqubits-1] (\offset -> addEdge (Port gate offset, Port output offset))
 where
  dfgHugr :: Namespace -> HG.HugrGraph HG.NodeId
  dfgHugr = evalState (HG.new "" (OpDFG (DFG signature [])))

  signature = FunctionType
   { input = io_qubits
   , output = io_qubits
   , extensions = ["tket.quantum", "tket.rotation"]
   }

  float2RotOp = CustomOp
   { extension = "tket.rotation"
   , op_name = "from_halfturns_unchecked"
   , signature_ = FunctionType [hugrFloat] [HTRotation] ["tket.rotation"]
   , args = []
   , metadata = []
   }

  gateOp = CustomOp
   { extension = "tket.quantum"
   , op_name = op
   , signature_ = FunctionType
                  { input = io_qubits ++ [HTRotation]
                  , output = io_qubits
                  , extensions = ["tket.quantum"]
                  }
   , args = []
   , metadata = []
   }

  io_qubits = [HTQubit | _ <- [1..nqubits]]

miniEval :: GraphInfo -> EvalEnv -> OutPort -> Value
miniEval _ env x | Just v <- M.lookup x env = v
miniEval gi@((nodes, _), _, _, _) env (Ex node 0) =
  let inputs = miniEval gi env <$> getNodeInputs gi node
  in  case mapLup "miniEval" nodes node of
        BratNode (ArithNode op) _ _ -> evalArith op inputs
        BratNode (Const x) _ _ -> evalSimpleTerm x
        BratNode (Constructor c) _ [(_,ty)] -> evalConstructor ty c inputs
        BratNode Id _ _ | [v] <- inputs -> v
        nw -> error $ "miniEval: " ++ show nw ++ " " ++ show node
miniEval gi@((nodes, _), _, _, _) env (Ex node _p) =
  let _inputs = miniEval gi env <$> getNodeInputs gi node
  in  case mapLup "miniEval" nodes node of
        nw -> error $ "miniEval (non-0): " ++ show nw
--        BratNode (ArithNode op) _ _ -> evalArith op inputs
--        BratNode (Const x) _ _ -> evalSimpleTerm x
--        BratNode (Constructor c) _ _ -> evalConstructor c inputs
--        BratNode Id _ _ | [v] <- inputs -> v

evalConstructor :: Val Z -> QualName -> [Value] -> Value
evalConstructor _ CTrue [] = BoolV True
evalConstructor _ CFalse [] = BoolV False
evalConstructor _ CZero [] = IntV 0
evalConstructor _ CSucc [IntV n] = IntV (n + 1)
evalConstructor _ CSucc [th@(ThinConsV _ _)] = ThinConsV True th
evalConstructor _ COmit [th] = ThinConsV False th
evalConstructor _ CDoub [IntV n] = IntV (2 * n)
evalConstructor _ CFull [IntV n] = IntV ((2 ^ n) - 1)
evalConstructor TUnit CNil [] = TupleV []
evalConstructor _ CNil [] = VecV []
evalConstructor _ CCons [hd, TupleV tl] = TupleV (hd:tl)
evalConstructor _ CCons [hd, VecV tl] = VecV (hd:tl)
evalConstructor _ CSnoc [VecV tl, hd] = VecV (tl ++ [hd])
evalConstructor _ CConcatEqEven [VecV ls, VecV rs] = VecV (ls ++ rs)
evalConstructor _ CRiffle [VecV evens, VecV odds] = VecV (riffle evens odds)
 where
  riffle [] [] = []
  riffle (e:es) (o:os) = e:o:riffle es os
evalConstructor _ CQubit [] = DummyV
evalConstructor _ CConcatEqOdd [VecV ls, mid, VecV rs] = VecV (ls ++ mid:rs)
evalConstructor _ name _ = error $ "Internal error: Unhandled constructor " ++ show name

doAllTests :: EvalEnv -> [(Src, PrimTest (BinderType Brat))] -> Maybe EvalEnv
doAllTests env [] = Just env
doAllTests env ((NamedPort outport _, test):tests) =
  case test of
    PrimLitTest term -> if testLiteral term (mapLup "PRimLitTest" env outport)
                        then doAllTests env tests
                        else Nothing
    PrimCtorTest ctor ty _ outSrcs -> do
      outputs <- testCtor ty ctor (mapLup "PrimCtorTest" env outport)
      doAllTests (env `M.union` M.fromList (zip (end . fst <$> outSrcs) outputs)) tests

captureEnv :: Bwd Frame -> S.Set OutPort -> EvalEnv
captureEnv B0 _ = M.empty
captureEnv (fz :< BratValues env) keys = M.union (captureEnv fz keys) (M.filterWithKey (\k _ -> S.member k keys) env)
captureEnv (fz :< _) keys = captureEnv fz keys

evalSimpleTerm :: SimpleTerm -> Value
evalSimpleTerm (Num x) = IntV x
evalSimpleTerm (Float x) = FloatV x
evalSimpleTerm (Text s) = StringV s
evalSimpleTerm t = error ("todo " ++ show t)

evalArith :: ArithOp -> [Value] -> Value
evalArith op [IntV x, IntV y] = IntV $ case op of
  Add -> x + y
  Sub -> x - y
  Mul -> x * y
  Div -> div x y
  Pow -> x ^ y
evalArith op [FloatV x, FloatV y] = FloatV $ case op of
  Add -> x + y
  Sub -> x - y
  Mul -> x * y
  Div -> x / y
  Pow -> x ** y
evalArith _ _ = error "Bad arith inputs"

testLiteral :: SimpleTerm -> Value -> Bool
testLiteral (Num x) (IntV y) = x == y
testLiteral (Float x) (FloatV y) = x == y
testLiteral _ _ = error "Internal error: Unexpected literal test"

testCtor :: QualName -> QualName -> Value -> Maybe [Value]
testCtor CBool CTrue (BoolV True) = Just []
testCtor CBool CFalse (BoolV False) = Just []
testCtor CNat CZero (IntV 0) = Just []
testCtor CNat CSucc (IntV x) | x > 0 = Just [IntV (x - 1)]
testCtor CNat CDoub (IntV x) | (half, 0) <- x `divMod` 2 = Just [IntV half]
testCtor CThin CZero (IntV 0) = Just []
testCtor CThin CSucc (IntV x) | x > 0 = Just [IntV (x - 1)]
testCtor CThin CSucc (ThinConsV True th) = Just [th]
testCtor CThin COmit (ThinConsV False th) = Just [th]
testCtor CVec CNil (VecV []) = Just []
testCtor CVec CCons (VecV (v:vs)) = Just [v, VecV vs]
testCtor CVec CSnoc (VecV vs@(_:_)) = Just [VecV (init vs), last vs]
testCtor CCons CCons (TupleV (x:xs)) = Just [x, TupleV xs]
testCtor CNil CNil (TupleV []) = Just []
testCtor CList CNil (VecV []) = Just []
testCtor CList CCons (VecV (v:vs)) = Just [v, VecV vs]
testCtor CVec CConcatEqEven (VecV vs) = do
  (half, 0) <- pure (length vs `divMod` 2)
  (xs, ys) <- pure (splitAt half vs)
  pure [VecV xs, VecV ys]
testCtor CVec CRiffle (VecV vs) = do
  (evens, odds) <- evenOdds vs
  pure [VecV evens, VecV odds]
 where
  evenOdds :: [a] -> Maybe ([a], [a])
  evenOdds [] = pure ([], [])
  evenOdds [_] = Nothing
  evenOdds (x:y:xs) = do
    (evens, odds) <- evenOdds xs
    pure (x:evens, y:odds)

testCtor CVec CConcatEqOdd (VecV vs) = do
  (half, 1) <- pure (length vs `divMod` 2)
  (xs, y:zs) <- pure (splitAt half vs)
  pure [VecV xs, y, VecV zs]
testCtor _ _ _ = Nothing

data Value =
    IntV Int
  | FloatV Double
  | BoolV Bool
  | VecV [Value]
  | ThunkV BratThunk
  | KernelV (HG.HugrGraph HG.NodeId)
  | ThinConsV Bool Value
  | DummyV
  | StringV String
  | TupleV [Value]

data BratThunk =
    -- this might want to be [EvalEnv] or something like that
    BratClosure EvalEnv Name Name  -- Captured environment, src node, tgt node
  | BratPrim String String (CTy Brat Z)
  | VectorisedThunks [BratThunk] -- result of MapFun
  | VectorisedKernel (HG.HugrGraph HG.NodeId, Int) -- result of MapFun
 deriving Show

instance Show Value where
  show (IntV x) = show x
  show (FloatV x) = show x
  show (BoolV x) = if x then "true" else "false" -- match Brat syntax
  show (VecV xs) = "[" ++ showSpaced xs ++ "]"
  show (ThunkV (VectorisedThunks ths)) = "<vectorized thunk of " ++ show (length ths) ++ ">"
  show (ThunkV _th) = "<thunk>"
  show (KernelV k) = "Kernel (" ++ show k ++ ")"
  show (ThinConsV b val) = (if b then "1" else "0") ++ "-" ++ show val
  show DummyV = "Dummy"
  show (StringV str) = show str
  show (TupleV xs) = '[' : showSpaced xs ++ "]"

type EvalEnv = M.Map OutPort Value
