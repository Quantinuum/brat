-- Module for printing out a HugrGraph as a hugr model
module Brat.Compile.Model (toModelString, toModelEnvelope) where

import Control.Monad.State
import Data.Foldable (for_)
import Data.List (delete, sortBy)
import qualified Data.Map as Map
import Data.Maybe (catMaybes, fromMaybe)
import Data.Maybe.HT (toMaybe)
import Data.Ord (comparing)
import Data.Traversable (for)

import Brat.Naming (Name, Namespace, fresh)
import Data.Hugr
import Data.Hugr.Extension (OpDef(..))
import qualified Data.Hugr.Extension as Ext
import qualified Data.Hugr.Extension.List as ListOp
import Data.HugrGraph
import qualified Data.Hugr as H
import qualified Data.Hugr.Model as M

data ModelState = State
 { ns :: Namespace
 , nameCount :: Int
 -- Scoping fuckery
 , outVars :: Map.Map NodeId [(Int, M.LinkName)]
 , inpVars :: Map.Map NodeId [(Int, M.LinkName)]
 }

type Model = State ModelState -- out nodes that have been compiled

setOutVar :: NodeId -> [(Int, M.LinkName)] -> Model ()
setOutVar key val = do
  ms <- get
  let newVal = case Map.lookup key (outVars ms) of
        Just orig -> Map.toList (Map.union (Map.fromList val) (Map.fromList orig))
        Nothing -> val
  put (ms { outVars = Map.insert key newVal (outVars ms) })

setInpVar :: NodeId -> [(Int, M.LinkName)] -> Model ()
setInpVar key val = do
  ms <- get
  let newVal = case Map.lookup key (inpVars ms) of
        Just orig -> Map.toList (Map.union (Map.fromList val) (Map.fromList orig))
        Nothing -> val
  put (ms { inpVars = Map.insert key newVal (inpVars ms) })

-- The thing had better be defined!
-- TODO: Allow it not to be?
getInpVars :: NodeId -> Model [(Int, M.LinkName)]
getInpVars nid = gets (fromMaybe [] . Map.lookup nid . inpVars)

getOutVars :: NodeId -> Model [(Int, M.LinkName)]
getOutVars nid = gets (fromMaybe [] . Map.lookup nid . outVars)

getDangling :: NodeId -> Int -> Model (Maybe M.LinkName)
getDangling nid port = do
  vars <- getOutVars nid
  pure (lookup port vars)

getHungry :: NodeId -> Int -> Model (Maybe M.LinkName)
getHungry nid port = do
  vars <- getInpVars nid
  pure (lookup port vars)

freshName :: Model Name
freshName = do
  st <- get
  let (name, ns') = fresh (show (nameCount st)) (ns st)
  put (st { ns = ns', nameCount = nameCount st + 1 })
  pure name

makeInputLink :: NodeId -> Int -> Model M.LinkName
makeInputLink nid port = do
  name <- freshName
  let link = '%':show name
  setInpVar nid [(port, '%':show name)]
  pure link

makeOutputLink :: NodeId -> Int -> Model M.LinkName
makeOutputLink nid port = do
  name <- freshName
  let link = '%':show name
  setOutVar nid [(port, '%':show name)]
  pure link

freshInputLinks :: NodeId
                -- List representing input ports.
                -- * Nothing means we create a fresh link for the port
                -- * (Just link) means it will be filled with an existing link
                -> [Maybe M.LinkName]
                -> Model [M.LinkName] -- Combined fresh and existing links
freshInputLinks nodeId mLinks = do
  links <- for mLinks $ \case
    Nothing -> ('%':) . show <$> freshName
    Just link -> pure link
  for_ (zip [0..] links) $ \(ix, link) -> setInpVar nodeId [(ix, link)]
  pure links

-- Makes an output link for every a in xs
freshOutputLinks :: NodeId -> [a] -> Model [M.LinkName]
freshOutputLinks nodeId xs = do
  links <- for xs (\_ -> ('%':) . show <$> freshName)
  for_ (zip [0..] links) $ \(ix, link) -> setOutVar nodeId [(ix, link)]
  pure links

customNode :: OpDef t => t -> [TypeArg] -> [M.LinkName] -> [M.LinkName] -> M.Node
customNode opdef args inWires outWires = M.Node
  { op = M.Custom (M.Apply (ext opdef ++ "." ++ opName opdef)
                           (convertTypeArg <$> args)
                  )
  , inputs = inWires
  , outputs = outWires
  , regions = []
  , nodeMetas = []
  , nodeSignature = Just (convertSig (Ext.signature opdef args))
  }

convertMeta :: [(String, String)] -> [M.Term]
convertMeta [] = []
convertMeta ((key,val):xs) = M.Apply "compat.meta_json"
                              [M.Literal (M.LitStr (escape key))
                              ,M.Literal (M.LitStr ('"':escape val ++ "\""))
                              ]
                             : convertMeta xs
 where
  escape :: String -> String
  escape ('"' : cs) = '\\':'\"':escape cs
  escape (c:cs) = c : escape cs
  escape [] = []

-- TODO: Work out how qubit should be represented and do that
convertType :: HugrType -> M.Term
convertType HTQubit = M.Var "prelude.qubit"
convertType HTUSize = M.Var "prelude.usize"
convertType HTString = M.Var "prelude.string" -- TODO: Need to add prelude.string, this is a hack
--convertType HTArray = _
convertType (HTSum (SU (UnitSum n)))
 = M.Apply "core.adt" [M.List [M.Item (M.List []) | _ <- [1..n]]]
convertType (HTSum (SG (GeneralSum rows)))
 = M.Apply "core.adt" [M.List [M.Item (M.List (M.Item . convertType <$> row)) | row <- rows ]]
convertType (HTOpaque ext typ [] _bound) = M.Var (ext ++ "." ++ typ)
convertType (HTOpaque ext typ args _bound)
 = M.Apply (ext ++ "." ++ typ) [convertTypeArg arg | arg <- args]
--convertType (HTFunc polyFuncType) = _
convertType HTAny = M.Var "?"
convertType (HTFunc (PolyFuncType [] sig)) = convertSig sig
convertType x = error $ "convertType " ++ show x

convertTypeArg :: TypeArg -> M.Term
convertTypeArg (TAType ht) = convertType ht
convertTypeArg (TANat n) = M.Literal (M.LitNat n)
--convertTypeArg (TAOpaque CustomTypeArg
convertTypeArg (TASequence tas) = M.List [M.Item (convertTypeArg ta) | ta <- tas]
-- convertTypeArg (TAVariable TypeArgVariable)



convertValue :: HugrValue -> M.Term
-- convertValue (HVFunction hugr) = undefined
convertValue (HVUSize n) = M.Literal (M.LitNat n)
convertValue (HVString str) = M.Literal (M.LitStr str)
convertValue (HVTuple vs) = M.Tuple (M.Item . convertValue <$> vs)
convertValue (HVFloat f) = M.Apply "arithmetic.float.const_f64" [M.Literal (M.LitFloat f)]
convertValue hv@(HVExtension _ _ (CC _ _)) = error $ show hv

convertSig :: FunctionType -> M.Term
convertSig (FunctionType { .. }) = M.Apply "core.fn" [inpTm, outTm]
 where
  inpTm = M.List (M.Item . convertType <$> input)
  outTm = M.List (M.Item . convertType <$> output)

-- Not associated with a node
freshLink :: Model M.LinkName
freshLink = ('%':) . show <$> freshName

-- inputs and outputs
makeRegion :: M.RegionKind -> FunctionType -> ([M.LinkName] -> [M.LinkName] -> Model [M.Node]) -> Model M.Region
makeRegion kind sig@(FunctionType ins outs _) f = do
 regionInputs <- traverse (\_ -> freshLink) ins
 regionOutputs <- traverse (\_ -> freshLink) outs
 childNodes <- f regionInputs regionOutputs
 pure M.Region
  { kind = kind
  , sources = regionInputs
  , targets = regionOutputs
  , children = childNodes
  , regionMetas = convertMeta [("source", "makeRegion")]
  , regionSignature = Just (convertSig sig)
  }

makeUnit :: M.LinkName -> M.Node
makeUnit out = M.Node
  { op = M.Custom (M.Apply "prelude.MakeTuple" [M.List []])
  , inputs = []
  , outputs = [out]
  , regions = []
  , nodeMetas = []
  , nodeSignature = Just (convertSig (FunctionType [] [HTUnit] []))
  }

-- TODO: Rewrite this so that we don't rely on HugrGraph internals
hugrToModel :: String -> HugrGraph NodeId -> Model M.Package
hugrToModel fnName hg@(HugrGraph { ..  }) =
  case getOp hg root of
    OpDFG (DFG sig meta) -> M.H <$> dfgToFunc fnName hg (root, sig, meta)
    OpDefn (FuncDefn name (PolyFuncType [] sig) meta) -> M.H <$>
      dfgToFunc name hg (root, sig, meta)
    op -> error $ "TODO: Non-DFG root op: " ++ show op


dfgToFunc :: String -> HugrGraph NodeId -> (NodeId, H.FunctionType, [(String, String)]) -> Model M.Node
dfgToFunc fnName hg (nodeId, sig, meta) = do
  dfgRegion <- dfgToRegion hg (nodeId, sig, meta)
  let op = M.DefineFunc (M.Symbol (Just M.Private) fnName [] [] (convertSig sig))
  pure (M.Node
       { op = op
       , inputs = []
       , outputs = []
       , regions = [dfgRegion]
       , nodeMetas = convertMeta meta
       , nodeSignature = Nothing
       })


-- Invariant: NodeId points to a DFG
dfgToRegion :: HugrGraph NodeId -> (NodeId, H.FunctionType, [(String, String)]) -> Model M.Region
dfgToRegion hg@(HugrGraph { ..  }) (nodeId, sig, meta) = do
  let [inp, out] = fromMaybe (error "no kids") $ Map.lookup nodeId first_children
  -- This isn't great, because if any inputs are wired to the outputs, we
  -- shouldn't make fresh links for them
  sourceVars <- freshOutputLinks inp (input sig)
  targetVars <- do
    let inputsToOutputNode = sortBy (comparing snd) (inEdges hg out)
    -- Check if any of the inputs to the output node come directly from the input
    -- node. If so, we shouldn't make fresh links for them.
    case (\p@(Port src _, _) -> toMaybe (src == inp) p) <$> inputsToOutputNode of
      [] -> freshInputLinks out (Nothing <$ output sig)
      ps -> do
        danglingLinks <- getOutVars inp
        let mInputLinks = fmap (>>= (\(Port _ outIx, _) -> lookup outIx danglingLinks)) ps
        freshInputLinks out mInputLinks

  let regionSignature = Just (convertSig sig)
  children <- traverse (convertNode hg)
              (delete inp $ delete out (getChildren hg nodeId))
  pure (M.Region
       { kind = M.DFG
       , sources = sourceVars
       , targets = targetVars
       , children = catMaybes children
       , regionMetas = convertMeta meta
       , regionSignature = regionSignature
       })

-- Get the links corresponding to the inputs and outputs of a Model Node
nodeInputs :: HugrGraph NodeId -> NodeId -> Model [M.LinkName] -- inputs
nodeInputs hg nodeId =
  for (sortBy (comparing snd) (inEdges hg nodeId)) $ \(Port srcNode srcIx, tgtIx) -> do
    getDangling srcNode srcIx >>= \case
      Just link -> pure link
      Nothing -> makeInputLink nodeId tgtIx

nodeOutputs :: HugrGraph NodeId -> NodeId -> Model [M.LinkName]
nodeOutputs hg nodeId =
  for (sortBy (comparing fst) (outEdges hg nodeId)) $ \(srcIx, Port tgtNode tgtIx) -> do
    getHungry tgtNode tgtIx >>= \case
      Just link -> pure link
      Nothing -> makeOutputLink nodeId srcIx


-- build a node and all of it's descendants
-- TODO: If nodes are deleted here, we need to keep a map of where the missing edges should end up
convertNode :: HugrGraph NodeId -> NodeId -> Model (Maybe M.Node)
convertNode hg nodeId = case getOp hg nodeId of
  (OpMod ModuleOp) -> pure Nothing -- Compilation should just produce hugrs, no modules
  -- We should write these edges to point to the parent
  (OpIn (InputNode _tys _meta)) -> error $ "Input node with parent " -- ++ show (getOp hg (getParent hg nodeId))
  (OpOut _) -> error "Output node"
  (OpCase _) -> error "Case node"
  (OpNoop _) -> pure Nothing
{-
                do
    inputs <- nodeInputs hg nodeId
    outputs <- nodeOutputs hg nodeId
    sources <- freshInputLinks nodeId ((\_ -> Nothing) <$> inputs)
    let region = M.Region
         { kind = M.DFG
         , sources = sources
         , targets = sources
         , children = []
         , regionMetas = convertMeta [("source", "noop")]
         , regionSignature = Nothing
         }
    pure $ Just $ M.Node
      { op = M.Dfg
      , inputs = inputs
      , outputs = outputs
      , regions = [region]
      , nodeMetas = []
      , nodeSignature = Nothing
      }
-}
  -- TODO: Not making the child here? And associating it with the symbol?
  (OpDefn (FuncDefn name _sig _fmeta)) -> case getChildren hg nodeId of
    [bodyId] -> case getOp hg bodyId of
      -- TODO: Check the sigs are equal
      (OpDFG (DFG sig meta)) -> do
        reg <- dfgToRegion hg (bodyId, sig, meta)
        pure . Just $ M.Node
         { op = M.DefineFunc
                (M.Symbol (Just M.Public) name [] [] (convertSig sig))
         , inputs = []
         , outputs = []
         , regions = [reg]
         }
      x -> error $ "Non-dfg function " ++ show x
  (OpDFG (DFG sig meta)) -> do
    inWires <- if null (input sig) then pure [] else nodeInputs hg nodeId
    outWires <- nodeOutputs hg nodeId
    region <- dfgToRegion hg (nodeId, sig, meta)
    pure (Just (M.Node
         { op = M.Dfg
         , inputs = inWires
         , outputs = outWires
         , regions = [region]
         , nodeMetas = convertMeta meta
         , nodeSignature = M.regionSignature region
         }))
  (OpConditional (Conditional { .. })) -> do
    inWires <- nodeInputs hg nodeId
    outWires <- nodeOutputs hg nodeId

    let discrim = M.Apply "core.adt" [M.List [M.Item (M.List (M.Item . convertType <$> row)) | row <- sum_rows ]]
    let signature = M.Apply "core.fn"
                    [M.List (M.Item discrim : [M.Item (convertType ty) | ty <- other_inputs])
                    ,M.List [M.Item (convertType ty) | ty <- outputs]
                    ]

    -- All of the children should be case nodes
    regions <- for (getChildren hg nodeId) $ \caseId -> case getOp hg caseId of
      (OpCase (Case sig meta)) -> dfgToRegion hg (caseId, sig, meta)
      x -> error ("Non case child of conditional: " ++ show x)

    pure (Just (M.Node
         { op = M.Conditional
         , inputs = inWires
         , outputs = outWires
         , regions = regions
         , nodeMetas = convertMeta metadata
         , nodeSignature = Just signature
         }))

  (OpTag (TagOp tag sumTy meta)) -> do
    inWires <- if null (sumTy !! tag) then pure [] else nodeInputs hg nodeId
    outWires <- nodeOutputs hg nodeId
    let op = M.Custom (M.Apply "core.make_adt" [M.Literal (M.LitNat tag)])
    let inTys = M.List (M.Item . convertType <$> sumTy !! tag)
    let outTy = M.List
                [M.Item (M.Apply "core.adt"
                 [M.List [M.Item (M.List (M.Item . convertType <$> row)) | row <- sumTy]]
                )]
    let signature = M.Apply "core.fn" [inTys, outTy]
    pure (Just (M.Node
         { op = op
         , inputs = inWires
         , outputs = outWires
         , regions = []
         , nodeMetas = convertMeta meta
         , nodeSignature = Just signature
         }))
  (OpCustom (CustomOp "builtin" "fresh" _ _ meta)) -> do
    let sig = FunctionType [] [HTQubit] ["tket.quantum"]
    outWires <- nodeOutputs hg nodeId
    pure (Just (M.Node
         { op = M.Custom (M.Apply "tket.quantum.QAlloc" [])
         , inputs = []
         , outputs = outWires
         , regions = []
         , nodeMetas = convertMeta meta
         , nodeSignature = Just (convertSig sig)
         }))
  (OpCustom (CustomOp "builtin" "measure" _ _ _)) -> do
    let sig = convertSig (FunctionType [HTQubit] [HTUnit, HTBool] ["tket.quantum"])
    inWires <- nodeInputs hg nodeId
    outWires <- nodeOutputs hg nodeId
    -- Create a DFG region that runs the MeasureFree op, and makes a unit
    -- then emit them both
    dfgIns <- freshInputLinks nodeId [Nothing]
    dfgOuts <- freshOutputLinks nodeId [Nothing, Nothing]
    let [moneyOut, bitOut] = case dfgOuts of
          [m, b] -> [m, b]
          _ -> error "impossible"
    tketBoolOut <- ('%':).show <$> freshName

    let measureFreeOp = (M.Node
         { op = M.Custom (M.Apply "tket.quantum.MeasureFree" [])
         , inputs = dfgIns
         , outputs = [tketBoolOut]
         , regions = []
         , nodeMetas = []
         , nodeSignature = Just (M.Apply "core.fn"
                                 [M.List [M.Item (M.Var "prelude.qubit")]
                                 ,M.List [M.Item (M.Var "tket.measurement.Measurement")]
                                 ])
         })

        readOp = (M.Node
         { op = M.Custom (M.Apply "tket.measurement.Read" [])
         , inputs = [tketBoolOut]
         , outputs = [bitOut]
         , regions = []
         , nodeMetas = []
         , nodeSignature = Just (M.Apply "core.fn"
                                 [M.List [M.Item (M.Var "tket.measurement.Measurement")]
                                 ,M.List [M.Item (convertType HTBool)]
                                 ])
         })


        unitOp = (M.Node
         { op = M.Custom (M.Apply "core.make_adt" [M.Literal (M.LitNat 0)])
         , inputs = []
         , outputs = [moneyOut]
         , regions = []
         , nodeMetas = []
         , nodeSignature = Just (convertSig (FunctionType [] [HTUnit] []))
         })

        dfgRegion = M.Region
         { kind = M.DFG
         , sources = dfgIns
         , targets = dfgOuts
         , children = [measureFreeOp, readOp, unitOp]
         , regionMetas = []
         , regionSignature = Just sig
         }

    pure (Just (M.Node
         { op = M.Dfg
         , inputs = inWires
         , outputs = outWires
         , regions = [dfgRegion]
         , nodeMetas = []
         , nodeSignature = Just sig
         }))

  -- Destructive measurement (no money returned) - probably controversial
  (OpCustom (CustomOp "builtin" "M" _ _ _)) -> do
    let sig = convertSig (FunctionType [HTQubit] [HTBool] ["tket.quantum"])
    inWires <- nodeInputs hg nodeId
    outWires <- nodeOutputs hg nodeId
    -- Create a DFG region that runs the MeasureFree op, and makes a unit
    -- then emit them both
    dfgIns <- freshInputLinks nodeId [Nothing]
    bitOut <- head <$> freshOutputLinks nodeId [Nothing]
    tketBoolOut <- ('%':).show <$> freshName

    let measureFreeOp = (M.Node
         { op = M.Custom (M.Apply "tket.quantum.MeasureFree" [])
         , inputs = dfgIns
         , outputs = [tketBoolOut]
         , regions = []
         , nodeMetas = []
         , nodeSignature = Just (M.Apply "core.fn"
                                 [M.List [M.Item (M.Var "prelude.qubit")]
                                 ,M.List [M.Item (M.Var "tket.measurement.Measurement")]
                                 ])
         })

        readOp = (M.Node
         { op = M.Custom (M.Apply "tket.measurement.Read" [])
         , inputs = [tketBoolOut]
         , outputs = [bitOut]
         , regions = []
         , nodeMetas = []
         , nodeSignature = Just (M.Apply "core.fn"
                                 [M.List [M.Item (M.Var "tket.measurement.Measurement")]
                                 ,M.List [M.Item (convertType HTBool)]
                                 ])
         })


        dfgRegion = M.Region
         { kind = M.DFG
         , sources = dfgIns
         , targets = [bitOut]
         , children = [measureFreeOp, readOp]
         , regionMetas = []
         , regionSignature = Just sig
         }

    pure (Just (M.Node
         { op = M.Dfg
         , inputs = inWires
         , outputs = outWires
         , regions = [dfgRegion]
         , nodeMetas = []
         , nodeSignature = Just sig
         }))

  (OpCustom (CustomOp "builtin" "Vec::cons" _sig args _)) -> case args of
    [ty] -> do
      nodeInputs hg nodeId >>= \case
       [hd, tl] -> do
         outWires <- nodeOutputs hg nodeId
         pure . Just $ customNode ListOp.Push [ty] [tl,hd] outWires
       _ -> error "Bad cons: Expected 2 inputs"
    _ -> error $ "Bad cons: Expected 1 type arg, got " ++ show args

  (OpCustom (CustomOp "builtin" "Vec::snoc" sig args meta)) -> case args of
    [ty@(TAType ty')] -> do
      inputs <- nodeInputs hg nodeId
      outputs <- nodeOutputs hg nodeId
      case (inputs, outputs) of
       ([_tl, _hd], [_out]) -> do
         zeroLink <- freshLink
         eitherElem <- freshLink
         region <- makeRegion M.DFG sig $ \[dfgInTl,dfgInHd] [dfgListOut] -> do
           -- Constant 0 for the index to insert at
           let const0 = M.Node
                 { op = M.Custom (M.Apply "core.load_const" [convertType HTUSize, M.Literal (M.LitNat 0)])
                 , inputs = []
                 , outputs = [zeroLink]
                 , regions = []
                 , nodeMetas = []
                 , nodeSignature = Just (M.Apply "core.fn"
                                         [M.List []
                                         ,M.List [M.Item (M.Var "prelude.usize")]
                                         ])
                 }
               -- insert op
               insert = customNode ListOp.Insert [ty] [dfgInTl, zeroLink, dfgInHd] [dfgListOut, eitherElem]

           -- Insert a conditional here
           panicCase0 <- makeRegion M.DFG (FunctionType [traceShowId ty'] [HTUnit] []) $ \ins [out] -> do
            -- Need to make some consts for the panic
            errMsg <- freshLink
            errCode <- freshLink
            err <- freshLink
            pure $
             [M.Node
             { op = M.Custom (M.Apply "prelude.panic" [M.List [M.Item (convertType ty')], M.List [M.Item (convertType HTUnit)]])
             , inputs = err:ins
             , outputs = [out]
             , regions = []
             , nodeMetas = []
             , nodeSignature = Just (convertSig (FunctionType [HTError, ty'] [HTUnit] []))
             }
             ,M.Node
             { op = M.Custom (M.Apply "core.load_const" [convertType HTUSize, convertValue (HVUSize 0)])
             , inputs = []
             , outputs = [errCode]
             , regions = []
             , nodeMetas = []
             , nodeSignature = Just (convertSig (FunctionType [] [HTUSize] []))
             }
             ,M.Node
             { op = M.Custom (M.Apply "core.load_const" [convertType HTString, convertValue (HVString "impossible")])
             , inputs = []
             , outputs = [errMsg]
             , regions = []
             , nodeMetas = []
             , nodeSignature = Just (convertSig (FunctionType [] [HTString] []))
             }
             ,M.Node
             { op = M.Custom (M.Apply "prelude.MakeError" [])
             , inputs = [errCode,errMsg]
             , outputs = [err]
             , regions = []
             , nodeMetas = []
             , nodeSignature = Just (convertSig (FunctionType [HTUSize,HTString] [HTError] []))
             }
             ]
           noopCase1 <- makeRegion M.DFG (FunctionType [] [HTUnit] []) $ \[] [out] ->
                 pure [makeUnit out]
           let cond = M.Node
                 { op = M.Conditional
                 , inputs = [eitherElem]
                 , outputs = []
                 , regions = [panicCase0, noopCase1]
                 , nodeMetas = []
                 , nodeSignature = Just (convertSig (FunctionType [HTEither [ty'] []] [HTUnit] []))
                 }
           pure [const0, insert, cond]

         pure (Just (M.Node
           { op = M.Dfg
           , inputs = inputs
           , outputs = outputs
           , regions = [region]
           , nodeMetas = convertMeta meta
           , nodeSignature = Just (convertSig sig)
           }))
       _ -> error "Confusing number of inputs/outputs"
    _ -> error "Bad args to snoc"

  (OpCustom (CustomOp "builtin" "Tuple::cons" sig args meta)) -> case args of
    [TAType hdTy, TAType HTUnit] -> nodeInputs hg nodeId >>= \case
      [hd,_tl] -> do
        outputs <- nodeOutputs hg nodeId
        pure (Just (M.Node
             { op = M.Custom (M.Apply "prelude.MakeTuple" [M.List [M.Item (convertType hdTy)]])
             , inputs = [hd]
             , outputs = outputs
             , regions = []
             , nodeMetas = []
             , nodeSignature = Just (convertSig (FunctionType [hdTy] [HTTuple [hdTy]] []))
             }))
    [TAType hd, (TAType tl@(HTTuple _))] ->
      nodeInputs hg nodeId >>= \case
       [_hd, _tl] -> do
         inputs <- nodeInputs hg nodeId
         outputs <- nodeOutputs hg nodeId
         dfgInHd <- freshLink
         dfgInTl <- freshLink
         dfgOut <- freshLink
         let tailTypes = elemTypes tl
         middleWires <- traverse (\_ -> freshLink) tailTypes

         let untuple = M.Node
              { op = M.Custom (M.Apply "prelude.UnpackTuple" [M.List [M.Item (convertType ty)
                                                                     | ty <- tailTypes]])
              , inputs = [dfgInTl]
              , outputs = middleWires
              , regions = []
              , nodeMetas = []
              , nodeSignature = Just (convertSig (FunctionType [tl] tailTypes []))
              }

         let retuple = M.Node
              { op = M.Custom (M.Apply "prelude.MakeTuple" [M.List [M.Item (convertType ty)
                                                                   |ty <- hd:tailTypes]])
              , inputs = dfgInHd:middleWires
              , outputs = [dfgOut]
              , regions = []
              , nodeMetas = []
              , nodeSignature = Just (convertSig (FunctionType (hd:tailTypes) [(HTTuple (hd:tailTypes))] []))
              }

         let dfgRegion = M.Region
              { kind = M.DFG
              , sources = [dfgInHd, dfgInTl]
              , targets = [dfgOut]
              , children = [untuple,retuple]
              , regionMetas = []
              , regionSignature = Just (convertSig sig)
              }

         pure (Just (M.Node
              { op = M.Dfg
              , inputs = inputs
              , outputs = outputs
              , regions = [dfgRegion]
              , nodeMetas = convertMeta (("btw","Tuple::cons (nasty case)"):meta)
              , nodeSignature = Just (convertSig sig)
              }))
       _ -> error "Bad cons: Expected 2 inputs"
    _ -> error $ "Bad cons: Expected 1 type arg, got " ++ show args
   where
    elemTypes :: HugrType -> [HugrType]
    elemTypes (HTTuple []) = []
    elemTypes (HTTuple [x]) = [x]
    elemTypes (HTTuple [hd,tl@(HTTuple _)]) = hd : elemTypes tl
    elemTypes x = error $ "elemTypes " ++ show x

{-
  (OpCustom (CustomOp "builtin" "uncons" _sig args)) -> case args of
    [elemTy] -> do
      inputs <- nodeInputs hg nodeId
      outputs <- nodeOutputs hg nodeId
      case (inputs, outputs) of
        ([list], [hd,tl]) -> do
          hdOpt <- ('%':).show <$> freshName
          let pop = customNode ListOp.Pop [elemTy] [list] [tl, hdOpt]
              insert = customNode ListOp.Insert [ty] [tl, zeroLink, hd] [out, eitherElem]
              region = M.Region
                { kind = M.DFG
                , sources = inputs
                , targets = outputs
                , children = [const0, insert]
                , regionMetas = []
                , regionSignature = Just (convertSig sig)
                }

          pure (Just (M.Node
            { op = M.Dfg
            , inputs = inputs
            , outputs = outputs
            , regions = [region]
            , nodeMetas = []
            , nodeSignature = Just (convertSig sig)
            }))
          pure . Just $ customNode ListOp.Pop [elemTy] [list] [tl,hd]
        xs -> error $ "Bad uncons wires: " ++ show xs
    _ -> error $ "Bad uncons: Expected 1 type arg, got " ++ show args
-}

  (OpCustom (CustomOp ext op sig args meta)) -> do
    inWires <- if null (input sig) then pure [] else nodeInputs hg nodeId
    outWires <- nodeOutputs hg nodeId
    pure (Just (M.Node
         { op = M.Custom (M.Apply (ext ++ "." ++ op) (convertTypeArg <$> args))
         , inputs = inWires
         , outputs = outWires
         , regions = []
         , nodeMetas = convertMeta meta
         , nodeSignature = Just (convertSig sig)
         }))
  (OpLoadConstant (LoadConstantOp ty)) -> case inEdges hg nodeId of
    [(Port constNode 0, 0)] -> case getOp hg constNode of
      OpConst (ConstOp val) -> do
        outputs <- nodeOutputs hg nodeId
        pure (Just (M.Node
         { op = M.Custom (M.Apply "core.load_const" [convertType ty, convertValue val])
         , inputs = []
         , outputs = outputs
         , regions = []
         , nodeMetas = []
         , nodeSignature = Just (convertSig (FunctionType [] [ty] []))
         }))

      _ -> error "Expected a const node"
    _ -> error "Bad const node"
  (OpConst _) -> pure Nothing
 {-
  (OpMakeTuple (MakeTupleOp [])) -> error "todo"
    outputs <- nodeOutputs hg nodeId
    pure (Just (M.Node
     { op = M.Custom (M.Apply "prelude.MakeTuple" [M.List [M.Item (convertType ty) | ty <- tys]])
     , inputs = inputs
     , outputs = outputs
     , regions = []
     , nodeMetas = []
     , nodeSignature = Just (convertSig (FunctionType tys [HTTuple tys] []))
     }))
-}
  (OpMakeTuple (MakeTupleOp tys)) -> do
    inputs <- if null tys then pure [] else nodeInputs hg nodeId
    outputs <- nodeOutputs hg nodeId
    pure (Just (M.Node
     { op = M.Custom (M.Apply "prelude.MakeTuple" [M.List [M.Item (convertType ty) | ty <- tys]])
     , inputs = inputs
     , outputs = outputs
     , regions = []
     , nodeMetas = []
     , nodeSignature = Just (convertSig (FunctionType tys [HTTuple tys] []))
     }))

  (OpUnpackTuple (UnpackTupleOp tys)) -> do
    inputs <- nodeInputs hg nodeId
    outputs <- nodeOutputs hg nodeId
    pure (Just (M.Node
     { op = M.Custom (M.Apply "prelude.UnpackTuple" [M.List [M.Item (convertType ty) | ty <- tys]])
     , inputs = inputs
     , outputs = outputs
     , regions = []
     , nodeMetas = []
     , nodeSignature = Just (convertSig (FunctionType [HTTuple tys] tys []))
     }))


  x -> error ("Unimplemented: emission of " ++ show x)

{-
convertOp hg (OpMakeTuple MakeTupleOp
convertOp hg (OpCustom CustomOp
convertOp hg (OpCall CallOp
convertOp hg (OpCallIndirect CallIndirectOp
convertOp hg (OpLoadFunction LoadFunctionOp
-}

toModelString :: Namespace -> String -> HugrGraph NodeId -> String
toModelString ns fnName hg = M.printDoc (M.serialise (evalState (hugrToModel fnName hg) (State ns 0 Map.empty Map.empty)))

magic = "HUGRiHJv)@[]"

toModelEnvelope :: Namespace -> String -> HugrGraph NodeId -> String
toModelEnvelope ns fnName hg = magic ++ M.printDoc (M.serialise (evalState (hugrToModel fnName hg) (State ns 0 Map.empty Map.empty)))
