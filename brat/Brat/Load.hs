module Brat.Load (checkDecl
                 ,loadFilename
                 ,loadFiles
                 ,parseFile
                 ,VMod
                 ) where

import Brat.Checker
import Brat.Checker.Helpers (ensureEmpty, next, showMode, wire)
import Brat.Checker.Monad
import Brat.Checker.Types (VEnv, EnvData, Store, TypedHole, initStore, combineDisjointEnvs)
import Brat.Elaborator (elabEnv)
import Brat.Error
import Brat.FC hiding (end)
import Brat.Graph (Graph, NodeType(..))
import Brat.Naming
import Brat.Parser
import Brat.Syntax.Common
import Brat.Syntax.Concrete (FEnv)
import Brat.Syntax.Core
import Brat.Syntax.FuncDecl (FunBody(..), FuncDecl(..), Locality(..))
import Brat.Syntax.Raw
import Brat.Syntax.Value
import Brat.QualName
import Bwd (Bwd(B0))
import Data.DebugTree (DebugTree(..), DebugZipper(..))
import Util (duplicates,duplicatesWith)
import Hasochism

import Control.Monad (filterM, foldM, forM, forM_, unless)
import Control.Monad.Except
import Control.Monad.Trans.Class (lift)
import Data.Bifunctor (first)
import Data.Functor ( (<&>), ($>) )
import Data.List (intercalate, sort)
import Data.List.HT (viewR)
import Data.List.NonEmpty (NonEmpty(..))
import qualified Data.Graph as G
import qualified Data.Map as M
import Data.Traversable (for)
import System.Directory (doesFileExist)
import System.FilePath

import Prelude hiding (last)

emptyZipper :: DebugZipper Header
emptyZipper = (B0, DT "" B0 [])

dummyZipper :: ExceptT SrcErr IO a -> ExceptT ErrInfo IO a
dummyZipper = mapExceptT $ fmap (first (emptyZipper,))


type ErrInfo = (DebugZipper Header, SrcErr)

-- A Module is a node in the dependency graph
type FlatMod = ((FEnv, String) -- data at the node: declarations, and file contents
               ,Import -- name of this node
               ,[Import]) -- other nodes on which this depends

type DeclEnv = M.Map QualName (EnvData Brat, VDecl)

-- Result of checking a program - all imported files
type VMod = (DeclEnv, -- for all decls in all modules, QualName to node and VDecl
             [TypedHole], -- } all
             Store,       -- } these
             Graph,       -- } are for
             CaptureSets, -- } all modules
             DebugZipper Header
            )


-- N.B. This should only be passed local functions
-- If the decl is a function with pattern matching clauses, return the Name of
-- the box that is created for it. For simple `NoLhs` definitions, we return
-- Nothing.
checkDecl :: Prefix -> VDecl -> [(Tgt, BinderType Brat)] -> Checking ()
checkDecl pre (VDecl FuncDecl{..}) to_define = (fnName -!) $ localFC fnLoc $ do
  trackM "\nCheckDecl:"
  unless (fnLocality == Local) $ err $ InternalError "checkDecl called on ext function"
  getFunTy fnSig >>= \case
    -- We must have a row of nouns as the definition
    Nothing -> case fnBody of
      NoLhs body -> do
        (((), ()), ((), rightUnders)) <- let ?my = Braty in "$rhs" -! check body ((), to_define)
        case rightUnders of
          [] -> pure ()
          _ -> localFC (fcOf body) $
               err $
               TypeMismatch fnName
               (showRow to_define)
               (showRow $ filter ((`notElem` (fst <$> rightUnders)) . fst) to_define)
      Undefined -> error "No body in `checkDecl`"
      ThunkOf _ -> case fnSig of
        Some ro -> err $ ExpectedThunk (showMode Braty) (show ro)
    Just (Some (my :* Flip cty)) -> getClauses fnBody (my, cty) >>= \case
      Right stuff -> do
        box_out :: Src <- case stuff of
          -- checkBody makes an outer box and wires up PatternMatch within.
          -- We'll wire the output of that box into the Id node representing
          -- this function (to_define)
          (Some (Braty :* Flip cty), body) -> let ?my = Braty in checkBody fnName body cty
          (Some (Kerny :* Flip cty), body) -> let ?my = Kerny in checkBody fnName body cty
        case to_define of
          [(thunk_in, _)] -> case my of
            Braty -> wire (box_out, VFun my cty, thunk_in)
            Kerny -> wire (box_out, VFun my cty, thunk_in)
          [] -> err $ ExpectedThunk (showMode my) "No body"
          row -> err $ ExpectedThunk (showMode my) (showRow row)
      Left body -> let ?my = Braty in "$rhs" -! check body ((), to_define) $> ()
 where
  getClauses :: FunBody Term Noun
             -> (Modey m, CTy m Z)
             -> Checking (Either
                          (WC (Term Chk Noun))
                          (Some (Modey :* Flip CTy Z), FunBody Term UVerb)
                         )
  getClauses (ThunkOf (WC _ verb)) (my, cty) = pure (Right (Some (my :* Flip cty), verb))
  getClauses (NoLhs rhs) _ = pure (Left rhs)
  getClauses Undefined _ = err (InternalError "No body in `checkDecl`")


  getFunTy :: Some (Ro m Z) -> Checking (Maybe (Some (Modey :* Flip CTy Z)))
  getFunTy (Some (RPr (_, VFun my cty) R0)) = pure $ Just (Some (my :* Flip cty))
  getFunTy (Some R0) = err $ EmptyRow (show $ PrefixName pre fnName)
  getFunTy _ = pure Nothing

loadAlias :: TypeAlias -> Checking (QualName, Alias)
loadAlias (TypeAlias fc name args body) = localFC fc $ do
  (_, [(hhungry, Left k)], _, _) <- next "load_alias" Hypo (S0,Some (Zy :* S0)) (REx ("type", Star args) R0) R0
  let abs = WC fc $ foldr ((:||:) . APat . Bind . fst) AEmpty args
  ([v], unders) <- kindCheck [(hhungry, k)] $ Th (WC fc (Lambda (abs, WC fc body) []))
  ensureEmpty "loadAlias unders" unders
  pure (name, (args, v))

withAliases :: [TypeAlias] -> Checking a -> Checking a
withAliases [] m = m
withAliases (a:as) m = loadAlias a >>= \a -> localAlias a $ withAliases as m

runChecking' :: VEnv
            -> Store
            -> Namespace
            -> (forall a. Either Error a -> Either SrcErr a)
            -> Checking a
            -- TODO: Both cases get the zipper
            -> Either ErrInfo (a, ([TypedHole], Store, Graph, CaptureSets, DebugZipper Header))
runChecking' venv st nm f c = case runChecking venv st nm c of
  (dbCtx, Left err) -> first (dbCtx,) $ f $ Left err
  (dbCtx, Right (a,(b,c,d,e))) -> Right (a,(b,c,d,e,dbCtx))

loadStmtsWithEnv :: Namespace -> VMod -> (FilePath, Prefix, FEnv, String) -> Either ErrInfo VMod
loadStmtsWithEnv ns (oldDeclEnv, oldHoles, oldStore, oldGraph, oldCaps, oldDbCtx) (fname, pre, stmts, cts) = do
  -- hacky mess - cleanup!
  (decls, aliases) <- fixup (desugarEnv =<< elabEnv stmts)
  -- Note the duplicates here works for anything Eq, but is O(n^2).
  -- TODO Since decl names can be ordered/hashed, we could be much faster.
  let declNames = M.keys oldDeclEnv
  let dups = duplicates (declNames ++ map (PrefixName pre . fnName) decls) in unless (null dups) $
    fixup . Left $ dumbErr $ NameClash $ show dups
  -- Generate some stuff for each entry:
    --  * A map from names to VDecls (aka an Env)
    --  * Some overs and outs??
  let (globalNS, newRoot) = split "globals" ns
  (entries, (holes, kcStore, kcGraph, capSets, _dbCtx)) <- runChecking' (M.map fst oldDeclEnv) initStore globalNS (addSrcContext fname cts)$
    withAliases aliases $ forM decls $ \d -> localFC (fnLoc d) $ do
      let name = PrefixName pre (fnName d)
      (thing, ins :->> outs, sig, prefix) <- case fnLocality d of
                        Local -> do
                          -- kindCheckAnnotation gives the signature of an Id node,
                          -- hence ins == outs (modulo haskell's knowledge about their scopes)
                          ins :->> outs <- kindCheckAnnotation Braty (show name) (fnSig d)
                          pure (Id, ins :->> outs, Some ins, "decl")
                        Extern sym -> do
                          (Some outs) <- kindCheckRow Braty (show name) (fnSig d)
                          pure (Prim sym, R0 :->> outs, Some outs, "prim")
      -- In the Extern case, unders will be empty
      (_, unders, overs, _) <- prefix -! next (show name) thing (S0, Some (Zy :* S0)) ins outs
      pure ((name, VDecl d{fnSig=sig}), (unders, overs))
  trackM "finished kind checking"
  unless (null holes) $ error "Should be no holes from kind-checking"
  unless (M.null capSets) $ error "Should be no captures from kind-checking"
  -- A list of local functions (read: with bodies) to define with checkDecl
  let to_define = M.fromList [ (name, unders) | ((name, VDecl decl), (unders, _)) <- entries, fnLocality decl == Local ]
  let vdecls = map fst entries
  -- Now generate environment mapping usernames to nodes in the graph
  let newDecls :: DeclEnv = M.fromList [(name, (overs, vdecl)) | ((name, vdecl), (_, overs)) <- entries]
  declEnv <- fixup $ first (\names -> Err (Just $ declLoc newDecls $ head names)
                                  (TypeErr $ "Function(s) defined twice: " ++ intercalate "," (map show names)))
                   (combineDisjointEnvs oldDeclEnv newDecls)

  ((), (holes, newStore, graph, capSets, dbCtx)) <- runChecking' (M.map fst declEnv) kcStore newRoot (addSrcContext fname cts)$ withAliases aliases $ do
    remaining <- "check_defs" -! foldM checkDecl' to_define vdecls
    if M.null remaining then pure ()
    else err $ InternalError $ "loadStmtsWithEnv: expected to define " ++ show (M.keys remaining)
  pure (declEnv, oldHoles <> holes, oldStore <> newStore, oldGraph <> kcGraph <> graph, oldCaps <> capSets, dbCtx)
 where
  fixup :: Either Error a -> Either ErrInfo a
  fixup = first (oldDbCtx,).addSrcContext fname cts

  checkDecl' :: M.Map QualName [(Tgt, BinderType Brat)]
             -> (QualName, VDecl)
             -> Checking (M.Map QualName [(Tgt, BinderType Brat)])
  checkDecl' to_define (name, decl) =
    -- Get the decl out of the map, and delete it from things to define
    case M.updateLookupWithKey (\_ _ -> Nothing) name to_define of
      -- If Nothing: We deleted this from the map, so must have checked it already
      (Nothing, remaining) -> pure remaining
      -- Decl defines are the inputs to the Id node which represents a definition
      (Just decl_defines, remaining) -> remaining <$ checkDecl pre decl decl_defines

declLoc :: DeclEnv -> QualName -> FC
declLoc declEnv name = let VDecl (FuncDecl {fnLoc=loc}) = snd (declEnv M.! name) in loc

loadFilename :: Namespace -> [FilePath] -> String -> ExceptT (DebugZipper Header, SrcErr) IO VMod
loadFilename ns libDirs file = do
  unless (takeExtension file == ".brat") $ fail $ "Filename " ++ file ++ " must end in .brat"
  let (path, fname) = splitFileName $ dropExtension file
  contents <- lift $ readFile file
  loadFiles ns (path :| libDirs) fname contents

-- Does not read the main file, but does read any imported files
loadFiles :: Namespace -> NonEmpty FilePath -> String -> String
          -> ExceptT (DebugZipper Header, SrcErr) IO VMod
loadFiles ns (cwd :| extraDirs) fname contents = do
  let mainImport = Import { importName = dummyFC (plain fname)
                          , importQualified = True
                          , importAlias = Nothing
                          , importSelection = ImportAll }
  idx_mods <- M.elems <$> dummyZipper (depGraph M.empty mainImport contents)
  dummyZipper $ liftEither $ checkNoCycles idx_mods
  let (g, f, _) = G.graphFromEdges (map snd idx_mods)
  let files = G.topSort (G.transposeG g)
  -- Validate imports
  dummyZipper $ liftEither . addSrcContext fname contents $ forM_ files (validateImports . f)

  let allStmts = getStmts . f <$> files
  -- remove the prefix for the starting file
  allStmts' <- case viewR allStmts of
    -- the original file should be at the end of the allStmts list
    Just (rest, (_, mainPrf, mainStmts, mainCts)) -> do
      unless (mainPrf == [fname]) $
        throwError (emptyZipper, SrcErr "" $ dumbErr (InternalError "Top of dependency graph wasn't main file"))
      deps <- for rest $ \(uname,b,c,d) -> dummyZipper (findFile uname <&> (,b,c,d))
      let main = (cwd </> fname ++ ".brat", [], mainStmts, mainCts)
      pure (deps ++ [main])
    Nothing -> throwError (emptyZipper, SrcErr "" $ dumbErr (InternalError "Empty dependency graph"))
  -- keep VMod and Namespace as we fold but discard Namespace at end
  liftEither $ fst <$> foldM loadStmtsSplitNS (emptyMod, ns) allStmts'
  where
    loadStmtsSplitNS :: (VMod, Namespace) -> (FilePath, Prefix, FEnv, String) -> Either ErrInfo (VMod, Namespace)
    loadStmtsSplitNS (mod, ns) file@(fname, _, _, _) =
      let (subns, ns') = split (takeBaseName fname) ns
      in (, ns') <$> (loadStmtsWithEnv subns mod file)

    emptyMod :: VMod
    emptyMod = (M.empty, [], initStore, (M.empty, []), M.empty, emptyZipper)

    -- builds a map from Import to (index in which discovered, module)
    depGraph :: M.Map Import (Int, FlatMod) -- input map to which to add
             -> Import -> String
             -> ExceptT SrcErr IO (M.Map Import (Int, FlatMod))
    depGraph visited imp cts = let name = unWC (importName imp) in
      case M.lookup imp visited of
        Just _ -> pure visited
        Nothing -> do
          (imports, env) <- liftEither $ parseFile (nameToFile cwd name) cts
          let with_mod = M.insert imp (M.size visited,((env, cts), imp, imports)) visited
          foldM visit with_mod imports
     where
      visit :: M.Map Import (Int, FlatMod) -> Import -> ExceptT SrcErr IO (M.Map Import (Int, FlatMod))
      visit visited' imp' = do
        file <- findFile (unWC (importName imp'))
        cts <- lift $ readFile file
        depGraph visited' imp' cts

    getStmts :: ((FEnv, String), Import, [Import]) -> (QualName, Prefix, FEnv, String)
    getStmts (((decls, ts), cts), Import (WC _ pn@(PrefixName ps name)) qual alias sel, _) =
      let prefix = case (qual, alias) of (True, Nothing) -> ps ++ [name]
                                         (False, Nothing) -> []
                                         (_, Just chosenName) -> [unWC chosenName] in
      let p = case sel of ImportAll -> const True
                          ImportPartial ss -> (\d -> fnName d `elem` map unWC ss)
                          ImportHiding ss -> (\d -> fnName d `notElem` map unWC ss) in
      (pn, prefix, (filter p decls, ts), cts)

    -- Check that the names mentioned in the import actually exist and
    -- that aliases are unique
    validateImports :: ((FEnv, String), Import, [Import]) -> Either Error ()
    validateImports (((decls, _), _), Import name _ _ selection, imports) = do
      let names = case selection of ImportAll -> []
                                    ImportHiding ss -> ss
                                    ImportPartial ss -> ss
      forM_ names (\(WC fc s) -> if s `elem` (fnName <$> decls) then pure ()
                         else throwError $ Err (Just fc) (SymbolNotFound s (show name)))
      let aliases = foldr (\i as -> case importAlias i of Just a -> a:as
                                                          Nothing -> as) [] imports
      case duplicatesWith unWC aliases of
        (WC fc dupl:_) -> throwError $ Err (Just fc) (NameClash ("Alias not unique: " ++ show dupl))
        [] -> pure ()

    findFile :: QualName -> ExceptT SrcErr IO String
    findFile uname = let possibleLocations = [nameToFile dir uname | dir <- cwd:extraDirs] in
                       filterM (lift . doesFileExist) possibleLocations >>= \case
      [] -> throwError $ addSrcName (show uname) $ dumbErr (FileNotFound (show uname) possibleLocations)
      (x:_) -> pure x

    nameToFile :: FilePath -> QualName -> String
    nameToFile dir (PrefixName ps file) = dir </> foldr (</>) file ps ++ ".brat"

checkNoCycles :: [(Int, FlatMod)] -> Either SrcErr ()
checkNoCycles mods =
  let idxAndNames = [(i, unWC (importName n), unWC . importName <$> ns)
                    | (i, (_, n, ns)) <- mods]
      justName (_, n, _) = show n
  in case [verts | G.CyclicSCC verts <- G.stronglyConnCompR idxAndNames] of
    [] -> Right ()
    -- Report just the first SCC. Would be great to reduce to a single smallest cycle,
    -- but Data.Graph doesn't offer anything useful (e.g. Dijkstra's algorithm!)
    scc:_ -> Left $ let scc' = map justName (sort scc) -- sort by indices, then discard
                    in addSrcName (head scc') $ dumbErr $ ImportCycle scc'
