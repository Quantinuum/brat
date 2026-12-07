module Test.Examples (getExamplesTestsAndOutputFiles) where

import Brat.Checker (runWithGraph, check)
import Brat.Checker.Helpers (next, rowToRo)
import Brat.Checker.Monad (Checking)
import Brat.Checker.Types (Overs)
import Brat.Compile.Model (toModelEnvelope)
import Brat.Compiler (compileToGraph)
import Brat.Elaborator (elaborateChkNoun)
import Brat.Error (showError)
import Brat.FC (WC(..))
import Brat.Graph (NodeType(..))
import Brat.Load (VMod, checkDecl, parseFile)
import Brat.Machine (interpretGraph)
import Brat.Naming (Namespace, (-!))
import qualified Brat.Naming as N (root)
import Brat.Parser (parseArgumentRow)
import Brat.QualName (QualName, plain)
import Brat.Syntax.Common (Mode(..), Dir(..), Kind(..), Modey(..))
import Brat.Syntax.FuncDecl (FuncDecl(..), FunBody(..), Locality(..))
import Brat.Syntax.Port (End, Src)
import Brat.Syntax.Raw (runDesugar, Desugarable(..), Raw, RawEnv)
import Brat.Syntax.Value (AddR(..), BinderType, Ro(..), Stack(..), VarChanger(..), VDecl(..), stkLen, varChangerThroughRo)
import Brat.Syntax.Core (Term(..))
import Test.Checking (parseAndCheckNamed)

import Hasochism (N(..), Ny(..), Some(..), (:*)(..))

import Bwd
import Control.Exception (catch)
import Control.Monad (foldM, unless, when)
import Data.Bifunctor (first)
import qualified Data.ByteString as BS
import Data.ByteString.Char8 (pack)
import Data.Char (isAlphaNum)
import Data.Functor ((<&>))
import Data.Hugr (isHole)
import Data.HugrGraph as HG
import qualified Data.Text.Lazy as T
import qualified Data.Map as M
import qualified Data.Set as S
import qualified Data.List as L
import Data.Maybe (catMaybes, fromJust, isJust)
import System.Directory (createDirectoryIfMissing)
import System.FilePath
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.Silver
import Test.Tasty.ExpectedFailure


--import Debug.Trace

outputDir :: FilePath
outputDir = "test" </> "examples"

execTestPrefix :: T.Text
execTestPrefix = T.pack "--!exec"

interpreterOutputPrefix :: String
interpreterOutputPrefix = "Finished with: "

{- We support inline test directives to run functions, perhaps with a row of arguments.
   Syntax:
   --!exec-hugr (<args>)?
       if arguments are present (non-null), calls decl to produce kernel hugr;
       otherwise, expects the decl to be a kernel hugr.
   --!exec (<args> -->)? output
       if arrow is present, calls decl with >=0 arguments on LHS of arrow;
       otherwise, just takes the value of the decl. (Then compares with output)
   --!exec-xfail (<args> -->)? output
       as --!exec, but expects the test to fail (when comparing output or earlier)
-}
data FunctionTestType = SaveHugr T.Text
                      | Output (Maybe T.Text) T.Text
                      | XfailOutput (Maybe T.Text) T.Text

-- makes a function that calls the subject with the specified arguments.
-- (if the arguments are none, just returns/evaluates the subject).
-- Returns either an error message, or a new module and the name of the function
-- calling which constitutes the desired test.
makeTestFunc :: (Namespace, VMod)
             -> String -- the function (in the input) to be tested
             -> Maybe T.Text -- optionally arguments to pass
             -> Either String ((Namespace, VMod), String)
makeTestFunc nsmod func_name Nothing = Right (nsmod, func_name)
makeTestFunc nsmod func_name (Just arg_expr) = do
  arg <- first (\err -> "In parsing: " ++ show err) (parseArgumentRow (T.unpack $ T.strip arg_expr))
  (WC fc raw_arg_noun) :: WC (Raw Chk Noun) <- first (("Could not elaborate arguments: " ++) . showError) (elaborateChkNoun arg)

  let env :: RawEnv = ([], [], M.empty) -- Will mean test args cannot use aliases etc.
  arg_noun <- first (("In desugaring: " ++) . showError) (runDesugar env (desugar' raw_arg_noun))
  let app :: WC (Term Syn Noun) = WC fc $ WC fc (Force (WC fc (Var (plain func_name)))) :$: (WC fc arg_noun)
      (ns, (oldDeclEnv, oldHoles, oldStore, oldGraph, oldCaps)) = nsmod
      test_func_name = findNameNotIn (M.keysSet oldDeclEnv) ("test_" ++ func_name)
      doCheck :: Checking (VDecl, Overs Brat UVerb) = do
        -- Should we split the namespace here?

        -- We're gonna check a function application, i.e. `app` above, but we want
        -- to put that inside a VDecl, which requires declaring its types :(.
        (((), outs :: [(Src, BinderType Brat)]), ((), ())) <- let ?my = Braty in "$rhs" -! check app ((), ())

        -- Do we need a non-empty stack here? Not sure for what
        outs :: Some (Ro Brat Z :* Stack Z End) <- rowToRo Braty outs S0

        let decl = case outs of
              Some (ro :* _) -> VDecl (FuncDecl test_func_name (Some ro) (NoLhs $ WC fc (Emb app)) fc Local)

        -- The decl needs wiring into an Id node whose *inputs* are the outs we just obtained,
        -- and whose *outputs* are another copy of that, hasochistically renumbered to come after.
        (unders, overs) <- case outs of
              Some (id_ins :* ends) -> case varChangerThroughRo (ParToInx (AddZ $ stkLen ends) ends) id_ins of
                Some (_ :* id_outs) -> do
                  (_, unders, overs, _) <- next test_func_name Id (S0, Some (Zy :* S0)) id_ins id_outs
                  pure (unders, overs)

        -- Finally check the decl onto that Id node.
        -- Of course this checks the application again!
        checkDecl [test_func_name] decl unders
        pure (decl, overs)

  ((decl, overs), (noHoles, newStore, newGraph, noCaps)) <- first showError $
       runWithGraph (M.map fst oldDeclEnv) oldStore ns oldGraph doCheck
  -- sanity check the arguments
  when (noCaps /= M.empty) $ Left "arguments capture"
  unless (null noHoles) $ Left "holes in arguments"

  let newDeclEnv = M.insert (plain test_func_name) (overs, decl) oldDeclEnv
      newNsmod = (ns, (newDeclEnv, oldHoles, newStore, newGraph, oldCaps))
  pure (newNsmod, test_func_name)

funcTest :: (Namespace, VMod) -> String -> String -> FunctionTestType -> (Maybe FilePath, TestTree)
funcTest nsmod path func_name testTy = case testTy of
  SaveHugr arg_expr ->
    -- TODO multiple tests of the same function will overwrite each other here,
    -- we need to pass in an ordinal, line number, or something.
    let outFile = outputDir </> dropExtension (takeFileName path) ++ "_" ++ func_name <.> "hugr" in
    (Just outFile,) $ testCaseInfo func_name $ do
        let args = if T.null arg_expr then Nothing else Just arg_expr
        (nsmod@(ns,_), func_to_call) <- case makeTestFunc nsmod func_name args of
                  Left err -> assertFailure err
                  Right val -> pure val
        hugr <- case interpretGraph nsmod func_to_call of
              Left s -> assertFailure $ "Expected hugr, got " ++ T.unpack s
              Right hugr -> pure hugr
        null (getHoles hugr) @? "holes in hugr"
        -- output the hugr for validation
        createDirectoryIfMissing False outputDir
        BS.writeFile outFile $! (pack $ toModelEnvelope ns "SaveHugr" hugr)
        pure $ "Written hugr to " ++ outFile ++ " pending validation"
  XfailOutput args out -> (Nothing,) $ expectFail (snd (funcTest nsmod path func_name (Output args out)))
  Output args out -> (Nothing,) $ testCase func_name $ do
        let expectedOutput = interpreterOutputPrefix ++ T.unpack (T.strip out)
        (nsmod, func_to_call) <- case makeTestFunc nsmod func_name args of
                  Left err -> assertFailure $ "Could not check args for " ++ func_name ++ ": " ++ err
                  Right val -> pure val
        case interpretGraph nsmod func_to_call of
              Left t -> T.unpack t @?= expectedOutput
              Right _ -> assertFailure $ "Expected output: '" ++ expectedOutput ++ "' but got a hugr!"

findNameNotIn :: S.Set QualName -> String -> String
findNameNotIn ss cand | notMem cand = cand
                      | otherwise = fromJust $ L.find notMem (map (\n -> cand ++ "_" ++ show n) [0..])
  where
    notMem x = plain x `S.notMember` ss

compilePrefix = "test/compilation"
compileOutputDir = compilePrefix </> "output"

getExamplesTestsAndOutputFiles :: IO ([FilePath], TestTree)
getExamplesTestsAndOutputFiles =  do
  paths <- findByExtension [".brat"] "examples"
  (outFiles, trees) <- foldM helper ([], []) paths
  pure (catMaybes outFiles, testGroup "examples" trees)
 where
  helper :: ([Maybe FilePath], [TestTree]) -> FilePath -> IO ([Maybe FilePath], [TestTree])
  helper (outFiles, trees) newPath = do
    file <- readFile newPath
    (newOutFiles, newTree) <- testTreeForFile newPath file
    pure (outFiles ++ newOutFiles, newTree : trees)

  testTreeForFile :: String -> String -> IO ([Maybe FilePath], TestTree)
  testTreeForFile path cts
    | "--!xfail-parsing" `L.isPrefixOf` cts =
      pure ([], testGroup (show path) [expectFail parseTest])
    |  "--!xfail-checking" `L.isPrefixOf` cts =
      pure ([], testGroup (show path) [parseTest, expectFail checkTest])
    | otherwise = do
      maybe_mod <- catch (compileToGraph N.root [] path <&> Just) (\(e :: IOError) -> pure Nothing)
      let interpreterTests = case maybe_mod of
            Nothing -> [(Nothing, testCaseInfo "execution" $ pure "SKIPPED as did not compile")]
            Just nsmod -> testLinesWithFunc <&> (\(testLine, func_name) -> funcTest nsmod path func_name (parseDirective testLine))
      pure $ if null trailingTestLines then
        case interpreterTests of
          [] -> ([],) $ testGroup (show path) [checkTest]
          intTests -> (fst <$> intTests,) $ sequentialTestGroup path AllSucceed
              (checkTest:[testGroup "execution" (snd <$> intTests)])
      else
        ([],) $ testGroup (show path) [testCase "trailing test lines" $ assertFailure $ "Trailing test lines: " ++ show trailingTestLines]
   where
    parseTest = testCase "parsing" $ do
      case parseFile path cts of
        Left err -> assertFailure (show err)
        Right _ -> return () -- OK
    checkTest = parseAndCheckNamed "checking" [] path
    (trailingTestLines, testLinesWithFunc) = foldl (
        \(testsSinceLastFunc, testsWithFuncName) (_, test) ->
          let (testLine, newlineDefn) = T.breakOn (T.pack "\n") test
              -- this repeats/roughly duplicates the logic for "identifiers" in the parser
              func_name = T.unpack $
                T.takeWhile (\c -> isAlphaNum c || c == '_' || c == '\'') (T.drop 1 newlineDefn)
              testsSinceLastFunc' = testsSinceLastFunc :< testLine
          in case func_name of
            "" -> (testsSinceLastFunc', testsWithFuncName)
            func_name -> (B0, (testsSinceLastFunc' <&> (,func_name)) <>> testsWithFuncName)
      ) (B0, []) (T.breakOnAll execTestPrefix (T.pack cts))
    parseDirective :: T.Text -> FunctionTestType
    parseDirective testLine = case fromJust $ T.stripPrefix execTestPrefix testLine of
        -- testLine is execTestPrefix followed by either
        -- " " and the expected result
        -- "-xfail " and the (un-)expected result
        -- "-hugr\n" (checks no splices, outputs hugr for validation)
          r | Just args <- T.stripPrefix (T.pack "-hugr") r -> (SaveHugr args)
            | Just args_out <- T.stripPrefix (T.pack "-xfail ") r ->
                (uncurry XfailOutput $ split_args args_out)
            | Just args_out <- T.stripPrefix (T.pack " ") r ->
                (uncurry Output $ split_args args_out)
            | otherwise -> error $ "Invalid exec test line: " ++ T.unpack testLine
    split_args :: T.Text -> (Maybe T.Text, T.Text)
    split_args txt = case T.splitOn (T.pack "-->") txt of
      [output] -> (Nothing, output)
      [args, out] -> (Just args, out)
      _ -> error $ "Test line contained more than one -->"

getHoles :: Ord a => HugrGraph a -> [a]
getHoles hg = [n | n <- getNodes hg, isJust (isHole $ getOp hg n)]
