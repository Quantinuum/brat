module Test.Validation (mkValidationTests) where

import Control.Arrow ((&&&))
import Data.Functor ((<&>))
import Data.List (isPrefixOf)
import System.Environment (lookupEnv)
import System.Process

import System.Console.ANSI (Color(..), ColorIntensity(..), ConsoleLayer(..), SGR(..), setSGRCode)
import System.Exit (ExitCode(..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Providers (IsTest(..), singleTest)
import Test.Tasty.Providers.ConsoleFormat (noResultDetails)
import Test.Tasty.Runners (FailureReason(..), Result(..), Outcome(..))

data ValidationTest = NoTketEnvVar | NoHugrCli | Go FilePath FilePath

tket2EnvVar = "TKET2_EXT_DIR"

checkHugrCli :: IO Bool
checkHugrCli = do
  (exitCode, output, _) <- readCreateProcessWithExitCode (shell "hugr --version") ""
  pure (exitCode == ExitSuccess && "hugr-cli" `isPrefixOf` output)

validationTestFn :: IO (FilePath -> ValidationTest)
validationTestFn = do
  cli <- checkHugrCli
  if not cli
  then pure (const NoHugrCli)
  else lookupEnv tket2EnvVar <&> \case
    Nothing -> const NoTketEnvVar
    Just tket2Path -> Go tket2Path

instance IsTest ValidationTest where
  testOptions = pure []
  run opts test _ = case test of
    NoHugrCli -> pure $
      Result Success "Couldn't find hugr-cli" (yellowText "SKIPPED") 0.0 noResultDetails
    NoTketEnvVar -> pure $
      Result Success
      ("tket2 extensions not specified in " ++ tket2EnvVar)
      (yellowText "SKIPPED")
      0.0 noResultDetails
    Go tket2 file -> do
      let cmd = unwords ["cat",'"':file++"\"","|","hugr validate -E",tket2]
      (exitCode, stdout, stderr) <- readCreateProcessWithExitCode (shell cmd) ""
      pure $ case exitCode of
        ExitSuccess -> Result Success "Validated hugr" "PASSED" 0.0 noResultDetails
        _ -> Result (Failure TestDepFailed) stderr "FAILED" 0.0 noResultDetails
   where
    yellowText text = setSGRCode [SetColor Foreground Vivid Yellow] ++ text ++ setSGRCode [Reset]

mkTests :: [FilePath] -> IO [TestTree]
mkTests files = do
  fn <- validationTestFn
  let namedVTests = (id &&& fn) <$> files
  pure ((\(name,test) -> singleTest name test) <$> namedVTests)

mkValidationTests :: [FilePath] -> IO TestTree
mkValidationTests fs = do
  tests <- mkTests fs
  pure (testGroup "Validation of Hugrs" tests)
