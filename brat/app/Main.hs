import Brat.Compiler
import Brat.Machine (interpretGraph)

import qualified Data.ByteString.Lazy as BS (putStr)
import Data.HugrGraph (toJson)

import Data.Text.Lazy.IO (putStr)
import Control.Monad (when)
import Options.Applicative

import Prelude hiding (putStr)

data Options = Opt {
  ast     :: Bool,
  dot     :: String,
  file    :: String,
  libs    :: String,
  raw     :: Bool,
  runFunc :: String,
  debugChecking :: Bool
 }

astFlag = switch (long "ast" <> help "Print desugared BRAT syntax tree")

rawFlag = switch (long "raw" <> help "Print raw BRAT syntax tree")

dotOption = strOption (long "dot" <> value "" <> help "Write graph in Dot format to the specified file")

libOption = strOption (long "lib" <> value "" <> help "Look in extra directories for libraries (delimited with ;)")

runFuncOption = strOption (long "run" <> value "" <> help "Run function with interpreter (must take no arguments)")

debugCheckingFlag = switch (long "debug-checking" <> short 'd')

opts :: Parser Options
opts = Opt <$> astFlag <*> dotOption <*> strArgument (metavar "FILE") <*> libOption <*> rawFlag <*> runFuncOption <*> debugCheckingFlag

-- Parse a list of library directories delimited by a semicolon
parseLibs :: String -> [String]
parseLibs "" = []
parseLibs libs = case break (==':') libs of
  (lib, []) -> if null lib then [] else [lib]
  ([], _:cs) -> parseLibs cs
  (lib, _:cs) -> lib : parseLibs cs

main = do
  Opt{..} <- execParser (info opts (progDesc "Compile a BRAT program"))
  when (ast || raw) $ printAST raw ast file
  let libDirs = parseLibs libs
  when (dot /= "") $ writeDot libDirs file dot
  let compileFlags = if debugChecking then Debug else NotDebug
  if runFunc == "" then printDeclsHoles compileFlags libDirs file
  else do
    nsmod <- compileToGraph compileFlags libDirs file
    let result = interpretGraph nsmod runFunc
    case result of
      Right hugr -> BS.putStr (toJson hugr)
      Left s -> putStr s
