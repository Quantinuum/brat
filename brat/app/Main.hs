import Brat.Compile.Model (toModelEnvelope)
import Brat.Compiler
import Brat.Machine (interpretGraph)
import Brat.Naming (split, root)

import qualified Data.Text.Lazy.IO as TIO (putStr)
import Control.Monad (when)
import Options.Applicative

data Options = Opt {
  ast     :: Bool,
  dot     :: String,
  file    :: String,
  libs    :: String,
  raw     :: Bool,
  runFunc :: String
}

astFlag = switch (long "ast" <> help "Print desugared BRAT syntax tree")

rawFlag = switch (long "raw" <> help "Print raw BRAT syntax tree")

dotOption = strOption (long "dot" <> value "" <> help "Write graph in Dot format to the specified file")

libOption = strOption (long "lib" <> value "" <> help "Look in extra directories for libraries (delimited with ;)")

runFuncOption = strOption (long "run" <> value "" <> help "Run function with interpreter (must take no arguments)")

opts :: Parser Options
opts = Opt <$> astFlag <*> dotOption <*> strArgument (metavar "FILE") <*> libOption <*> rawFlag <*> runFuncOption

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
  if runFunc == "" then printDeclsHoles libDirs file
  else do
    (ns,mod) <- compileToGraph root libDirs file
    -- HACK: Add a 'v' to names for printing variables in the model representation
    let (modelNS, newRoot) = split "v" ns
    let result = interpretGraph (newRoot, mod) runFunc
    case result of
      Right hugr -> putStr (toModelEnvelope modelNS runFunc hugr)
      Left s -> TIO.putStr s
