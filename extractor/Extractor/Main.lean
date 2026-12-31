import Extractor.CLI

def main (args : List String) : IO UInt32 := do
  let cwd ← IO.currentDir
  Extractor.CLI.run cwd args
