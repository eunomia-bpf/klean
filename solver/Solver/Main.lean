import Solver.CLI

def main (args : List String) : IO UInt32 := do
  let cwd ← IO.currentDir
  Solver.CLI.run cwd args
