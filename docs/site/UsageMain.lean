import UsageGuide

open Verso.Genre Manual

def main (args : List String) : IO UInt32 :=
  manualMain (%doc UsageGuide) (options := args) (config := {
    htmlDepth := 1
    emitTeX := false
  })
