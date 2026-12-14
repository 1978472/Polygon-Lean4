import Lean
import Lean.Replay
open Lean

/-- Read the project oleans as data only, and replay their declarations
against an environment containing only the pinned upstream imports. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut extra : Std.HashMap Name ConstantInfo := {}
  let mut imports : Array Import := #[]
  let mut n := 0
  for entry in ← System.FilePath.readDir "Polygon" do
    if entry.path.extension == some "lean" then
      let mod := Name.str (Name.mkSimple "Polygon") entry.path.fileStem.get!
      let (data, _) ← readModuleData (← findOLean mod)
      for imp in data.imports do
        if imp.module.getRoot != Name.mkSimple "Polygon" then
          imports := imports.push imp
      for c in data.constants do
        extra := extra.insert c.name c
      n := n+1
  let base ← importModules imports {} 0
  let checked ← base.replay extra
  for k in [`Polygon.main_inequality,`Polygon.counterexamples,`Polygon.optimal_range] do
    if base.contains k || !checked.contains k then throw <| IO.userError s!"Missing replay {k}"
  IO.println s!"REPLAY PASS modules={n} constants supplied={extra.size}"

