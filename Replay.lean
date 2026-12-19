import Lean.CoreM
import Lean.Replay

/-! Replay the local and Kapre modules against Mathlib, and check every
transitive dependency of each safe declaration for unexpected axioms. -/
open Lean

private partial def visit (env : Kernel.Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some ci := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
  if let .axiomInfo _ := ci then
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"Unexpected axiom {n}"
    return
  for m in ci.getUsedConstantsAsSet do visit env m

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Mathlib }] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  for arg in args do
    let path ← findOLean arg.toName
    let data ← readModuleDataParts #[path]
    let some (m,_) := data[0]? | throw <| IO.userError s!"Failed to load {arg}"
    for ci in m.constants do
      cs := cs.insert ci.name ci
      if !ci.isUnsafe && !ci.isPartial then count := count + 1
  if count == 0 then throw <| IO.userError "No declarations to replay"
  IO.println s!"Replaying {count} safe declarations from {args.length} modules"
  let env ← base.toKernelEnv.replay cs
  let mut seen : NameSet := {}
  for (n, ci) in cs do
    if !ci.isUnsafe && !ci.isPartial then
      let (_, next) ← (visit env n).run seen
      seen := next
  IO.println s!"Replay passed. Checked {seen.size} declarations including dependencies."
