import Lean.Elab.ParseImportsFast
import Lean.Util.Path

open Lean System

/-- Read just the import header using the same parser as the pinned Mathlib cache. -/
private def mathlibImports (file : FilePath) : IO (Array Name) := do
  let imports ← parseImports' (← IO.FS.readFile file) file.toString
  return imports.map (·.module) |>.filter (·.getRoot == `Mathlib)

/-- Emit NUL-delimited module arguments for Mathlib's cache CLI. A missing
root is enough because the CLI already fetches its transitive dependencies. -/
def main : IO Unit := do
  let tracked ← IO.Process.run { cmd := "git", args := #["ls-files", "-z", "--", "*.lean"] }
  let mut pending := #[]
  for file in tracked.splitOn "\x00" do
    unless file.isEmpty do
      pending := pending ++ (← mathlibImports file)

  let source : FilePath := ".lake/packages/mathlib"
  let library := source / ".lake/build/lib/lean"
  let mut seen : NameSet := {}
  let mut missing := #[]
  while !pending.isEmpty do
    let mod := pending.back!
    pending := pending.pop
    if seen.contains mod then continue
    seen := seen.insert mod
    if (← (modToFilePath library mod "olean").pathExists) &&
        (← (modToFilePath library mod "trace").pathExists) then
      -- An existing root can still have a missing dependency in a partial build.
      pending := pending ++ (← mathlibImports (modToFilePath source mod "lean"))
    else
      missing := missing.push mod.toString

  IO.eprintln s!"Requesting {missing.size} additional Mathlib cache roots"
  let stdout ← IO.getStdout
  for mod in missing.qsort (· < ·) do
    stdout.putStr (mod ++ "\x00")
