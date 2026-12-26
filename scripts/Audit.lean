module

import all ReluMax.Basic
import all ReluMax.AbsRep
import all ReluMax.Max
import all ReluMax.MainLemma
import all ReluMax.Bounds
import all ReluMax.Network
import all ReluMax.Examples
import all ReluMax.TheoremA
import all ReluMax.Antipodal
import all ReluMax.Local
import all ReluMax.Sharp
import all ReluMax.Braid.Graph
import all ReluMax.Braid.Defs
import all ReluMax.Braid.CertCheck
import all ReluMax.Braid.CertData
import all ReluMax.Braid.CertSound
import all ReluMax.Braid.Cert
import all ReluMax.Braid.Fold
import all ReluMax.Braid.TheoremL
import all ReluMax.Braid.Psi
import all ReluMax.Braid.PhiFirst
import all ReluMax.Braid.Flag
import all ReluMax.Braid.Reduce
import all ReluMax.Braid.Closed
import all ReluMax.Braid.Hub
import all ReluMax.Braid.Main
import all ReluMax
import all Solution
import Lean.Util.CollectAxioms

open Lean

/-! Audit every declaration of the proof development, private helpers included: each may depend
only on `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true scripts/Audit.lean`. -/
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  if modules.contains `Challenge then
    throwError "The solution imports the challenge statements"
  let sources := #[`ReluMax.Basic, `ReluMax.AbsRep, `ReluMax.Max, `ReluMax.MainLemma,
    `ReluMax.Bounds, `ReluMax.Network, `ReluMax.Examples, `ReluMax.TheoremA,
    `ReluMax.Antipodal, `ReluMax.Local, `ReluMax.Sharp, `ReluMax.Braid.Graph, `ReluMax.Braid.Defs,
    `ReluMax.Braid.CertCheck, `ReluMax.Braid.CertData, `ReluMax.Braid.CertSound,
    `ReluMax.Braid.Cert, `ReluMax.Braid.Fold, `ReluMax.Braid.TheoremL, `ReluMax.Braid.Psi,
    `ReluMax.Braid.PhiFirst, `ReluMax.Braid.Flag, `ReluMax.Braid.Reduce, `ReluMax.Braid.Closed,
    `ReluMax.Braid.Hub, `ReluMax.Braid.Main, `ReluMax, `Solution]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if sources.contains modules[idx.toNat]! then
        for ax in ← collectAxioms name do
          unless allowed.contains ax do throwError "{name} depends on {ax}"
        count := count + 1
  if count == 0 then throwError "Empty declaration audit"
  logInfo m!"Checked {count} declarations for nonstandard axioms."
