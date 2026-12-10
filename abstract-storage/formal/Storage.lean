import Storage.Statement
import Storage.Examples
import Lean.Util.CollectAxioms

/-! Audit the endpoint declarations, including their transitive imports.
    Fail the build on any unexpected axiom, including placeholder proofs. -/
open Lean in
run_cmd do
  for decl in [``ASD.Device.minimal, ``ASD.Device.Reduced.isomorphic,
      ``ASD.Device.common_refinement, ``ASD.unique_factorization,
      ``ASD.Device.unique_prime_factors, ``ASD.cancellation,
      ``ASD.Device.binary_vs_arbitrary] do
    let deps ← collectAxioms decl
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo m!"{decl} uses {deps}"

#check ASD.Device.common_refinement
#check ASD.Device.unique_prime_factors
#check ASD.Device.binary_vs_arbitrary
#check ASD.cancellation
