import Storage.Statement

/-! Small checks of the public definitions. Each perfect state is a
connected component, so the 60-state example exercises multiplicities. -/
namespace ASD.Examples
open Device
noncomputable section

def perfect (n : Nat) [NeZero n] : Device where
  Q := Unit
  F := {S := Fin n, R := fun _ x y => x = y, eqv := fun _ => eq_equivalence}

theorem perfect_mul (n m : Nat) [NeZero n] [NeZero m] :
    ((perfect n) * (perfect m)).Same (perfect (n*m)) := by
  let e : (Fin n × Fin m) ≃ Fin (n*m) := Fintype.equivOfCardEq (by simp)
  refine Device.Iso.same ⟨e,Equiv.punitProd _,fun _ x y => ?_⟩
  change (x.1 = y.1 ∧ x.2 = y.2) ↔ e x = e y
  rw [e.injective.eq_iff]
  exact Prod.ext_iff.symm

example : ((perfect 6) * (perfect 10)).Same ((perfect 15) * (perfect 4)) :=
  (perfect_mul 6 10).trans (perfect_mul 15 4).symm

theorem bit_prime : (perfect 2).prime := by
  apply binary_prime
  · intro _ x y z
    exact (by decide : ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c) x y z
  · intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (h () (0 : Fin 2) (1 : Fin 2))

example : ¬ (perfect 4).prime := by
  intro h
  exact ((h.2 _ _ (perfect_mul 2 2).symm).elim bit_prime.1 bit_prime.1)

example (l : List Device) (h : (perfect 4).factorization l) :
    (l.map cls).Perm [cls (perfect 2),cls (perfect 2)] := by
  have two : (perfect 4).factorization [perfect 2, perfect 2] := by
    refine ⟨?_,by simp [bit_prime]⟩
    exact (perfect_mul 2 2).symm.trans (Same.mul (.refl _) ((swap _ _).trans (unit _)).symm)
  exact laws.uniqueness ((factors_iff ..).mp h) ((factors_iff ..).mp two)

end
end ASD.Examples
