import Storage.Refine

/-! No refinement axiom remains. The monoid consists of actual devices
modulo mutual reduction, with size the cardinality of a reduced state set. -/
noncomputable section
namespace ASD
open AsdUnique
namespace Device

def reduced (A : Device) := (minimal A).choose
theorem equivalent (A : Device) : Same A A.reduced := (minimal A).choose_spec.1
theorem normal (A : Device) : Reduced A.reduced := (minimal A).choose_spec.2

def size (A : Device) := Nat.card A.reduced.X
theorem reduced_size {A : Device} (h : A.Reduced) : size A = Nat.card A.X :=
  Nat.card_congr (((A.normal).isomorphic h A.equivalent.symm).some.x)
theorem Same.size_eq {A B : Device} (h : A.Same B) : size A = size B :=
  Nat.card_congr (A.normal.isomorphic B.normal (A.equivalent.symm.trans (h.trans B.equivalent))).some.x

theorem size_product (A B : Device) : size (A*B) = size A * size B := by
  rw [(A.equivalent.mul B.equivalent).size_eq, reduced_size (A.normal.mul B.normal)]
  exact Nat.card_prod A.reduced.X B.reduced.X

theorem size_unit (A : Device) : size A = 1 ↔ A.Same 1 := by
  constructor
  · intro h
    have single := (Nat.card_eq_one_iff_unique.mp h).1
    apply A.equivalent.trans
    refine ⟨⟨fun _ => (),fun _ => (),?_⟩,
      ⟨fun _ => Classical.arbitrary A.reduced.X, fun _ => Classical.arbitrary A.reduced.Q,
        fun _ _ _ _ => trivial⟩⟩
    intro q x y _
    rw [single.elim x y]
    exact (A.reduced.F.eqv _).refl _
  · intro h
    have one : Reduced 1 := ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    rw [h.size_eq,reduced_size one]
    exact Nat.card_eq_one_iff_unique.mpr (show Subsingleton Unit ∧ Nonempty Unit from
      ⟨inferInstance,inferInstance⟩)

def eqv : Setoid Device := ⟨Same,Same.refl,Same.symm,Same.trans⟩
end Device

abbrev Class := Quotient Device.eqv
def cls : Device → Class := Quotient.mk _
theorem same {A B : Device} : cls A = cls B ↔ A.Same B := Quotient.eq
instance : OfNat Class 1 := ⟨cls 1⟩
instance : Mul Class := ⟨Quotient.map₂ (· * ·) (fun _ _ a _ _ b => Device.Same.mul a b)⟩
theorem product_class (A B : Device) : cls (A * B) = cls A * cls B := rfl
def size : Class → Nat := Quotient.lift Device.size (fun _ _ h => Device.Same.size_eq h)

def laws : Laws Class where
  assoc := by
    intro a b c
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        induction c using Quotient.inductionOn with | _ c =>
          exact same.mpr (Device.assoc a b c)
  comm := by
    intro a b
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b => exact same.mpr (Device.swap a b)
  unit := by
    intro a
    induction a using Quotient.inductionOn with | _ a => exact same.mpr (Device.unit a)
  size := size
  pos := by
    intro a
    induction a using Quotient.inductionOn with | _ a => exact Nat.card_pos (α := a.reduced.X)
  mul_size := by
    intro a b
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b => exact Device.size_product a b
  one_size := by
    intro a
    induction a using Quotient.inductionOn with | _ a => exact a.size_unit.trans same.symm
  refinePair := by
    intro p x q y e
    obtain ⟨p,rfl⟩ := Quotient.mk_surjective p
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨q,rfl⟩ := Quotient.mk_surjective q
    obtain ⟨y,rfl⟩ := Quotient.mk_surjective y
    obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := Device.common_refinement
      (E := p) (F := x) (G := q) (H := y) (same.mp e)
    exact ⟨cls a,cls b,cls c,cls d,same.mpr ha,same.mpr hb,same.mpr hc,same.mpr hd⟩

/-- Prime means nonunit and indecomposable under the simultaneous product.
    Equality of factors is exactly mutual device reduction. -/
theorem unique_factorization (D : Device) :
    ∃ l : List Class, Factors (cls D) l ∧ ∀ t, Factors (cls D) t → l.Perm t :=
  laws.unique_factorization _

theorem cancellation (A B C : Device) (h : (C*A).Same (C*B)) : A.Same B :=
  same.mp (laws.cancel (a := cls A) (b := cls B) (c := cls C) (same.mpr h))

end ASD
