import Storage.Labels
noncomputable section
namespace ASD
open Function
variable {Q : Type} {P A B C D : Family Q} {U V W Z : Mask Q}
namespace Count
variable {I X Y : Type}
abbrev Copies (u : X → Nat) := Σ x, Fin (u x)

def numbering [Finite I] : I ≃ Fin (Nat.card I) :=
  letI := Fintype.ofFinite I
  Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)

def boxes [Finite I] (f : I → X × Y) (u : X → Nat) (v : Y → Nat)
    (eq : ∀ a b, weight f a b = u a * v b) (p : X × Y) :
    Fiber f p ≃ Fin (u p.1) × Fin (v p.2) := by
  let T := Fin (u p.1) × Fin (v p.2)
  have size : Nat.card (Fiber f p) = Nat.card T := by
    rw [show T = (Fin (u p.1) × Fin (v p.2)) from rfl,Nat.card_prod,
      Nat.card_eq_of_equiv_fin (Equiv.refl _),Nat.card_eq_of_equiv_fin (Equiv.refl _)]
    exact eq _ _
  exact numbering.trans ((finCongr size).trans numbering.symm)

def distribute (u : X → Nat) (v : Y → Nat) :
    (Σ p : X × Y, Fin (u p.1) × Fin (v p.2)) ≃ Copies u × Copies v where
  toFun z := (⟨z.1.1,z.2.1⟩,⟨z.1.2,z.2.2⟩)
  invFun z := ⟨(z.1.1,z.2.1),(z.1.2,z.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def assign [Finite I] (f : I → X × Y) (u : X → Nat) (v : Y → Nat)
    (eq : ∀ a b, weight f a b = u a * v b) : I ≃ Copies u × Copies v :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight (boxes f u v eq)).trans (distribute u v))

theorem assigned [Finite I] (f : I → X × Y) (u : X → Nat) (v : Y → Nat)
    (eq : ∀ a b, weight f a b = u a * v b) (i : I) :
    f i = ((assign f u v eq i).1.1,(assign f u v eq i).2.1) := rfl

def enumeration (X : Type) [Finite X] := letI := Fintype.ofFinite X; (Finset.univ : Finset X).toList
theorem covers (X : Type) [Finite X] (x : X) : x ∈ enumeration X := by
  simp [enumeration]

end Count
namespace Family
variable {I J : Type}
inductive Along (F : I → Family Q) (q : Q) : (Σ i, (F i).S) → (Σ i, (F i).S) → Prop
  | edge (i : I) (x y : (F i).S) : (F i).R q x y → Along F q ⟨i,x⟩ ⟨i,y⟩

def bundle [Finite I] [Nonempty I] (F : I → Family Q) : Family Q where
  S := Σ i, (F i).S
  ne := ⟨Classical.arbitrary I,Classical.arbitrary _⟩
  R := Along F
  eqv q := by
    constructor
    · rintro ⟨i,x⟩; exact .edge _ _ _ ((F i).eqv q |>.refl x)
    · intro x y h; cases h with
      | edge i x y h => exact .edge _ _ _ (((F i).eqv q).symm h)
    · intro x y z h k; cases h with
      | edge i x y h =>
        cases k with
        | edge _ _ _ k => exact .edge _ _ _ (((F i).eqv q).trans h k)

theorem bundleUses [Finite I] [Nonempty I] (F : I → Family Q) (ok : ∀ i, (F i).Uses U) :
    (bundle F).Uses U := by
  intro q r e x y
  constructor
  · intro h; cases h with | edge i _ _ a => exact .edge _ _ _ ((ok i q r e _ _).mp a)
  · intro h; cases h with | edge i _ _ a => exact .edge _ _ _ ((ok i q r e _ _).mpr a)

theorem along_iff (F : I → Family Q) (q i x y) :
    Along F q ⟨i,x⟩ ⟨i,y⟩ ↔ (F i).R q x y := by
  constructor
  · intro h; cases h; assumption
  · exact .edge _ _ _

theorem along_idx (F : I → Family Q) {q i j x y} (h : Along F q ⟨i,x⟩ ⟨j,y⟩) :
    i = j := by cases h; rfl

def gather (A : Family Q) : A.Iso (bundle A.sub) where
  x := (Equiv.sigmaFiberEquiv A.idx).symm
  rel q x y := by
    change A.R q x y ↔ Along A.sub q ⟨A.idx x,⟨x,rfl⟩⟩ ⟨A.idx y,⟨y,rfl⟩⟩
    constructor
    · intro h
      have go (i j : A.Idx) (ex : A.idx x = i) (ey : A.idx y = j) (e : i = j) :
          Along A.sub q ⟨i,⟨x,ex⟩⟩ ⟨j,⟨y,ey⟩⟩ := by
        cases e; apply (along_iff ..).mpr; exact h
      exact go _ _ rfl rfl (A.edge h)
    · have drop {a b} (e : Along A.sub q a b) : A.R q a.2.val b.2.val := by
        cases e; assumption
      exact drop

def unzip (F : I → Family Q) (G : J → Family Q) :
    (Σ p : I × J, (F p.1).S × (G p.2).S) ≃ (Σ i, (F i).S) × (Σ j, (G j).S) where
  toFun z := (⟨z.1.1,z.2.1⟩,⟨z.1.2,z.2.2⟩)
  invFun z := ⟨(z.1.1,z.2.1),(z.1.2,z.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def assemble [Finite I] [Finite J] [Nonempty I] [Nonempty J]
    (F : I → Family Q) (G : J → Family Q) (e : A.Idx ≃ I × J)
    (pieces : ∀ i, Split (A.sub i) (F (e i).1) (G (e i).2)) :
    Split A (bundle F) (bundle G) := by
  let join := (Equiv.sigmaCongr e (β₂ := fun p => (F p.1).S × (G p.2).S)
    (fun i => (pieces i).x)).trans (unzip F G)
  have law (q : Q) (u v : (bundle A.sub).S) :
      Along A.sub q u v ↔ Along F q (join u).1 (join v).1 ∧ Along G q (join u).2 (join v).2 := by
    rcases u with ⟨i,x⟩
    rcases v with ⟨j,y⟩
    by_cases h : i = j
    · subst j
      rw [along_iff]
      exact ((pieces i).rel ..).trans (and_congr (along_iff ..).symm (along_iff ..).symm)
    · exact ⟨fun z => False.elim (h (along_idx _ z)),fun z =>
        False.elim (h (e.injective (Prod.ext (along_idx _ z.1) (along_idx _ z.2))))⟩
  exact ⟨A.gather.x.trans join,fun q x y => (A.gather.rel q x y).trans (law q _ _)⟩

end Family
end ASD
