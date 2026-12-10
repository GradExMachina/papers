import Storage.Kernels
noncomputable section
namespace ASD
open Function AsdKernel
variable {Q : Type}
namespace Family
variable (A : Family Q)
def Connected := ∀ x y, A.conn x y
def sub (i : A.Idx) : Family Q where
  S := { x // A.idx x = i }
  ne := ⟨i.out,Quotient.out_eq _⟩
  R q x y := A.R q x.val y.val
  eqv q := ⟨fun _ => (A.eqv _).refl _,fun h => (A.eqv q).symm h,fun h k => (A.eqv q).trans h k⟩

theorem subConnected (i : A.Idx) : (A.sub i).Connected := by
  intro x y
  have lift (z : A.S) (chain : A.conn x.val z) :
      ∃ (w : (A.sub i).S), w.val = z ∧ (A.sub i).conn x w := by
    induction chain with
    | refl => exact ⟨x,rfl,.refl _⟩
    | step _ q e ih =>
      obtain ⟨w,rfl,h⟩ := ih
      exact ⟨⟨_,(A.edge e).symm.trans w.property⟩,rfl,.step h q e⟩
  obtain ⟨w,hw,h⟩ := lift y.val ((A.connected ..).mp (x.property.trans y.property.symm))
  exact (show w = y from Subtype.ext hw) ▸ h

theorem Uses.sub {U : Mask Q} {A : Family Q} (h : A.Uses U) (i : A.Idx) :
    (A.sub i).Uses U := fun q r e x y => h q r e x.val y.val
theorem Separate.sub {A : Family Q} (h : A.Separate) (i : A.Idx) : (A.sub i).Separate :=
  fun _ _ e => Subtype.ext (h _ _ e)

def ks (U : Mask Q) : Setoid A.S := ⟨A.K U,A.keq U⟩
abbrev Z (U : Mask Q) := Quotient (A.ks U)
def proj (U : Mask Q) : A.S → A.Z U := Quotient.mk _
theorem projEq (U : Mask Q) (x y) : A.proj U x = A.proj U y ↔ A.K U x y := Quotient.eq
theorem onto (U : Mask Q) : Surjective (A.proj U) := Quotient.mk_surjective

/-- Least equivalence containing the projection of each named relation.
    On a genuine product the reverse implication in splitCells proves
    that closing the image adds no extra agreements. -/
def cell (U : Mask Q) : Family Q where
  S := A.Z U
  fin := Finite.of_surjective _ (A.onto U)
  ne := ⟨A.proj U (Classical.arbitrary _)⟩
  R q u v := ∀ E : A.Z U → A.Z U → Prop, Equivalence E →
    (∀ x y, A.R q x y → E (A.proj U x) (A.proj U y)) → E u v
  eqv _ := ⟨fun _ _ h _ => h.refl _,fun e E h r => h.symm (e E h r),
    fun e f E h r => h.trans (e E h r) (f E h r)⟩

theorem project {U : Mask Q} {q : Q} {x y : A.S} (h : A.R q x y) :
    (A.cell U).R q (A.proj U x) (A.proj U y) := fun _ _ e => e _ _ h

theorem factor {B : Family Q} {U : Mask Q} (f : A.Z U → B.S) (q : Q)
    (ok : ∀ x y, A.R q x y → B.R q (f (A.proj U x)) (f (A.proj U y)))
    {u v} (h : (A.cell U).R q u v) : B.R q (f u) (f v) :=
  h (fun x y => B.R q (f x) (f y)) ⟨fun _ => (B.eqv _).refl _,fun e => (B.eqv q).symm e,
    fun e k => (B.eqv q).trans e k⟩ ok

theorem Uses.cell {U : Mask Q} {A : Family Q} (h : A.Uses U) (V : Mask Q) :
    (A.cell V).Uses U := by
  intro q r e x y
  exact ⟨fun a E b l => a E b fun u v z => l u v ((h _ _ e _ _).mp z),
    fun a E b l => a E b fun u v z => l u v ((h _ _ e _ _).mpr z)⟩

structure Iso (A B : Family Q) where
  x : A.S ≃ B.S
  rel : ∀ q u v, A.R q u v ↔ B.R q (x u) (x v)

namespace Iso
variable {A B C : Family Q}
def refl (A : Family Q) : Iso A A := ⟨Equiv.refl _,fun _ _ _ => Iff.rfl⟩
def symm (e : Iso A B) : Iso B A := ⟨e.x.symm,fun q u v => by
  simpa only [Equiv.apply_symm_apply] using (e.rel q (e.x.symm u) (e.x.symm v)).symm⟩
def trans (e : Iso A B) (d : Iso B C) : Iso A C :=
  ⟨e.x.trans d.x,fun _ _ _ => (e.rel ..).trans (d.rel ..)⟩
theorem uses (e : Iso A B) {U : Mask Q} (h : B.Uses U) : A.Uses U :=
  fun q r z x y => (e.rel q x y).trans ((h q r z _ _).trans (e.rel r x y).symm)
end Iso
end Family

namespace Split
variable {P A B : Family Q} (s : Split P A B)

def parts (k : P.Idx) : A.Idx × B.Idx := (A.idx (s.l k.out),B.idx (s.r k.out))
theorem partEq (x : P.S) (i : P.Idx) :
    P.idx x = i ↔ (A.idx (s.l x) = (s.parts i).1 ∧ B.idx (s.r x) = (s.parts i).2) := by
  have e := (P.connected x i.out).trans (s.conn x i.out)
  rw [← A.connected,← B.connected] at e
  exact (show P.idx x = i ↔ P.idx x = P.idx i.out by rw [show P.idx i.out = i from i.out_eq]).trans e
theorem partPair (i : A.Idx) (j : B.Idx) :
    s.parts (P.idx (s.pair i.out j.out)) = (i,j) := by
  have h := (s.partEq (s.pair i.out j.out) _).mp rfl
  rw [s.lp,s.rp,show A.idx i.out = i from i.out_eq,show B.idx j.out = j from j.out_eq] at h
  exact Prod.ext h.1.symm h.2.symm

def index : P.Idx ≃ A.Idx × B.Idx := Equiv.ofBijective s.parts (by
  constructor
  · intro i j e
    have h := (s.partEq i.out j).mpr (Prod.mk.inj (show (A.idx (s.l i.out),B.idx (s.r i.out)) =
      ((s.parts j).1,(s.parts j).2) from e))
    exact i.out_eq.symm.trans h
  · rintro ⟨i,j⟩; exact ⟨_,s.partPair i j⟩)

def localSplit (i : P.Idx) : Split (P.sub i) (A.sub (s.index i).1) (B.sub (s.index i).2) where
  x := {
    toFun := fun x => (⟨s.l x.val,((s.partEq _ _).mp x.property).1⟩,
      ⟨s.r x.val,((s.partEq _ _).mp x.property).2⟩)
    invFun := fun x => ⟨s.pair x.1.val x.2.val,(s.partEq ..).mpr (by
      rw [s.lp,s.rp]; exact ⟨x.1.property,x.2.property⟩)⟩
    left_inv := fun _ => Subtype.ext (s.lr _)
    right_inv := fun _ => Prod.ext (Subtype.ext (s.lp _ _)) (Subtype.ext (s.rp _ _)) }
  rel := fun q x y => s.rel q x.val y.val

end Split
end ASD
