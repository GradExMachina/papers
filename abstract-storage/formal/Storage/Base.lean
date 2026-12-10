import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

import AsdAlignment
import AsdKernel
import AsdCounts
import AsdUnique

/-! Finite partition families. Named reads may initially be redundant. -/
noncomputable section
namespace ASD
open Function
structure Family (Q : Type) where
  S : Type
  [fin : Finite S]
  [ne : Nonempty S]
  R : Q → S → S → Prop
  eqv : ∀ q, Equivalence (R q)
attribute [instance] Family.fin Family.ne

structure Device where
  Q : Type
  [fin : Finite Q]
  [ne : Nonempty Q]
  F : Family Q
attribute [instance] Device.fin Device.ne

namespace Device
abbrev X (D : Device) := D.F.S
abbrev R (D : Device) := D.F.R
variable {A B C : Device}

structure Map (A B : Device) where
  f : A.X → B.X
  g : A.Q → B.Q
  law : ∀ q x y, B.R (g q) (f x) (f y) → A.R q x y

def Map.id (A : Device) : Map A A := ⟨_root_.id,_root_.id,fun _ _ _ h => h⟩
def Map.thenMap (u : Map A B) (v : Map B C) : Map A C :=
  ⟨v.f ∘ u.f,v.g ∘ u.g,fun q x y h => u.law q x y (v.law _ _ _ h)⟩

def Same (A B : Device) := Nonempty (Map A B) ∧ Nonempty (Map B A)
@[refl] theorem Same.refl (A : Device) : Same A A := ⟨⟨.id A⟩,⟨.id A⟩⟩
theorem Same.symm (e : Same A B) : Same B A := ⟨e.2,e.1⟩
theorem Same.trans (h : Same A B) (k : Same B C) : Same A C := by
  obtain ⟨⟨u⟩,⟨v⟩⟩ := h
  obtain ⟨⟨a⟩,⟨b⟩⟩ := k
  exact ⟨⟨u.thenMap a⟩,⟨b.thenMap v⟩⟩

structure Reduced (A : Device) : Prop where
  sep : ∀ x y, (∀ q, A.R q x y) → x = y
  anti : ∀ q r, (∀ x y, A.R q x y → A.R r x y) → q = r

def prod (A B : Device) : Device where
  Q := A.Q × B.Q
  F := {
    S := A.X × B.X
    R := fun q x y => A.R q.1 x.1 y.1 ∧ B.R q.2 x.2 y.2
    eqv := fun q => ⟨fun _ => ⟨(A.F.eqv _).refl _,(B.F.eqv _).refl _⟩,
      fun h => ⟨(A.F.eqv q.1).symm h.1,(B.F.eqv q.2).symm h.2⟩,
      fun h k => ⟨(A.F.eqv q.1).trans h.1 k.1,(B.F.eqv q.2).trans h.2 k.2⟩⟩ }
instance : Mul Device := ⟨prod⟩
instance : OfNat Device 1 := ⟨{ Q := Unit, F := {
  S := Unit, R := fun _ _ _ => True, eqv := fun _ => ⟨fun _ => trivial,fun _ => trivial,
    fun _ _ => trivial⟩ } }⟩

def Map.mul {D : Device} (u : Map A B) (v : Map C D) : Map (A*C) (B*D) :=
  ⟨Prod.map u.f v.f,Prod.map u.g v.g,fun _ _ _ h =>
    ⟨u.law _ _ _ h.1,v.law _ _ _ h.2⟩⟩
theorem Same.mul {D : Device} (u : Same A B) (v : Same C D) : Same (A*C) (B*D) :=
  ⟨⟨u.1.some.mul v.1.some⟩,⟨u.2.some.mul v.2.some⟩⟩
theorem Reduced.mul (u : Reduced A) (v : Reduced B) : Reduced (A*B) := by
  constructor
  · intro x y h
    exact Prod.ext (u.sep _ _ fun q => (h (q,Classical.arbitrary _)).1)
      (v.sep _ _ fun r => (h (Classical.arbitrary _,r)).2)
  · intro q r h
    let a : A.X := Classical.arbitrary _
    let b : B.X := Classical.arbitrary _
    exact Prod.ext (u.anti _ _ fun x y e => (h (x,b) (y,b) ⟨e,(B.F.eqv _).refl _⟩).1)
      (v.anti _ _ fun x y e => (h (a,x) (a,y) ⟨(A.F.eqv _).refl _,e⟩).2)

structure Iso (A B : Device) where
  x : A.X ≃ B.X
  q : A.Q ≃ B.Q
  rel : ∀ t u v, A.R t u v ↔ B.R (q t) (x u) (x v)

theorem Iso.same (e : Iso A B) : Same A B := by
  refine ⟨⟨e.x,e.q,fun q x y => (e.rel q x y).mpr⟩,⟨e.x.symm,e.q.symm,?_⟩⟩
  intro q x y h
  simpa only [Equiv.apply_symm_apply] using (e.rel _ _ _).mp h

theorem swap (A B : Device) : Same (A*B) (B*A) :=
  Iso.same ⟨Equiv.prodComm _ _,Equiv.prodComm _ _,fun _ _ _ => and_comm⟩
theorem assoc (A B C : Device) : Same ((A*B)*C) (A*(B*C)) :=
  Iso.same ⟨Equiv.prodAssoc _ _ _,Equiv.prodAssoc _ _ _,fun _ _ _ => and_assoc⟩
theorem unit (A : Device) : Same (1*A) A :=
  Iso.same ⟨Equiv.punitProd _,Equiv.punitProd _,fun _ _ _ => ⟨And.right,And.intro trivial⟩⟩

end Device
end ASD
