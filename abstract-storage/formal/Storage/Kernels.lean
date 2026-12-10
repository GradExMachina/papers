import Storage.Base

/-! All factors are indexed by the same global read names. Independent
choices are expressed by mixing names, so no renumbering of reads within
a connected component is possible. -/
noncomputable section
namespace ASD
open Function AsdKernel
abbrev Mask (Q : Type) := Q → Q → Prop
variable {Q : Type}

namespace Family
variable (A : Family Q)
abbrev conn := Join A.R
def cs : Setoid A.S := ⟨A.conn,joinEquivalence A.eqv⟩
abbrev Idx := Quotient A.cs
def idx : A.S → A.Idx := Quotient.mk A.cs
instance : Finite A.Idx := Finite.of_surjective A.idx Quotient.mk_surjective
instance : Nonempty A.Idx := ⟨A.idx (Classical.arbitrary _)⟩
theorem connected (x y : A.S) : A.idx x = A.idx y ↔ A.conn x y := Quotient.eq
theorem edge {x y : A.S} {q : Q} (h : A.R q x y) : A.idx x = A.idx y :=
  Quotient.sound (show A.conn x y from .step (.refl _) q h)

def K (U : Mask Q) (x y : A.S) := ∀ q, Join (fun r : {r // U q r} => A.R r.val) x y
theorem keq (U : Mask Q) : Equivalence (A.K U) :=
  ⟨fun _ _ => .refl _,fun h q => Join.symm (fun r => A.eqv r.val) (h q),
    fun h k q => (h q).trans (k q)⟩
theorem mono {U V : Mask Q} (le : ∀ q r, U q r → V q r) {x y : A.S}
    (h : A.K U x y) : A.K V x y := fun q =>
  (h q).least (joinEquivalence (fun r => A.eqv r.val))
    (fun r _ _ e => .step (.refl _) ⟨r.val,le q _ r.property⟩ e)
theorem inside [Nonempty Q] {U : Mask Q} {x y : A.S} (h : A.K U x y) : A.conn x y :=
  (h (Classical.arbitrary _)).least (joinEquivalence A.eqv)
    (fun r _ _ e => .step (.refl _) r.val e)

def Uses (U : Mask Q) := ∀ q r, U q r → ∀ x y, A.R q x y ↔ A.R r x y
def Separate := ∀ x y, (∀ q, A.R q x y) → x = y
theorem rigid {U : Mask Q} (use : A.Uses U) (sep : A.Separate) {x y : A.S}
    (h : A.K U x y) : x = y := sep x y fun q =>
  (h q).least (A.eqv q) (fun (r : {r // U q r}) u v => (use q r.val r.property u v).mpr)
theorem forget {U V : Mask Q} (use : A.Uses V) (mix : ∀ a b, ∃ t, U a t ∧ V b t)
    {x y : A.S} (h : A.conn x y) : A.K U x y := by
  intro q
  apply h.least (joinEquivalence (fun (r : {r // U q r}) => A.eqv r.val))
  intro b u v e
  obtain ⟨t,hu,hv⟩ := mix q b
  exact .step (.refl _) ⟨t,hu⟩ ((use _ _ hv _ _).mp e)

end Family

structure Split (P A B : Family Q) where
  x : P.S ≃ A.S × B.S
  rel : ∀ q u v, P.R q u v ↔ A.R q (x u).1 (x v).1 ∧ B.R q (x u).2 (x v).2

namespace Split
variable {P A B : Family Q} (s : Split P A B)
abbrev l (x : P.S) := (s.x x).1
abbrev r (x : P.S) := (s.x x).2
def pair (a : A.S) (b : B.S) := s.x.symm (a,b)
@[simp] theorem lp (a b) : s.l (s.pair a b) = a := by simp [l,pair]
@[simp] theorem rp (a b) : s.r (s.pair a b) = b := by simp [r,pair]
@[simp] theorem lr (u) : s.pair (s.l u) (s.r u) = u := s.x.symm_apply_apply _
def flip : Split P B A := ⟨s.x.trans (Equiv.prodComm _ _),fun q u v => (s.rel q u v).trans and_comm⟩
theorem combine (q : Q) {x y : A.S} {u v : B.S} (a : A.R q x y) (b : B.R q u v) :
    P.R q (s.pair x u) (s.pair y v) := by
  apply (s.rel ..).mpr
  change A.R q (s.l _) (s.l _) ∧ B.R q (s.r _) (s.r _)
  simpa only [lp,rp] using (show A.R q x y ∧ B.R q u v from ⟨a,b⟩)

theorem liftChain {J : Type} (f : J → Q) {x y : A.S} (b : B.S)
    (h : Join (fun j => A.R (f j)) x y) :
    Join (fun j => P.R (f j)) (s.pair x b) (s.pair y b) := by
  induction h with
  | refl => exact .refl _
  | step _ j e ih => exact .step ih j (s.combine _ e ((B.eqv _).refl _))

theorem chains {J : Type} (f : J → Q) (x y : P.S) :
    Join (fun j => P.R (f j)) x y ↔
    Join (fun j => A.R (f j)) (s.l x) (s.l y) ∧ Join (fun j => B.R (f j)) (s.r x) (s.r y) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨.refl _,.refl _⟩
    | step _ j e ih =>
      have u := (s.rel _ _ _).mp e
      exact ⟨.step ih.1 j u.1,.step ih.2 j u.2⟩
  · rintro ⟨a,b⟩
    have z := s.liftChain f (s.r x) a
    have w := s.flip.liftChain f (s.l y) b
    have result : Join (fun j => P.R (f j)) (s.pair (s.l x) (s.r x)) (s.pair (s.l y) (s.r y)) :=
      z.trans w
    simpa only [lr] using result

theorem conn (x y : P.S) :
    P.conn x y ↔ A.conn (s.l x) (s.l y) ∧ B.conn (s.r x) (s.r y) := s.chains id _ _
theorem kernel (U : Mask Q) (x y : P.S) :
    P.K U x y ↔ A.K U (s.l x) (s.l y) ∧ B.K U (s.r x) (s.r y) := by
  unfold Family.K
  have key (q : Q) := s.chains (fun r : {r // U q r} => r.val) x y
  exact ⟨fun h => ⟨fun q => ((key q).mp (h q)).1,fun q => ((key q).mp (h q)).2⟩,
    fun h q => (key q).mpr ⟨h.1 q,h.2 q⟩⟩
end Split
end ASD
