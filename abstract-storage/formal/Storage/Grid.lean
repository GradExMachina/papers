import Storage.Cells
noncomputable section
namespace ASD
open Function AsdKernel
variable {Q : Type} {P A B C D : Family Q} {U V W Z : Mask Q}
def cross (U V : Mask Q) : Mask Q := fun x y => U x y ∧ V x y
def Mix (U V : Mask Q) := ∀ a b, ∃ t, U a t ∧ V b t
structure Grid (U V W Z : Mask Q) : Prop where
  first : Equivalence U
  second : Equivalence V
  third : Equivalence W
  fourth : Equivalence Z
  fill : ∀ a b c d, ∃ t, U a t ∧ V b t ∧ W c t ∧ Z d t
namespace Grid
variable (g : Grid U V W Z)
include g
theorem swap : Grid W Z U V :=
  ⟨g.third,g.fourth,g.first,g.second,fun a b c d => by
    obtain ⟨t,h,i,j,k⟩ := g.fill c d a b
    exact ⟨t,j,k,h,i⟩⟩
theorem transpose : Grid U W V Z :=
  ⟨g.first,g.third,g.second,g.fourth,fun a b c d => by
    obtain ⟨t,h,i,j,k⟩ := g.fill a c b d
    exact ⟨t,h,j,i,k⟩⟩
theorem flip : Grid V U Z W := g.transpose.swap.transpose
theorem rowMix : Mix U V := by
  intro a b; obtain ⟨t,h,i,_⟩ := g.fill a b a b; exact ⟨t,h,i⟩
theorem opp : Mix U (cross W Z) := by
  intro a b; obtain ⟨t,h,_,i,j⟩ := g.fill a a b b; exact ⟨t,h,i,j⟩

/-- Fixing the other axis cannot change the first factor's chain. -/
theorem squeeze (use : C.Uses (cross U W)) {x y : C.S} (h : C.K U x y) :
    C.K (cross U V) x y := by
  intro q
  apply (h q).least (joinEquivalence (fun (t : {t // cross U V q t}) => C.eqv t.val))
  intro r a b e
  obtain ⟨t,i,j,k,_⟩ := g.fill r.val q r.val q
  exact .step (.refl _) ⟨t,g.first.trans r.property i,j⟩ ((use _ _ ⟨i,k⟩ _ _).mp e)

theorem restrictName (h : A.Uses (cross U V)) (k : A.Uses (cross U W)) :
    A.Uses U := by
  intro q r e x y
  obtain ⟨t,i,j,l,_⟩ := g.fill q q r r
  exact (h q t ⟨i,j⟩ x y).trans (k r t ⟨g.first.trans (g.first.symm e) i,l⟩ x y).symm
end Grid

namespace Split
variable (s : Split P A B)
def toCell (U : Mask Q) : P.Z U → A.Z U :=
  Quotient.map s.l fun x y h => ((s.kernel U x y).mp h).1
theorem toCellProj (x : P.S) : s.toCell U (P.proj U x) = A.proj U (s.l x) := rfl
def cellIso (univ : ∀ x y, B.K U x y) : (P.cell U).Iso (A.cell U) := by
  let f := s.toCell U
  have inj : Injective f := by
    intro x y
    obtain ⟨x,rfl⟩ := P.onto U x
    obtain ⟨y,rfl⟩ := P.onto U y
    intro h
    exact (P.projEq ..).mpr ((s.kernel ..).mpr ⟨(A.projEq ..).mp h,univ _ _⟩)
  let b : B.S := Classical.arbitrary _
  have onto : Surjective f := by
    intro y
    obtain ⟨y,rfl⟩ := A.onto U y
    refine ⟨P.proj U (s.pair y b),?_⟩
    change A.proj U (s.l _) = _
    rw [s.lp]
  let e := Equiv.ofBijective f ⟨inj,onto⟩
  have back (x) : e.symm (A.proj U x) = P.proj U (s.pair x b) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change _ = A.proj U (s.l _)
    rw [s.lp]
  refine ⟨e,fun q x y => ⟨P.factor (B := A.cell U) (U := U) f q
    (fun _ _ h => A.project ((s.rel ..).mp h).1),?_⟩⟩
  intro h
  have z := A.factor (B := P.cell U) (U := U) e.symm q
    (fun u v h => by rw [back,back]; exact P.project (s.combine _ h ((B.eqv _).refl b)))
    (u := e x) (v := e y) h
  simpa only [Equiv.symm_apply_apply] using z

end Split

/-- On one row, equality of both quotient coordinates separates states,
and edges with either prescribed projection can be spliced. -/
structure Rectangle (A : Family Q) (U V : Mask Q) : Prop where
  sep : ∀ x y, A.K U x y → A.K V x y → x = y
  mix : ∀ q x y u v, A.R q x y → A.R q u v →
    ∃ a b, A.R q a b ∧ A.K U a x ∧ A.K U b y ∧ A.K V a u ∧ A.K V b v

namespace Grid
variable (g : Grid U V W Z) (s : Split P A B) (t : Split P C D)
include g s t

theorem rectangle (a : A.Uses (cross U V)) (c : C.Uses (cross U W))
    (d : D.Uses (cross V Z)) (sep : A.Separate) (cc : C.Connected) (dc : D.Connected) :
    Rectangle A U V := by
  let b : B.S := Classical.arbitrary _
  let f := fun x => s.pair x b
  have left {x y} {L : Mask Q} (h : P.K L x y) : A.K L (s.l x) (s.l y) :=
    ((s.kernel ..).mp h).1
  have right {x y} {L : Mask Q} (h : A.K L x y) : P.K L (f x) (f y) := by
    apply (s.kernel ..).mpr
    simp only [f,s.lp,s.rp]
    exact ⟨h,(B.keq _).refl _⟩
  constructor
  · intro x y u v
    have hu := ((t.kernel ..).mp (right u)).1
    have hv := ((t.kernel ..).mp (right v)).2
    have h : P.K (cross U V) (f x) (f y) := by
      apply (t.kernel ..).mpr
      exact ⟨g.squeeze c hu,D.mono (fun _ _ e => ⟨e.2,e.1⟩) (g.flip.squeeze d hv)⟩
    have r := left h
    simp only [f,s.lp] at r
    exact A.rigid a sep r
  · intro q x y u v ex eu
    let m := fun x y => t.pair (t.l (f x)) (t.r (f y))
    have mix (x y) : A.K U (s.l (m x y)) x ∧ A.K V (s.l (m x y)) y := by
      have h : P.K U (m x y) (f x) := by
        apply (t.kernel ..).mpr
        rw [show t.l (m x y) = t.l (f x) from t.lp ..]
        exact ⟨(C.keq _).refl _, D.forget d g.transpose.opp (dc _ _)⟩
      have k : P.K V (m x y) (f y) := by
        apply (t.kernel ..).mpr
        rw [show t.r (m x y) = t.r (f y) from t.rp ..]
        exact ⟨C.forget c g.flip.transpose.opp (cc _ _),(D.keq _).refl _⟩
      have z := And.intro (left h) (left k)
      simpa only [f,s.lp] using z
    have edge : P.R q (m x u) (m y v) := t.combine q
      ((t.rel ..).mp (s.combine q ex ((B.eqv q).refl b))).1
      ((t.rel ..).mp (s.combine q eu ((B.eqv q).refl b))).2
    exact ⟨_,_,((s.rel ..).mp edge).1,(mix x u).1,(mix y v).1,(mix x u).2,(mix y v).2⟩
end Grid
end ASD
