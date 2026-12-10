import Storage.Grid
noncomputable section
namespace ASD
open Function
variable {Q : Type} [Nonempty Q] {P A B C D : Family Q} {U V W Z : Mask Q}
namespace Rectangle

def splitCells (rect : Rectangle A U V) : Split A (A.cell U) (A.cell V) := by
  let f := fun x => (A.proj U x,A.proj V x)
  have bij : Bijective f := by
    constructor
    · intro x y h
      exact rect.sep x y ((A.projEq ..).mp (congrArg Prod.fst h))
        ((A.projEq ..).mp (congrArg Prod.snd h))
    · rintro ⟨x,y⟩
      obtain ⟨x,rfl⟩ := A.onto U x
      obtain ⟨y,rfl⟩ := A.onto V y
      let q : Q := Classical.arbitrary Q
      obtain ⟨u,_,_,a,_,b,_⟩ := rect.mix q x x y y ((A.eqv q).refl _) ((A.eqv q).refl _)
      exact ⟨u,Prod.ext ((A.projEq ..).mpr a) ((A.projEq ..).mpr b)⟩
  let e := Equiv.ofBijective f bij
  refine ⟨e,fun q x y => ⟨fun h => ⟨A.project h,A.project h⟩,?_⟩⟩
  have lift (a b c d) (h : A.R q a b) (k : A.R q c d) :
      A.R q (e.symm (A.proj U a,A.proj V c)) (e.symm (A.proj U b,A.proj V d)) := by
    obtain ⟨u,v,z,i,j,l,m⟩ := rect.mix q a b c d h k
    have hu : e u = (A.proj U a,A.proj V c) :=
      Prod.ext ((A.projEq ..).mpr i) ((A.projEq ..).mpr l)
    have hv : e v = (A.proj U b,A.proj V d) :=
      Prod.ext ((A.projEq ..).mpr j) ((A.projEq ..).mpr m)
    rw [← hu,← hv,e.symm_apply_apply,e.symm_apply_apply]
    exact z
  rintro ⟨h,k⟩
  have first := A.factor (U := U) (B := A) (fun u => e.symm (u,A.proj V x)) q
    (fun a b w => lift a b x x w ((A.eqv q).refl _)) (u := A.proj U x) (v := A.proj U y) h
  have second := A.factor (U := V) (B := A) (fun v => e.symm (A.proj U y,v)) q
    (fun a b w => lift y y a b ((A.eqv q).refl _) w) (u := A.proj V x) (v := A.proj V y) k
  have z : A.R q (e.symm (e x)) (e.symm (e y)) := (A.eqv q).trans first second
  simpa only [Equiv.symm_apply_apply] using z
end Rectangle

/-- All four row/column permutations use this same local theorem.
The target cells are defined on the global component, independently of
which decomposition was used to reach it. -/
structure Crossing (s : Split P A B) (t : Split P C D) (U V W Z : Mask Q) : Prop where
  grid : Grid U V W Z
  a : A.Uses (cross U V)
  b : B.Uses (cross W Z)
  c : C.Uses (cross U W)
  d : D.Uses (cross V Z)
  sa : A.Separate
  sb : B.Separate
  sc : C.Separate
  sd : D.Separate

namespace Crossing
variable {s : Split P A B} {t : Split P C D} (h : Crossing s t U V W Z)
include h
omit [Nonempty Q] in
theorem swap : Crossing s.flip t W Z U V :=
  ⟨h.grid.swap,h.b,h.a,fun _ _ z => h.c _ _ z.symm,fun _ _ z => h.d _ _ z.symm,
    h.sb,h.sa,h.sc,h.sd⟩
omit [Nonempty Q] in
theorem transpose : Crossing t s U W V Z :=
  ⟨h.grid.transpose,h.c,h.d,h.a,h.b,h.sc,h.sd,h.sa,h.sb⟩
omit [Nonempty Q] in
theorem flip : Crossing s t.flip V U Z W := h.transpose.swap.transpose

abbrev part (A : Family Q) (i : A.Idx) (U : Mask Q) := (A.sub i).cell U

def compareCell (k : P.Idx) : (part P k U).Iso (part A (s.index k).1 U) :=
  (s.localSplit k).cellIso (fun x y => (B.sub _).forget (h.b.sub _) h.grid.opp
    (B.subConnected _ x y))

omit [Nonempty Q] in
theorem uses (k : P.Idx) : (part P k U).Uses U :=
  h.grid.restrictName ((h.compareCell k).uses ((h.a.sub _).cell _))
    ((h.transpose.compareCell k).uses ((h.c.sub _).cell _))

def row (i : A.Idx) : Split (A.sub i) (part A i U) (part A i V) := by
  let j : B.Idx := Classical.arbitrary _
  let k := s.index.symm (i,j)
  have e : s.index k = (i,j) := s.index.apply_symm_apply _
  have r := h.grid.rectangle (s.localSplit k) (t.localSplit k) (h.a.sub _) (h.c.sub _)
    (h.d.sub _) (h.sa.sub _) (C.subConnected _) (D.subConnected _)
  rw [e] at r
  exact r.splitCells

end Crossing
end ASD
