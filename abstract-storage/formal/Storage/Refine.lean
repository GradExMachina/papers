import Storage.Assembly
import Storage.Reduction

/-! Assemble a common refinement over all components. Read names remain
global. The reverse reduction uses independent choice of cell reads. -/
noncomputable section
namespace ASD
open Function Count
variable {Q : Type} [Finite Q] [Nonempty Q] {P A B C D : Family Q} {U V W Z : Mask Q}
def Family.device (A : Family Q) : Device := { Q := Q, F := A }

theorem Split.same (s : Split P A B) (a : A.Uses U) (b : B.Uses V) (mix : Mix U V) :
    P.device.Same (A.device * B.device) := by
  refine ⟨⟨s.x,fun q => (q,q),fun q u v h => (s.rel ..).mpr h⟩,
    ⟨s.x.symm,fun q => (mix q.1 q.2).choose,?_⟩⟩
  intro q u v h
  have z := (s.rel _ _ _).mp h
  rw [s.x.apply_symm_apply,s.x.apply_symm_apply] at z
  exact ⟨(a _ _ (mix q.1 q.2).choose_spec.1 _ _).mpr z.1,
    (b _ _ (mix q.1 q.2).choose_spec.2 _ _).mpr z.2⟩

namespace Crossing
def copies (P : Family Q) (U : Mask Q) (u : P.Tag U → Nat) [Nonempty (Copies u)] :=
  Family.bundle (fun i : Copies u => P.rep U i.1)

variable {s : Split P A B} {t : Split P C D} (h : Crossing s t U V W Z)
include h
theorem realize (u : P.Tag U → Nat) (v : P.Tag V → Nat)
    [Nonempty (Copies u)] [Nonempty (Copies v)]
    (eq : ∀ a b, weight (s.labels U V) a b = u a * v b) :
    A.device.Same ((copies P U u).device * (copies P V v).device) := by
  let row := Family.assemble (A := A) (fun i : Copies u => P.rep U i.1)
    (fun j : Copies v => P.rep V j.1) (assign (s.labels U V) u v eq)
    (fun i => (h.rowSplit i _ _ (assigned _ _ _ eq i)).some)
  exact row.same (Family.bundleUses _ (fun i => h.uses i.1.out))
    (Family.bundleUses _ (fun j => h.flip.uses j.1.out)) h.grid.rowMix

theorem refinement :
    ∃ a b c d : Device, A.device.Same (a*b) ∧ B.device.Same (c*d) ∧
      C.device.Same (a*c) ∧ D.device.Same (b*d) := by
  let f := s.labels U V
  let g := s.flip.labels W Z
  let i : A.Idx := Classical.arbitrary _
  let j : B.Idx := Classical.arbitrary _
  obtain ⟨u,v,w,z,r₁,r₂,c₁,c₂⟩ := AsdCounts.refine_counts
    (enumeration _) (enumeration _) (enumeration _) (enumeration _)
    (covers _) (covers _) (covers _) (covers _)
    (weight f) (weight g) (weight (t.labels U W)) (weight (t.flip.labels V Z)) h.counts
    ⟨_,_,_,_,Nat.mul_pos (positive f i) (positive g j)⟩
  have ab := assign f u v r₁ i
  have cd := assign g w z r₂ j
  letI : Nonempty (Copies u) := ⟨ab.1⟩
  letI : Nonempty (Copies v) := ⟨ab.2⟩
  letI : Nonempty (Copies w) := ⟨cd.1⟩
  letI : Nonempty (Copies z) := ⟨cd.2⟩
  exact ⟨_,_,_,_,h.realize u v r₁,h.swap.realize w z r₂,
    h.transpose.realize u w c₁,h.transpose.swap.realize v z c₂⟩
end Crossing

namespace Device
def pull (E : Device) (f : Q → E.Q) : Family Q where
  S := E.X
  R q := E.R (f q)
  eqv q := E.F.eqv (f q)

theorem pull_same (E : Device) (f : Q → E.Q) (onto : Surjective f) :
    E.Same (E.pull f).device := by
  refine ⟨⟨id,fun q => (onto q).choose,?_⟩,⟨id,f,fun _ _ _ h => h⟩⟩
  intro q x y
  change E.R (f (onto q).choose) x y → E.R q x y
  rw [(onto q).choose_spec]; exact id

omit [Finite Q] [Nonempty Q] in
theorem pull_sep {E : Device} (e : E.Reduced) (f : Q → E.Q) (onto : Surjective f) :
    (E.pull f).Separate := by
  intro x y h
  apply e.sep
  intro q
  obtain ⟨q,rfl⟩ := onto q
  exact h q

abbrev witness (E : Device) (r : E.Reduced) : AsdWitness.Device :=
  ⟨E.X,E.Q,Classical.arbitrary _,Classical.arbitrary _,E.R,fun q => (E.F.eqv q).refl,
    fun q t h => r.anti q t fun x y => (h x y).mp⟩

def coords {X Y T : Type} (e : X ≃ Y × T) : AsdWitness.Coords X Y T :=
  ⟨fun x => (e x).1,fun x => (e x).2,fun y z => e.symm (y,z),
    fun y z => congrArg Prod.fst (e.apply_symm_apply (y,z)),
    fun y z => congrArg Prod.snd (e.apply_symm_apply (y,z)),fun _ => e.symm_apply_apply _⟩

variable {E F G H L : Device}
def presentation (l : L.Reduced) (e : E.Reduced) (f : F.Reduced) (i : L.Iso (E*F)) :
    AsdWitness.Product (L.witness l) (E.witness e) (F.witness f) :=
  ⟨coords i.x,coords i.q,i.rel⟩

theorem reduced_refine (e : E.Reduced) (f : F.Reduced) (g : G.Reduced) (h : H.Reduced)
    (same : Same (E*F) (G*H)) :
    ∃ a b c d : Device, E.Same (a*b) ∧ F.Same (c*d) ∧ G.Same (a*c) ∧ H.Same (b*d) := by
  let i := ((e.mul f).isomorphic (g.mul h) same).some
  let j : Iso (E*F) (E*F) := ⟨Equiv.refl _,Equiv.refl _,fun _ _ _ => Iff.rfl⟩
  let s := presentation (e.mul f) e f j
  let t := presentation (e.mul f) g h i
  let p := s.profiles t
  have a : Surjective s.q.l := fun y => ⟨_,s.q.lp y (Classical.arbitrary F.Q)⟩
  have b : Surjective s.q.r := fun y => ⟨_,s.q.rp (Classical.arbitrary E.Q) y⟩
  have c : Surjective t.q.l := fun y => ⟨_,t.q.lp y (Classical.arbitrary H.Q)⟩
  have d : Surjective t.q.r := fun y => ⟨_,t.q.rp (Classical.arbitrary G.Q) y⟩
  let row : Split (E*F).F (E.pull s.q.l) (F.pull s.q.r) := ⟨j.x,j.rel⟩
  let col : Split (E*F).F (G.pull t.q.l) (H.pull t.q.r) := ⟨i.x,i.rel⟩
  obtain ⟨_,fill,ea,eb,ec,ed⟩ := s.query_alignment t
  have grid : Grid p.e11 p.e12 p.e21 p.e22 := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact ⟨fun _ _ => Iff.rfl,fun z i => (z i).symm,fun z w i => (z i).trans (w i)⟩
    · exact ⟨fun _ _ => Iff.rfl,fun z i => (z i).symm,fun z w i => (z i).trans (w i)⟩
    · exact ⟨fun _ _ => Iff.rfl,fun z i => (z i).symm,fun z w i => (z i).trans (w i)⟩
    · exact ⟨fun _ _ => Iff.rfl,fun z i => (z i).symm,fun z w i => (z i).trans (w i)⟩
    · intro a b c d
      obtain ⟨x,ha,hb,hc,hd⟩ := fill a b c d
      exact ⟨x,fun i => (ha i).symm,fun i => (hb i).symm,fun i => (hc i).symm,fun i => (hd i).symm⟩
  have crossEq : Crossing row col p.e11 p.e12 p.e21 p.e22 := by
    refine ⟨grid,?_,?_,?_,?_,pull_sep e _ a,pull_sep f _ b,pull_sep g _ c,pull_sep h _ d⟩
    · intro q r z x y; change E.R (s.q.l q) x y ↔ E.R (s.q.l r) x y; rw [(ea q r).mpr z]
    · intro q r z x y; change F.R (s.q.r q) x y ↔ F.R (s.q.r r) x y; rw [(eb q r).mpr z]
    · intro q r z x y; change G.R (t.q.l q) x y ↔ G.R (t.q.l r) x y; rw [(ec q r).mpr z]
    · intro q r z x y; change H.R (t.q.r q) x y ↔ H.R (t.q.r r) x y; rw [(ed q r).mpr z]
  obtain ⟨u,v,w,z,eu,fv,gw,hz⟩ := crossEq.refinement
  exact ⟨u,v,w,z,(E.pull_same _ a).trans eu,(F.pull_same _ b).trans fv,
    (G.pull_same _ c).trans gw,(H.pull_same _ d).trans hz⟩

theorem common_refinement (same : Same (E*F) (G*H)) :
    ∃ a b c d : Device, E.Same (a*b) ∧ F.Same (c*d) ∧ G.Same (a*c) ∧ H.Same (b*d) := by
  obtain ⟨_,e,re⟩ := minimal E
  obtain ⟨_,f,rf⟩ := minimal F
  obtain ⟨_,g,rg⟩ := minimal G
  obtain ⟨_,h,rh⟩ := minimal H
  obtain ⟨a,b,c,d,ea,fb,gc,hd⟩ := reduced_refine re rf rg rh
    ((e.mul f).symm.trans (same.trans (g.mul h)))
  exact ⟨a,b,c,d,e.trans ea,f.trans fb,g.trans gc,h.trans hd⟩
end Device
end ASD
