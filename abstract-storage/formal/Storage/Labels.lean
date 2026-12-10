import Storage.Local
noncomputable section
namespace ASD
open Function
variable {Q : Type} {P A B C D : Family Q} {U V W Z : Mask Q}
open Crossing
namespace Family
def similar (P : Family Q) (U : Mask Q) : Setoid P.Idx where
  r i j := Nonempty ((part P i U).Iso (part P j U))
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩,fun h => ⟨h.some.symm⟩,
    fun h k => ⟨h.some.trans k.some⟩⟩
abbrev Tag (P : Family Q) (U : Mask Q) := Quotient (P.similar U)
def tag (P : Family Q) (U : Mask Q) : P.Idx → P.Tag U := Quotient.mk _
instance (P : Family Q) (U : Mask Q) : Finite (P.Tag U) :=
  Finite.of_surjective (P.tag U) Quotient.mk_surjective
def rep (P : Family Q) (U : Mask Q) (a : P.Tag U) := part P a.out U
theorem tagEq (i j : P.Idx) : P.tag U i = P.tag U j ↔
    Nonempty ((part P i U).Iso (part P j U)) := Quotient.eq
end Family

namespace Split
def extendIdx (s : Split P A B) (i : A.Idx) := s.index.symm (i,Classical.arbitrary _)
def label (s : Split P A B) (U : Mask Q) (i : A.Idx) : P.Tag U := P.tag U (s.extendIdx i)
def labels (s : Split P A B) (U V : Mask Q) (i : A.Idx) := (s.label U i,s.label V i)
end Split

namespace Crossing
variable {s : Split P A B} {t : Split P C D} (h : Crossing s t U V W Z)
include h
theorem localIso (i : A.Idx) : Nonempty ((part A i U).Iso (part P (s.extendIdx i) U)) := by
  have e : (s.index (s.extendIdx i)).1 = i := congrArg Prod.fst (s.index.apply_symm_apply _)
  have f := (h.compareCell (s.extendIdx i)).symm
  rw [e] at f
  exact ⟨f⟩

theorem labelEq (i : P.Idx) : s.label U (s.index i).1 = P.tag U i :=
  (Family.tagEq ..).mpr ⟨(h.localIso _).some.symm.trans (h.compareCell i).symm⟩

theorem component (i : A.Idx) (a : P.Tag U) (same : s.label U i = a) :
    Nonempty ((part A i U).Iso (P.rep U a)) :=
  ⟨(h.localIso i).some.trans ((Family.tagEq ..).mp (same.trans a.out_eq.symm)).some⟩

theorem rowSplit [Nonempty Q] (i : A.Idx) (a : P.Tag U) (b : P.Tag V)
    (same : s.labels U V i = (a,b)) : Nonempty (Split (A.sub i) (P.rep U a) (P.rep V b)) := by
  let l := (h.component i a (congrArg Prod.fst same)).some
  let r := (h.flip.component i b (congrArg Prod.snd same)).some
  exact ⟨(h.row i).x.trans (Equiv.prodCongr l.x r.x),fun q x y =>
    ((h.row i).rel ..).trans (and_congr (l.rel ..) (r.rel ..))⟩

end Crossing
namespace Count
variable {I J X Y : Type}
abbrev Fiber (f : I → X) (x : X) := {i // f i = x}
def weight (f : I → X × Y) (x : X) (y : Y) := Nat.card (Fiber f (x,y))

def matchPairs {α β γ δ : Type} (e : I × J ≃ X × Y)
    (f : I → α × β) (g : J → γ × δ) (h : X → α × γ) (k : Y → β × δ)
    (compat : ∀ i j, (h (e (i,j)).1,k (e (i,j)).2) =
      (((f i).1,(g j).1),((f i).2,(g j).2)))
    (a : α) (b : β) (c : γ) (d : δ) :
    Fiber f (a,b) × Fiber g (c,d) ≃ Fiber h (a,c) × Fiber k (b,d) := by
  have test (u : I × J) : (h (e u).1 = (a,c) ∧ k (e u).2 = (b,d)) ↔
      (f u.1 = (a,b) ∧ g u.2 = (c,d)) := by
    have eq := compat u.1 u.2
    rw [← Prod.mk.injEq,eq]
    simp only [Prod.mk.injEq,Prod.ext_iff]
    exact ⟨fun z => ⟨⟨z.1.1,z.2.1⟩,z.1.2,z.2.2⟩,fun z => ⟨⟨z.1.1,z.2.1⟩,z.1.2,z.2.2⟩⟩
  have back (x : Fiber h (a,c)) (y : Fiber k (b,d)) :=
    (test (e.symm (x.val,y.val))).mp (by rw [e.apply_symm_apply]; exact ⟨x.property,y.property⟩)
  exact {
    toFun := fun z =>
      let ok := (test (z.1.val,z.2.val)).mpr ⟨z.1.property,z.2.property⟩
      (⟨_,ok.1⟩,⟨_,ok.2⟩)
    invFun := fun z => (⟨_,(back z.1 z.2).1⟩,⟨_,(back z.1 z.2).2⟩)
    left_inv := fun z => Prod.ext
      (Subtype.ext (congrArg Prod.fst (e.symm_apply_apply (z.1.val,z.2.val))))
      (Subtype.ext (congrArg Prod.snd (e.symm_apply_apply (z.1.val,z.2.val))))
    right_inv := fun z => Prod.ext
      (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (z.1.val,z.2.val))))
      (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (z.1.val,z.2.val)))) }

theorem positive [Finite I] (f : I → X × Y) (i : I) : 0 < weight f (f i).1 (f i).2 :=
  Nat.card_pos_iff.mpr ⟨⟨i,rfl⟩,inferInstance⟩

end Count
namespace Crossing
open Count
variable {s : Split P A B} {t : Split P C D} (h : Crossing s t U V W Z)
include h
theorem counts (a : P.Tag U) (b : P.Tag V) (c : P.Tag W) (d : P.Tag Z) :
    weight (s.labels U V) a b * weight (s.flip.labels W Z) c d =
    weight (t.labels U W) a c * weight (t.flip.labels V Z) b d := by
  let e := s.index.symm.trans t.index
  have compat (i : A.Idx) (j : B.Idx) :
      (t.labels U W (e (i,j)).1,t.flip.labels V Z (e (i,j)).2) =
      (((s.labels U V i).1,(s.flip.labels W Z j).1),((s.labels U V i).2,(s.flip.labels W Z j).2)) := by
    suffices ∀ k, (t.labels U W (t.index k).1,t.flip.labels V Z (t.index k).2) =
        ((s.label U (s.index k).1,s.flip.label W (s.index k).2),
         (s.label V (s.index k).1,s.flip.label Z (s.index k).2)) by
      simpa only [s.index.apply_symm_apply] using this (s.index.symm (i,j))
    intro k
    have bot := h.swap.labelEq k
    have bot' := h.swap.flip.labelEq k
    have rt := h.transpose.swap.labelEq k
    have rt' := h.transpose.swap.flip.labelEq k
    exact Prod.ext (Prod.ext ((h.transpose.labelEq k).trans (h.labelEq k).symm)
      ((h.transpose.flip.labelEq k).trans bot.symm))
      (Prod.ext (rt.trans (h.flip.labelEq k).symm) (rt'.trans bot'.symm))
  unfold weight
  rw [← Nat.card_prod,← Nat.card_prod]
  exact Nat.card_congr (matchPairs e _ _ _ _ compat a b c d)
end Crossing
end ASD
