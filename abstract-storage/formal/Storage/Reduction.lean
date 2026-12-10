import Storage.Base
noncomputable section
namespace ASD.Device
open Function
variable {A B : Device}

/-- The image of an endomorphism, with all reads restricted to its states. -/
def image (m : Map A A) : Device where
  Q := Set.range m.g
  F := {
    S := Set.range m.f
    R := fun q x y => A.R q.val x.val y.val
    eqv := fun q => ⟨fun _ => (A.F.eqv _).refl _, fun h => (A.F.eqv q.val).symm h,
      fun h k => (A.F.eqv q.val).trans h k⟩ }

theorem image_same (m : Map A A) : Same A (image m) :=
  ⟨⟨Set.rangeFactorization m.f,Set.rangeFactorization m.g,m.law⟩,
    ⟨Subtype.val,Subtype.val,fun _ _ _ h => h⟩⟩

def cost (A : Device) := Nat.card A.X + Nat.card A.Q

theorem minimal (A : Device) : ∃ B, Same A B ∧ Reduced B := by
  classical
  have ex : ∃ n, ∃ B, Same A B ∧ cost B = n := ⟨_,A,.refl _,rfl⟩
  obtain ⟨B,h,e⟩ := Nat.find_spec ex
  have rigid (m : Map B B) : Injective m.f ∧ Injective m.g := by
    have le : cost B ≤ cost (image m) := e ▸ Nat.find_min' ex ⟨_,h.trans (image_same m),rfl⟩
    have x : Surjective (Set.rangeFactorization m.f) := by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩
    have q : Surjective (Set.rangeFactorization m.g) := by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩
    have lx := Nat.card_le_card_of_surjective _ x
    have lq := Nat.card_le_card_of_surjective _ q
    change Nat.card B.X + Nat.card B.Q ≤ Nat.card (Set.range m.f) + Nat.card (Set.range m.g) at le
    exact ⟨fun _ _ eq => (x.bijective_of_nat_card_le (by omega)).1 (Subtype.ext eq),
           fun _ _ eq => (q.bijective_of_nat_card_le (by omega)).1 (Subtype.ext eq)⟩
  refine ⟨B,h,?_,?_⟩
  · intro x y he
    let f := fun z => if z = x then y else z
    have move (q : B.Q) (z : B.X) : B.R q z (f z) := by
      unfold f
      split
      · subst z; exact he q
      · exact (B.F.eqv q).refl _
    let m : Map B B := ⟨f,id,fun q u v r =>
      (B.F.eqv q).trans (move q u) ((B.F.eqv q).trans r ((B.F.eqv q).symm (move q v)))⟩
    apply (rigid m).1
    change f x = f y
    simp [f]
  · intro q r hqr
    let g := fun t => if t = r then q else t
    have law (t : B.Q) (x y : B.X) : B.R (g t) x y → B.R t x y := by
      unfold g
      split
      · subst t; exact hqr _ _
      · exact id
    apply (rigid ⟨id,g,law⟩).2
    change g q = g r
    simp [g]

theorem Reduced.inj (h : Reduced A) (m : Map A B) : Injective m.f :=
  fun x y e => h.sep _ _ fun q => m.law q x y (by rw [e]; exact (B.F.eqv _).refl _)

/-- Finite endomorphism state maps form a group on a separating device.
    Inverting a state map also inverts its query map by the antichain law. -/
theorem Reduced.inverse (h : Reduced A) (m : Map A A) :
    ∃ n : Map A A, LeftInverse n.f m.f ∧ LeftInverse n.g m.g := by
  let T := { f : A.X → A.X // ∃ g : A.Q → A.Q, ∀ q x y, A.R (g q) (f x) (f y) → A.R q x y }
  let act : T → T := fun v => ⟨m.f ∘ v.val, fun q => m.g (v.property.choose q),
    fun q x y e => v.property.choose_spec q x y (m.law _ _ _ e)⟩
  have inj : Injective act :=
    fun a b eq => Subtype.ext (funext fun x => h.inj m (congrFun (congrArg Subtype.val eq) x))
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective inj ⟨id,id,fun _ _ _ e => e⟩
  let n : Map A A := ⟨v.val,v.property.choose,v.property.choose_spec⟩
  have right (x : A.X) : m.f (n.f x) = x := congrFun (congrArg Subtype.val hv) x
  have left : LeftInverse n.f m.f := fun x => h.inj m (right (m.f x))
  refine ⟨n,left,fun q => h.anti _ _ ?_⟩
  intro x y r
  apply (m.thenMap n).law
  simpa only [Map.thenMap,comp_apply,left _] using r

theorem Reduced.isomorphic (a : Reduced A) (b : Reduced B) (e : Same A B) :
    Nonempty (Iso A B) := by
  obtain ⟨⟨m⟩,⟨n⟩⟩ := e
  obtain ⟨k,hx,hq⟩ := a.inverse (m.thenMap n)
  obtain ⟨_,_,hq'⟩ := b.inverse (n.thenMap m)
  have x := (a.inj m).bijective_of_nat_card_le (Nat.card_le_card_of_injective _ (b.inj n))
  have g : Injective m.g := fun _ _ h => hq.injective (congrArg n.g h)
  have g' : Injective n.g := fun _ _ h => hq'.injective (congrArg m.g h)
  refine ⟨Equiv.ofBijective m.f x, Equiv.ofBijective m.g
    (g.bijective_of_nat_card_le (Nat.card_le_card_of_injective _ g')),fun q u v =>
    ⟨fun r => (n.thenMap k).law (m.g q) (m.f u) (m.f v) ?_,m.law _ _ _⟩⟩
  change A.R (k.g ((m.thenMap n).g q)) (k.f ((m.thenMap n).f u)) (k.f ((m.thenMap n).f v))
  rw [hq q,hx u,hx v]
  exact r

end ASD.Device
