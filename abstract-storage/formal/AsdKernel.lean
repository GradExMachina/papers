import Std

/-! Recovering state coordinates from query coordinates.

For a fixed choice of some query coordinates, take the join of all
agreement equivalences as the other coordinates vary. Intersect these
joins over all fixed choices. This construction commutes with products.
For the entire left query block it recovers left state equality inside a
connected component. A block with no coordinates has one choice (Unit).
-/

namespace AsdKernel

variable {X Y A B C D : Type}

/-- Finite chains, each step using any one of the indicated queries. -/
inductive Join (R : B → X → X → Prop) : X → X → Prop
  | refl (x : X) : Join R x x
  | step {x y z : X} : Join R x y → (b : B) → R b y z → Join R x z

variable {R : B → X → X → Prop} {x y z : X}

theorem Join.trans (h : Join R x y) (k : Join R y z) : Join R x z := by
  induction k with
  | refl => exact h
  | step _ b e ih => exact .step ih b e

theorem Join.symm (eqv : ∀ b, Equivalence (R b)) (h : Join R x y) :
    Join R y x := by
  induction h with
  | refl => exact .refl _
  | step _ b e ih =>
    exact Join.trans (.step (.refl _) b ((eqv b).symm e)) ih

theorem joinEquivalence (eqv : ∀ b, Equivalence (R b)) :
    Equivalence (Join R) :=
  ⟨Join.refl, Join.symm eqv, Join.trans⟩

theorem Join.least {T : X → X → Prop} (ht : Equivalence T)
    (incl : ∀ b u v, R b u v → T u v) (h : Join R x y) : T x y := by
  induction h with
  | refl => exact ht.refl _
  | step _ b e ih => exact ht.trans ih (incl b _ _ e)

/-- Intersection over the first argument of joins over the second. -/
def K (r : A → B → X → X → Prop) (x y : X) : Prop :=
  ∀ a, Join (r a) x y

theorem kernelEquivalence (r : A → B → X → X → Prop)
    (eqv : ∀ a b, Equivalence (r a b)) : Equivalence (K r) :=
  ⟨fun _ _ => .refl _, fun h a => Join.symm (eqv a) (h a),
   fun h k a => Join.trans (h a) (k a)⟩

/-- Agreement in the device product is coordinatewise agreement. -/
def both (r : B → X → X → Prop) (s : D → Y → Y → Prop)
    (q : B × D) (u v : X × Y) : Prop :=
  r q.1 u.1 v.1 ∧ s q.2 u.2 v.2

/-- Project any chain. Conversely lift one coordinate at a time,
using reflexivity of every query in the stationary coordinate. -/
theorem joinProduct [Nonempty B] [Nonempty D]
    (r : B → X → X → Prop) (s : D → Y → Y → Prop)
    (hr : ∀ b, Equivalence (r b)) (hs : ∀ d, Equivalence (s d))
    (u v : X × Y) :
    Join (both r s) u v ↔ Join r u.1 v.1 ∧ Join s u.2 v.2 := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  obtain ⟨d₀⟩ := ‹Nonempty D›
  constructor
  · intro h
    induction h with
    | refl => exact ⟨.refl _, .refl _⟩
    | step _ p e ih =>
      exact ⟨.step ih.1 p.1 e.1, .step ih.2 p.2 e.2⟩
  · have left : ∀ {i j : X}, Join r i j → ∀ t : Y,
        Join (both r s) (i,t) (j,t) := by
      intro i j h t
      induction h with
      | refl => exact .refl _
      | step _ b e ih =>
        exact .step ih (b,d₀) ⟨e,(hs d₀).refl t⟩
    have right : ∀ {i j : Y}, Join s i j → ∀ t : X,
        Join (both r s) (t,i) (t,j) := by
      intro i j h t
      induction h with
      | refl => exact .refl _
      | step _ d e ih =>
        exact .step ih (b₀,d) ⟨(hr b₀).refl t,e⟩
    rintro ⟨h,k⟩
    exact Join.trans (left h u.2) (right k v.1)

/-- Fixed choices are indexed by A × C, remaining choices by B × D. -/
theorem kernelProduct [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (r : A → B → X → X → Prop) (s : C → D → Y → Y → Prop)
    (hr : ∀ a b, Equivalence (r a b)) (hs : ∀ c d, Equivalence (s c d))
    (u v : X × Y) :
    K (fun p : A × C => both (r p.1) (s p.2)) u v ↔
      K r u.1 v.1 ∧ K s u.2 v.2 := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨c₀⟩ := ‹Nonempty C›
  constructor
  · intro h
    exact ⟨fun a => ((joinProduct _ _ (hr a) (hs c₀) u v).mp (h (a,c₀))).1,
           fun c => ((joinProduct _ _ (hr a₀) (hs c) u v).mp (h (a₀,c))).2⟩
  · rintro ⟨h,k⟩ ⟨a,c⟩
    exact (joinProduct _ _ (hr a) (hs c) u v).mpr ⟨h a,k c⟩

/-- Even across disconnected devices, knowing the left block determines
the left state up to agreement of all left queries and determines the
connected component on the right. -/
theorem leftBlock [Nonempty A] [Nonempty D]
    (r : A → X → X → Prop) (s : D → Y → Y → Prop)
    (hr : ∀ a, Equivalence (r a)) (hs : ∀ d, Equivalence (s d))
    (u v : X × Y) :
    K (fun a d => both r s (a,d)) u v ↔
      (∀ a, r a u.1 v.1) ∧ Join s u.2 v.2 := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have fixed (a : A) :
      Join (fun d => both r s (a,d)) u v ↔
        r a u.1 v.1 ∧ Join s u.2 v.2 := by
    constructor
    · intro h
      induction h with
      | refl => exact ⟨(hr a).refl _, .refl _⟩
      | step _ d e ih => exact ⟨(hr a).trans ih.1 e.1, .step ih.2 d e.2⟩
    · obtain ⟨d₀⟩ := ‹Nonempty D›
      rintro ⟨e,h⟩
      have lift : ∀ {i j : Y}, Join s i j →
          Join (fun d => both r s (a,d)) (v.1,i) (v.1,j) := by
        intro i j k
        induction k with
        | refl => exact .refl _
        | step _ d f ih => exact .step ih d ⟨(hr a).refl _,f⟩
      exact Join.trans (y := (v.1,u.2)) (.step (.refl u) d₀ ⟨e,(hs d₀).refl u.2⟩) (lift h)
  constructor
  · intro h
    exact ⟨fun a => ((fixed a).mp (h a)).1, ((fixed a₀).mp (h a₀)).2⟩
  · rintro ⟨h,k⟩ a
    exact (fixed a).mpr ⟨h a,k⟩

/-- For a separating left device and connected right device, K for the
whole left query block is exactly equality on the left state coordinate. -/
theorem recoverLeft [Nonempty A] [Nonempty D]
    (r : A → X → X → Prop) (s : D → Y → Y → Prop)
    (hr : ∀ a, Equivalence (r a)) (hs : ∀ d, Equivalence (s d))
    (separates : ∀ i j, (∀ a, r a i j) → i = j)
    (connected : ∀ i j, Join s i j)
    (u v : X × Y) :
    K (fun a d => both r s (a,d)) u v ↔ u.1 = v.1 := by
  rw [leftBlock r s hr hs u v]
  exact ⟨fun h => separates _ _ h.1, fun e =>
    ⟨fun a => e ▸ (hr a).refl _, connected _ _⟩⟩

end AsdKernel
