import Std
set_option warningAsError true

/-! Local correctness of the private witness decoder. Rows are indexed so
an incidence coefficient can depend on both the vertex and the row. The
existence of small families of maps with the stated coverage properties,
the cost of finding them and the polynomial solver are separate arguments.

-/
namespace PrivateWitness

def hits (ids : List Nat) (row : Nat → List Nat) (s : List Nat) : Prop :=
  ∀ i ∈ ids, ∃ y ∈ row i, y ∈ s

/-- Deleting any chosen vertex destroys coverage. -/
def minimal (ids : List Nat) (row : Nat → List Nat) (s : List Nat) : Prop :=
  hits ids row s ∧ ∀ x ∈ s, ¬ hits ids row (s.erase x)

/-- A failed deletion supplies a row hit only by the deleted vertex. -/
theorem private_row {ids s : List Nat} {row : Nat → List Nat}
    (m : minimal ids row s) {x : Nat} (hx : x ∈ s) :
    ∃ i ∈ ids, x ∈ row i ∧ ∀ y ∈ row i, y ∈ s → y = x := by
  have failed := m.2 x hx
  unfold hits at failed
  obtain ⟨i, h⟩ := Classical.not_forall.mp failed
  obtain ⟨hi, miss⟩ := Classical.not_forall.mp h
  have only : ∀ y ∈ row i, y ∈ s → y = x := by
    intro y hy ys
    by_cases h : y = x
    · exact h
    · exact False.elim (miss ⟨y, hy, (List.mem_erase_of_ne h).mpr ys⟩)
  obtain ⟨y, hy, ys⟩ := m.1 i hi
  exact ⟨i, hi, only y hy ys ▸ hy, only⟩

/-- Keep incidences where all other vertices of the row are red. -/
def support (ids : List Nat) (row : Nat → List Nat) (red : Nat → Bool)
    (x : Nat) : List Nat :=
  ids.filter fun i => (row i).contains x && (row i).all (fun y => y == x || red y)

theorem mem_support {ids : List Nat} {row : Nat → List Nat} {red : Nat → Bool}
    {x i : Nat} :
    i ∈ support ids row red x ↔
      i ∈ ids ∧ x ∈ row i ∧ ∀ y ∈ row i, y = x ∨ red y = true := by
  simp [support, List.all_eq_true]

/-- Every vertex outside a cover has empty support if the cover avoids red.
This works for all colors of the remaining vertices. -/
theorem outside {ids s : List Nat} {row : Nat → List Nat} {red : Nat → Bool}
    (h : hits ids row s) (black : ∀ y ∈ s, red y = false)
    {x : Nat} (hx : x ∉ s) : support ids row red x = [] := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨hi, _, others⟩ := mem_support.mp hi
  obtain ⟨y, hy, ys⟩ := h i hi
  rcases others y hy with eq | r
  · exact hx (eq ▸ ys)
  · simp [black y ys] at r

def parity (a : Nat → Bool) : List Nat → Bool
  | [] => false
  | i :: rest => a i ^^ parity a rest

def decode (ids : List Nat) (row : Nat → List Nat) (red : Nat → Bool)
    (a : Nat → Nat → Bool) (x : Nat) : Bool :=
  parity (a x) (support ids row red x)

/-- The first coverage hypothesis lets us choose colors for the selected
vertices and the co-members of one private row per selection. The second
lets us set one parity on each selected vertex for its nonempty list of
retained incidences. Each seed may include the choice of a map. Neither
hypothesis constrains values on other vertices. -/
theorem recover {ids s : List Nat} {row : Nat → List Nat}
    (m : minimal ids row s) (distinct : ids.Nodup) {C A : Type}
    (red : C → Nat → Bool) (a : A → Nat → Nat → Bool)
    (colors : ∀ w : Nat → Nat,
      (∀ x ∈ s, w x ∈ ids ∧ x ∈ row (w x) ∧ ∀ y ∈ row (w x), y ∈ s → y = x) →
      ∃ c, (∀ x ∈ s, red c x = false) ∧
        ∀ x ∈ s, ∀ y ∈ row (w x), y ≠ x → red c y = true)
    (sums : ∀ masks : Nat → List Nat,
      (∀ x ∈ s, masks x ≠ [] ∧ (masks x).Nodup ∧
        ∀ i ∈ masks x, i ∈ ids ∧ x ∈ row i) →
      ∃ t, ∀ x ∈ s, parity (a t x) (masks x) = true) :
    ∃ c t, ∀ x, decode ids row (red c) (a t) x = true ↔ x ∈ s := by
  classical
  let w (x : Nat) := if h : x ∈ s then Classical.choose (private_row m h) else 0
  have hw : ∀ x ∈ s, w x ∈ ids ∧ x ∈ row (w x) ∧ ∀ y ∈ row (w x), y ∈ s → y = x := by
    intro x hx
    simp only [w, dif_pos hx]
    exact Classical.choose_spec (private_row m hx)
  obtain ⟨c, black, others⟩ := colors w hw
  have live : ∀ x ∈ s, support ids row (red c) x ≠ [] ∧
      (support ids row (red c) x).Nodup ∧ ∀ i ∈ support ids row (red c) x, i ∈ ids ∧ x ∈ row i := by
    intro x hx
    have mem : w x ∈ support ids row (red c) x := by
      refine mem_support.mpr ⟨(hw x hx).1, (hw x hx).2.1, ?_⟩
      intro y hy
      by_cases eq : y = x
      · exact Or.inl eq
      · exact Or.inr (others x hx y hy eq)
    refine ⟨List.ne_nil_of_mem mem, List.Nodup.sublist List.filter_sublist distinct, ?_⟩
    intro i hi
    exact ⟨(mem_support.mp hi).1, (mem_support.mp hi).2.1⟩
  obtain ⟨t, odd⟩ := sums _ live
  refine ⟨c, t, fun x => ?_⟩
  by_cases hx : x ∈ s
  · exact ⟨fun _ => hx, fun _ => odd x hx⟩
  · simp [decode, outside m.1 black hx, parity, hx]

/-- Each unit of an integer price contributes a separate copy. -/
def copies (price : Nat → Nat) (s : List Nat) : List (Nat × Nat) :=
  s.flatMap fun x => (List.range (price x)).map fun i => (x,i)

theorem copies_length (price : Nat → Nat) (s : List Nat) :
    (copies price s).length = (s.map price).sum := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp [copies] at ih ⊢

private theorem map_distinct {α β : Type} {xs : List α} (distinct : xs.Nodup)
    (f : α → β) (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro mem
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
      have := inj y (by simp [hy]) x (by simp) eq
      exact fresh (this ▸ hy)
    · exact ih tail (fun u hu v hv => inj u (by simp [hu]) v (by simp [hv]))

theorem copies_distinct (price : Nat → Nat) {s : List Nat} (distinct : s.Nodup) :
    (copies price s).Nodup := by
  induction s with
  | nil => simp [copies]
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    unfold copies
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨map_distinct List.nodup_range _ (by simp), ih tail, ?_⟩
    intro a ha b hb eq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    cases eq
    exact fresh hy

private theorem fits {xs slots : List Nat} (distinct : xs.Nodup)
    (uses : xs ⊆ slots) : xs.length ≤ slots.length := by
  induction xs generalizing slots with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    have mem : x ∈ slots := uses (by simp)
    have sub : xs ⊆ slots.erase x := by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (uses (by simp [hy]))
    have h := ih tail sub
    rw [List.length_erase_of_mem mem] at h
    have pos : 0 < slots.length := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

/-- If each decoded copy uses an active slot and distinct copies cannot
share a slot, an upper bound on the active count certifies the price.
Extra active slots are harmless. -/
theorem affordable (price : Nat → Nat) {s active : List Nat} {k : Nat}
    (slot : Nat × Nat → Nat) (distinct : s.Nodup)
    (uses : ∀ p ∈ copies price s, slot p ∈ active)
    (inj : ∀ p ∈ copies price s, ∀ q ∈ copies price s, slot p = slot q → p = q)
    (cap : active.length ≤ k) : (s.map price).sum ≤ k := by
  have sub : (copies price s).map slot ⊆ active := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    exact uses p hp
  have h := fits (map_distinct (copies_distinct price distinct) slot inj) sub
  rw [List.length_map, copies_length] at h
  exact Nat.le_trans h cap

end PrivateWitness

/-!
# Slot equations for integer costs

A copy has two endpoints indexed by bits. Both may name the same slot.
We use Boolean AND for multiplication in the binary field and Boolean
negation for addition of one. A list of active slot indices represents
the activation bits by membership.

To apply the preceding results, take `chosen` to be
`PrivateWitness.copies price s` and let `selected u` indicate membership
in that list. Apply the forward direction of `equations_iff`. Its two
conclusions are exactly the `uses` and `inj` premises of
`PrivateWitness.affordable` for `slot := assigned target orient`.

In the reverse direction, `PrivateWitness.copies_distinct` supplies
distinct copies and `PrivateWitness.copies_length` rewrites their number
as the price. Given an injective placement, `activate_exactly` then
constructs an activation satisfying the endpoint equations and the cap.
The existence of a suitable placement across trials is a separate claim.
-/

namespace SlotEquations

variable {α : Type}

/-- The two expressions D for one copy, before imposing any slot tests. -/
def endpoint (selected orient : α → Bool) (u : α) (i : Bool) : Bool :=
  if i then selected u && orient u else selected u && !orient u

theorem endpoint_true (selected orient : α → Bool) (u : α) (i : Bool) :
    endpoint selected orient u i = true ↔ selected u = true ∧ i = orient u := by
  cases i <;> cases h : orient u <;> simp [endpoint, h]

def assigned (target : α → Bool → Nat) (orient : α → Bool) (u : α) : Nat :=
  target u (orient u)

/-- The activation and collision equations, including endpoints of unselected copies. -/
def equations (selected orient : α → Bool) (target : α → Bool → Nat)
    (active : List Nat) : Prop :=
  (∀ u i, (endpoint selected orient u i && !(active.contains (target u i))) = false) ∧
  (∀ u i v j, (u, i) ≠ (v, j) → target u i = target v j →
    (endpoint selected orient u i && endpoint selected orient v j) = false)

variable {chosen : List α} {selected orient : α → Bool} {target : α → Bool → Nat}

/-- For any activation, extra active slots are allowed. The endpoints
that are true must pick distinct active slots, and that condition suffices. -/
theorem equations_iff (membership : ∀ u, selected u = true ↔ u ∈ chosen)
    (active : List Nat) :
    equations selected orient target active ↔
      (∀ u ∈ chosen, assigned target orient u ∈ active) ∧
      (∀ u ∈ chosen, ∀ v ∈ chosen,
        assigned target orient u = assigned target orient v → u = v) := by
  have on_choice (u : α) (hu : u ∈ chosen) :
      endpoint selected orient u (orient u) = true :=
    (endpoint_true ..).mpr ⟨(membership u).mpr hu, rfl⟩
  constructor
  · rintro ⟨enabled, separate⟩
    constructor
    · intro u hu
      have h := enabled u (orient u)
      simpa [on_choice u hu, assigned] using h
    · intro u hu v hv same
      apply Classical.byContradiction
      intro ne
      have different : (u, orient u) ≠ (v, orient v) :=
        fun eq => ne (congrArg Prod.fst eq)
      have h := separate u (orient u) v (orient v) different same
      simp [on_choice u hu, on_choice v hv] at h
  · rintro ⟨uses, inj⟩
    constructor
    · intro u i
      cases h : endpoint selected orient u i with
      | false => rfl
      | true =>
        obtain ⟨hu, rfl⟩ := (endpoint_true ..).mp h
        have mem := uses u ((membership u).mp hu)
        simpa [assigned] using mem
    · intro u i v j different same
      cases h : endpoint selected orient u i with
      | false => rfl
      | true =>
        cases g : endpoint selected orient v j with
        | false => rfl
        | true =>
          obtain ⟨hu, rfl⟩ := (endpoint_true ..).mp h
          obtain ⟨hv, rfl⟩ := (endpoint_true ..).mp g
          have eq := inj u ((membership u).mp hu) v ((membership v).mp hv) same
          subst v
          exact (different rfl).elim

/-- Activate precisely the image of the placement. The resulting list
has no duplicates, so its length counts the true activation bits. -/
theorem activate_exactly {k : Nat}
    (membership : ∀ u, selected u = true ↔ u ∈ chosen)
    (distinct : chosen.Nodup)
    (inj : ∀ u ∈ chosen, ∀ v ∈ chosen,
      assigned target orient u = assigned target orient v → u = v)
    (budget : chosen.length ≤ k) :
    ∃ active : List Nat, equations selected orient target active ∧ active.Nodup ∧
      active.length = chosen.length ∧ active.length ≤ k ∧
      ∀ j, j ∈ active ↔ ∃ u ∈ chosen, assigned target orient u = j := by
  refine ⟨chosen.map (assigned target orient), ?_, ?_, List.length_map _,
    by simpa using budget, fun _ => List.mem_map⟩
  · apply (equations_iff membership _).mpr
    exact ⟨fun u hu => List.mem_map.mpr ⟨u, hu, rfl⟩, inj⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun hu hv ne same => ne (inj _ hu _ hv same)) distinct

end SlotEquations

namespace CopyBudget
open SlotEquations PrivateWitness

theorem budget_sound (price : Nat → Nat) (s active : List Nat) (k : Nat)
    (selected orient : Nat × Nat → Bool) (target : Nat × Nat → Bool → Nat)
    (membership : ∀ u, selected u = true ↔ u ∈ copies price s)
    (distinct : s.Nodup) (eqs : equations selected orient target active)
    (cap : active.length ≤ k) : (s.map price).sum ≤ k := by
  obtain ⟨uses, inj⟩ := (equations_iff membership active).mp eqs
  exact affordable price (assigned target orient) distinct uses inj cap

theorem budget_complete (price : Nat → Nat) (s : List Nat) (k : Nat)
    (selected orient : Nat × Nat → Bool) (target : Nat × Nat → Bool → Nat)
    (membership : ∀ u, selected u = true ↔ u ∈ copies price s)
    (distinct : s.Nodup)
    (inj : ∀ u ∈ copies price s, ∀ v ∈ copies price s,
      assigned target orient u = assigned target orient v → u = v)
    (budget : (s.map price).sum ≤ k) :
    ∃ active, equations selected orient target active ∧ active.Nodup ∧ active.length ≤ k := by
  obtain ⟨active, valid, nd, _, cap, _⟩ := activate_exactly membership
    (copies_distinct price distinct) inj (show (copies price s).length ≤ k by
      rwa [copies_length])
  exact ⟨active, valid, nd, cap⟩

end CopyBudget

#print axioms PrivateWitness.recover
#print axioms SlotEquations.equations_iff
#print axioms CopyBudget.budget_sound
#print axioms CopyBudget.budget_complete
