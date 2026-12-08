import Std
set_option warningAsError true

/-! The reversible step in width reduction for positive clauses. A live child
retains or has already hit every earlier row. The transcript stores just the
fresh positions in each chosen row, in reverse order. A Boolean list here
represents a subset of positions. Its sparse encoding length is counted
separately in the written argument. -/
namespace ReverseWidth

abbrev Roster := Nat → List Nat
abbrev Partial := Nat → Option Bool

def FalseRow (r : List Nat) (x : Partial) := ∀ j ∈ r, x j = some false
def Hit (r : List Nat) (x : Partial) := ∃ j ∈ r, x j = some true
def fresh (r : List Nat) (x : Partial) := r.map (fun j => (x j).isNone)
def pin (r : List Nat) (x : Partial) : Partial :=
  fun j => if j ∈ r ∧ x j = none then some false else x j

/-- All fresh variables of an unhit chosen row are pinned to zero. -/
theorem pinned {r : List Nat} {x : Partial} (h : ¬Hit r x) :
    FalseRow r (pin r x) := by
  intro j hj
  cases e : x j with
  | none => simp [pin, hj, e]
  | some b =>
    cases b
    · simp [pin, e]
    · exact (h ⟨j, hj, e⟩).elim

theorem restore {r : List Nat} {x y : Partial}
    (p : pin r x = pin r y) (m : fresh r x = fresh r y) : x = y := by
  funext j
  have v := congrFun p j
  by_cases hj : j ∈ r
  · have eq : (x j).isNone = (y j).isNone :=
      List.map_eq_map_iff.mp m j hj
    unfold pin at v
    cases ex : x j <;> cases ey : y j <;> simp_all
  · simpa [pin, hj] using v

structure LiveStep (R : Roster) (x : Partial) (i : Nat) (y : Partial) : Prop where
  unhit : ¬ Hit (R i) x
  pins : pin (R i) x = y
  retained : ∃ active : Nat → Prop,
    (∀ j, j < i → active j ∨ Hit (R j) y) ∧
    (∀ j, active j → ¬ FalseRow (R j) y)

theorem first {R : Roster} {x y : Partial} {i : Nat} (s : LiveStep R x i y) :
    FalseRow (R i) y ∧ ∀ j, j < i → ¬ FalseRow (R j) y := by
  refine ⟨s.pins ▸ pinned s.unhit, ?_⟩
  obtain ⟨_, earlier, live⟩ := s.retained
  intro j hj f
  rcases earlier j hj with a | ⟨k, hk, e⟩
  · exact live j a f
  · have := f k hk
    simp [e] at this

/-- Reverse-ordered choices and masks on a path of live steps. -/
inductive Path (R : Roster) :
    Partial → Partial → List Nat → List (List Bool) → Prop where
  | root (x) : Path R x x [] []
  | next {x y z i is ms} : Path R x y is ms → LiveStep R y i z →
      Path R x z (i :: is) (fresh (R i) y :: ms)

/-- A terminal restriction and the sparse masks uniquely identify both
the root restriction and every selected row, even across different roots. -/
theorem injective {R : Roster} {x z : Partial} {is ms}
    (p : Path R x z is ms) :
    ∀ {y js}, Path R y z js ms → x = y ∧ is = js := by
  induction p with
  | root => intro y js q; cases q; exact ⟨rfl, rfl⟩
  | @next a z i is ms _ s ih =>
    intro y js q
    generalize hm : (fresh (R i) a :: ms) = masks at q
    cases q with
    | root => contradiction
    | @next b _ j _ _ prev t =>
      obtain ⟨m, e⟩ := List.cons.inj hm
      subst_vars
      have ij : i = j := by
        have u := first s
        have v := first t
        by_cases h : i < j
        · exact (v.2 i h u.1).elim
        by_cases g : j < i
        · exact (u.2 j g v.1).elim
        omega
      subst j
      have ab := restore (s.pins.trans t.pins.symm) m
      subst b
      obtain ⟨a1, a2⟩ := ih prev
      exact ⟨a1, congrArg (List.cons i) a2⟩

/-- For a fixed assignment passing the protected short rows and price test,
the wide rows either all pass or have exactly one first failure. -/
theorem partition (passes : Nat → Prop) (n : Nat) :
    (∀ i, i < n → passes i) ∨
    (∃ i, i < n ∧ ¬passes i ∧ (∀ j, j < i → passes j) ∧
      ∀ k, k < n → ¬passes k → (∀ j, j < k → passes j) → k = i) := by
  classical
  induction n with
  | zero => left; intro i h; omega
  | succ n ih =>
    have aux (i : Nat) (hi : i < n+1) (f : ¬passes i) (p : ∀ j, j < i → passes j) :
        ∃ i, i < n+1 ∧ ¬passes i ∧ (∀ j, j < i → passes j) ∧
          ∀ k, k < n+1 → ¬passes k → (∀ j, j < k → passes j) → k = i := by
      refine ⟨i, hi, f, p, ?_⟩
      intro k _ g q
      by_cases h : i < k
      · exact (f (q i h)).elim
      by_cases h' : k < i
      · exact (g (p k h')).elim
      omega
    rcases ih with ok | ⟨i, hi, f, p, _⟩
    · by_cases h : passes n
      · left
        intro i hi
        by_cases e : i = n
        · exact e.symm ▸ h
        exact ok i (by omega)
      · exact Or.inr (aux n (by omega) h ok)
    · exact Or.inr (aux i (by omega) f p)
end ReverseWidth

#print axioms ReverseWidth.injective
