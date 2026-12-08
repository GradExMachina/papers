import Std
set_option warningAsError true

/-!
# Reusing a covering family

Take the padded object type to be `Fin B` and every padded incidence type
to be `Fin P`. An actual interval may have fewer objects, each with a
different incidence count. Numbering them gives the injections below.

For parities, a seed specifies a retained matrix and its input bits. For
slots, a trial specifies both candidate slots for every copy. The same
family works after restriction. Different intervals can choose different
seeds, trials and orientations, and use disjoint copies of the slot set.

Coverage of the padded family is a hypothesis. This file does not bound
its size, prove the construction algorithm or solve the global constraints.
-/

namespace IntervalReuse

variable {A B : Type} {I : A → Type} {J : B → Type}

private theorem distinct_map (f : A → B) (inj : ∀ x y, f x = f y → x = y)
    {xs : List A} (h : xs.Nodup) : (xs.map f).Nodup :=
  List.Pairwise.map f (fun x y ne eq => ne (inj x y eq)) h

/-- One required parity on a nonempty subset of the incidences at an object. -/
structure Request (A : Type) (I : A → Type) where
  obj : A
  indices : List (I obj)
  target : Bool

def Request.move (f : A → B) (g : ∀ x, I x → J (f x))
    (q : Request A I) : Request B J :=
  ⟨f q.obj, q.indices.map (g q.obj), q.target⟩

def parity (bits : List Bool) : Bool := bits.foldr (· ^^ ·) false

/-- All requested parities must hold on a single common seed. -/
def CoversSums {Seed : Type} (b : Nat) (value : Seed → (x : A) → I x → Bool) : Prop :=
  ∀ qs : List (Request A I), qs.length ≤ b → (qs.map Request.obj).Nodup →
    (∀ q ∈ qs, q.indices ≠ [] ∧ q.indices.Nodup) →
    ∃ seed, ∀ q ∈ qs, parity (q.indices.map (value seed q.obj)) = q.target

/-- Embed the requests in the padded interval. Each XOR receives the
same list of bits when evaluated on the restricted family. -/
theorem reuse_sums {Seed : Type} {b : Nat} (value : Seed → (y : B) → J y → Bool)
    (covers : CoversSums b value)
    (f : A → B) (g : ∀ x, I x → J (f x))
    (objects : ∀ x y, f x = f y → x = y)
    (indices : ∀ x i j, g x i = g x j → i = j) :
    CoversSums b (fun seed x i => value seed (f x) (g x i)) := by
  intro qs size distinct valid
  let move := Request.move f g
  have objs : ((qs.map move).map Request.obj).Nodup := by
    have mapped := distinct_map f objects distinct
    rw [List.map_map] at mapped ⊢
    exact mapped
  have good : ∀ q ∈ qs.map move, q.indices ≠ [] ∧ q.indices.Nodup := by
    intro q h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨nonempty, nodup⟩ := valid r hr
    exact ⟨fun eq => nonempty (List.map_eq_nil_iff.mp eq),
      distinct_map (g r.obj) (indices r.obj) nodup⟩
  obtain ⟨seed, solves⟩ := covers (qs.map move) (by simpa using size) objs good
  refine ⟨seed, fun q h => ?_⟩
  have solved := solves (move q) (List.mem_map.mpr ⟨q, h, rfl⟩)
  simpa only [move, Request.move, List.map_map, Function.comp_def] using solved

/-- A trial and one orientation per copy give distinct slots. -/
def CoversSlots {Trial Slot : Type} (b : Nat) (slot : Trial → A → Bool → Slot) : Prop :=
  ∀ xs : List A, xs.length ≤ b → xs.Nodup →
    ∃ (t : Trial) (orient : A → Bool), (xs.map (fun x => slot t x (orient x))).Nodup

/-- Restrict both candidate slots along the injection. Pulling back the
successful orientation preserves the entire list of assigned slots. -/
theorem reuse_slots {Trial Slot : Type} {b : Nat} (slot : Trial → B → Bool → Slot)
    (covers : CoversSlots b slot) (f : A → B) (copies : ∀ x y, f x = f y → x = y) :
    CoversSlots b (fun t x => slot t (f x)) := by
  intro xs size distinct
  obtain ⟨t, orient, placed⟩ := covers (xs.map f) (by simpa using size)
    (distinct_map f copies distinct)
  refine ⟨t, fun x => orient (f x), ?_⟩
  rw [List.map_map] at placed
  exact placed

end IntervalReuse

#print axioms IntervalReuse.reuse_sums
#print axioms IntervalReuse.reuse_slots
