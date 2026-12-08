import Std
set_option warningAsError true

/-! Local arithmetic for signed sparsification. The row list is evaluated
at one assignment. In the mass calculation the supplied list contains
exactly the omission sets passing the current pins and protected rows
within the radius. Scaling by q^radius clears all denominators for u=1/q.
The entropy estimates and construction of that list are separate. -/
namespace SparseMass

def accepted (gate : Bool) : List Bool → Bool
  | [] => gate
  | b :: rest => accepted (gate && b) rest

/-- Count child contributions at a single assignment. The next child
requires the protected gate, all preceding rows, and failure here. -/
def failures (gate : Bool) : List Bool → Int
  | [] => 0
  | b :: rest => (if gate && !b then 1 else 0) + failures (gate && b) rest

theorem subtract_children (gate : Bool) (pending : List Bool) :
    (if gate then 1 else (0 : Int)) - failures gate pending =
      (if accepted gate pending then 1 else 0) := by
  induction pending generalizing gate with
  | nil => simp [accepted, failures]
  | cons b rest ih =>
    rw [failures, accepted, ← ih]
    cases gate <;> cases b <;> simp <;> omega

abbrev Omission := List Nat

def mass (q radius pins : Nat) : List Omission → Nat
  | [] => 0
  | x :: xs => q ^ (radius - x.length + pins) + mass q radius pins xs

/-- A frequent move removes exactly the measured failure portion. -/
theorem split (q r t : Nat) (miss : Omission → Bool) (xs : List Omission) :
    mass q r t (xs.filter miss) + mass q r t (xs.filter (fun x => !miss x)) =
      mass q r t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : miss x <;> simp [List.filter, h, mass] <;> omega

/-- Pinning b new positions in the failure portion rescales every weight. -/
theorem rescale (q r t b : Nat) (xs : List Omission) :
    mass q r (t+b) xs = q^b * mass q r t xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    rw [mass, mass, ih, Nat.mul_add, ← Nat.pow_add]
    rw [show r - x.length + (t+b) = b + (r - x.length + t) by omega]

/-- At the rare threshold, the descendant mass pays for the supplied
positive integer charge (in the application 2^b times binomial(k,b)). -/
theorem rare (q r t b charge : Nat) (miss : Omission → Bool) (xs : List Omission)
    (test : charge * (q^b * mass q r t (xs.filter miss)) < mass q r t xs) :
    charge * mass q r (t+b) (xs.filter miss) < mass q r t xs := by
  rwa [rescale]

theorem live_floor (q r t : Nat) (xs : List Omission) (pins : Omission)
    (len : pins.length = t) (fits : t ≤ r) (live : pins ∈ xs) :
    q^r ≤ mass q r t xs := by
  induction xs with
  | nil => simp at live
  | cons x xs ih =>
    rw [mass]
    rcases List.mem_cons.mp live with eq | inside
    · subst x
      rw [len, Nat.sub_add_cancel fits]
      omega
    · have := ih inside
      omega

/-- Frequent moves cost one in this product and may decrease the mass.
Rare moves pay their full transcript charge. -/
inductive Paid : Nat → Nat → Nat → Prop where
  | root (z : Nat) : Paid z z 1
  | step {initial z charge} : Paid initial z charge →
      ∀ {next cost}, cost * next ≤ z → Paid initial next (charge * cost)

theorem telescope {initial z charge : Nat} (path : Paid initial z charge) :
    charge * z ≤ initial := by
  induction path with
  | root => simp
  | step _ decrease ih =>
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ decrease) ih

theorem transcript {initial z charge floor : Nat} (path : Paid initial z charge)
    (live : floor ≤ z) : charge * floor ≤ initial :=
  Nat.le_trans (Nat.mul_le_mul_left charge live) (telescope path)

end SparseMass

#print axioms SparseMass.subtract_children
#print axioms SparseMass.transcript
