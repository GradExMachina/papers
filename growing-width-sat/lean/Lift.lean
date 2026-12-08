import Std

/-!
# Integer parity lift with one total-degree cutoff

This file formalizes the integer evaluation of the SAT manuscript's
marker product. A term records its total marker degree and integer
coefficient. Keeping terms of degree at most K and adding their values
evaluates the truncated representative at marker one.

The main result `recoverCount` applies to any list of at most 2^n
assignments and their lists of nonnegative check inputs. It recovers the
exact number passing all parity tests from the lifted sum. No hypothesis
of independence between checks is needed. The definitions expand finite
sums for specification and make no running-time claim. The rational
polynomial interpolation used to compute that sum is outside this file.
-/

namespace ParityLift

/-- Finite sum over occurrences, including repeats. -/
def total {α : Type} (xs : List α) (f : α → Int) : Int :=
  (xs.map f).sum

@[simp] theorem total_nil {α : Type} (f : α → Int) : total [] f = 0 := rfl

@[simp] theorem total_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_append {α : Type} (xs ys : List α) (f : α → Int) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

theorem total_map {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs <;> simp_all

theorem total_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    total (xs.flatMap g) f = total xs (fun x => total (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total_append, ih]

theorem total_add {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total_cons, ih, total_cons, total_cons]
    omega

theorem total_scale {α : Type} (xs : List α) (f : α → Int) (a : Int) :
    total xs (fun x => f x * a) = total xs f * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons, ih, total_cons, Int.add_mul]

/-- Pascal's recurrence for the integer binomial coefficients. -/
def binom : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | s + 1, j + 1 => binom s j + binom s (j + 1)

@[simp] theorem binom_first (s : Nat) : binom s 0 = 1 := by
  cases s <;> rfl

theorem binom_past (s j : Nat) (h : s < j) : binom s j = 0 := by
  induction s generalizing j with
  | zero => cases j <;> simp_all [binom]
  | succ s ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [binom, ih j (by omega), ih (j+1) (by omega)]
      rfl

/-- Newton coefficients, with division removed at every positive index. -/
def coeff : Nat → Int
  | 0 => 1
  | j + 1 => -((-2 : Int)^j)

theorem coeff_formula (j : Nat) : coeff (j+1) = (-2 : Int)^(j+1) / 2 := by
  rw [coeff, Int.pow_succ]
  have h (x : Int) : x * (-2) = (-x) * 2 := by omega
  rw [h, Int.mul_ediv_cancel _ (by decide : (2 : Int) ≠ 0)]

def factor (s j : Nat) : Int := binom s j * coeff j

def tail (s : Nat) : Int :=
  total (List.range s) (fun j => factor s (j+1))

def complete (s : Nat) : Int :=
  total (List.range (s+1)) (factor s)

theorem complete_tail (s : Nat) : complete s = 1 + tail s := by
  unfold complete tail
  rw [List.range_succ_eq_map, total_cons, total_map]
  simp [factor, coeff]

/-- Pascal splits the positive-index sum into the old tail and a shift.
The shift begins at -1 and multiplies every later summand by -2. -/
theorem tail_step (s : Nat) : tail (s+1) = -1 - tail s := by
  have split : (fun j => factor (s+1) (j+1)) =
      (fun j => (binom s j * coeff (j+1)) + factor s (j+1)) := by
    funext j
    rw [factor, binom, Int.add_mul, factor]
  have shift : (fun j : Nat => binom s (j+1) * coeff (j+2)) =
      (fun j => factor s (j+1) * (-2)) := by
    funext j
    simp [factor, coeff, Int.pow_succ, Int.neg_mul, Int.mul_assoc]
  have first : total (List.range (s+1)) (fun j => binom s j * coeff (j+1)) =
      -1 + tail s * (-2) := by
    rw [List.range_succ_eq_map, total_cons, total_map]
    change binom s 0 * coeff 1 +
      total (List.range s) (fun j => binom s (j+1) * coeff (j+2)) = _
    rw [shift, total_scale, binom_first, Int.one_mul]
    rfl
  have second : total (List.range (s+1)) (fun j => factor s (j+1)) = tail s := by
    rw [List.range_succ, total_append, total_cons, total_nil]
    have h : factor s (s+1) = 0 := by
      rw [factor, binom_past s (s+1) (by omega), Int.zero_mul]
    simp [h, tail]
  unfold tail at ⊢
  rw [split, total_add, first, second]
  unfold tail
  omega

/-- The full single-check Newton expansion is exactly the evenness bit. -/
theorem complete_even (s : Nat) :
    complete s = if s % 2 = 0 then 1 else 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [complete_tail, tail_step]
    rw [complete_tail] at ih
    split <;> split at ih <;> omega


/-- Each multiplication adds marker degrees and multiplies integer values.
The empty product has degree zero and value one. -/
abbrev Term := Nat × Int

def terms : List Nat → List Term
  | [] => [(0, 1)]
  | s :: ss =>
      (List.range (s+1)).flatMap fun j =>
        (terms ss).map fun t => (j + t.1, t.2 * factor s j)

def passes (ss : List Nat) : Bool := ss.all (fun s => s % 2 == 0)

theorem complete_product (ss : List Nat) :
    total (terms ss) Prod.snd = if passes ss then 1 else 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have inside (j : Nat) :
        total ((terms ss).map (fun t => (j + t.1, t.2 * factor s j))) Prod.snd =
          factor s j * total (terms ss) Prod.snd := by
      rw [total_map]
      change total (terms ss) (fun t => t.2 * factor s j) = _
      rw [total_scale, Int.mul_comm]
    rw [terms, total_flatMap]
    simp only [inside]
    rw [total_scale, ih]
    change complete s * _ = _
    rw [complete_even]
    by_cases h : s % 2 = 0 <;> simp [passes, h]

private theorem power_add (a b : Nat) :
    (2 : Int)^(a+b) = 2^a * 2^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

private theorem weaken {a b : Nat} {x : Int} (h : a ≤ b) (hx : (2 : Int)^b ∣ x) :
    (2 : Int)^a ∣ x := by
  apply Int.dvd_trans _ hx
  exact ⟨2^(b-a), by rw [← power_add, Nat.add_sub_of_le h]⟩

private theorem combine {a b : Nat} {x y : Int}
    (hx : (2 : Int)^a ∣ x) (hy : (2 : Int)^b ∣ y) :
    (2 : Int)^(a+b) ∣ x*y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine ⟨u*v, ?_⟩
  rw [power_add, Int.mul_assoc, ← Int.mul_assoc u, Int.mul_comm u ((2 : Int)^b),
      Int.mul_assoc, Int.mul_assoc]

private theorem signed_power (j : Nat) : (2 : Int)^j ∣ (-2 : Int)^j := by
  induction j with
  | zero => exact Int.dvd_refl _
  | succ j ih =>
    rw [Int.pow_succ (-2)]
    exact combine (a := j) (b := 1) ih ⟨-1, by decide⟩

theorem factor_divisible (s j : Nat) : (2 : Int)^(j-1) ∣ factor s j := by
  cases j with
  | zero => exact ⟨factor s 0, by simp⟩
  | succ j =>
    have h : (2 : Int)^j ∣ coeff (j+1) := Int.dvd_neg.mpr (signed_power j)
    have h₀ : (2 : Int)^0 ∣ binom s (j+1) := ⟨binom s (j+1), by simp⟩
    simpa [factor] using combine h₀ h

/-- Each product of total index d from p checks is divisible by 2^(d-p),
where natural subtraction saturates at zero. -/
theorem term_divisible (ss : List Nat) (t : Term) (h : t ∈ terms ss) :
    (2 : Int)^(t.1 - ss.length) ∣ t.2 := by
  induction ss generalizing t with
  | nil =>
    simp [terms] at h
    subst t
    exact Int.dvd_refl 1
  | cons s ss ih =>
    rw [terms, List.mem_flatMap] at h
    obtain ⟨j, _, hj⟩ := h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hj
    apply weaken _ (combine (ih u hu) (factor_divisible s j))
    simp only [List.length_cons]
    omega

theorem omitted_divisible (n : Nat) (ss : List Nat) (t : Term)
    (h : t ∈ terms ss) (high : n + ss.length < t.1) :
    (2 : Int)^(n+1) ∣ t.2 :=
  weaken (by omega) (term_divisible ss t h)


private theorem total_congr {α : Type} (xs : List α) (f g : α → Int) (m : Int)
    (h : ∀ x ∈ xs, m ∣ f x - g x) :
    m ∣ total xs f - total xs g := by
  induction xs with
  | nil => exact Int.dvd_zero m
  | cons x xs ih =>
    have head := h x (by simp)
    have rest := ih (fun y hy => h y (by simp [hy]))
    rw [total_cons, total_cons,
        show f x + total xs f - (g x + total xs g) =
          f x - g x + (total xs f - total xs g) by omega]
    exact Int.dvd_add head rest

/-- Expanded integer evaluation of G(1,s) after truncation in the marker.
We can begin with all j ≤ s in each factor. Terms with j > K have total
degree > K, and binomial coefficients past s vanish by `binom_past`. -/
def lifted (n : Nat) (ss : List Nat) : Int :=
  total (terms ss) (fun t => if t.1 ≤ n + ss.length then t.2 else 0)

theorem lifted_correct (n : Nat) (ss : List Nat) :
    (2 : Int)^(n+1) ∣ lifted n ss - (if passes ss then 1 else 0) := by
  rw [← complete_product ss, lifted]
  apply total_congr
  intro t ht
  split
  · rw [Int.sub_self]
    exact Int.dvd_zero _
  · rename_i high
    rw [Int.zero_sub]
    exact Int.dvd_neg.mpr (omitted_divisible n ss t ht (by omega))

theorem indicator_count {α : Type} (xs : List α) (p : α → Bool) :
    total xs (fun x => if p x then 1 else 0) = ((xs.filter p).length : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total_cons, ih]
    cases h : p x <;> simp [h] <;> omega

/-- Exact unsigned count recovered by reducing the final integer. The
assignment list may be the entire Boolean cube, or a sublist after pins.
The modulus is strictly larger than the largest possible true count. -/
theorem recoverCount {α : Type} (n : Nat) (xs : List α) (size : xs.length ≤ 2^n)
    (checks : α → List Nat) :
    total xs (fun x => lifted n (checks x)) % (2 : Int)^(n+1) =
      ((xs.filter (fun x => passes (checks x))).length : Int) := by
  let p := fun x => passes (checks x)
  have congruent :
      (2 : Int)^(n+1) ∣ total xs (fun x => lifted n (checks x)) -
        ((xs.filter p).length : Int) := by
    rw [← indicator_count xs p]
    exact total_congr xs _ _ _ (fun x _ => lifted_correct n (checks x))
  have small : ((xs.filter p).length : Int) < (2 : Int)^(n+1) := by
    have le : (xs.filter p).length ≤ xs.length := List.length_filter_le _ _
    have pos : 0 < (2 : Nat)^n := Nat.pow_pos (by decide)
    have bound : (xs.filter p).length < (2 : Nat)^(n+1) := by
      rw [Nat.pow_succ]
      omega
    have cast := Int.ofNat_lt.mpr bound
    rw [Int.natCast_pow] at cast
    exact cast
  have eqmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd congruent)
  exact eqmod.trans (Int.emod_eq_of_lt (by omega) small)

end ParityLift

#print axioms ParityLift.recoverCount
