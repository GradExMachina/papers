import Std
set_option warningAsError true

/-!
# Three statuses at a cut

A key records everything needed to join a pair of prefixes to a pair of
suffixes. The Boolean flag says whether the two members already differ.
Within a key every prefix witness may use every suffix witness. A joined
pair differs if either flag is true.

The lower bounds assume that all coordinate assignments are realizable
and that fixed suffix tests can read the indicated observations. Building
a family with these properties is a separate obligation.
-/

namespace ResidualWidth

inductive Status where
  | absent
  | agreeing
  | differing
deriving DecidableEq

/-- Can the prefix and a suffix with this flag witness a difference? -/
def accepts : Status → Bool → Bool
  | .absent, _ => false
  | .agreeing, flag => flag
  | .differing, _ => true

variable {E : Type}

/-- A relation records existence. A differing witness covers the agreeing
one at the same key, even when both exist. -/
noncomputable def summarize (p : E → Bool → Prop) (e : E) : Status := by
  classical
  exact if p e true then .differing else if p e false then .agreeing else .absent

theorem local_exact (p : E → Bool → Prop) (e : E) (s : Bool) :
    accepts (summarize p e) s = true ↔ ∃ d, p e d ∧ (d = true ∨ s = true) := by
  classical
  by_cases hd : p e true
  · exact ⟨fun _ => ⟨true, hd, Or.inl rfl⟩, fun _ => by simp [summarize, hd, accepts]⟩
  by_cases ha : p e false
  · simp [summarize, hd, ha, accepts, Bool.exists_bool]
  · simp [summarize, hd, ha, accepts, Bool.exists_bool]

def conflict (p q : E → Bool → Prop) : Prop :=
  ∃ e d s, p e d ∧ q e s ∧ (d = true ∨ s = true)

def detects (a : E → Status) (q : E → Bool → Prop) : Prop :=
  ∃ e s, q e s ∧ accepts (a e) s = true

/-- All common continuations are covered by the same prefix summary. -/
theorem join_exact (p q : E → Bool → Prop) :
    conflict p q ↔ detects (summarize p) q := by
  constructor
  · rintro ⟨e, d, s, hp, hq, diff⟩
    exact ⟨e, s, hq, (local_exact p e s).mpr ⟨d, hp, diff⟩⟩
  · rintro ⟨e, s, hq, h⟩
    obtain ⟨d, hp, diff⟩ := (local_exact p e s).mp h
    exact ⟨e, d, s, hp, hq, diff⟩

/-- A stronger status witnesses every difference a weaker one can. -/
def dominates (a b : Status) : Prop :=
  ∀ s, accepts b s = true → accepts a s = true

theorem differing_dominates (a : Status) : dominates .differing a := by
  exact fun _ _ => rfl

theorem dominates_absent (a : Status) : dominates a .absent := by
  simp [dominates, accepts]

/-- Pointwise dominance is also necessary when arbitrary continuations
are allowed. A single key and a single suffix flag suffice to test it. -/
theorem dominance_iff (a b : E → Status) :
    (∀ e, dominates (a e) (b e)) ↔ (∀ q, detects b q → detects a q) := by
  constructor
  · rintro h q ⟨e, s, hq, hb⟩
    exact ⟨e, s, hq, h e s hb⟩
  · intro h e s hb
    obtain ⟨f, t, ⟨rfl, rfl⟩, ha⟩ :=
      h (fun f t => f = e ∧ t = s) ⟨e, s, ⟨rfl, rfl⟩, hb⟩
    exact ha

/-! Elementary finite counting, using only the standard library. -/

private theorem pigeon {n m : Nat} (f : Fin n → Fin m)
    (inj : ∀ i j, f i = f j → i = j) : n ≤ m := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f 0)
    | succ m =>
      have avoid (i : Fin n) : f i.succ ≠ f 0 := by
        intro h
        have impossible := congrArg Fin.val (inj _ _ h)
        simp at impossible
      let g : Fin n → Fin m := fun i =>
        ⟨if (f i.succ).val < (f 0).val then (f i.succ).val else (f i.succ).val - 1,
          by have := avoid i; split <;> omega⟩
      have g_inj : ∀ i j, g i = g j → i = j := by
        intro i j h
        have eq := congrArg Fin.val h
        simp only [g] at eq
        have hi := avoid i
        have hj := avoid j
        have same : f i.succ = f j.succ := by split at eq <;> split at eq <;> omega
        apply Fin.ext
        simpa using congrArg Fin.val (inj _ _ same)
      exact Nat.succ_le_succ (ih g g_inj)

/-- The low digit comes first. -/
private def digits {b : Nat} (hb : 0 < b) : (m : Nat) → Fin (b^m) → Fin m → Fin b
  | 0, _, i => Fin.elim0 i
  | m+1, x, i =>
    Fin.cases (motive := fun _ => Fin b)
      ⟨x.val % b, Nat.mod_lt _ hb⟩
      (digits hb m ⟨x.val / b, (Nat.div_lt_iff_lt_mul hb).mpr
        (by simpa only [Nat.pow_succ] using x.isLt)⟩) i

private theorem digits_inj {b : Nat} (hb : 0 < b) (m : Nat) (x y : Fin (b^m))
    (h : digits hb m x = digits hb m y) : x = y := by
  induction m with
  | zero =>
    have hx : x.val < 1 := Nat.lt_of_lt_of_le x.isLt (by simp)
    have hy : y.val < 1 := Nat.lt_of_lt_of_le y.isLt (by simp)
    omega
  | succ m ih =>
    have low : x.val % b = y.val % b :=
      congrArg Fin.val (congrFun h 0)
    have smaller (z : Fin (b^(m+1))) : z.val / b < b^m :=
      (Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [Nat.pow_succ] using z.isLt)
    have high := ih ⟨_, smaller x⟩ ⟨_, smaller y⟩ (by
      funext i
      simpa only [digits, Fin.cases_succ] using congrFun h i.succ)
    have eq : x.val / b = y.val / b := congrArg Fin.val high
    apply Fin.ext
    calc
      x.val = x.val % b + b * (x.val / b) := (Nat.mod_add_div _ _).symm
      _ = y.val % b + b * (y.val / b) := by rw [low, eq]
      _ = y.val := Nat.mod_add_div _ _

variable {S T : Type} {b m N : Nat}

/-- If some fixed suffix observations distinguish the digit at every key,
two assignments sent to the same deterministic state must be identical. -/
theorem state_injective
    (test : Fin b → T → Bool)
    (separates : ∀ i j, (∀ t, test i t = test j t) → i = j)
    (state : (E → Fin b) → S) (observe : S → E → T → Bool)
    (correct : ∀ x e t, observe (state x) e t = test (x e) t)
    (x y : E → Fin b) (same : state x = state y) : x = y := by
  funext e
  apply separates
  intro t
  rw [← correct x, ← correct y, same]

/-- The selected m coordinates vary independently. Only the observations
at those keys are prescribed. The ambient key type can be arbitrary. -/
theorem state_bound (hb : 0 < b) (key : Fin m → E)
    (test : Fin b → T → Bool)
    (separates : ∀ i j, (∀ t, test i t = test j t) → i = j)
    (state : (Fin m → Fin b) → Fin N) (observe : Fin N → E → T → Bool)
    (correct : ∀ x i t, observe (state x) (key i) t = test (x i) t) :
    b^m ≤ N := by
  apply pigeon (fun i => state (digits hb m i))
  intro i j eq
  apply digits_inj hb
  exact state_injective test separates state
    (fun s i t => observe s (key i) t) correct _ _ eq

def trit (i : Fin 3) : Status :=
  if i.val = 0 then .absent else if i.val = 1 then .agreeing else .differing

/-- An agreeing suffix and a differing suffix at each key distinguish
the three independent possibilities. -/
theorem ternary_bound
    (key : Fin m → E)
    (state : (Fin m → Fin 3) → Fin N) (observe : Fin N → E → Bool → Bool)
    (correct : ∀ x e s, observe (state x) (key e) s = accepts (trit (x e)) s) :
    3^m ≤ N := by
  exact state_bound (by decide : 0 < 3) key
    (fun i => accepts (trit i)) (by decide) state observe correct

/-- A single test distinguishing absence from presence at each key
already separates all independent binary assignments. -/
theorem binary_bound
    (key : Fin m → E)
    (state : (Fin m → Fin 2) → Fin N) (observe : Fin N → E → Bool)
    (correct : ∀ x e, observe (state x) (key e) = decide ((x e).val = 1)) :
    2^m ≤ N := by
  exact state_bound (by decide : 0 < 2) key
    (fun i (_ : Bool) => decide (i.val = 1)) (by decide) state
    (fun s e _ => observe s e) (fun x e _ => correct x e)

/-- One distinguished key carries a presence bit. Each other selected key
carries a trit. The same observations must work on every joint assignment. -/
theorem mixed_bound
    (special : E) (key : Fin m → E)
    (state : Fin 2 → (Fin m → Fin 3) → Fin N)
    (present : Fin N → E → Bool) (observe : Fin N → E → Bool → Bool)
    (bit_ok : ∀ a x, present (state a x) special = decide (a.val = 1))
    (trits_ok : ∀ a x i s, observe (state a x) (key i) s = accepts (trit (x i)) s) :
    2 * 3^m ≤ N := by
  have separate (a b : Fin 2) (x y : Fin m → Fin 3)
      (same : state a x = state b y) : a = b ∧ x = y := by
    have read_bit : ∀ i j : Fin 2, decide (i.val = 1) = decide (j.val = 1) → i = j :=
      by decide
    have ab : a = b := read_bit a b (by rw [← bit_ok a x, ← bit_ok b y, same])
    subst b
    refine ⟨rfl, ?_⟩
    exact state_injective (fun i => accepts (trit i)) (by decide)
      (state a) (fun s i t => observe s (key i) t) (trits_ok a) x y same
  let bit (z : Fin (2 * 3^m)) : Fin 2 := ⟨z.val % 2, by omega⟩
  let high (z : Fin (2 * 3^m)) : Fin (3^m) := ⟨z.val / 2, by omega⟩
  have pos : 0 < 3 := by decide
  apply pigeon (fun z => state (bit z) (digits pos m (high z)))
  intro u v same
  obtain ⟨lo, hi⟩ := separate _ _ _ _ same
  have low_eq : u.val % 2 = v.val % 2 := congrArg Fin.val lo
  have high_eq : u.val / 2 = v.val / 2 :=
    congrArg Fin.val (digits_inj pos m (high u) (high v) hi)
  omega

/-- Renumber states after reserving one for permanent rejection. -/
private def pack (reject x : Fin N) (unused : x ≠ reject) : Fin (N - 1) :=
  ⟨if x.val < reject.val then x.val else x.val - 1, by split <;> omega⟩

private def unpack (reject : Fin N) (x : Fin (N - 1)) : Fin N :=
  ⟨if x.val < reject.val then x.val else x.val + 1, by split <;> omega⟩

private theorem round_trip (reject x : Fin N) (unused : x ≠ reject) :
    unpack reject (pack reject x unused) = x := by
  apply Fin.ext
  simp only [unpack, pack]
  split <;> (try split) <;> omega

/-- Count a rejecting state separately when no ternary assignment reaches it. -/
theorem ternary_bound_with_reject
    (key : Fin m → E)
    (state : (Fin m → Fin 3) → Fin N) (observe : Fin N → E → Bool → Bool)
    (correct : ∀ x e s, observe (state x) (key e) s = accepts (trit (x e)) s)
    (reject : Fin N) (unused : ∀ x, state x ≠ reject) :
    3^m + 1 ≤ N := by
  have bound : 3^m ≤ N - 1 := by
    refine ternary_bound key (fun x => pack reject (state x) (unused x))
      (fun z => observe (unpack reject z)) ?_
    intro x e s
    simp only [round_trip]
    exact correct x e s
  have hn := reject.isLt
  omega

/-- Count a rejecting state separately when no mixed assignment reaches it. -/
theorem mixed_bound_with_reject
    (special : E) (key : Fin m → E)
    (state : Fin 2 → (Fin m → Fin 3) → Fin N)
    (present : Fin N → E → Bool) (observe : Fin N → E → Bool → Bool)
    (bit_ok : ∀ a x, present (state a x) special = decide (a.val = 1))
    (trits_ok : ∀ a x i s, observe (state a x) (key i) s = accepts (trit (x i)) s)
    (reject : Fin N) (unused : ∀ a x, state a x ≠ reject) :
    2 * 3^m + 1 ≤ N := by
  have bound : 2 * 3^m ≤ N - 1 := by
    refine mixed_bound special key (fun a x => pack reject (state a x) (unused a x))
      (fun z => present (unpack reject z)) (fun z => observe (unpack reject z)) ?_ ?_
    · intro a x
      simp only [round_trip]
      exact bit_ok a x
    · intro a x i s
      simp only [round_trip]
      exact trits_ok a x i s
  have hn := reject.isLt
  omega

end ResidualWidth

#print axioms ResidualWidth.join_exact
#print axioms ResidualWidth.dominance_iff
#print axioms ResidualWidth.binary_bound
#print axioms ResidualWidth.ternary_bound_with_reject
#print axioms ResidualWidth.mixed_bound_with_reject
