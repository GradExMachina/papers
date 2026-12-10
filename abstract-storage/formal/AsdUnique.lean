import Std

/-!
Prime factorization from binary common refinement.

Take the elements to be isomorphism classes of minimal finite nonempty
devices and the size to be the number of states. The proof uses no prior
cancellation theorem. The key step matches a prime and preserves the exact
product of the remaining factors.
-/

namespace AsdUnique

variable {M : Type u} [OfNat M 1] [Mul M]

/-- Hypotheses on the product, cardinality, and common refinement. -/
structure Laws (M : Type u) [OfNat M 1] [Mul M] where
  assoc : ∀ a b c : M, (a * b) * c = a * (b * c)
  comm : ∀ a b : M, a * b = b * a
  unit : ∀ a : M, 1 * a = a
  size : M → Nat
  pos : ∀ x, 0 < size x
  mul_size : ∀ x y, size (x * y) = size x * size y
  one_size : ∀ x, size x = 1 ↔ x = 1
  refinePair : ∀ {p x q y : M}, p * x = q * y →
    ∃ a b c d : M, p = a * b ∧ x = c * d ∧ q = a * c ∧ y = b * d

def Prime (p : M) : Prop :=
  p ≠ 1 ∧ ∀ a b, p = a * b → a = 1 ∨ b = 1

def product : List M → M
  | [] => 1
  | a :: t => a * product t

def Factors (x : M) (l : List M) : Prop :=
  x = product l ∧ ∀ p ∈ l, Prime p

namespace Laws

variable (L : Laws M)
include L

theorem unitR (a : M) : a * 1 = a :=
  (L.comm _ _).trans (L.unit _)

theorem conical {a b : M} (e : a * b = 1) : a = 1 := by
  apply (L.one_size a).mp
  have ha := L.pos a
  have hb := L.pos b
  have h := Nat.mul_le_mul_left (L.size a) (show 1 ≤ L.size b from hb)
  rw [Nat.mul_one, ← L.mul_size, e, (L.one_size 1).mpr rfl] at h
  omega

theorem smaller (a : M) {b : M} (hb : b ≠ 1) :
    L.size a < L.size (a * b) := by
  have ne : L.size b ≠ 1 := fun e => hb ((L.one_size b).mp e)
  have hp := L.pos b
  have h := Nat.mul_lt_mul_of_pos_left (show 1 < L.size b by omega) (L.pos a)
  rwa [Nat.mul_one, ← L.mul_size] at h

theorem product_append (l t : List M) : product (l ++ t) = product l * product t := by
  induction l with
  | nil => exact (L.unit _).symm
  | cons a l ih => simp only [List.cons_append, product, ih, L.assoc]

theorem existence (x : M) : ∃ l, Factors x l := by
  classical
  by_cases hx : x = 1
  · exact ⟨[], hx, by simp⟩
  by_cases hp : ∀ a b, x = a * b → a = 1 ∨ b = 1
  · refine ⟨[x], (L.unitR x).symm, ?_⟩
    simpa only [List.mem_singleton, forall_eq] using (show Prime x from ⟨hx, hp⟩)
  obtain ⟨a, ha⟩ := Classical.not_forall.mp hp
  obtain ⟨b, hb⟩ := Classical.not_forall.mp ha
  obtain ⟨eq, ne⟩ := Classical.not_imp.mp hb
  have an : a ≠ 1 := fun e => ne (.inl e)
  have bn : b ≠ 1 := fun e => ne (.inr e)
  have sa : L.size a < L.size x := eq.symm ▸ L.smaller a bn
  have sb : L.size b < L.size x := by rw [eq, L.comm]; exact L.smaller b an
  obtain ⟨l, el, pl⟩ := existence a
  obtain ⟨t, et, pt⟩ := existence b
  refine ⟨l ++ t, by rw [eq, el, et, L.product_append], ?_⟩
  intro p h
  exact (List.mem_append.mp h).elim (pl p) (pt p)
termination_by L.size x

/-- Matching a prime also recovers the cofactor. This sidesteps cancellation. -/
theorem matchPrime {p x : M} (hp : Prime p) (l : List M)
    (all : ∀ q ∈ l, Prime q) (e : p * x = product l) :
    ∃ t, l.Perm (p :: t) ∧ x = product t := by
  induction l generalizing x with
  | nil => exact (hp.1 (L.conical e)).elim
  | cons q l ih =>
    have hq := all q List.mem_cons_self
    obtain ⟨a, b, c, d, ep, ex, eq, el⟩ := L.refinePair
      (show p * x = q * product l from e)
    rcases hp.2 a b ep with ea | eb
    · rw [ea, L.unit] at ep eq
      rw [← ep] at el
      obtain ⟨t, perm, ed⟩ := ih
        (fun z hz => all z (List.mem_cons_of_mem q hz)) el.symm
      refine ⟨q :: t, (List.Perm.cons q perm).trans (List.Perm.swap _ _ _), ?_⟩
      rw [ex, product, eq, ed]
    · rw [eb, L.unitR] at ep
      have ec := (hq.2 a c eq).resolve_left (fun ea => hp.1 (ep.trans ea))
      rw [ec, L.unitR, ← ep] at eq
      rw [eb, L.unit] at el
      rw [ec, L.unit] at ex
      exact ⟨l, by rw [eq], ex.trans el.symm⟩

theorem uniqueness {x : M} {l t : List M} (hl : Factors x l) (ht : Factors x t) :
    l.Perm t := by
  induction l generalizing x t with
  | nil =>
    cases t with
    | nil => exact .nil
    | cons q t =>
      exact ((ht.2 q List.mem_cons_self).1 (L.conical (ht.1.symm.trans hl.1))).elim
  | cons p l ih =>
    obtain ⟨s, perm, e⟩ := L.matchPrime (hl.2 p List.mem_cons_self) t ht.2
      (show p * product l = product t from hl.1.symm.trans ht.1)
    have rest : l.Perm s := ih (x := product l)
      ⟨rfl, fun q h => hl.2 q (List.mem_cons_of_mem p h)⟩
      ⟨e, fun q h => ht.2 q (perm.mem_iff.mpr (List.mem_cons_of_mem p h))⟩
    exact (List.Perm.cons p rest).trans perm.symm

/-- Existence and uniqueness up to permutation, including the empty
factorization for the unit. -/
theorem unique_factorization (x : M) :
    ∃ l, Factors x l ∧ ∀ t, Factors x t → l.Perm t := by
  obtain ⟨l, hl⟩ := L.existence x
  exact ⟨l, hl, fun _ ht => L.uniqueness hl ht⟩

theorem product_perm {l t : List M} (h : l.Perm t) : product l = product t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [product, ih]
  | swap x y l => simp only [product, ← L.assoc, L.comm y x]
  | trans _ _ h k => exact h.trans k

theorem combine {x y : M} {l t : List M} (h : Factors x l) (k : Factors y t) :
    Factors (x * y) (l ++ t) := by
  refine ⟨by rw [L.product_append, h.1, k.1], ?_⟩
  intro p hp
  exact (List.mem_append.mp hp).elim (h.2 p) (k.2 p)

/-- Removing identical prime occurrences gives cancellation. -/
theorem cancel {a b c : M} (e : c * a = c * b) : a = b := by
  obtain ⟨l, hl⟩ := L.existence a
  obtain ⟨t, ht⟩ := L.existence b
  obtain ⟨u, hu⟩ := L.existence c
  have h : (u ++ l).Perm (u ++ t) :=
    L.uniqueness (L.combine hu hl) (e.symm ▸ L.combine hu ht : Factors (c * a) (u ++ t))
  have strip (w : List M) : (w ++ l).Perm (w ++ t) → l.Perm t := by
    induction w with
    | nil => exact id
    | cons _ _ ih => exact fun g => ih (List.Perm.cons_inv g)
  exact hl.1.trans ((L.product_perm (strip u h)).trans ht.1.symm)

end Laws
end AsdUnique
