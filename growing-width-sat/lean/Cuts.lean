import Std
set_option warningAsError true

/-!
The recursive assignment sum in "Interpolation with recursive cuts".

A fixed offset, target and grid point give a list of factors, each a
function of a Boolean assignment. Use integer scores after multiplying
scores and band radii by a common denominator. The hypothesis `Local`
says that changing one bit farther than the band radius from a factor's
center leaves that factor unchanged, in every remaining block.

`traverse_eq_total` proves the whole recursion equal to exhaustive
summation, for any depth, free variable list and initial pinned values.
The coefficient laws are just those needed from the paper's truncated
polynomial arithmetic. The construction of the factors, interpolation,
band estimates and resource bounds lie outside this file.
-/
namespace RecursiveCuts

class Scalars (R : Type) extends Add R, Mul R, OfNat R 1 where
  add_assoc (x y z : R) : x + y + z = x + (y + z)
  add_comm (x y : R) : x + y = y + x
  mul_assoc (x y z : R) : x * y * z = x * (y * z)
  mul_comm (x y : R) : x * y = y * x
  one_mul (x : R) : 1 * x = x
  mul_add (x y z : R) : x * (y + z) = x * y + x * z

open Scalars

abbrev Assignment := Nat → Bool

def pin (x : Assignment) (j : Nat) (b : Bool) : Assignment :=
  fun i => if i = j then b else x i

theorem pin_swap {i j : Nat} (ne : i ≠ j) (x : Assignment) (b d : Bool) :
    pin (pin x i b) j d = pin (pin x j d) i b := by
  funext k
  by_cases e : k = i
  · subst k
    simp [pin, ne]
  · simp [pin, e]

variable {R : Type} [Scalars R]

/-- Sum over both values of a bit, leaving earlier pins in force. -/
def both (i : Nat) (f : Assignment → R) (x : Assignment) : R :=
  f (pin x i false) + f (pin x i true)

/-- Exhaustive enumeration. The caller lists each free bit once.
An unused bit is still summed, as in ordinary model counting. -/
def total : List Nat → (Assignment → R) → Assignment → R
  | [], f => f
  | i :: js, f => both i (total js f)

theorem both_swap {i j : Nat} (ne : i ≠ j) (f : Assignment → R) :
    both i (both j f) = both j (both i f) := by
  funext x
  simp only [both, pin_swap ne]
  have interchange (a b c d : R) : a + b + (c + d) = a + c + (b + d) := by
    rw [add_assoc, ← add_assoc b, add_comm b c, add_assoc c, ← add_assoc]
  exact interchange _ _ _ _

theorem both_total {i : Nat} (js : List Nat) (absent : i ∉ js)
    (f : Assignment → R) :
    both i (total js f) = total js (both i f) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons, not_or] at absent
    rw [total, total, both_swap absent.1, ih absent.2]

/-- Group the free variables by a test, independently of their input order. -/
theorem total_partition (p : Nat → Bool) (js : List Nat) (f : Assignment → R) :
    total js f =
      total (js.filter p) (total (js.filter (fun j => !(p j))) f) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    cases h : p j with
    | true => simp [List.filter, h, total, ih]
    | false =>
      have absent : j ∉ js.filter p := by simp [h]
      simp only [List.filter_cons, h, Bool.false_eq_true, if_false,
        Bool.not_false, if_true, total, ih, both_total _ absent]

def Ignores (f : Assignment → R) (j : Nat) : Prop :=
  ∀ x b, f (pin x j b) = f x

theorem total_ignores {j : Nat} {f : Assignment → R} (h : Ignores f j)
    (ks : List Nat) (absent : j ∉ ks) : Ignores (total ks f) j := by
  induction ks with
  | nil => exact h
  | cons k ks ih =>
    simp only [List.mem_cons, not_or] at absent
    intro x b
    simp only [total, both, pin_swap absent.1, ih absent.2 _ b]

theorem pull_left (is : List Nat) (f g : Assignment → R)
    (fixed : ∀ i ∈ is, Ignores f i) :
    total is (fun x => f x * g x) = fun x => f x * total is g x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have head := fixed i (by simp)
    have tail : ∀ j ∈ is, Ignores f j :=
      fun j hj => fixed j (List.mem_cons_of_mem _ hj)
    funext x
    simp only [total, both, ih tail, head _ _, mul_add]

theorem total_append (is js : List Nat) (f : Assignment → R) :
    total (is ++ js) f = total is (total js f) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append, total, ih]

/-- Two components may have different interiors. If their sums agree for
every setting of the remaining bits, either can be used in any exterior
that does not read their private bits. In particular take js = [] and g
equal to a previously computed summary. -/
theorem replace_component (rest is js : List Nat) (f g outside : Assignment → R)
    (same : total is f = total js g)
    (closed_f : ∀ i ∈ is, Ignores outside i)
    (closed_g : ∀ j ∈ js, Ignores outside j) :
    total (rest ++ is) (fun x => outside x * f x) =
      total (rest ++ js) (fun x => outside x * g x) := by
  rw [total_append, total_append, pull_left _ _ _ closed_f, pull_left _ _ _ closed_g, same]

/-- Once shared choices are fixed, the two independent sums multiply. -/
theorem separate (p : Nat → Bool) (js : List Nat) (f g : Assignment → R)
    (left : ∀ j ∈ js, p j = false → Ignores f j)
    (right : ∀ j ∈ js, p j = true → Ignores g j) (x : Assignment) :
    total js (fun y => f y * g y) x =
      total (js.filter p) f x * total (js.filter (fun j => !(p j))) g x := by
  let ks := js.filter (fun j => !(p j))
  have a : ∀ j ∈ ks, Ignores f j := by
    intro j hj
    obtain ⟨mem, side⟩ := List.mem_filter.mp hj
    exact left j mem (by simpa using side)
  have b : ∀ j ∈ js.filter p, Ignores (total ks g) j := by
    intro j hj
    obtain ⟨mem, side⟩ := List.mem_filter.mp hj
    exact total_ignores (right j mem side) ks (by simp [ks, side])
  have swap : (fun y => f y * total ks g y) = (fun y => total ks g y * f y) :=
    funext fun _ => mul_comm _ _
  rw [total_partition p js, pull_left ks f g a, swap, pull_left _ _ _ b, mul_comm]

/-- A product runs over occurrences, so equal factors may occur repeatedly. -/
def product (f : Nat → Assignment → R) : List Nat → Assignment → R
  | [], _ => 1
  | i :: is, x => f i x * product f is x

theorem product_partition (f : Nat → Assignment → R) (p : Nat → Bool)
    (is : List Nat) (x : Assignment) :
    product f is x =
      product f (is.filter p) x * product f (is.filter (fun i => !(p i))) x := by
  induction is with
  | nil => simp [product, one_mul]
  | cons i is ih =>
    cases h : p i with
    | true => simp [List.filter, h, product, ih, mul_assoc]
    | false =>
      simp [List.filter, h, product, ih]
      rw [← mul_assoc, mul_comm (f i x), mul_assoc]

theorem product_ignores (f : Nat → Assignment → R) (is : List Nat) (j : Nat)
    (fixed : ∀ i ∈ is, Ignores (f i) j) : Ignores (product f is) j := by
  induction is with
  | nil => intro x b; rfl
  | cons i is ih =>
    intro x b
    have head := fixed i (by simp)
    have tail : ∀ k ∈ is, Ignores (f k) j :=
      fun k hk => fixed k (List.mem_cons_of_mem _ hk)
    simp only [product, head x b, ih tail x b]

structure Block where
  score : Nat → Int
  center : Nat → Int
  radius : Nat

def Block.shared (c : Block) (j : Nat) : Bool :=
  decide (-(c.radius : Int) ≤ c.score j ∧ c.score j ≤ (c.radius : Int))

def Block.plusBit (c : Block) (j : Nat) : Bool := decide (0 ≤ c.score j)

/-- Send a center tied at zero to the plus side. -/
def Block.plusFactor (c : Block) (i : Nat) : Bool := decide (0 ≤ c.center i)

/-- Assignment reads outside the allowed score difference have already
been eliminated at this stage of the paper. -/
def Local (cs : List Block) (f : Nat → Assignment → R) (is : List Nat) : Prop :=
  ∀ c ∈ cs, ∀ i ∈ is, ∀ j,
    (c.score j < c.center i - (c.radius : Int) ∨
     c.center i + (c.radius : Int) < c.score j) → Ignores (f i) j

theorem opposite_far (c : Block) (i j : Nat) (deep : c.shared j = false)
    (opp : c.plusFactor i ≠ c.plusBit j) :
    c.score j < c.center i - (c.radius : Int) ∨
    c.center i + (c.radius : Int) < c.score j := by
  simp only [Block.shared, decide_eq_false_iff_not] at deep
  by_cases a : 0 ≤ c.center i <;> by_cases b : 0 ≤ c.score j
  all_goals simp [Block.plusFactor, Block.plusBit, a, b] at opp
  all_goals omega

def remaining (c : Block) (js : List Nat) : List Nat :=
  js.filter (fun j => !(c.shared j))

/-- The two child calls see the very same values on the shared band.
The product for a pinned bit follows its center just like any other factor. -/
def traverse (f : Nat → Assignment → R) :
    List Block → List Nat → List Nat → Assignment → R
  | [], is, js => total js (product f is)
  | c :: cs, is, js =>
    total (js.filter c.shared) fun x =>
      traverse f cs (is.filter c.plusFactor) ((remaining c js).filter c.plusBit) x *
      traverse f cs (is.filter (fun i => !(c.plusFactor i)))
        ((remaining c js).filter (fun j => !(c.plusBit j))) x

theorem outside_ignores {c : Block} {cs : List Block}
    {f : Nat → Assignment → R} {is : List Nat} (ok : Local (c :: cs) f is)
    (keep : Nat → Bool) (j : Nat) (deep : c.shared j = false)
    (opp : ∀ i, keep i = true → c.plusFactor i ≠ c.plusBit j) :
    Ignores (product f (is.filter keep)) j := by
  apply product_ignores
  intro i hi
  obtain ⟨mem, side⟩ := List.mem_filter.mp hi
  exact ok c (by simp) i mem j (opposite_far c i j deep (opp i side))

/-- Correctness at arbitrary recursion depth, including repeated factors,
empty children, unused variables and arbitrary values pinned by ancestors. -/
theorem traverse_eq_total (f : Nat → Assignment → R) (cs : List Block)
    (is js : List Nat) (ok : Local cs f is) :
    traverse f cs is js = total js (product f is) := by
  induction cs generalizing is js with
  | nil => rfl
  | cons c cs ih =>
    have child (p : Nat → Bool) : Local cs f (is.filter p) := by
      intro d hd i hi
      exact ok d (List.mem_cons_of_mem _ hd) i (List.mem_filter.mp hi).1
    let pos := product f (is.filter c.plusFactor)
    let neg := product f (is.filter (fun i => !(c.plusFactor i)))
    have mul : product f is = fun x => pos x * neg x :=
      funext (product_partition f c.plusFactor is)
    have deep (j : Nat) (hj : j ∈ remaining c js) : c.shared j = false := by
      simpa using (List.mem_filter.mp hj).2
    have left : ∀ j ∈ remaining c js, c.plusBit j = false → Ignores pos j := by
      intro j hj side
      exact outside_ignores ok _ j (deep j hj) (by intro i hi; simp [hi, side])
    have right : ∀ j ∈ remaining c js, c.plusBit j = true → Ignores neg j := by
      intro j hj side
      refine outside_ignores ok _ j (deep j hj) ?_
      intro i hi
      have h : c.plusFactor i = false := by simpa using hi
      simp [h, side]
    rw [traverse, total_partition c.shared js, mul]
    apply congrArg (total (js.filter c.shared))
    funext x
    rw [ih _ _ (child _), ih _ _ (child _)]
    exact (separate c.plusBit (remaining c js) pos neg left right x).symm

end RecursiveCuts

#print axioms RecursiveCuts.replace_component
#print axioms RecursiveCuts.traverse_eq_total
