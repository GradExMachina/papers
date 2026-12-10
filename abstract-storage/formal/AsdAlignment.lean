import Std

/-! Common refinement of two binary direct products of a poset with bottom.
No finiteness, lattice, or choice assumption is needed. -/

namespace AsdAxes

structure Poset where
  Pt : Type
  le : Pt → Pt → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  anti : ∀ {x y}, le x y → le y x → x = y
  bot : Pt
  least : ∀ x, le bot x

/-- A specified isomorphism from P to the ordered product A × B. -/
structure Split (P A B : Poset) where
  fst : P.Pt → A.Pt
  snd : P.Pt → B.Pt
  pair : A.Pt → B.Pt → P.Pt
  fst_pair : ∀ a b, fst (pair a b) = a
  snd_pair : ∀ a b, snd (pair a b) = b
  pair_proj : ∀ x, pair (fst x) (snd x) = x
  order : ∀ x y, P.le x y ↔ A.le (fst x) (fst y) ∧ B.le (snd x) (snd y)

/-- Projection to a lower set, returning its greatest member below the input. -/
structure Axis (P : Poset) where
  get : P.Pt → P.Pt
  below : ∀ x, P.le (get x) x
  down : ∀ {x y}, P.le y (get x) → get y = y
  greatest : ∀ {x y}, get y = y → P.le y x → P.le y (get x)

variable {P A B C D : Poset}

theorem Axis.fixed (a : Axis P) (x : P.Pt) : a.get (a.get x) = a.get x :=
  a.down (P.refl _)

theorem Axis.lower (a : Axis P) {x y} (hx : a.get x = x) (h : P.le y x) : a.get y = y :=
  a.down (x := x) (hx.symm ▸ h : P.le y (a.get x))

/-- Each composite gives the greatest common fixed point below x. -/
theorem Axis.commute (a b : Axis P) (x : P.Pt) : a.get (b.get x) = b.get (a.get x) := by
  apply P.anti
  · exact b.greatest (b.down (a.below _))
      (a.greatest (a.fixed _) (P.trans (a.below _) (b.below _)))
  · exact a.greatest (a.down (b.below _))
      (b.greatest (b.fixed _) (P.trans (b.below _) (a.below _)))

namespace Split

def flip (s : Split P A B) : Split P B A where
  fst := s.snd
  snd := s.fst
  pair b a := s.pair a b
  fst_pair b a := s.snd_pair a b
  snd_pair b a := s.fst_pair a b
  pair_proj := s.pair_proj
  order x y := (s.order x y).trans and_comm

theorem pair_order (s : Split P A B) (a b c d) :
    P.le (s.pair a b) (s.pair c d) ↔ A.le a c ∧ B.le b d := by
  have h := s.order (s.pair a b) (s.pair c d)
  rw [s.fst_pair, s.fst_pair, s.snd_pair, s.snd_pair] at h
  exact h

def left (s : Split P A B) : Axis P where
  get x := s.pair (s.fst x) B.bot
  below x := by
    apply (s.order _ _).mpr
    rw [s.fst_pair, s.snd_pair]
    exact ⟨A.refl _, B.least _⟩
  down := by
    intro x y h
    have e := (s.order _ _).mp h
    rw [s.snd_pair] at e
    have hy := B.anti e.2 (B.least _)
    rw [← hy, s.pair_proj]
  greatest := by
    intro x y hy h
    have e := (s.order _ _).mp h
    rw [← hy]
    apply (s.pair_order _ _ _ _).mpr
    exact ⟨e.1, B.refl _⟩

def right (s : Split P A B) := s.flip.left

theorem left_order (s : Split P A B) (x y) :
    P.le (s.left.get x) (s.left.get y) ↔ A.le (s.fst x) (s.fst y) := by
  change P.le (s.pair _ _) (s.pair _ _) ↔ _
  exact (s.pair_order _ _ _ _).trans ⟨And.left, fun h => ⟨h, B.refl _⟩⟩

theorem axes_order (s : Split P A B) (x y) :
    P.le x y ↔ P.le (s.left.get x) (s.left.get y) ∧ P.le (s.right.get x) (s.right.get y) :=
  (s.order x y).trans (and_congr (s.left_order x y).symm (s.flip.left_order x y).symm)

/-- Join the embedded left coordinate of x and right coordinate of y. -/
def mix (s : Split P A B) (x y : P.Pt) := s.pair (s.fst x) (s.snd y)

theorem left_mix (s : Split P A B) (x y) : s.left.get (s.mix x y) = s.left.get x := by
  change s.pair (s.fst (s.pair _ _)) _ = _
  rw [s.fst_pair]
  rfl

theorem right_mix (s : Split P A B) (x y) : s.right.get (s.mix x y) = s.right.get y :=
  s.flip.left_mix y x

/-- If x and y lie on another axis, so does their splice. The splice is
the least upper bound of the two projections, which are below x and y. -/
theorem mix_fixed (s : Split P A B) (a : Axis P) {x y}
    (hx : a.get x = x) (hy : a.get y = y) : a.get (s.mix x y) = s.mix x y := by
  let z := s.mix x y
  have hl : a.get (s.left.get z) = s.left.get z := by
    rw [show s.left.get z = s.left.get x from s.left_mix x y]
    exact a.lower hx (s.left.below _)
  have hr : a.get (s.right.get z) = s.right.get z := by
    rw [show s.right.get z = s.right.get y from s.right_mix x y]
    exact a.lower hy (s.right.below _)
  apply P.anti (a.below z)
  apply (s.axes_order z (a.get z)).mpr
  rw [s.left.commute a, s.right.commute a, hl, hr]
  exact ⟨P.refl _, P.refl _⟩

end Split

/-- The subposet where the two axes intersect. -/
def cell (a b : Axis P) : Poset where
  Pt := {x : P.Pt // a.get x = x ∧ b.get x = x}
  le x y := P.le x.val y.val
  refl _ := P.refl _
  trans h k := P.trans h k
  anti h k := Subtype.ext (P.anti h k)
  bot := ⟨P.bot, a.down (x := P.bot) (P.least _), b.down (x := P.bot) (P.least _)⟩
  least _ := P.least _

def project (a b : Axis P) (x : P.Pt) : (cell a b).Pt :=
  ⟨b.get (a.get x), a.down (b.below _), b.fixed _⟩

namespace Split

abbrev Grid (s : Split P A B) (t : Split P C D) :=
  ((cell s.left t.left).Pt × (cell s.left t.right).Pt) ×
  ((cell s.right t.left).Pt × (cell s.right t.right).Pt)

/-- The four cell coordinates, grouped by the first splitting. -/
def refine (s : Split P A B) (t : Split P C D) (x : P.Pt) : s.Grid t :=
  ((project s.left t.left x, project s.left t.right x),
   (project s.right t.left x, project s.right t.right x))

def restore (s : Split P A B) (t : Split P C D) (g : s.Grid t) : P.Pt :=
  s.mix (t.mix g.1.1.val g.1.2.val) (t.mix g.2.1.val g.2.2.val)

/-- Both row orders and both column orders are precisely the original ones. -/
theorem row_left (s : Split P A B) (t : Split P C D) (x y : P.Pt) :
    A.le (s.fst x) (s.fst y) ↔
      (cell s.left t.left).le (s.refine t x).1.1 (s.refine t y).1.1 ∧
      (cell s.left t.right).le (s.refine t x).1.2 (s.refine t y).1.2 :=
  (s.left_order x y).symm.trans (t.axes_order _ _)

theorem row_right (s : Split P A B) (t : Split P C D) (x y : P.Pt) :
    B.le (s.snd x) (s.snd y) ↔
      (cell s.right t.left).le (s.refine t x).2.1 (s.refine t y).2.1 ∧
      (cell s.right t.right).le (s.refine t x).2.2 (s.refine t y).2.2 :=
  s.flip.row_left t x y

theorem col_left (s : Split P A B) (t : Split P C D) (x y : P.Pt) :
    C.le (t.fst x) (t.fst y) ↔
      (cell s.left t.left).le (s.refine t x).1.1 (s.refine t y).1.1 ∧
      (cell s.right t.left).le (s.refine t x).2.1 (s.refine t y).2.1 := by
  change _ ↔ P.le (t.left.get (s.left.get x)) (t.left.get (s.left.get y)) ∧
    P.le (t.left.get (s.right.get x)) (t.left.get (s.right.get y))
  rw [t.left.commute s.left, t.left.commute s.left, t.left.commute s.right, t.left.commute s.right]
  exact (t.left_order x y).symm.trans (s.axes_order _ _)

theorem col_right (s : Split P A B) (t : Split P C D) (x y : P.Pt) :
    D.le (t.snd x) (t.snd y) ↔
      (cell s.left t.right).le (s.refine t x).1.2 (s.refine t y).1.2 ∧
      (cell s.right t.right).le (s.refine t x).2.2 (s.refine t y).2.2 :=
  s.col_left t.flip x y

def gridLE (s : Split P A B) (t : Split P C D) (x y : s.Grid t) : Prop :=
  ((cell s.left t.left).le x.1.1 y.1.1 ∧ (cell s.left t.right).le x.1.2 y.1.2) ∧
  ((cell s.right t.left).le x.2.1 y.2.1 ∧ (cell s.right t.right).le x.2.2 y.2.2)

theorem refine_order (s : Split P A B) (t : Split P C D) (x y : P.Pt) :
    P.le x y ↔ s.gridLE t (s.refine t x) (s.refine t y) :=
  (s.order x y).trans (and_congr (s.row_left t x y) (s.row_right t x y))

theorem mix_axes (s : Split P A B) (x : P.Pt) :
    s.mix (s.left.get x) (s.right.get x) = x := by
  change s.pair (s.fst (s.pair _ _)) (s.snd (s.pair _ _)) = _
  rw [s.fst_pair, s.snd_pair]
  exact s.pair_proj x

theorem restore_refine (s : Split P A B) (t : Split P C D) (x : P.Pt) :
    s.restore t (s.refine t x) = x := by
  change s.mix (t.mix (t.left.get (s.left.get x)) (t.right.get (s.left.get x)))
    (t.mix (t.left.get (s.right.get x)) (t.right.get (s.right.get x))) = x
  rw [t.mix_axes, t.mix_axes, s.mix_axes]

private theorem recover_row (t : Split P C D) (a : Axis P)
    (u : (cell a t.left).Pt) (v : (cell a t.right).Pt)
    {z : P.Pt} (hz : a.get z = t.mix u.val v.val) :
    (project a t.left z, project a t.right z) = (u, v) := by
  apply Prod.ext
  · apply Subtype.ext
    change t.left.get (a.get z) = u.val
    rw [hz, t.left_mix, u.property.2]
  · apply Subtype.ext
    change t.right.get (a.get z) = v.val
    rw [hz, t.right_mix, v.property.2]

theorem refine_restore (s : Split P A B) (t : Split P C D) (g : s.Grid t) :
    s.refine t (s.restore t g) = g := by
  apply Prod.ext
  · apply recover_row t s.left g.1.1 g.1.2
    rw [restore, s.left_mix]
    exact t.mix_fixed _ g.1.1.property.1 g.1.2.property.1
  · apply recover_row t s.right g.2.1 g.2.2
    rw [restore, s.right_mix]
    exact t.mix_fixed _ g.2.1.property.1 g.2.2.property.1

theorem refine_bijective (s : Split P A B) (t : Split P C D) :
    (∀ x y, s.refine t x = s.refine t y → x = y) ∧
    (∀ g, ∃ x, s.refine t x = g) := by
  refine ⟨?_, fun g => ⟨s.restore t g, s.refine_restore t g⟩⟩
  intro x y h
  exact (s.restore_refine t x).symm.trans
    ((congrArg (s.restore t) h).trans (s.restore_refine t y))

end Split

end AsdAxes

/-! Query alignment once the agreement poset has been aligned.

The four argument types are the cells of a common witness grid. The
distinguished point is the bottom witness, which agrees on every query.
The two mix operations take the first row (or column) of one query and
the second of another. Their membership laws follow directly from the
product laws for agreement sets by substituting the bottom witness in
the omitted coordinates. No cardinality or nondegeneracy is required.
-/

namespace AsdQueries

structure Profiles (Q A B C D : Type) where
  a₀ : A
  b₀ : B
  c₀ : C
  d₀ : D
  mem : Q → A → B → C → D → Prop
  bottom : ∀ q, mem q a₀ b₀ c₀ d₀
  separate : ∀ x y, (∀ a b c d, mem x a b c d ↔ mem y a b c d) → x = y
  row : Q → Q → Q
  col : Q → Q → Q
  row_self : ∀ x, row x x = x
  col_self : ∀ x, col x x = x
  row_mem : ∀ x y a b c d, mem (row x y) a b c d ↔
    mem x a b c₀ d₀ ∧ mem y a₀ b₀ c d
  col_mem : ∀ x y a b c d, mem (col x y) a b c d ↔
    mem x a b₀ c d₀ ∧ mem y a₀ b c₀ d

namespace Profiles

variable {Q A B C D : Type} (p : Profiles Q A B C D)

/-- The four coordinates of a query, compared by pointwise agreement. -/
def e11 (x y : Q) := ∀ a, p.mem x a p.b₀ p.c₀ p.d₀ ↔ p.mem y a p.b₀ p.c₀ p.d₀
def e12 (x y : Q) := ∀ b, p.mem x p.a₀ b p.c₀ p.d₀ ↔ p.mem y p.a₀ b p.c₀ p.d₀
def e21 (x y : Q) := ∀ c, p.mem x p.a₀ p.b₀ c p.d₀ ↔ p.mem y p.a₀ p.b₀ c p.d₀
def e22 (x y : Q) := ∀ d, p.mem x p.a₀ p.b₀ p.c₀ d ↔ p.mem y p.a₀ p.b₀ p.c₀ d

theorem rectangle (x : Q) (a b c d) :
    p.mem x a b c d ↔
    (p.mem x a p.b₀ p.c₀ p.d₀ ∧ p.mem x p.a₀ b p.c₀ p.d₀) ∧
    (p.mem x p.a₀ p.b₀ c p.d₀ ∧ p.mem x p.a₀ p.b₀ p.c₀ d) := by
  have h := p.row_mem x x a b c d
  have k := p.col_mem x x a b p.c₀ p.d₀
  have l := p.col_mem x x p.a₀ p.b₀ c d
  rw [p.row_self] at h
  rw [p.col_self] at k l
  exact h.trans (and_congr k l)

theorem injective {x y : Q} (a : p.e11 x y) (b : p.e12 x y)
    (c : p.e21 x y) (d : p.e22 x y) : x = y := by
  apply p.separate
  intro i j k l
  exact (p.rectangle x i j k l).trans
    ((and_congr (and_congr (a i) (b j)) (and_congr (c k) (d l))).trans
      (p.rectangle y i j k l).symm)

private theorem takeL {M N : Prop} (n : N) : (M ∧ N) ↔ M :=
  ⟨And.left, fun m => ⟨m,n⟩⟩

private theorem takeR {M N : Prop} (m : M) : (M ∧ N) ↔ N :=
  ⟨And.right, fun n => ⟨m,n⟩⟩

theorem row_cells (x y : Q) :
    p.e11 (p.row x y) x ∧ p.e12 (p.row x y) x ∧
    p.e21 (p.row x y) y ∧ p.e22 (p.row x y) y :=
  ⟨fun _ => (p.row_mem _ _ _ _ _ _).trans (takeL (p.bottom y)),
   fun _ => (p.row_mem _ _ _ _ _ _).trans (takeL (p.bottom y)),
   fun _ => (p.row_mem _ _ _ _ _ _).trans (takeR (p.bottom x)),
   fun _ => (p.row_mem _ _ _ _ _ _).trans (takeR (p.bottom x))⟩

theorem col_cells (x y : Q) :
    p.e11 (p.col x y) x ∧ p.e12 (p.col x y) y ∧
    p.e21 (p.col x y) x ∧ p.e22 (p.col x y) y :=
  ⟨fun _ => (p.col_mem _ _ _ _ _ _).trans (takeL (p.bottom y)),
   fun _ => (p.col_mem _ _ _ _ _ _).trans (takeR (p.bottom x)),
   fun _ => (p.col_mem _ _ _ _ _ _).trans (takeL (p.bottom y)),
   fun _ => (p.col_mem _ _ _ _ _ _).trans (takeR (p.bottom x))⟩

/-- Every combination of four realized cell values is realized by a query. -/
theorem surjective (a b c d : Q) :
    ∃ x, p.e11 x a ∧ p.e12 x b ∧ p.e21 x c ∧ p.e22 x d := by
  have u := p.col_cells a b
  have v := p.col_cells c d
  have w := p.row_cells (p.col a b) (p.col c d)
  exact ⟨p.row (p.col a b) (p.col c d),
    fun i => (w.1 i).trans (u.1 i),
    fun j => (w.2.1 j).trans (u.2.1 j),
    fun k => (w.2.2.1 k).trans (v.2.2.1 k),
    fun l => (w.2.2.2 l).trans (v.2.2.2 l)⟩

/-- In a product, replacing the first coordinate of y by that of x
leaves y unchanged exactly when the two first coordinates coincide.
The next four lemmas identify each original coordinate in the new grid. -/
theorem same_top (x y : Q) : p.row x y = y ↔ p.e11 x y ∧ p.e12 x y := by
  have h := p.row_cells x y
  constructor
  · intro e
    rw [e] at h
    exact ⟨fun i => (h.1 i).symm, fun j => (h.2.1 j).symm⟩
  · intro e
    exact p.injective (fun i => (h.1 i).trans (e.1 i))
      (fun j => (h.2.1 j).trans (e.2 j)) h.2.2.1 h.2.2.2

theorem same_bottom (x y : Q) : p.row x y = x ↔ p.e21 x y ∧ p.e22 x y := by
  have h := p.row_cells x y
  constructor
  · intro e
    rw [e] at h
    exact h.2.2
  · intro e
    exact p.injective h.1 h.2.1 (fun i => (h.2.2.1 i).trans (e.1 i).symm)
      (fun j => (h.2.2.2 j).trans (e.2 j).symm)

theorem same_left (x y : Q) : p.col x y = y ↔ p.e11 x y ∧ p.e21 x y := by
  have h := p.col_cells x y
  constructor
  · intro e
    rw [e] at h
    exact ⟨fun i => (h.1 i).symm, fun j => (h.2.2.1 j).symm⟩
  · intro e
    exact p.injective (fun i => (h.1 i).trans (e.1 i)) h.2.1
      (fun j => (h.2.2.1 j).trans (e.2 j)) h.2.2.2

theorem same_right (x y : Q) : p.col x y = x ↔ p.e12 x y ∧ p.e22 x y := by
  have h := p.col_cells x y
  constructor
  · intro e
    rw [e] at h
    exact ⟨h.2.1, h.2.2.2⟩
  · intro e
    exact p.injective h.1 (fun i => (h.2.1 i).trans (e.1 i).symm)
      h.2.2.1 (fun j => (h.2.2.2 j).trans (e.2 j).symm)

end Profiles
end AsdQueries

/-! Query alignment for actual device products. Only reflexivity of each
agreement relation and distinctness of the queries are needed here. -/

namespace AsdWitness
open AsdAxes

structure Device where
  X : Type
  Q : Type
  x₀ : X
  q₀ : Q
  agrees : Q → X → X → Prop
  refl : ∀ q x, agrees q x x
  distinct : ∀ q r, (∀ x y, agrees q x y ↔ agrees r x y) → q = r

/-- Nonempty agreement profiles, ordered by reverse inclusion. -/
def witness (D : Device) : Poset where
  Pt := {w : D.Q → Prop // (∃ x y, ∀ q, w q ↔ D.agrees q x y) ∧ ∃ q, w q}
  le u v := ∀ q, v.val q → u.val q
  refl _ _ h := h
  trans h k q e := h q (k q e)
  anti := by
    intro u v h k
    exact Subtype.ext (funext fun q => propext ⟨k q, h q⟩)
  bot := ⟨fun _ => True, ⟨D.x₀, D.x₀, fun q => ⟨fun _ => D.refl q _, fun _ => trivial⟩⟩,
    D.q₀, trivial⟩
  least _ _ _ := trivial

variable {P A B C D : Device}

theorem separated (q r : P.Q) (h : ∀ w : (witness P).Pt, w.val q ↔ w.val r) : q = r := by
  apply P.distinct
  intro x y
  let f := fun t => P.agrees t x y
  have hf : ∀ t, f t ↔ P.agrees t x y := fun _ => Iff.rfl
  exact ⟨fun e => (h ⟨f, ⟨x, y, hf⟩, q, e⟩).mp e,
         fun e => (h ⟨f, ⟨x, y, hf⟩, r, e⟩).mpr e⟩

structure Coords (S L R : Type) where
  l : S → L
  r : S → R
  pair : L → R → S
  lp : ∀ a b, l (pair a b) = a
  rp : ∀ a b, r (pair a b) = b
  proj : ∀ x, pair (l x) (r x) = x

def Coords.flip {S L R} (c : Coords S L R) : Coords S R L :=
  ⟨c.r, c.l, fun b a => c.pair a b, fun b a => c.rp a b, fun b a => c.lp a b, c.proj⟩

structure Product (P A B : Device) where
  x : Coords P.X A.X B.X
  q : Coords P.Q A.Q B.Q
  factor : ∀ t u v, P.agrees t u v ↔
    A.agrees (q.l t) (x.l u) (x.l v) ∧ B.agrees (q.r t) (x.r u) (x.r v)

namespace Product

def flip (s : Product P A B) : Product P B A :=
  ⟨s.x.flip, s.q.flip, fun t u v => (s.factor t u v).trans and_comm⟩

theorem pair_agrees (s : Product P A B) (a b u v) :
    P.agrees (s.q.pair a b) u v ↔
    A.agrees a (s.x.l u) (s.x.l v) ∧ B.agrees b (s.x.r u) (s.x.r v) := by
  have e := s.factor (s.q.pair a b) u v
  rw [s.q.lp, s.q.rp] at e
  exact e

theorem project_spec (s : Product P A B) (w : (witness P).Pt) {u v}
    (h : ∀ t, w.val t ↔ P.agrees t u v) (a) :
    (∃ b, w.val (s.q.pair a b)) ↔ A.agrees a (s.x.l u) (s.x.l v) := by
  constructor
  · rintro ⟨b,e⟩
    exact ((s.pair_agrees _ _ _ _).mp ((h _).mp e)).1
  · intro e
    obtain ⟨r,k⟩ := w.property.2
    exact ⟨s.q.r r, (h _).mpr ((s.pair_agrees _ _ _ _).mpr
      ⟨e, ((s.factor _ _ _).mp ((h _).mp k)).2⟩)⟩

def first (s : Product P A B) (w : (witness P).Pt) : (witness A).Pt :=
  ⟨fun a => ∃ b, w.val (s.q.pair a b), by
    obtain ⟨u,v,h⟩ := w.property.1
    obtain ⟨r,k⟩ := w.property.2
    exact ⟨⟨_,_,s.project_spec w h⟩, s.q.l r, s.q.r r, by rw [s.q.proj]; exact k⟩⟩

def pair (s : Product P A B) (a : (witness A).Pt) (b : (witness B).Pt) : (witness P).Pt :=
  ⟨fun t => a.val (s.q.l t) ∧ b.val (s.q.r t), by
    obtain ⟨i,j,h⟩ := a.property.1
    obtain ⟨k,l,g⟩ := b.property.1
    obtain ⟨m,e⟩ := a.property.2
    obtain ⟨n,f⟩ := b.property.2
    refine ⟨⟨s.x.pair i k, s.x.pair j l, ?_⟩, s.q.pair m n, ?_⟩
    · intro t
      have z := s.factor t (s.x.pair i k) (s.x.pair j l)
      rw [s.x.lp, s.x.lp, s.x.rp, s.x.rp] at z
      exact (and_congr (h _) (g _)).trans z.symm
    · dsimp only
      rw [s.q.lp, s.q.rp]
      exact ⟨e,f⟩⟩

theorem pair_mem (s : Product P A B) (a : (witness A).Pt) (b : (witness B).Pt) (i j) :
    (s.pair a b).val (s.q.pair i j) ↔ a.val i ∧ b.val j := by
  change (a.val (s.q.l _) ∧ b.val (s.q.r _)) ↔ _
  rw [s.q.lp,s.q.rp]

theorem first_pair (s : Product P A B) (a b) : s.first (s.pair a b) = a := by
  apply Subtype.ext
  funext i
  apply propext
  constructor
  · rintro ⟨j,h⟩
    exact ((s.pair_mem _ _ _ _).mp h).1
  · intro h
    obtain ⟨j,g⟩ := b.property.2
    exact ⟨j,(s.pair_mem _ _ _ _).mpr ⟨h,g⟩⟩

theorem second_pair (s : Product P A B) (a b) : s.flip.first (s.pair a b) = b := by
  apply Subtype.ext
  funext j
  apply propext
  constructor
  · rintro ⟨i,h⟩
    exact ((s.pair_mem _ _ _ _).mp h).2
  · intro h
    obtain ⟨i,g⟩ := a.property.2
    exact ⟨i,(s.pair_mem _ _ _ _).mpr ⟨g,h⟩⟩

theorem rectangle (s : Product P A B) (w : (witness P).Pt) (t) :
    w.val t ↔ (s.first w).val (s.q.l t) ∧ (s.flip.first w).val (s.q.r t) := by
  obtain ⟨u,v,h⟩ := w.property.1
  exact ((h t).trans (s.factor t u v)).trans
    (and_congr (s.project_spec w h _).symm (s.flip.project_spec w h _).symm)

def split (s : Product P A B) : Split (witness P) (witness A) (witness B) where
  fst := s.first
  snd := s.flip.first
  pair := s.pair
  fst_pair := s.first_pair
  snd_pair := s.second_pair
  pair_proj w := Subtype.ext (funext fun t => propext (s.rectangle w t).symm)
  order u v := by
    constructor
    · intro h
      constructor
      · rintro i ⟨j,e⟩
        exact ⟨j,h _ e⟩
      · rintro j ⟨i,e⟩
        exact ⟨i,h _ e⟩
    · rintro ⟨h,g⟩ t e
      have f := (s.rectangle v t).mp e
      exact (s.rectangle u t).mpr ⟨h _ f.1,g _ f.2⟩

def mix (s : Product P A B) (x y) := s.q.pair (s.q.l x) (s.q.r y)

theorem left_mem (s : Product P A B) {w : (witness P).Pt}
    (h : s.split.left.get w = w) (x y) : w.val (s.mix x y) ↔ w.val x := by
  rw [← h]
  change ((s.first w).val (s.q.l (s.mix x y)) ∧ True) ↔ ((s.first w).val (s.q.l x) ∧ True)
  rw [mix,s.q.lp]

theorem right_mem (s : Product P A B) {w : (witness P).Pt}
    (h : s.split.right.get w = w) (x y) : w.val (s.mix x y) ↔ w.val y := by
  rw [← h]
  change (True ∧ (s.flip.first w).val (s.q.r (s.mix x y))) ↔
    (True ∧ (s.flip.first w).val (s.q.r y))
  rw [mix,s.q.rp]

theorem axis_mem (s : Product P A B) (w : (witness P).Pt) (q) :
    w.val q ↔ (s.split.left.get w).val q ∧ (s.split.right.get w).val q := by
  change _ ↔ ((s.first w).val (s.q.l q) ∧ True) ∧ (True ∧ (s.flip.first w).val (s.q.r q))
  exact (s.rectangle w q).trans
    ⟨fun h => ⟨⟨h.1,trivial⟩,trivial,h.2⟩,fun h => ⟨h.1.1,h.2.2⟩⟩

private theorem trimRow {a b c d : Prop} :
    ((a ∧ b) ∧ (c ∧ d)) ↔ (((a ∧ b) ∧ (True ∧ True)) ∧ ((True ∧ True) ∧ (c ∧ d))) :=
  ⟨fun h => ⟨⟨h.1,trivial,trivial⟩,⟨trivial,trivial⟩,h.2⟩, fun h => ⟨h.1.1,h.2.2⟩⟩

private theorem trimCol {a b c d : Prop} :
    ((a ∧ b) ∧ (c ∧ d)) ↔ (((a ∧ True) ∧ (c ∧ True)) ∧ ((True ∧ b) ∧ (True ∧ d))) :=
  ⟨fun h => ⟨⟨⟨h.1.1,trivial⟩,h.2.1,trivial⟩,⟨trivial,h.1.2⟩,trivial,h.2.2⟩,
   fun h => ⟨⟨h.1.1.1,h.2.1.2⟩,h.1.2.1,h.2.2.2⟩⟩

/-- Each cell carries an actual agreement witness. Membership on a grid is
the conjunction of membership on the four individual witnesses. -/
def profiles (s : Product P A B) (t : Product P C D) :
    AsdQueries.Profiles P.Q
      (cell s.split.left t.split.left).Pt (cell s.split.left t.split.right).Pt
      (cell s.split.right t.split.left).Pt (cell s.split.right t.split.right).Pt where
  a₀ := (cell _ _).bot
  b₀ := (cell _ _).bot
  c₀ := (cell _ _).bot
  d₀ := (cell _ _).bot
  mem q a b c d := (a.val.val q ∧ b.val.val q) ∧ (c.val.val q ∧ d.val.val q)
  bottom _ := ⟨⟨trivial,trivial⟩,trivial,trivial⟩
  separate := by
    intro x y h
    apply separated
    intro w
    have e := h (project s.split.left t.split.left w) (project s.split.left t.split.right w)
      (project s.split.right t.split.left w) (project s.split.right t.split.right w)
    have f (q) := (s.axis_mem w q).trans
      (and_congr (t.axis_mem (s.split.left.get w) q) (t.axis_mem (s.split.right.get w) q))
    exact (f x).trans (e.trans (f y).symm)
  row := s.mix
  col := t.mix
  row_self := s.q.proj
  col_self := t.q.proj
  row_mem := by
    intro x y a b c d
    exact (and_congr
      (and_congr (s.left_mem a.property.1 x y) (s.left_mem b.property.1 x y))
      (and_congr (s.right_mem c.property.1 x y) (s.right_mem d.property.1 x y))).trans trimRow
  col_mem := by
    intro x y a b c d
    exact (and_congr
      (and_congr (t.left_mem a.property.2 x y) (t.right_mem b.property.2 x y))
      (and_congr (t.left_mem c.property.2 x y) (t.right_mem d.property.2 x y))).trans trimCol

theorem same_left (s : Product P A B) (x y) : s.q.l x = s.q.l y ↔ s.mix x y = y := by
  constructor
  · intro h
    rw [mix,h,s.q.proj]
  · intro h
    exact (s.q.lp _ _).symm.trans (congrArg s.q.l h)

theorem same_right (s : Product P A B) (x y) : s.q.r x = s.q.r y ↔ s.mix x y = x := by
  constructor
  · intro h
    rw [mix,← h,s.q.proj]
  · intro h
    exact ((s.q.rp _ _).symm.trans (congrArg s.q.r h)).symm

/-- Every query is uniquely determined by the four cell profiles, all
combinations of realized profiles occur, and both original coordinate
systems agree exactly with their corresponding rows or columns. -/
theorem query_alignment (s : Product P A B) (t : Product P C D) :
    let p := s.profiles t
    (∀ x y, p.e11 x y → p.e12 x y → p.e21 x y → p.e22 x y → x = y) ∧
    (∀ a b c d, ∃ x, p.e11 x a ∧ p.e12 x b ∧ p.e21 x c ∧ p.e22 x d) ∧
    (∀ x y, s.q.l x = s.q.l y ↔ p.e11 x y ∧ p.e12 x y) ∧
    (∀ x y, s.q.r x = s.q.r y ↔ p.e21 x y ∧ p.e22 x y) ∧
    (∀ x y, t.q.l x = t.q.l y ↔ p.e11 x y ∧ p.e21 x y) ∧
    (∀ x y, t.q.r x = t.q.r y ↔ p.e12 x y ∧ p.e22 x y) := by
  let p := s.profiles t
  exact ⟨fun _ _ => p.injective, p.surjective,
    fun x y => (s.same_left x y).trans (p.same_top x y),
    fun x y => (s.same_right x y).trans (p.same_bottom x y),
    fun x y => (t.same_left x y).trans (p.same_left x y),
    fun x y => (t.same_right x y).trans (p.same_right x y)⟩

end Product
end AsdWitness

/-! Markers encode finite orders and lie on axes in every product. -/
namespace AsdAxes

variable {P A B : Poset}

/-- Some upper bound of all strict predecessors fails to bound x itself. -/
def Marker (P : Poset) (x : P.Pt) : Prop :=
  ∃ z, ¬ P.le x z ∧ ∀ y, P.le y x → y ≠ x → P.le y z

def code (P : Poset) (x : P.Pt) (m : {p // Marker P p}) : Prop :=
  P.le m.val x

private theorem minimalBelow (bad : P.Pt → Prop) (xs : List P.Pt)
    (x : P.Pt) (hx : bad x) :
    ∃ m, bad m ∧ P.le m x ∧ ∀ y ∈ xs, bad y → P.le y m → y = m := by
  classical
  induction xs generalizing x with
  | nil => exact ⟨x, hx, P.refl _, by simp⟩
  | cons a xs ih =>
    obtain ⟨m, hm, hmx, hmin⟩ := ih x hx
    by_cases h : bad a ∧ P.le a m
    · refine ⟨a, h.1, P.trans h.2 hmx, ?_⟩
      intro y hy hb hya
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · have e := hmin y hy hb (P.trans hya h.2)
        subst y
        exact P.anti hya h.2
    · refine ⟨m, hm, hmx, ?_⟩
      intro y hy hb hym
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (h ⟨hb, hym⟩).elim
      · exact hmin y hy hb hym

/-- A minimal counterexample below x is itself a distinguishing marker. -/
theorem code_order (xs : List P.Pt) (covers : ∀ p, p ∈ xs) (x z : P.Pt) :
    P.le x z ↔ ∀ m, code P x m → code P z m := by
  classical
  constructor
  · exact fun h _ hm => P.trans hm h
  · intro h
    by_cases hx : P.le x z
    · exact hx
    obtain ⟨m, hm, hmx, hmin⟩ := minimalBelow (P := P) (fun y => ¬ P.le y z) xs x hx
    have mark : Marker P m := by
      refine ⟨z, hm, ?_⟩
      intro y hym ne
      exact Classical.byContradiction fun hy => ne (hmin y (covers y) hy hym)
    exact (hm (h ⟨m, mark⟩ hmx)).elim

theorem code_separates (xs : List P.Pt) (covers : ∀ p, p ∈ xs)
    {x y : P.Pt} (h : ∀ m, code P x m ↔ code P y m) : x = y :=
  P.anti ((code_order xs covers x y).mpr fun m => (h m).mp)
    ((code_order xs covers y x).mpr fun m => (h m).mpr)

theorem marker_not_bottom {x : P.Pt} (h : Marker P x) : x ≠ P.bot := by
  rintro rfl
  obtain ⟨z, hn, _⟩ := h
  exact hn (P.least z)

private theorem projected_bound (s : Split P A B) {x z : P.Pt}
    (upper : ∀ y, P.le y x → y ≠ x → P.le y z) (hb : s.snd x ≠ B.bot) :
    A.le (s.fst x) (s.fst z) := by
  let y := s.pair (s.fst x) B.bot
  have ly : P.le y x := by
    apply (s.order _ _).mpr
    simp only [y, s.fst_pair, s.snd_pair]
    exact ⟨A.refl _, B.least _⟩
  have ne : y ≠ x := by
    intro e
    exact hb ((congrArg s.snd e).symm.trans (s.snd_pair _ _))
  have h := ((s.order y z).mp (upper y ly ne)).1
  simpa only [y, s.fst_pair] using h

theorem marker_axis (s : Split P A B) {x : P.Pt} (h : Marker P x) :
    s.fst x = A.bot ∨ s.snd x = B.bot := by
  classical
  obtain ⟨z, hn, upper⟩ := h
  by_cases a : s.fst x = A.bot
  · exact Or.inl a
  by_cases b : s.snd x = B.bot
  · exact Or.inr b
  exact (hn ((s.order x z).mpr
    ⟨projected_bound s upper b, projected_bound s.flip upper a⟩)).elim

/-- Each marker bit is a function of one coordinate alone. -/
theorem code_axis (s : Split P A B) (m : {p // Marker P p}) :
    (∀ x, code P x m ↔ A.le (s.fst m.val) (s.fst x)) ∨
    (∀ x, code P x m ↔ B.le (s.snd m.val) (s.snd x)) := by
  rcases marker_axis s m.property with a | b
  · right
    intro x
    unfold code
    rw [s.order, a]
    exact ⟨And.right, fun h => ⟨A.least _, h⟩⟩
  · left
    intro x
    unfold code
    rw [s.order, b]
    exact ⟨And.left, fun h => ⟨h, B.least _⟩⟩

end AsdAxes
