import Std

/-!
For four finite index sets, two crossing product decompositions of a nonzero
array of natural numbers have a common refinement over the natural numbers.
Lists enumerate the indices. Repetitions and zero entries are harmless.
-/

namespace AsdCounts

variable {A B C D : Type}

/-- Gcd of a finite family. -/
def content (l : List A) (x : A → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: t => Nat.gcd (x a) (content t x)

theorem content_dvd (l : List A) (x : A → Nat) {a : A} (ha : a ∈ l) :
    content l x ∣ x a := by
  induction l with
  | nil => simp at ha
  | cons p t ih =>
    rw [content]
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact Nat.gcd_dvd_left _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (ih h)

theorem content_scale (l : List A) (x : A → Nat) (m : Nat) :
    content l (fun a => x a * m) = content l x * m := by
  induction l with
  | nil => simp [content]
  | cons p t ih => simp only [content, ih, Nat.gcd_mul_right]

/-- A common normalized vector propagates along any proportionality with
positive multiplier on the new vector. This includes an all-zero new vector. -/
theorem propagate (l : List A) (x y u : A → Nat) {m n : Nat}
    (hm : 0 < m) (hx : ∀ a, x a = u a * content l x)
    (h : ∀ a, y a * m = x a * n) :
    ∀ a, y a = u a * content l y := by
  have hc : content l y * m = content l x * n := by
    rw [← content_scale, ← content_scale, funext h]
  intro a
  apply Nat.eq_of_mul_eq_mul_right hm
  rw [h, hx, Nat.mul_assoc, ← hc, Nat.mul_assoc]

/-- The two matrices sharing an index share the same integral vector
in that index. The complementary factors are their slice gcds. -/
theorem common_axis (la : List A) (ha : ∀ a, a ∈ la)
    (f : A → B → Nat) (g : C → D → Nat)
    (h : A → C → Nat) (k : B → D → Nat)
    (eq : ∀ a b c d, f a b * g c d = h a c * k b d)
    {b₀ : B} {c₀ : C} {d₀ : D}
    (pg : 0 < g c₀ d₀) (pk : 0 < k b₀ d₀) :
    ∃ u : A → Nat,
      (∀ a b, f a b = u a * content la (fun x => f x b)) ∧
      (∀ a c, h a c = u a * content la (fun x => h x c)) := by
  let base := fun a => h a c₀
  let u := fun a => base a / content la base
  have hb : ∀ a, base a = u a * content la base :=
    fun a => (Nat.div_mul_cancel (content_dvd la base (ha a))).symm
  have hf : ∀ a b, f a b = u a * content la (fun x => f x b) := by
    intro a b
    exact propagate la base (fun x => f x b) u pg hb (fun x => eq x b c₀ d₀) a
  refine ⟨u, hf, ?_⟩
  intro a c
  exact propagate la (fun x => f x b₀) (fun x => h x c) u pk
    (fun x => hf x b₀) (fun x => (eq x b₀ c d₀).symm) a

/-- Two such descriptions on opposite indices recover one scalar. -/
theorem scalar (la : List A) (lb : List B)
    (f : A → B → Nat) (u : A → Nat) (v : B → Nat)
    (hu : ∀ a b, f a b = u a * content la (fun x => f x b))
    (hv : ∀ b a, f a b = v b * content lb (fun y => f a y)) :
    ∃ m : Nat, ∀ a b, f a b = m * u a * v b := by
  let y := fun x => content lb (fun t => f x t)
  refine ⟨content la y, ?_⟩
  intro a b
  have e : (fun x => f x b) = (fun x => y x * v b) := by
    funext x
    exact (hv b x).trans (Nat.mul_comm _ _)
  rw [hu, e, content_scale]
  ac_rfl

theorem positive_factors {x y : Nat} (h : 0 < x * y) : 0 < x ∧ 0 < y := by
  cases x <;> cases y <;> simp_all

/-- The integral four-cell refinement up to positive scalar factors. -/
theorem four_counts (la : List A) (lb : List B) (lc : List C) (ld : List D)
    (ha : ∀ a, a ∈ la) (hb : ∀ b, b ∈ lb)
    (hc : ∀ c, c ∈ lc) (hd : ∀ d, d ∈ ld)
    (f : A → B → Nat) (g : C → D → Nat)
    (h : A → C → Nat) (k : B → D → Nat)
    (eq : ∀ a b c d, f a b * g c d = h a c * k b d)
    (nz : ∃ a b c d, 0 < f a b * g c d) :
    ∃ (u : A → Nat) (v : B → Nat) (w : C → Nat) (z : D → Nat)
      (r s t p : Nat),
      0 < r ∧ 0 < s ∧ 0 < t ∧ 0 < p ∧ r * s = t * p ∧
      (∀ a b, f a b = r * u a * v b) ∧
      (∀ c d, g c d = s * w c * z d) ∧
      (∀ a c, h a c = t * u a * w c) ∧
      (∀ b d, k b d = p * v b * z d) := by
  obtain ⟨a, b, c, d, pos⟩ := nz
  obtain ⟨pf, pg⟩ := positive_factors pos
  obtain ⟨ph, pk⟩ := positive_factors ((eq a b c d) ▸ pos : 0 < h a c * k b d)
  obtain ⟨u, fu, hu⟩ := common_axis la ha f g h k eq pg pk
  obtain ⟨v, fv, kv⟩ := common_axis lb hb (fun b a => f a b) (fun d c => g c d)
    k h (fun b a d c => (eq a b c d).trans (Nat.mul_comm _ _)) pg ph
  obtain ⟨w, gw, hw⟩ := common_axis lc hc g f (fun c a => h a c) (fun d b => k b d)
    (fun c d a b => (Nat.mul_comm _ _).trans (eq a b c d)) pf pk
  obtain ⟨z, gz, kz⟩ := common_axis ld hd (fun d c => g c d) (fun b a => f a b)
    (fun d b => k b d) (fun c a => h a c)
    (fun d c b a => (Nat.mul_comm _ _).trans ((eq a b c d).trans (Nat.mul_comm _ _)))
    pf ph
  obtain ⟨r, F⟩ := scalar la lb f u v fu fv
  obtain ⟨s, G⟩ := scalar lc ld g w z gw gz
  obtain ⟨t, H⟩ := scalar la lc h u w hu hw
  obtain ⟨p, K⟩ := scalar lb ld k v z kv kz
  rw [F] at pf
  rw [G] at pg
  rw [H] at ph
  rw [K] at pk
  obtain ⟨pru, pv⟩ := positive_factors pf
  obtain ⟨pr, pu⟩ := positive_factors pru
  obtain ⟨psw, pz⟩ := positive_factors pg
  obtain ⟨ps, pw⟩ := positive_factors psw
  have pt := (positive_factors (positive_factors ph).1).1
  have pp := (positive_factors (positive_factors pk).1).1
  refine ⟨u, v, w, z, r, s, t, p, pr, ps, pt, pp, ?_, F, G, H, K⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos pu pv) (Nat.mul_pos pw pz))
  calc
    _ = r * u a * v b * (s * w c * z d) := by ac_rfl
    _ = t * u a * w c * (p * v b * z d) := by rw [← F, ← G, ← H, ← K, eq]
    _ = _ := by ac_rfl

/-- Allocate the scalar multiplicities to cells by splitting a divisor. -/
theorem split_scalars {r s t p : Nat} (pr : 0 < r) (eq : r * s = t * p) :
    ∃ i j m n : Nat, r = i * j ∧ s = m * n ∧ t = i * m ∧ p = j * n := by
  have dvd : r ∣ t * p := ⟨s, eq.symm⟩
  obtain ⟨i, j, ⟨m, hm⟩, ⟨n, hn⟩, hr⟩ := Nat.dvd_mul.mp dvd
  refine ⟨i, j, m, n, hr.symm, ?_, hm, hn⟩
  apply Nat.eq_of_mul_eq_mul_left pr
  rw [eq, hm, hn, ← hr]
  ac_rfl

/-- Exact, simultaneous integral refinement of both crossing factorizations.
The four output vectors include the scalar multiplicities, so each product
is exactly the corresponding component count. -/
theorem refine_counts (la : List A) (lb : List B) (lc : List C) (ld : List D)
    (ha : ∀ a, a ∈ la) (hb : ∀ b, b ∈ lb)
    (hc : ∀ c, c ∈ lc) (hd : ∀ d, d ∈ ld)
    (f : A → B → Nat) (g : C → D → Nat)
    (h : A → C → Nat) (k : B → D → Nat)
    (eq : ∀ a b c d, f a b * g c d = h a c * k b d)
    (nz : ∃ a b c d, 0 < f a b * g c d) :
    ∃ (u : A → Nat) (v : B → Nat) (w : C → Nat) (z : D → Nat),
      (∀ a b, f a b = u a * v b) ∧
      (∀ c d, g c d = w c * z d) ∧
      (∀ a c, h a c = u a * w c) ∧
      (∀ b d, k b d = v b * z d) := by
  obtain ⟨u, v, w, z, r, s, t, p, pr, _, _, _, e, F, G, H, K⟩ :=
    four_counts la lb lc ld ha hb hc hd f g h k eq nz
  obtain ⟨i, j, m, n, hr, hs, ht, hp⟩ := split_scalars pr e
  refine ⟨fun a => i * u a, fun b => j * v b, fun c => m * w c, fun d => n * z d,
    ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [F, hr]
    dsimp only
    ac_rfl
  · intro c d
    rw [G, hs]
    dsimp only
    ac_rfl
  · intro a c
    rw [H, ht]
    dsimp only
    ac_rfl
  · intro b d
    rw [K, hp]
    dsimp only
    ac_rfl

end AsdCounts
