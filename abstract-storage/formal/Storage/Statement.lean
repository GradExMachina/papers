import Storage.Factorization

/-! User-facing statements with raw devices and lists as inputs. -/
noncomputable section
namespace ASD.Device
open AsdUnique

def trivialRead (D : Device) := ∀ q x y, D.R q x y

theorem unit_iff (D : Device) : D.Same 1 ↔ D.trivialRead := by
  constructor
  · intro h q x y
    exact h.1.some.law q x y trivial
  · intro h
    exact ⟨⟨fun _ => (),fun _ => (),fun q x y _ => h q x y⟩,
      ⟨fun _ => Classical.arbitrary D.X,fun _ => Classical.arbitrary D.Q,fun _ _ _ _ => trivial⟩⟩

def prime (D : Device) :=
  ¬D.trivialRead ∧ ∀ A B : Device, D.Same (A*B) → A.trivialRead ∨ B.trivialRead

theorem prime_iff (D : Device) : Prime (cls D) ↔ D.prime := by
  constructor
  · rintro ⟨ne,irr⟩
    refine ⟨fun h => ne (same.mpr ((D.unit_iff).mpr h)),fun A B eq => ?_⟩
    exact (irr (cls A) (cls B) (same.mpr eq)).imp
      (fun a => A.unit_iff.mp (same.mp a)) (fun b => B.unit_iff.mp (same.mp b))
  · rintro ⟨ne,irr⟩
    refine ⟨fun h => ne (D.unit_iff.mp (same.mp h)),?_⟩
    intro a b
    obtain ⟨A,rfl⟩ := Quotient.mk_surjective a
    obtain ⟨B,rfl⟩ := Quotient.mk_surjective b
    intro eq
    exact (irr A B (same.mp eq)).imp (fun h => same.mpr (A.unit_iff.mpr h))
      (fun h => same.mpr (B.unit_iff.mpr h))

def fold : List Device → Device
  | [] => 1
  | d :: ds => d * fold ds

theorem fold_class (l : List Device) : cls (fold l) = product (l.map cls) := by
  induction l with
  | nil => rfl
  | cons d l ih => rw [fold,product_class,ih]; rfl

def factorization (D : Device) (l : List Device) :=
  D.Same (fold l) ∧ ∀ A ∈ l, A.prime

theorem factors_iff (D : Device) (l : List Device) :
    factorization D l ↔ Factors (cls D) (l.map cls) := by
  unfold factorization Factors
  rw [← fold_class,same]
  exact and_congr_right fun _ =>
    ⟨fun h _ mem => by
      obtain ⟨A,m,rfl⟩ := List.mem_map.mp mem
      exact A.prime_iff.mpr (h A m),
     fun h A m => A.prime_iff.mp (h _ (List.mem_map_of_mem m))⟩

/-- Each component in each list is nontrivial and indecomposable.
Permuting the list of equivalence classes preserves multiplicities. -/
theorem unique_prime_factors (D : Device) :
    ∃ l : List Device, D.factorization l ∧
      ∀ t : List Device, D.factorization t → (l.map cls).Perm (t.map cls) := by
  obtain ⟨l,hl,unique⟩ := ASD.unique_factorization D
  have back : (l.map Quotient.out).map cls = l := by
    rw [List.map_map]
    have h : (cls ∘ Quotient.out : Class → Class) = id := funext Quotient.out_eq
    rw [h,List.map_id]
  refine ⟨l.map Quotient.out,(factors_iff ..).mpr (by rw [back]; exact hl),?_⟩
  intro t ht
  rw [back]
  exact unique _ ((factors_iff ..).mp ht)

/-- Every read has at most two answers. This permits redundant constant
reads, which are excluded from the binary definition in the original paper. -/
def two (D : Device) :=
  ∀ q x y z, D.R q x y ∨ D.R q x z ∨ D.R q y z

theorem binary_prime (D : Device) (small : D.two) (nonunit : ¬ D.trivialRead) :
    D.prime := by
  classical
  refine ⟨nonunit,fun A B eq => ?_⟩
  by_cases a : A.trivialRead
  · exact .inl a
  right
  by_contra b
  obtain ⟨q,h⟩ := Classical.not_forall.mp a
  obtain ⟨x,h⟩ := Classical.not_forall.mp h
  obtain ⟨y,h⟩ := Classical.not_forall.mp h
  obtain ⟨r,k⟩ := Classical.not_forall.mp b
  obtain ⟨u,k⟩ := Classical.not_forall.mp k
  obtain ⟨v,k⟩ := Classical.not_forall.mp k
  let m := eq.2.some
  rcases small (m.g (q,r)) (m.f (x,u)) (m.f (y,u)) (m.f (x,v)) with z|z|z
  · exact h (m.law (q,r) (x,u) (y,u) z).1
  · exact k (m.law (q,r) (x,u) (x,v) z).2
  · exact k (m.law (q,r) (y,u) (x,v) z).2

/-- Any factorization into binary devices agrees with *every* prime
factorization, with no bound on the arity of competing reads. -/
theorem binary_vs_arbitrary (D : Device) (l t : List Device)
    (given : D.Same (fold l)) (binary : ∀ A ∈ l, A.two ∧ ¬ A.trivialRead)
    (other : D.factorization t) : (l.map cls).Perm (t.map cls) :=
  laws.uniqueness ((factors_iff ..).mp ⟨given,fun A m =>
    A.binary_prime (binary A m).1 (binary A m).2⟩) ((factors_iff ..).mp other)
end ASD.Device
