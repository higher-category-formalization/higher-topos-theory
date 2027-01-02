module

public import Mathlib.Order.NonemptyFiniteChains

/-!
# Finite chains with prescribed endpoints

For the finite-chain interpretation of HTT Example 1.1.5.9 (printed p. 23),
only the support of each path is finite. The ambient partial order and its
intervals may be infinite. Composable supports have a common chain given by
their union, even though arbitrary supports need not have a common chain.
This gives the target-side operations, not the comparison with coherent
realization.
-/

@[expose] public section

open PartialOrder
open scoped Classical

universe u v

namespace HigherToposTheory

variable {A : Type u} [PartialOrder A] {B : Type v} [PartialOrder B]

/-- The inclusion poset of finite chains with least element `a` and greatest element `b`. -/
def EndpointChain (a b : A) :=
  {s : NonemptyFiniteChains A // a ∈ s.finset ∧ b ∈ s.finset ∧
    ∀ x ∈ s.finset, a ≤ x ∧ x ≤ b}

namespace EndpointChain

variable {a b c d : A}

instance : PartialOrder (EndpointChain a b) := inferInstanceAs
  (PartialOrder {s : NonemptyFiniteChains A // a ∈ s.finset ∧ b ∈ s.finset ∧
    ∀ x ∈ s.finset, a ≤ x ∧ x ≤ b})

/-- Forget the endpoints. -/
def chain (s : EndpointChain a b) : NonemptyFiniteChains A := s.val

theorem left (s : EndpointChain a b) : a ∈ s.chain.finset := s.property.1

theorem right (s : EndpointChain a b) : b ∈ s.chain.finset := s.property.2.1

theorem bounds (s : EndpointChain a b) {x : A} (hx : x ∈ s.chain.finset) :
    a ≤ x ∧ x ≤ b := s.property.2.2 x hx

theorem le (s : EndpointChain a b) : a ≤ b := (s.bounds s.right).1

theorem le_iff (s t : EndpointChain a b) : s ≤ t ↔ s.chain.finset ⊆ t.chain.finset :=
  Iff.rfl

@[ext]
theorem ext {s t : EndpointChain a b}
    (h : ∀ x, x ∈ s.chain.finset ↔ x ∈ t.chain.finset) : s = t :=
  Subtype.ext (NonemptyFiniteChains.ext (Finset.ext h))

/-- The singleton chain. -/
def single (a : A) : EndpointChain a a :=
  ⟨{ finset := {a}
     comparable := by
       rintro ⟨x, hx⟩ ⟨y, hy⟩
       change x ≤ y ∨ y ≤ x
       simp only [Finset.mem_singleton] at hx hy
       exact Or.inl (le_of_eq (hx.trans hy.symm)) }, by simp⟩

@[simp]
theorem mem_single (a x : A) : x ∈ (single a).chain.finset ↔ x = a :=
  Finset.mem_singleton

theorem eq_single (s : EndpointChain a a) : s = single a := by
  ext x
  rw [mem_single]
  exact ⟨fun h => le_antisymm (s.bounds h).2 (s.bounds h).1, fun h => h.symm ▸ s.left⟩

/-- Even in an infinite interval the two endpoints form a finite support. -/
noncomputable def edge (h : a ≤ b) : EndpointChain a b := by
  refine ⟨{ finset := {a, b}
            nonempty := by simp
            comparable := ?_ }, ?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    change x ≤ y ∨ y ≤ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [h]
  · change a ∈ ({a, b} : Finset A)
    simp
  · change b ∈ ({a, b} : Finset A)
    simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [h]

@[simp]
theorem mem_edge (h : a ≤ b) (x : A) : x ∈ (edge h).chain.finset ↔ x = a ∨ x = b :=
  Finset.mem_insert.trans (or_congr Iff.rfl Finset.mem_singleton)

theorem nonempty_iff : Nonempty (EndpointChain a b) ↔ a ≤ b :=
  ⟨fun ⟨s⟩ => s.le, fun h => ⟨edge h⟩⟩

/-- Composable chains concatenate by union, ordered across the common endpoint. -/
noncomputable def comp (s : EndpointChain a b) (t : EndpointChain b c) : EndpointChain a c := by
  let u : NonemptyFiniteChains A :=
    { finset := s.chain.finset ∪ t.chain.finset
      nonempty := ⟨a, Finset.mem_union.mpr (Or.inl s.left)⟩
      comparable := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        change x ≤ y ∨ y ≤ x
        rcases Finset.mem_union.mp hx with hx | hx <;>
          rcases Finset.mem_union.mp hy with hy | hy
        · exact s.chain.comparable ⟨x, hx⟩ ⟨y, hy⟩
        · exact Or.inl ((s.bounds hx).2.trans (t.bounds hy).1)
        · exact Or.inr ((s.bounds hy).2.trans (t.bounds hx).1)
        · exact t.chain.comparable ⟨x, hx⟩ ⟨y, hy⟩ }
  refine ⟨u, Finset.mem_union.mpr (Or.inl s.left), Finset.mem_union.mpr (Or.inr t.right), ?_⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact ⟨(s.bounds hx).1, (s.bounds hx).2.trans t.le⟩
  · exact ⟨s.le.trans (t.bounds hx).1, (t.bounds hx).2⟩

@[simp]
theorem mem_comp (s : EndpointChain a b) (t : EndpointChain b c) (x : A) :
    x ∈ (s.comp t).chain.finset ↔ x ∈ s.chain.finset ∨ x ∈ t.chain.finset :=
  Finset.mem_union

theorem comp_mono {s s' : EndpointChain a b} {t t' : EndpointChain b c}
    (hs : s ≤ s') (ht : t ≤ t') : s.comp t ≤ s'.comp t' :=
  (le_iff _ _).mpr (Finset.union_subset_union ((le_iff _ _).mp hs) ((le_iff _ _).mp ht))

/-- Union as a map of posets, for taking the nerve. -/
noncomputable def compOrderHom (a b c : A) :
    EndpointChain a b × EndpointChain b c →o EndpointChain a c where
  toFun p := p.1.comp p.2
  monotone' _ _ h := comp_mono h.1 h.2

theorem comp_assoc (s : EndpointChain a b) (t : EndpointChain b c)
    (u : EndpointChain c d) : (s.comp t).comp u = s.comp (t.comp u) := by
  ext x
  simp only [mem_comp, or_assoc]

@[simp]
theorem single_comp (s : EndpointChain a b) : (single a).comp s = s := by
  ext x
  simp only [mem_comp, mem_single]
  exact or_iff_right_of_imp (fun h => h.symm ▸ s.left)

@[simp]
theorem comp_single (s : EndpointChain a b) : s.comp (single b) = s := by
  ext x
  simp only [mem_comp, mem_single]
  exact or_iff_left_of_imp (fun h => h.symm ▸ s.right)

/-- Taking images permits repeated labels, as required for degenerate simplices. -/
noncomputable def map (f : A →o B) (s : EndpointChain a b) : EndpointChain (f a) (f b) := by
  refine ⟨s.chain.map f, (NonemptyFiniteChains.mem_map_iff _ _ _).mpr ⟨a, s.left, rfl⟩,
    (NonemptyFiniteChains.mem_map_iff _ _ _).mpr ⟨b, s.right, rfl⟩, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (NonemptyFiniteChains.mem_map_iff _ _ _).mp hy
  exact ⟨f.monotone (s.bounds hx).1, f.monotone (s.bounds hx).2⟩

@[simp]
theorem mem_map (f : A →o B) (s : EndpointChain a b) (y : B) :
    y ∈ (s.map f).chain.finset ↔ ∃ x, x ∈ s.chain.finset ∧ f x = y :=
  NonemptyFiniteChains.mem_map_iff _ _ _

theorem map_mono (f : A →o B) {s t : EndpointChain a b} (h : s ≤ t) : s.map f ≤ t.map f :=
  (NonemptyFiniteChains.orderHomMap f).monotone (show s.chain ≤ t.chain from h)

/-- Direct image on the whole inclusion poset. -/
noncomputable def mapOrderHom (f : A →o B) (a b : A) :
    EndpointChain a b →o EndpointChain (f a) (f b) where
  toFun s := s.map f
  monotone' _ _ h := map_mono f h

@[simp]
theorem map_id (s : EndpointChain a b) : s.map (OrderHom.id : A →o A) = s := by
  exact Subtype.ext (NonemptyFiniteChains.ext Finset.image_id)

theorem map_map {C : Type*} [PartialOrder C] (f : A →o B) (g : B →o C)
    (s : EndpointChain a b) : (s.map f).map g = s.map (g.comp f) := by
  exact Subtype.ext (NonemptyFiniteChains.ext Finset.image_image)

@[simp]
theorem map_single (f : A →o B) (a : A) : (single a).map f = single (f a) := by
  exact Subtype.ext (NonemptyFiniteChains.ext (Finset.image_singleton f a))

theorem map_comp (f : A →o B) (s : EndpointChain a b) (t : EndpointChain b c) :
    (s.comp t).map f = (s.map f).comp (t.map f) := by
  exact Subtype.ext (NonemptyFiniteChains.ext (Finset.image_union _ _))

end EndpointChain
end HigherToposTheory
