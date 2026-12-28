module

public import HigherToposTheory.Chapter7.WielandRelativeAdd
import HigherToposTheory.Chapter7.WielandCyclicSquare

/-!
# Relative additivity of simplicial squares on finite sums

For the tower in HTT Warning 7.2.2.31, a coordinate of a map between products
can combine operations on several projections. The comparison with the sum
of their squares is stationary wherever all the summands vanish.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

variable {X : SSet.{0}} {n : ℕ} {ι : Type*}

local instance : Std.Commutative (emAdd (X := X) (m := n)) where
  comm f g := by
    ext m x
    exact Subtype.ext (Subtype.ext (add_comm (f.app m x).1.1 (g.app m x).1.1))

local instance : Std.Associative (emAdd (X := X) (m := n)) where
  assoc f g h := by
    ext m x
    exact Subtype.ext (Subtype.ext (add_assoc (f.app m x).1.1 (g.app m x).1.1 (h.app m x).1.1))

/-- Finite sum of mod-two cocycle representatives on a common source. -/
def emSum (s : Finset ι) (f : ι → (X ⟶ EM n)) : X ⟶ EM n :=
  s.fold emAdd (emZero n) f

@[simp]
lemma emSum_empty (f : ι → (X ⟶ EM n)) : emSum ∅ f = emZero n :=
  Finset.fold_empty

lemma emSum_insert [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s)
    (f : ι → (X ⟶ EM n)) : emSum (insert a s) f = emAdd (f a) (emSum s f) :=
  Finset.fold_insert ha

/-- The square of a finite sum is homotopic to the sum of the squares
relative to any subcomplex on which every summand vanishes. -/
theorem steenrodSq_sum_relCylinder (A : X.Subcomplex) (i n : ℕ) (s : Finset ι)
    (f : ι → (X ⟶ EM n)) (h : ∀ a ∈ s, A.ι ≫ f a = emZero n) :
    RelCylinder A (emSum s f ≫ steenrodSq i n)
      (emSum s fun a ↦ f a ≫ steenrodSq i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [emSum_empty, emSum_empty, emZero, SSet.const_comp, steenrodSq_point]
    exact .refl _ _
  | @insert a s ha ih =>
    rw [emSum_insert ha, emSum_insert ha]
    obtain ⟨H, h₀, h₁, hA⟩ := steenrodSq_add_relCylinder A i n (f a) (emSum s f)
      (.inl (h a (Finset.mem_insert_self _ _)))
    -- Add the tail comparison translated to start at zero.
    obtain ⟨K, k₀, k₁, kA⟩ := relCylinder_iff_emZero_emAdd.mp
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))
    refine ⟨emAdd H K, ?_, ?_, ?_⟩
    · rw [comp_emAdd, h₀, k₀, emAdd_emZero]
    · rw [comp_emAdd, h₁, k₁, Std.Associative.assoc (op := emAdd), emAdd_left_cancel]
    · rw [comp_emAdd, hA, kA, comp_emZero, comp_emZero, emAdd_emZero]

end HigherToposTheory.WielandTower
