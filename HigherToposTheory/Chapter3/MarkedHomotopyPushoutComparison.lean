module

public import HigherToposTheory.Chapter3.MarkedHomotopyPushoutPreservation

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u v

namespace HigherToposTheory

/-- A morphism of squares that is a weak equivalence at each of its
four objects preserves and reflects the homotopy pushout property. -/
theorem isHomotopyPushout_iff_of_objectwise_comparison
    {M : Type u} [Category.{v} M] [ModelCategory M]
    {A B C P A' B' C' P' : M}
    {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P}
    {f' : A' ⟶ B'} {g' : A' ⟶ C'} {l' : B' ⟶ P'} {r' : C' ⟶ P'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {p : P ⟶ P'}
    (s : CommSq f g l r) (s' : CommSq f' g' l' r')
    [WeakEquivalence a] [WeakEquivalence b] [WeakEquivalence c] [WeakEquivalence p]
    (h₀ : f ≫ b = a ≫ f') (h₁ : g ≫ c = a ≫ g')
    (h₂ : l ≫ p = b ≫ l') (h₃ : r ≫ p = c ≫ r') :
    IsHomotopyPushout s ↔ IsHomotopyPushout s' := by
  let t := CofibrantSpanResolution.ofSpan f g
  let := t.weakEquivalence_π
  let := t.weakEquivalence_π₀
  let := t.weakEquivalence_π₁
  let u : CofibrantSpanResolution f' g' := {
    apex := t.apex
    left := t.left
    right := t.right
    i := t.i
    j := t.j
    π := t.π ≫ a
    π₀ := t.π₀ ≫ b
    π₁ := t.π₁ ≫ c
    i_π₀ := by rw [← Category.assoc, t.i_π₀, Category.assoc, h₀, ← Category.assoc]
    j_π₁ := by rw [← Category.assoc, t.j_π₁, Category.assoc, h₁, ← Category.assoc]
    cofibration_i := t.cofibration_i
    cofibration_j := t.cofibration_j
    cofibrant_apex := t.cofibrant_apex
    weakEquivalence_π := inferInstance
    weakEquivalence_π₀ := inferInstance
    weakEquivalence_π₁ := inferInstance }
  have h : t.comparison s ≫ p = u.comparison s' := by
    apply pushout.hom_ext
    · rw [← Category.assoc, CofibrantSpanResolution.inl_comparison]
      change (t.π₀ ≫ l) ≫ p = pushout.inl u.i u.j ≫ u.comparison s'
      rw [CofibrantSpanResolution.inl_comparison, Category.assoc, h₂]
      exact (Category.assoc _ _ _).symm
    · rw [← Category.assoc, CofibrantSpanResolution.inr_comparison]
      change (t.π₁ ≫ r) ≫ p = pushout.inr u.i u.j ≫ u.comparison s'
      rw [CofibrantSpanResolution.inr_comparison, Category.assoc, h₃]
      exact (Category.assoc _ _ _).symm
  rw [isHomotopyPushout_iff s t, isHomotopyPushout_iff s' u, ← h]
  constructor
  · intro w
    let := w
    infer_instance
  · intro w
    let := w
    exact weakEquivalence_of_postcomp (t.comparison s) p

end HigherToposTheory
