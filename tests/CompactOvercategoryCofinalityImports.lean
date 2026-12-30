import HigherToposTheory.Chapter6.CompactOvercategoryCofinality

/-!
Import checks for HTT Lemma 5.4.6.1.
See `Examples/CompactOvercategoryCofinality.lean` for a witness.
-/

open CategoryTheory Opposite HigherToposTheory SSet
open scoped Simplicial

universe u v w

namespace CompactOvercategoryCofinalityImportTests

-- The functor on compact objects over `x` lies over `f`.
example {C D : SSet.{u}} {κ : Cardinal.{v}} (f : C ⟶ D)
    (hf : ∀ c : C _⦋0⦌, IsKappaCompactObject.{u, v, w} κ c →
      IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) c)) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    compactOvercategoryMap.{u, v, w} f hf x rfl ≫ (compactOvercategory κ (x ≫ f)).ι ≫
        simplicialOvercategoryProjection (x ≫ f) =
      ((compactOvercategory κ x).ι ≫ simplicialOvercategoryProjection x) ≫ f := by
  rw [compactOvercategoryMap_ι_assoc, simplicialOvercategoryChange_projection, Category.assoc]

-- The definition of a filtered colimit of compact objects is exposed: the diagram has a vertex.
example {C : SSet.{u}} {κ : Cardinal.{v}} {x : C _⦋0⦌}
    (hx : IsFilteredColimitOfCompactObjects.{u, v, w} κ x) :
    ∃ y : C _⦋0⦌, IsKappaCompactObject.{u, v, w} κ y := by
  obtain ⟨I, _, c, hI, -, hc, -⟩ := hx
  let E : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have : IsEmpty E.N := ⟨fun s ↦ s.simplex.2⟩
  obtain ⟨g, -⟩ := hI.2.2 (K := E) (hasCardinalLT_of_finite _ κ hI.2.1.aleph0_le)
    (Subcomplex.isInitialBot.to I)
  exact ⟨_, hc (g.app _ (simplicialRightConeVertex _))⟩

end CompactOvercategoryCofinalityImportTests

example : List Lean.Name := [
  ``HigherToposTheory.isKappaCofinal_compactOvercategoryMap_of_accessible,
  ``HigherToposTheory.isKappaCofinal_compactOvercategoryMap,
  ``HigherToposTheory.isCofinal_compactOvercategoryMap,
  ``HigherToposTheory.isWeaklyCofinal_undercategoryPostcomp_compactOvercategoryMap,
  ``HigherToposTheory.isKappaFiltered_compactOvercategory,
  ``HigherToposTheory.IsFilteredColimitOfCompactObjects.map,
  ``HigherToposTheory.IsKappaAccessibleQuasicategory.isFilteredColimitOfCompactObjects]
