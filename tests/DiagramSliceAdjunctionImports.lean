module

import HigherToposTheory.Chapter5.DiagramSliceAdjunction

/-!
Narrow-import regression test ensuring `HigherToposTheory.Chapter5.DiagramSliceAdjunction`
alone exposes its full public API for HTT Lemma 5.2.5.2.
-/

open CategoryTheory MonoidalCategory HigherToposTheory HigherToposTheory.DiagramSliceAdjunction SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``fatSliceChangeSection,
    ``fatSliceChangeSection_spec,
    ``fatSliceChange,
    ``areHomotopic_fatSliceChange_of_section,
    ``sliceChangeSection,
    ``sliceChangeSection_spec,
    ``sliceChange,
    ``areHomotopic_sliceChange_of_section,
    ``IsAdjointTransformation,
    ``exists_adjointTransformation,
    ``exists_fatDiagramSliceAdjunction_of_isAdjointTransformation,
    ``exists_fatDiagramSliceAdjunction,
    ``exists_diagramSliceAdjunction_of_isAdjointTransformation,
    ``exists_diagramSliceAdjunction]

example {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hPull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit q c)
    (hKLim : ∀ q : K ⟶ C, ∃ c, IsInfinityLimit q c)
    (p₀ : K ⟶ C) (p₁ : K ⟶ D) (h : K ⊗ Δ[1] ⟶ D)
    (h₀ : CocartesianParametrizedOvercategories.face K 0 ≫ h = p₀ ≫ F)
    (h₁ : CocartesianParametrizedOvercategories.face K 1 ≫ h = p₁) :
    ∃ (h' : K ⊗ Δ[1] ⟶ C) (h₀' : CocartesianParametrizedOvercategories.face K 0 ≫ h' = p₀)
      (h₁' : CocartesianParametrizedOvercategories.face K 1 ≫ h' = p₁ ≫ G)
      (g : simplicialOvercategory p₁ ⟶ simplicialOvercategory p₀)
      (g'' : simplicialOvercategory (CocartesianParametrizedOvercategories.face K 1 ≫ h') ⟶
        simplicialOvercategory (CocartesianParametrizedOvercategories.face K 0 ≫ h')),
      IsAdjointTransformation F G h h' ∧
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryPostcomp p₀ F ≫
          eqToHom (congrArg simplicialOvercategory h₀.symm) ≫
          sliceChange h ≫ eqToHom (congrArg simplicialOvercategory h₁)) g ∧
      IsQuasicategoryLeftAdjoint (sliceChange h') g'' ∧
      AreHomotopic g
        (simplicialOvercategoryPostcomp p₁ G ≫
          eqToHom (congrArg simplicialOvercategory h₁'.symm) ≫
          g'' ≫ eqToHom (congrArg simplicialOvercategory h₀')) :=
  exists_diagramSliceAdjunction hAdj hPull hKLim p₀ p₁ h h₀ h₁
