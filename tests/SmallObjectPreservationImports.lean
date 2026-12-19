module

import HigherToposTheory

open CategoryTheory HigherToposTheory Limits MorphismProperty

universe w v u

example : List Lean.Name := [
  ``HigherToposTheory.factorizationDiagram_obj,
  ``HigherToposTheory.smallObjectFactorization,
  ``HigherToposTheory.smallObjectFactorizationFunctor,
  ``HigherToposTheory.isCardinalAccessible_smallObjectFactorizationFunctor,
  ``HigherToposTheory.hasFunctorialFactorization_smallObject]

example {C : Type u} [Category.{v} C] [IsLocallyPresentable.{w} C]
    (G : MorphismProperty C) [IsSmall.{w} G] (κ μ : Cardinal.{w})
    [Fact κ.IsRegular] [Fact μ.IsRegular]
    (hAκ : ∀ a : G.toSet, IsCardinalPresentable a.1.left κ)
    (hBκ : ∀ a : G.toSet, IsCardinalPresentable a.1.right κ)
    (hAμ : ∀ a : G.toSet, IsCardinalPresentable a.1.left μ)
    (hBμ : ∀ a : G.toSet, IsCardinalPresentable a.1.right μ)
    (J K : Type w) [SmallCategory J] [SmallCategory K]
    [IsCardinalFiltered J κ] [IsCardinalFiltered K μ] :
    ∃ data : FunctorialFactorizationData (weakSaturation.{w} G) G.rlp,
      PreservesColimitsOfShape J (factorizationDiagram data) ∧
      PreservesColimitsOfShape K (factorizationDiagram data) := by
  obtain ⟨data, h⟩ := exists_smallObjectFactorization G
  let := h κ hAκ hBκ
  let := h μ hAμ hBμ
  exact ⟨data, Functor.preservesColimitsOfShape_of_isCardinalAccessible _ κ J,
    Functor.preservesColimitsOfShape_of_isCardinalAccessible _ μ K⟩
