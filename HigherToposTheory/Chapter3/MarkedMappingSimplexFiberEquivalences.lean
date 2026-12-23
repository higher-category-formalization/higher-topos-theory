module

public import HigherToposTheory.Chapter3.MarkedMappingSimplexEarlierVertex
public import HigherToposTheory.Chapter3.MarkedMappingSimplexFinalVertex
public import HigherToposTheory.Chapter3.MarkedStraighteningSimplexCriterion

public section

open CategoryTheory Opposite SSet HomotopicalAlgebra
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

/-- HTT Lemma 3.2.3.3 for the original marked straightening of the literal
Cartesian mapping simplex. -/
theorem absoluteCartesianEquivalences_markedCartesianMappingSimplexStraighteningComparison :
    ∀ {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 1)),
      absoluteCartesianEquivalences (markedCartesianMappingSimplexStraighteningComparison D i) := by
  intro n
  induction n with
  | zero =>
    intro D i
    have : IsIso (markedCartesianMappingSimplexStraighteningComparison D i) :=
      isIso_markedCartesianMappingSimplexStraighteningComparison_zero D i
    exact isCartesianEquivalence_of_isIso (overPointFunctor.map
      (markedCartesianMappingSimplexStraighteningComparison D i))
  | succ n ih =>
    intro D i
    exact Fin.lastCases (motive := fun k ↦ absoluteCartesianEquivalences
      (markedCartesianMappingSimplexStraighteningComparison D k))
      (absoluteCartesianEquivalences_markedMappingSimplexFinalVertex D)
      (fun k ↦ absoluteCartesianEquivalences_markedMappingSimplexEarlierVertex D k
        (ih ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom.toFunctor.op ⋙ D) k)) i


/-- A pointwise weak comparison from the original marked mapping simplex to a
fibrant diagram has Cartesian-equivalent transpose. -/
theorem isCartesianEquivalence_transpose_of_markedMappingSimplex_pointwise
    [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    {F : MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))}
    (f : (coherentMarkedStraighteningFunctor (𝟙 _)).obj (markedCartesianMappingSimplexOver D) ⟶ F)
    (hF : IsCartesianFibrant ((coherentMarkedUnstraighteningFunctor (𝟙 _)).obj F))
    (hFV : ∀ b, IsFibrant (F.value b))
    (hf : ∀ b, absoluteCartesianEquivalences (component f b)) :
    IsCartesianEquivalence ((coherentMarkedStraighteningAdjunction (𝟙 _)).homEquiv _ F f) :=
  isCartesianEquivalence_transpose_of_markedMappingSimplex hC hW D f hF hFV hf
    (absoluteCartesianEquivalences_markedCartesianMappingSimplexStraighteningComparison D)

end HigherToposTheory
