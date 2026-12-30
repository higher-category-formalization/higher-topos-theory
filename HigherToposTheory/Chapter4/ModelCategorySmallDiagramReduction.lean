module

public import HigherToposTheory.Chapter4.BifibrantDiagramNerves
public import HigherToposTheory.Chapter4.DiagramExistenceTransport
public import HigherToposTheory.Chapter4.ModelCategoryDerivedCones

/-!
# Reducing HTT Corollary 4.2.4.8 to the two diagram comparisons

The inputs are strict representatives of diagrams and preservation of the
universal property by the coherent nerve. The proof constructs the model-category
cones using replacement at the apex. Cofinal or coinitial restriction then
recovers cones on the supplied diagrams with literal base equations.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalClosed SSet
open scoped Simplicial

namespace HigherToposTheory

universe u v w

variable {A : Type v} [Category.{w} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

section StrictRepresentatives

variable {I : Type u} [SmallCategory I] [ModelCategory (I ⥤ A)]

/-- The vertex data of the strict diagram comparison. A representative belongs
to the bifibrant subcategory of the relevant model on diagrams, and evaluation
is the nerve of its pointwise bifibrant diagram. -/
structure StrictModelDiagramComparison
    (hC : cofibrations (I ⥤ A) ≤ injectiveCofibrations I A)
    (hF : fibrations (I ⥤ A) ≤ projectiveFibrations I A) where
  source : SSet.{max u v}
  comparison : source ⟶ (ihom ((SSet.uliftFunctor.{v, u}).obj (nerve I))).obj
    (modelBifibrantNerve.{u, v, w} A)
  isCategoricalEquivalence : SimplicialMap.IsCategoricalEquivalence comparison
  representative : source _⦋0⦌ → BifibrantObject (I ⥤ A)
  comparison_vertex (x : source _⦋0⦌) :
    (functionSpaceVertexEquiv _ _).symm (comparison.app _ x) =
      bifibrantDiagramNerve (pointwiseBifibrantDiagram (representative x).obj
        (fun j ↦
          letI : IsCofibrant (representative x).obj := (representative x).property.1
          letI : IsFibrant (representative x).obj := (representative x).property.2
          diagram_pointwise_bifibrant hC hF (representative x).obj j))

/-- The diagram comparison and the strict homotopy-colimit comparison give a
colimit on every supplied diagram on this ordinary nerve. -/
theorem exists_colimitDiagram_of_projective_comparisons [HasColimitsOfShape I A]
    (hA : IsSimplicialModelCategory.{u} A)
    (hC : cofibrations (I ⥤ A) ≤ injectiveCofibrations I A)
    (hF : fibrations (I ⥤ A) = projectiveFibrations I A)
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
    (M : StrictModelDiagramComparison hC hF.le)
    (hComparison : ∀ (F : I ⥤ A) [IsCofibrant F] [IsFibrant F] (c : Cocone F)
      (hc : IsCofibrant c.pt ∧ IsFibrant c.pt),
      WeakEquivalence (colimit.desc F c) →
        IsColimitDiagram (bifibrantCoconeNerve (pointwiseBifibrantCocone
          (diagram_pointwise_bifibrant hC hF.le F) c hc)))
    (p : (SSet.uliftFunctor.{v, u}).obj (nerve I) ⟶ modelBifibrantNerve.{u, v, w} A) :
    ∃ q : simplicialRightCone ((SSet.uliftFunctor.{v, u}).obj (nerve I)) ⟶
      modelBifibrantNerve.{u, v, w} A,
      simplicialRightConeDiagram.app _ ≫ q = p ∧ IsColimitDiagram q := by
  let : (modelBifibrantNerve.{u, v, w} A).Quasicategory := bifibrantNerve_quasicategory.{u, v, w, 0} A hA
  obtain ⟨x, hx⟩ := exists_diagram_representative M.isCategoricalEquivalence p
  let F := (M.representative x).obj
  let : IsCofibrant F := (M.representative x).property.1
  let : IsFibrant F := (M.representative x).property.2
  obtain ⟨c, hcof, hfib, hw⟩ := exists_projective_colimitCocone hF hW F
  let hc : IsCofibrant c.pt ∧ IsFibrant c.pt := ⟨hcof, hfib⟩
  rw [M.comparison_vertex x] at hx
  exact exists_colimitDiagram_of_functionSpaceIsoClass_eq hx
    (bifibrantCoconeNerve_base _) (hComparison F c hc hw)

/-- The diagram comparison and the strict homotopy-limit comparison give a
limit on every supplied diagram on this ordinary nerve. -/
theorem exists_limitDiagram_of_injective_comparisons [HasLimitsOfShape I A]
    (hA : IsSimplicialModelCategory.{u} A)
    (hC : cofibrations (I ⥤ A) = injectiveCofibrations I A)
    (hF : fibrations (I ⥤ A) = injectiveFibrations I A)
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
    (hPoint : fibrations (I ⥤ A) ≤ projectiveFibrations I A)
    (M : StrictModelDiagramComparison hC.le hPoint)
    (hComparison : ∀ (F : I ⥤ A) [IsCofibrant F] [IsFibrant F] (c : Cone F)
      (hc : IsCofibrant c.pt ∧ IsFibrant c.pt),
      IsHomotopyLimit c →
        IsLimitDiagram (bifibrantConeNerve (pointwiseBifibrantCone
          (diagram_pointwise_bifibrant hC.le hPoint F) c hc)))
    (p : (SSet.uliftFunctor.{v, u}).obj (nerve I) ⟶ modelBifibrantNerve.{u, v, w} A) :
    ∃ q : simplicialLeftCone ((SSet.uliftFunctor.{v, u}).obj (nerve I)) ⟶
      modelBifibrantNerve.{u, v, w} A,
      simplicialLeftConeDiagram.app _ ≫ q = p ∧ IsLimitDiagram q := by
  let : (modelBifibrantNerve.{u, v, w} A).Quasicategory := bifibrantNerve_quasicategory.{u, v, w, 0} A hA
  obtain ⟨x, hx⟩ := exists_diagram_representative M.isCategoricalEquivalence p
  let F := (M.representative x).obj
  let : IsCofibrant F := (M.representative x).property.1
  let : IsFibrant F := (M.representative x).property.2
  obtain ⟨c, hcof, hfib, _, hlim⟩ := exists_injective_limitCone hC hW hF F
  let hc : IsCofibrant c.pt ∧ IsFibrant c.pt := ⟨hcof, hfib⟩
  rw [M.comparison_vertex x] at hx
  exact exists_limitDiagram_of_functionSpaceIsoClass_eq hx
    (bifibrantConeNerve_base _) (hComparison F c hc hlim)

end StrictRepresentatives

end HigherToposTheory
