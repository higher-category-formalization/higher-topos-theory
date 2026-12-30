module

public import HigherToposTheory.Chapter4.ModelCategorySmallDiagramReduction
public import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.PerfectModelRecognition
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories

/-!
# The ordinary-index reduction for the combinatorial model category

The original projective and injective diagram models give the ordinary
cones and all the objectwise model conditions. The two simplicial
comparison statements are the inputs to the reduction.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A] [IsLocallyPresentable.{u} A]

/-- The ordinary projective model for the original small diagram category
suffices for the colimit part of HTT 4.2.4.8 once the strict representative
comparison and the coherent-nerve homotopy colimit test are available. -/
theorem exists_small_colimitDiagram_of_original_projective_comparisons
    (hA : IsSimplicialModelCategory.{u} A)
    (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
    (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A)
    (hComparisons : ∀ (I : Type u) [SmallCategory I] (M : ModelCategory (I ⥤ A)),
      letI := M
      ∀ (hC : cofibrations (I ⥤ A) ≤ injectiveCofibrations I A)
        (hF : fibrations (I ⥤ A) = projectiveFibrations I A)
        (_hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A),
        Nonempty (StrictModelDiagramComparison hC hF.le) ∧
        ∀ (F : I ⥤ A) [IsCofibrant F] [IsFibrant F] (c : Cocone F)
          (hc : IsCofibrant c.pt ∧ IsFibrant c.pt),
          WeakEquivalence (colimit.desc F c) →
          IsColimitDiagram (bifibrantCoconeNerve (pointwiseBifibrantCocone
            (diagram_pointwise_bifibrant hC hF.le F) c hc)))
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ modelBifibrantNerve.{u,u+1,u} A) :
    ∃ q : simplicialRightCone K ⟶ modelBifibrantNerve.{u,u+1,u} A,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q := by
  let : HasLimitsOfSize.{u,u} A := hasLimitsOfSize_of_isLocallyPresentable
  let : (modelBifibrantNerve.{u,u+1,u} A).Quasicategory :=
    bifibrantNerve_quasicategory.{u,u+1,u,0} A hA
  apply exists_small_colimitDiagrams_of_liftedNerves.{u,u+1} _ p
  intro I _ d
  let P := projectiveDiagramModelCategory I A I₀ J₀ hI₀ hJ₀
  let : ModelCategory (I ⥤ A) := P
  obtain ⟨hF, hW, hC⟩ := projectiveDiagramModelCategory_classes I₀ J₀ hI₀ hJ₀ (J := I)
  have hC' : cofibrations (I ⥤ A) ≤ injectiveCofibrations I A :=
    hC ▸ projectiveCofibrations_le_injectiveCofibrations
  obtain ⟨⟨N⟩, hTest⟩ := hComparisons I P hC' hF hW
  exact exists_colimitDiagram_of_projective_comparisons hA hC' hF hW N hTest d

/-- The analogous reduction for the limit part of HTT 4.2.4.8 uses the
original injective diagram model and the coherent-nerve homotopy limit test. -/
theorem exists_small_limitDiagram_of_original_injective_comparisons
    (hA : IsSimplicialModelCategory.{u} A)
    (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
    (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A)
    (hComparisons : letI := hasLimitsOfSize_of_isLocallyPresentable (C := A)
      ∀ (I : Type u) [SmallCategory I] (M : ModelCategory (I ⥤ A)),
      letI := M
      ∀ (hC : cofibrations (I ⥤ A) = injectiveCofibrations I A)
        (_hF : fibrations (I ⥤ A) = injectiveFibrations I A)
        (_hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
        (hPoint : fibrations (I ⥤ A) ≤ projectiveFibrations I A),
        Nonempty (StrictModelDiagramComparison hC.le hPoint) ∧
        ∀ (F : I ⥤ A) [IsCofibrant F] [IsFibrant F] (c : Cone F)
          (hc : IsCofibrant c.pt ∧ IsFibrant c.pt),
          IsHomotopyLimit c →
          IsLimitDiagram (bifibrantConeNerve (pointwiseBifibrantCone
            (diagram_pointwise_bifibrant hC.le hPoint F) c hc)))
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ modelBifibrantNerve.{u,u+1,u} A) :
    ∃ q : simplicialLeftCone K ⟶ modelBifibrantNerve.{u,u+1,u} A,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q := by
  let : HasLimitsOfSize.{u,u} A := hasLimitsOfSize_of_isLocallyPresentable
  let : (modelBifibrantNerve.{u,u+1,u} A).Quasicategory :=
    bifibrantNerve_quasicategory.{u,u+1,u,0} A hA
  apply exists_small_limitDiagrams_of_liftedNerves.{u,u+1} _ p
  intro I _ d
  have hInjectiveLe : injectiveFibrations I A ≤ projectiveFibrations I A := by
    let P := projectiveDiagramModelCategory I A I₀ J₀ hI₀ hJ₀
    let : ModelCategory (I ⥤ A) := P
    obtain ⟨hF, hW, hC⟩ := projectiveDiagramModelCategory_classes I₀ J₀ hI₀ hJ₀ (J := I)
    rw [← hF, ← trivialCofibrations_rlp, injectiveFibrations, trivialCofibrations, hC, hW]
    exact antitone_rlp (inf_le_inf_right _ projectiveCofibrations_le_injectiveCofibrations)
  obtain ⟨M, _, _, _, _, hC, hW, hF, _, _, _⟩ :=
    exists_injectiveDiagramModelCategory I A I₀ J₀ hI₀ hJ₀
  let : ModelCategory (I ⥤ A) := M
  have hPoint : fibrations (I ⥤ A) ≤ projectiveFibrations I A := hF ▸ hInjectiveLe
  obtain ⟨⟨N⟩, hTest⟩ := hComparisons I M hC hF hW hPoint
  exact exists_limitDiagram_of_injective_comparisons hA hC hF hW hPoint N hTest d

end HigherToposTheory
