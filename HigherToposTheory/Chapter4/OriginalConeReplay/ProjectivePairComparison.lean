module

import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralDiagramEvaluation
import all HigherToposTheory.Chapter5.CoherentNervePostcomposition
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe s a h

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "N" => simplicialNerveFunctor
local notation "RMMap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  (I : SmallSimplicialCategory.{s})
  (P P' : ObjectProperty (EnrichedFunctorCategory SSet.{s} I A))
  (U : ObjectProperty A)
  (hPU : ∀ (G : P.FullSubcategory) (i : I), U (G.obj.toEnrichedFunctor.obj i))
  (hPU' : ∀ (G : P'.FullSubcategory) (i : I), U (G.obj.toEnrichedFunctor.obj i))
  (h : P ≤ P') {S : SSet.{s}} (w : coherentRealization.obj S ⟶ I)

private abbrev includeEnrichment :
    evaluationEnrichedCategory I P ⟶ evaluationEnrichedCategory I P' :=
  simplicialEnrichmentULiftMap P.FullSubcategory (fullInclusion h)

private theorem fullInclusionNerve_refl : fullInclusionNerve (le_rfl (a := U)) = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro σ
  change σ.comp SSet.{s} (fullInclusion (le_rfl (a := U))) = σ
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (σ.map x y ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp only [Category.comp_id]

private theorem literalEvaluation_fullInclusion :
    (N).map (includeEnrichment I P P' h) ≫ evaluateOriginal I P' U hPU' w =
      evaluateOriginal I P U hPU w := by
  unfold evaluateOriginal
  rw [← Category.assoc, simplicialNerveEnrichmentULiftIso_naturality, Category.assoc]
  change _ ≫ (fullInclusionNerve h ≫ restriction I P' U hPU' w) = _
  rw [restriction_fullInclusion I P U hPU h le_rfl hPU' w, fullInclusionNerve_refl,
    CategoryTheory.Functor.map_id]
  exact congrArg (fun m ↦ (simplicialNerveEnrichmentULiftIso
    (ForgetEnrichment SSet.{s} P.FullSubcategory)).hom ≫ m) (Category.comp_id _)

private theorem includeEnrichment_vertex (F : P.FullSubcategory) :
    ((N).map (includeEnrichment I P P' h)).app (op ⦋0⦌) (diagramVertex I P F) =
      diagramVertex I P' ((fullInclusion h).obj F) := by
  apply (coherentNerveVertexEquiv (evaluationEnrichedCategory I P')).injective
  rw [coherentNerveVertexEquiv_naturality, diagramVertex_label, diagramVertex_label]
  rfl

/-- Pairwise full faithfulness of the smaller restriction supplies the exact
pair comparison for its original objects in the larger diagram category. -/
theorem literalEvaluation_pair_of_fullInclusion (F G : P.FullSubcategory)
    (h₀ : IsIso (coherentNerveRightMappingToHom (diagramVertex I P F) (diagramVertex I P G)))
    (h₁ : IsIso (coherentNerveRightMappingToHom
      (diagramVertex I P' ((fullInclusion h).obj F)) (diagramVertex I P' ((fullInclusion h).obj G))))
    (hW : simplicialGeometricWeakEquivalences
      (RMMap (evaluateOriginal I P U hPU w) (diagramVertex I P F) (diagramVertex I P G))) :
    simplicialGeometricWeakEquivalences
      (RMMap (evaluateOriginal I P' U hPU' w)
        (diagramVertex I P' ((fullInclusion h).obj F)) (diagramVertex I P' ((fullInclusion h).obj G))) := by
  let L := includeEnrichment I P P' h
  let x := diagramVertex I P F
  let y := diagramVertex I P G
  have hm : IsIso (homMap L (coherentNerveVertexEquiv_naturality L x).symm
      (coherentNerveVertexEquiv_naturality L y).symm) := by
    unfold homMap
    have : IsIso (L.map (coherentNerveVertexEquiv _ x) (coherentNerveVertexEquiv _ y)) := by
      change IsIso (L.map (coherentNerveVertexEquiv _ (diagramVertex I P F))
        (coherentNerveVertexEquiv _ (diagramVertex I P G)))
      rw [diagramVertex_label, diagramVertex_label]
      change IsIso ((SSet.uliftFunctor.{a,s}).map (𝟙 (F.obj ⟶[SSet.{s}] G.obj)))
      infer_instance
    infer_instance
  let : IsIso (coherentNerveRightMappingToHom (((N).map L).app _ x) (((N).map L).app _ y)) := by
    change IsIso (coherentNerveRightMappingToHom (((N).map L).app _ (diagramVertex I P F))
      (((N).map L).app _ (diagramVertex I P G)))
    rw [includeEnrichment_vertex, includeEnrichment_vertex]
    exact h₁
  have : IsIso ((Q).map (RMMap ((N).map L) x y) ≫ coherentNerveRightMappingToHom
      (((N).map L).app _ x) (((N).map L).app _ y)) := by
    rw [coherentNerveRightMappingToHom_naturality]
    infer_instance
  let : IsIso ((Q).map (RMMap ((N).map L) x y)) :=
    IsIso.of_isIso_comp_right ((Q).map (RMMap ((N).map L) x y))
      (coherentNerveRightMappingToHom (((N).map L).app _ x) (((N).map L).app _ y))
  have hcomp : IsIso ((Q).map (RMMap ((N).map L) x y) ≫
      (Q).map (RMMap (evaluateOriginal I P' U hPU' w) (((N).map L).app _ x) (((N).map L).app _ y))) := by
    rw [← Functor.map_comp, ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    have hf := literalEvaluation_fullInclusion I P P' U hPU hPU' h w
    have hw : simplicialGeometricWeakEquivalences
        (RMMap ((N).map L ≫ evaluateOriginal I P' U hPU' w) x y) :=
      Eq.mpr (congrArg (fun g ↦ simplicialGeometricWeakEquivalences (RMMap g x y)) hf) hW
    exact Localization.inverts (Q) _ _ hw
  have hmap := geometric_of_isIso_localized _ ((isIso_comp_left_iff _ _).1 hcomp)
  exact Eq.mp (congrArg₂ (fun x y ↦ simplicialGeometricWeakEquivalences
    (RMMap (evaluateOriginal I P' U hPU' w) x y)) (includeEnrichment_vertex I P P' h F)
      (includeEnrichment_vertex I P P' h G)) hmap

end

end HigherToposTheory.StrictSimplicialDiagrams
