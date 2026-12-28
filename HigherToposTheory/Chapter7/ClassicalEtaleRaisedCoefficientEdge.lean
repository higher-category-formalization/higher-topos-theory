module

public import HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import all HigherToposTheory.Chapter7.ClassicalEtaleConstantChartEdge
import all HigherToposTheory.Chapter7.ClassicalEtaleBifibrantCoefficientEdge

import all HigherToposTheory.Chapter7.ClassicalEtaleConstantChartEndpoint
import all HigherToposTheory.Chapter7.ClassicalEtaleConstantChart
import all HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
import all HigherToposTheory.Chapter7.HypercoverFixedLocalHomEquivalence
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCocone
import all HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter4.OriginalThinConeHomTest
import all HigherToposTheory.Chapter6.LocalModelStructure.StrictPresheafComparison
import all HigherToposTheory.Chapter7.BoundedHypercoverKanTestNaturality
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafHomChart

/-! Readback of the strict constant coefficient map. -/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open EnrichedFunctorCategory DerivedHypercoverColimit HypercoverExInfinity
  LocalModelStructure RestrictionEquivalence StrictSimplicialDiagrams

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

variable (C : Type u) [SmallCategory C]

variable {X : C} (hX : IsTerminal X)

/-- The literal constant presheaf morphism on the original Kan coefficient map. -/
@[expose] public def constantCoefficientDiagram
    {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    HoyoisLocalizedComparison.constantCoefficient (C := C) Y.obj ⟶
      HoyoisLocalizedComparison.constantCoefficient (C := C) Z.obj :=
  (Functor.const Cᵒᵖ).map f.hom

private theorem raisedConstantTest_stageZero {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    SSet.yonedaEquiv.symm ((spacesEdgeOfHom f).map (raisedConstantTest C hX)).edge =
      (completedPresheafEdge C (constantCoefficientDiagram C f)).val := by
  let e := raisedPresheafNerveIso C
  let U := HypercoverExInfinity.unit (D := Cᵒᵖ ⥤ SSet.{u})
  let s := kanBifibrantNerveIso.inv.app (op ⦋1⦌) (spacesEdgeOfHom f).edge
  let K := bifibrantObjects (⊤ : ObjectProperty SSet.{u})
  let := (presheafProjectiveModel C).model
  let T := bifibrantDiagrams (presheafIndex C) (⊤ : ObjectProperty SSet.{u})
  let D₀ := supportedEnrichedDiagonal (presheafIndex C) T K (constantStrict_bifibrant hX)
  let D₁ := StrictSimplicialDiagrams.fullInclusion (projectiveBifibrant_objectwiseKan (C := C))
  let D := (D₀.comp SSet.{u} D₁).comp SSet.{u} (pointwiseToPresheaves C)
  let A := ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨0⟩⟩)
  let B := ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨1⟩⟩)
  have hs : kanBifibrantNerveIso.hom.app (op ⦋1⦌) s = (spacesEdgeOfHom f).edge :=
    Iso.inv_hom_id_app_apply kanBifibrantNerveIso _ _
  obtain ⟨hY, hZ, hf'⟩ := bifibrantInverseEdge_map_eq f s hs
  apply (cancel_mono e.hom).1
  rw [completedPresheafEdge_eq_stageZero]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have hLeft := congrArg (e.hom.app (op ⦋1⦌))
    (SSet.yonedaEquiv.apply_symm_apply ((spacesEdgeOfHom f).map (raisedConstantTest C hX)).edge)
  refine hLeft.trans ?_
  unfold stageZeroPresheafEdge
  erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  refine Eq.trans ?_ (congrArg ((SimplicialNerve.map U).app (op ⦋1⦌))
    (SSet.yonedaEquiv.apply_symm_apply (rawEdge (constantCoefficientDiagram C f)))).symm
  change ((s.comp SSet.{u} D₀).comp SSet.{u} D₁).comp SSet.{u} (pointwiseCompletedPresheaves C) =
    (rawEdge (constantCoefficientDiagram C f)).comp SSet.{u} U
  simp only [pointwiseCompletedPresheaves, ← EnrichedFunctor.comp_assoc]
  have hD : s.comp SSet.{u} D = rawEdge (constantCoefficientDiagram C f) := by
    rw [← ordinaryToSimplicialNerve_simplicialNerveEdgeHom s]
    change (ordinaryChainSimplex (ComposableArrows.mk₁ (simplicialNerveEdgeHom s))).comp SSet.{u} D =
      ordinaryChainSimplex (ComposableArrows.mk₁
        (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (constantCoefficientDiagram C f))))
    let Df : EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} K.FullSubcategory)
        (ForgetEnrichment SSet.{u} (Cᵒᵖ ⥤ SSet.{u})) := D
    refine (ordinaryChainSimplex_comp Df (ComposableArrows.mk₁ (simplicialNerveEdgeHom s))).trans ?_
    let g := ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (constantCoefficientDiagram C f))
    suffices h : ComposableArrows.mk₁ (simplicialNerveEdgeHom s) ⋙ underlyingFunctor Df =
        ComposableArrows.mk₁ g from congrArg (fun z ↦ ordinaryChainSimplex z) h
    refine ComposableArrows.ext₁
      (constantStrictObj A.obj |>.trans (congrArg (Functor.const Cᵒᵖ).obj hY.symm))
      (constantStrictObj B.obj |>.trans (congrArg (Functor.const Cᵒᵖ).obj hZ.symm)) ?_
    change (underlyingFunctor Df).map (simplicialNerveEdgeHom s) = eqToHom _ ≫ g ≫ eqToHom _
    let F := ForgetEnrichment.equiv SSet.{u} (D := Cᵒᵖ ⥤ SSet.{u})
    apply F.functor.map_injective
    rw [F.functor.map_comp, F.functor.map_comp, eqToHom_map, eqToHom_map]
    have hg : F.functor.map g = constantCoefficientDiagram C f :=
      Equiv.symm_apply_apply _ _
    have hpt : eHomEquiv SSet.{u} (simplicialNerveEdgeHom s) =
        eHomEquiv SSet.{u} (kanEdgeMap s) := (Equiv.apply_symm_apply _ _).symm
    have hDf : Df.map (s.obj ⟨⟨0⟩⟩) (s.obj ⟨⟨1⟩⟩) =
        ((nativeEnrichedDiagonal (presheafIndex C)).comp SSet.{u} (strictToPresheaf C)).map A.obj B.obj := by
      simp only [Df, D, D₀, D₁, pointwiseToPresheaves, forgetPointwiseProperty, supportedEnrichedDiagonal,
        StrictSimplicialDiagrams.fullInclusion, EnrichedFunctor.comp_map, Category.id_comp, Category.comp_id]
      rfl
    have hmap : F.functor.map ((underlyingFunctor Df).map (simplicialNerveEdgeHom s)) =
        (eHomEquiv SSet.{u}).symm (eHomEquiv SSet.{u} (kanEdgeMap s) ≫
          ((nativeEnrichedDiagonal (presheafIndex C)).comp SSet.{u} (strictToPresheaf C)).map A.obj B.obj) :=
      congrArg (eHomEquiv SSet.{u}).symm ((eHomEquiv_underlyingFunctor_map Df _).trans
        (congrArg₂ (· ≫ ·) hpt hDf))
    rw [hmap, hg]
    rw [constantStrict_morphism, hf']
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]
    rfl
  have h := congrArg (fun z ↦ z.comp SSet.{u} U) hD
  simpa only [D, ← EnrichedFunctor.comp_assoc] using h


end

end HigherToposTheory.HoyoisTestSpaceNaturality
