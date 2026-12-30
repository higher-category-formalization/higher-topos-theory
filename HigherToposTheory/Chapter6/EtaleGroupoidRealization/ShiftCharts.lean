module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.OneFace
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CoCartRestriction
import HigherToposTheory.Chapter2.RelativeHomotopyStrictFiber
import LeanFormalizations.Quasicategories.CofinalComposition
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter2.ArrowBifibrations

/-!
# Cartesian section charts for the shift correspondence

HTT Theorem 6.3.5.13 (b″), pp. 625–626. The terminal shift convention
follows Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open PointwiseKanExtension
noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev chartPoint (k : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm k)

private theorem chartEndpoint (k : Fin 2) :
    chartPoint k ≫ curry baseCylinder.{u} =
      functionSpaceDiagramPoint (if k = 0 then shift else 𝟙 Base) := by
  apply uncurry_injective
  have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hu := uncurry_functionSpaceDiagramPoint
    (if k = 0 then shift.{u} else 𝟙 Base) Δ[0]
  rw [hc, Category.id_comp] at hu
  rw [hu]
  fin_cases k
  · change uncurry (chartPoint 0 ≫ curry baseCylinder.{u}) = fst Base Δ[0] ≫ shift
    rw [chartPoint, ← stdSimplex.δ_one_eq_const, RelativeHomotopyStrictFiber.uncurry_face_source,
      uncurry_curry, zeroBase]
  · change uncurry (chartPoint 1 ≫ curry baseCylinder.{u}) = fst Base Δ[0] ≫ 𝟙 Base
    rw [chartPoint, ← stdSimplex.δ_zero_eq_const, RelativeHomotopyStrictFiber.uncurry_face_target,
      uncurry_curry, oneBase]

variable {Z : SSet.{u}} (q : Z ⟶ Base)

private abbrev chartProjection := pullback.snd ((ihom Base).map q) (curry baseCylinder)

private abbrev chartLeg (k : Fin 2) :=
  pullback.fst (chartProjection q) (chartPoint k) ≫
    pullback.fst ((ihom Base).map q) (curry baseCylinder)

/-- Pasting with the endpoint pullback retains the original map to Fun(Base, Z). -/
private theorem chartPullback (k : Fin 2) :
    IsPullback (chartLeg q k) (pullback.snd (chartProjection q) (chartPoint k))
      ((ihom Base).map q) (functionSpaceDiagramPoint (if k = 0 then shift else 𝟙 Base)) := by
  rw [← chartEndpoint]
  exact (IsPullback.of_hasPullback (chartProjection q) (chartPoint k)).paste_horiz
    (IsPullback.of_hasPullback ((ihom Base).map q) (curry baseCylinder))

private abbrev shiftBaseChange :=
  LeanFormalizations.Quasicategories.sectionSpaceBaseChange q shift (𝟙 Base) shift
    (Category.id_comp _)

private theorem shiftBaseChange_leg :
    inv (shiftBaseChange q) ≫ pullback.fst ((ihom Base).map q) (functionSpaceDiagramPoint shift) =
      pullback.fst ((ihom Base).map (pullback.snd q shift)) (functionSpaceDiagramPoint (𝟙 Base)) ≫
        (ihom Base).map (pullback.fst q shift) := by
  apply (cancel_epi (shiftBaseChange q)).1
  rw [IsIso.hom_inv_id_assoc, ← Category.assoc]
  apply uncurry_injective
  rw [uncurry_natural_right]
  change _ = (sectionSpaceHomEquiv (pullback.snd q shift) (𝟙 Base) _
    (shiftBaseChange q)).val ≫ pullback.fst q shift
  rw [shiftBaseChange, LeanFormalizations.Quasicategories.sectionSpaceBaseChange,
    Equiv.apply_symm_apply, pullback.lift_fst]
  change _ = uncurry (𝟙 _ ≫ _)
  rw [Category.id_comp]

/-- The two full subcategories in the transport correspondence, with strict
projection formulas for the shifted and unshifted sections. -/
private theorem shiftCharts (hq : IsCartesianFibration q) :
    let r := pullback.snd q shift
    let m := pullback.snd ((ihom Base).map q) (curry baseCylinder)
    ∃ (i : (cartesianSections r : SSet.{u}) ⟶ correspondenceFiber m 0)
      (j : (cartesianSections q : SSet.{u}) ⟶ correspondenceFiber m 1),
      SimplicialMap.IsFullyFaithful i ∧ SimplicialMap.IsFullyFaithful j ∧
      i ≫ pullback.fst m (chartPoint 0) ≫ pullback.fst ((ihom Base).map q) (curry baseCylinder) =
        sectionInclusion r ≫ (ihom Base).map (pullback.fst q shift) ∧
      j ≫ pullback.fst m (chartPoint 1) ≫ pullback.fst ((ihom Base).map q) (curry baseCylinder) =
        sectionInclusion q := by
  intro r m
  let e₀ : sectionSpace r (𝟙 Base) ≅ correspondenceFiber m 0 :=
    (asIso (shiftBaseChange q)).symm ≪≫ (chartPullback q 0).isoPullback.symm
  let e₁ : sectionSpace q (𝟙 Base) ≅ correspondenceFiber m 1 :=
    (chartPullback q 1).isoPullback.symm
  let : InnerFibration q := hq.innerFibration
  let : InnerFibration r :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q shift) hq).innerFibration
  let := quasicategory_sectionSpace_of_innerFibration r (𝟙 Base)
  let := quasicategory_sectionSpace_of_innerFibration q (𝟙 Base)
  refine ⟨(cartesianSections r).ι ≫ e₀.hom, (cartesianSections q).ι ≫ e₁.hom,
    (isFullyFaithful_fullSubcategory_ι (cartesianSectionsProperty r)).comp
      (((SimplicialMap.isGeometricEquivalence_iff e₀.hom).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e₀.hom)).1),
    (isFullyFaithful_fullSubcategory_ι (cartesianSectionsProperty q)).comp
      (((SimplicialMap.isGeometricEquivalence_iff e₁.hom).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e₁.hom)).1), ?_, ?_⟩
  · change (_ ≫ inv (shiftBaseChange q) ≫ (chartPullback q 0).isoPullback.inv) ≫
      chartLeg q 0 = _
    rw [Category.assoc, Category.assoc, IsPullback.isoPullback_inv_fst]
    exact (congrArg ((cartesianSections r).ι ≫ ·) (shiftBaseChange_leg q)).trans
      (Category.assoc _ _ _).symm
  · change (_ ≫ (chartPullback q 1).isoPullback.inv) ≫ chartLeg q 1 = _
    rw [Category.assoc, IsPullback.isoPullback_inv_fst]
    rfl

end

end HigherToposTheory.ShiftSection
