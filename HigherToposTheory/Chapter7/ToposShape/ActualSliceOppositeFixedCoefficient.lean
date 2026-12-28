module
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeSectionFibration
public import HigherToposTheory.Chapter7.ToposShape.RepresentableSliceMapping
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeSectionFibration
import all HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import all HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import all HigherToposTheory.Chapter3.MarkedDiagramHomLiftingObject
import all HigherToposTheory.Chapter7.ToposShape.CoefficientRightFibrations
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients

/-!
# Fixed coefficients in the bivariate marked slice evaluation

Restricting the chosen bivariate spaces coefficient to a single coefficient
recovers the established fixed-space coefficient section. Pulling back the
ordinary universal overcategory on this restriction gives the existing
fixed-slice section comparison over any test diagram of spaces.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v
namespace HigherToposTheory.ToposShape

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem markedCoefficientFamily_formula {B T K : SSet.{v}} (b : T ⟶ B)
    (Z : MarkedSSetOver B)
    (j : Over.mk b ⟶ Over.mk (MarkedSSet.coefficientProjection K Z)) :
    let i := pullback.fst ((ihom (MarkedSSet.flat.obj K)).map Z.hom)
      (curry (snd (MarkedSSet.flat.obj K) (MarkedSSet.sharp.obj B)))
    ((MarkedSSet.coefficientOverHomEquiv K (Over.mk b) Z).symm j).left =
      MarkedSSet.sharpFamily T (MarkedSSet.flat.obj K) Z.left
        (j.left ≫ MarkedSSet.markedCoreFunctor.map i) := by
  intro i
  rw [MarkedSSet.sharpFamily_apply, MarkedSSet.sharpCoreAdjunction.homEquiv_naturality_right_symm]
  have hβ : (β_ (MarkedSSet.sharp.obj T) (MarkedSSet.flat.obj K)).hom =
      (β_ (MarkedSSet.flat.obj K) (MarkedSSet.sharp.obj T)).inv :=
    SymmetricCategory.braiding_swap_eq_inv_braiding _ _
  rw [hβ]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem markedCoefficientFamily_pre {B T K L : SSet.{v}} (b : T ⟶ B)
    (Z : MarkedSSetOver B)
    (j : Over.mk b ⟶ Over.mk (MarkedSSet.coefficientProjection K Z))
    (k : L ⟶ K) :
    ((MarkedSSet.coefficientOverHomEquiv L (Over.mk b) Z).symm
      (j ≫ coefficientProjectionPre k Z)).left =
      (MarkedSSet.sharp.obj T ◁ MarkedSSet.flat.map k) ≫
        ((MarkedSSet.coefficientOverHomEquiv K (Over.mk b) Z).symm j).left := by
  rw [markedCoefficientFamily_formula, markedCoefficientFamily_formula]
  let i := pullback.fst ((ihom (MarkedSSet.flat.obj K)).map Z.hom)
    (curry (snd (MarkedSSet.flat.obj K) (MarkedSSet.sharp.obj B)))
  let i' := pullback.fst ((ihom (MarkedSSet.flat.obj L)).map Z.hom)
    (curry (snd (MarkedSSet.flat.obj L) (MarkedSSet.sharp.obj B)))
  have h :
      (j ≫ coefficientProjectionPre k Z).left ≫ MarkedSSet.markedCoreFunctor.map i' =
        (j.left ≫ MarkedSSet.markedCoreFunctor.map i) ≫
          MarkedSSet.markedCoreFunctor.map ((pre (MarkedSSet.flat.map k)).app Z.left) := by
    have hPre : (coefficientProjectionPre k Z).left =
        MarkedSSet.markedCoreFunctor.map (coefficientCotensorPre k Z).left := by
      apply (cancel_mono (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor L Z).left).ι).1
      rw [coefficientProjectionPre_left_ι, MarkedSSet.markedCoreMap_ι]
    rw [Over.comp_left, hPre, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, coefficientCotensorPre_left_fst]
  rw [h]
  exact MarkedSSet.sharpFamily_pre (MarkedSSet.flat.map k) _

set_option backward.isDefEq.respectTransparency false in
private theorem markedPointCoefficientFamily_eval {B T : SSet.{v}} (b : T ⟶ B)
    (Z : MarkedSSetOver B)
    (j : Over.mk b ⟶ Over.mk (MarkedSSet.coefficientProjection (Δ[0] : SSet.{v}) Z)) :
    let z := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
    lift (𝟙 T) (SSet.const z) ≫
        ((MarkedSSet.coefficientOverHomEquiv (Δ[0] : SSet.{v}) (Over.mk b) Z).symm j).left.hom =
      j.left ≫ (coefficientProjectionPointIso Z).hom.left ≫ (MarkedSSet.markedCore Z.left).ι := by
  intro z
  rw [markedCoefficientFamily_formula, MarkedSSet.sharpFamily_apply]
  let P := MarkedSSet.flat.obj (Δ[0] : SSet.{v})
  let f := pullback.fst ((ihom P).map Z.hom) (curry (snd P (MarkedSSet.sharp.obj B)))
  let a := j.left ≫ MarkedSSet.markedCoreFunctor.map f
  let m := (MarkedSSet.sharpCoreAdjunction.homEquiv T _).symm a
  let i := (MarkedSSet.ihomSubcomplex P Z.left).ι
  have hm : m.hom = a ≫ (MarkedSSet.markedCore _).ι := rfl
  have hβ : lift (𝟙 T) (SSet.const z) ≫ (β_ (MarkedSSet.sharp.obj T) P).hom.hom =
      lift (SSet.const z) (𝟙 T) := by
    change lift (𝟙 T) (SSet.const z) ≫ (β_ T (Δ[0] : SSet.{v})).hom = _
    exact lift_braiding_hom _ _
  change lift (𝟙 T) (SSet.const z) ≫
      ((β_ (MarkedSSet.sharp.obj T) P).hom ≫ uncurry m).hom =
    j.left ≫ (coefficientProjectionPointIso Z).hom.left ≫ (MarkedSSet.markedCore Z.left).ι
  rw [MarkedSSet.comp_hom, ← Category.assoc, hβ]
  have hu : (uncurry m).hom = uncurry (m.hom ≫ i) :=
    MarkedSSet.tensorHomUnderlying_uncurryHom m
  rw [hu, ← comp_evalAtVertex]
  have hp : evalAtVertex z Z.left.obj = pointCotensorNatIso.hom.app Z.left.obj := by
    rw [← Category.id_comp (evalAtVertex z Z.left.obj), comp_evalAtVertex,
      uncurry_id_eq_ev, pointCotensorNatIso_hom_app]
  rw [hp, coefficientProjectionPointIso_hom_left_comp_ι, hm]
  simp only [a, i, f, Category.assoc, MarkedSSet.markedCoreMap_ι_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem markedCoefficientFamily_eval {B T K : SSet.{v}} (b : T ⟶ B)
    (Z : MarkedSSetOver B)
    (j : Over.mk b ⟶ Over.mk (MarkedSSet.coefficientProjection K Z)) (k : K _⦋0⦌) :
    lift (𝟙 T) (SSet.const k) ≫
        ((MarkedSSet.coefficientOverHomEquiv K (Over.mk b) Z).symm j).left.hom =
      (j ≫ coefficientProjectionPre (SSet.const k) Z).left ≫
        (coefficientProjectionPointIso Z).hom.left ≫ (MarkedSSet.markedCore Z.left).ι := by
  rw [← markedPointCoefficientFamily_eval b]
  rw [markedCoefficientFamily_pre, MarkedSSet.comp_hom, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [MarkedSSet.whiskerLeft_hom]
  change _ = lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
    (T ◁ (SSet.const k : (Δ[0] : SSet.{v}) ⟶ K))
  rw [lift_whiskerLeft, SSet.comp_const]

/-- The chosen inverse-image coefficient section pulled back to the space
diagram through its marked opposite-fibre classifier. -/
def chosenSliceOppositeSpacesCoefficient {T : SSet.{v + 2}}
    {ψ : sliceClassifierSpaces.{v}.op ⟶ (LTop.{v} : SSet.{v + 2})}
    (d : T ⟶ sliceClassifierSpaces.{v}) :
    let b := d ≫ actualSliceOppositeBase ψ
    let K := (SSet.uliftFunctor.{v + 2, v + 1}).obj spaces.{v}.op
    Over.mk (𝟙 T) ⟶
      (Over.pullback b).obj (Over.mk (MarkedSSet.coefficientProjection K lTopMarkedFibration.{v})) := by
  intro b K
  let q := MarkedSSet.coefficientProjection K lTopMarkedFibration.{v}
  let F : (LTop.{v} : SSet.{v + 2}).op ⟶ _ :=
    lTopSpacesCoeffSection.{v}.left ≫ (lTopInverseImageCoeffSub spaces.{v}).ι
  have hF : F ≫ q = 𝟙 ((LTop.{v} : SSet.{v + 2}).op) :=
    (Category.assoc _ _ _).trans (Over.w lTopSpacesCoeffSection.{v})
  exact Over.homMk (pullback.lift (b ≫ F) (𝟙 T) (by
    change (b ≫ F) ≫ q = 𝟙 T ≫ b
    rw [Category.assoc, hF, Category.comp_id]
    exact (Category.id_comp b).symm)) (pullback.lift_snd _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- With its coefficient held at a fixed space, the bivariate evaluation is
the pullback of the existing Cartesian space section. -/
theorem chosenSliceOppositeSpacesCoefficient_eval {T : SSet.{v + 2}}
    {ψ : sliceClassifierSpaces.{v}.op ⟶ (LTop.{v} : SSet.{v + 2})}
    (d : T ⟶ sliceClassifierSpaces.{v}) (k : spaces.{v} _⦋0⦌) :
    lift (𝟙 T) (SSet.const (ULift.up (opObjEquiv.symm k))) ≫
      (actualSliceOppositeCoefficientFamily d (chosenSliceOppositeSpacesCoefficient (ψ := ψ) d)).left.hom =
      (d ≫ actualSliceOppositeBase ψ) ≫ lTopCartesianSpaceSection k := by
  let b := d ≫ actualSliceOppositeBase ψ
  let K := (SSet.uliftFunctor.{v + 2, v + 1}).obj spaces.{v}.op
  let Z := lTopMarkedFibration.{v}
  let q := MarkedSSet.coefficientProjection K Z
  let F := lTopSpacesCoeffSection.{v}.left ≫ (lTopInverseImageCoeffSub spaces.{v}).ι
  let s := chosenSliceOppositeSpacesCoefficient (ψ := ψ) d
  have hS : s.left ≫ pullback.fst q b = b ≫ F := pullback.lift_fst _ _ _
  unfold actualSliceOppositeCoefficientFamily
  rw [markedCoefficientFamily_eval]
  change ((s.left ≫ pullback.fst q b) ≫ (coefficientProjectionPre (spaceOpPoint k) Z).left) ≫
      (coefficientProjectionPointIso Z).hom.left ≫ (MarkedSSet.markedCore Z.left).ι =
    b ≫ lTopCartesianSpaceSection k
  rw [hS, lTopCartesianSpaceSection, lTopSpaceCoeffPointSection_left]
  simp only [F, Z, Category.assoc]

private theorem RightFibrationZigzag.pullback_local {B T : SSet.{v}} (b : T ⟶ B)
    {P Q : Over B} (h : RightFibrationZigzag P Q) :
    RightFibrationZigzag ((Over.pullback b).obj P) ((Over.pullback b).obj Q) := by
  unfold RightFibrationZigzag at h
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel A C h =>
    obtain ⟨hA, hC, f, hf⟩ := h
    exact .of_pointwise (rightFibrations.pullback_snd _ _ hA)
      (rightFibrations.pullback_snd _ _ hC) ((Over.pullback b).map f)
      (rightFibrationPointwiseEquivalence_baseChange b hA hC hf)

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the bivariate evaluation of the chosen spaces coefficient
recovers the fixed-slice section comparison over an arbitrary space diagram. -/
theorem rightFibrationZigzag_chosenSliceOppositeCoefficientFixedSlice
    {T : SSet.{v + 2}}
    {ψ : sliceClassifierSpaces.{v}.op ⟶ (LTop.{v} : SSet.{v + 2})}
    (d : T ⟶ sliceClassifierSpaces.{v}) (k : spaces.{v} _⦋0⦌) :
    let S := (LTop.{v} : SSet.{v + 2}).op
    let b := d ≫ actualSliceOppositeBase ψ
    let i := lift (𝟙 T) (SSet.const (ULift.up (opObjEquiv.symm k)))
    let evaluation := (actualSliceOppositeCoefficientFamily d
      (chosenSliceOppositeSpacesCoefficient (ψ := ψ) d)).left.hom
    RightFibrationZigzag
      ((Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection
        (SSet.const (lTopOpVertex (spaceSliceTopos k) (isInfinityTopos_spaceSliceTopos k)) :
          (Δ[0] : SSet.{v + 2}) ⟶ S))))
      ((Over.pullback i).obj (Over.mk (pullback.snd lTopOverInitialProj.{v} evaluation))) := by
  intro S b i evaluation
  let q := lTopOverInitialProj.{v}
  let l := lTopCartesianSpaceSection k
  have hEval : i ≫ evaluation = b ≫ l := chosenSliceOppositeSpacesCoefficient_eval d k
  let P := (Over.pullback b).obj (Over.mk (pullback.snd q l))
  let Q := (Over.pullback i).obj (Over.mk (pullback.snd q evaluation))
  let eP := pullbackLeftPullbackSndIso q l b
  let eQ := pullbackLeftPullbackSndIso q evaluation i
  let eM := pullback.congrHom (rfl : q = q) hEval.symm
  have heP : eP.hom ≫ pullback.snd q (b ≫ l) = P.hom :=
    pullbackLeftPullbackSndIso_hom_snd _ _ _
  have heQ : eQ.inv ≫ Q.hom = pullback.snd q (i ≫ evaluation) := by
    rw [Iso.inv_comp_eq]
    exact (pullbackLeftPullbackSndIso_hom_snd _ _ _).symm
  have heM : eM.hom ≫ pullback.snd q (i ≫ evaluation) = pullback.snd q (b ≫ l) := by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    rw [pullback.lift_snd, Category.comp_id]
  let e : P ≅ Q := Over.isoMk (eP ≪≫ eM ≪≫ eQ.symm) (by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, heQ, heM, heP])
  have hZ := (rightFibrationZigzag_lTopSlice_to_universalSections k).pullback_local b
  let : S.Quasicategory := quasicategory_op (X := (LTop.{v} : SSet.{v + 2}))
  let : InnerFibration lTopMarkedFibration.{v}.hom.hom :=
    isCartesianFibration_lTopMarkedFibration.{v}.innerFibration
  let : lTopMarkedFibration.{v}.left.obj.Quasicategory :=
    quasicategory_of_innerFibration lTopMarkedFibration.{v}.hom.hom
  have hQ : rightFibrations q := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)
  have hP₀ : rightFibrations P.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hQ)
  have hQ₀ : rightFibrations Q.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hQ)
  have he : SimplicialMap.IsCategoricalEquivalence e.hom.left := .of_isIso ((Over.forget T).mapIso e).hom
  exact hZ.trans (.of_pointwise hP₀ hQ₀ e.hom
    ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hP₀ hQ₀).2 he))

end
end HigherToposTheory.ToposShape
