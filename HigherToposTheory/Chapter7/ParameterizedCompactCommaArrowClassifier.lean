module

public import HigherToposTheory.Chapter7.RelativeDegreeCoreRightFibrationClassifier
public import HigherToposTheory.Chapter7.ParameterizedCompactCommaSmallClassifier
import HigherToposTheory.Chapter3.EquivalentCartesianFibrations
import all HigherToposTheory.Chapter2.ProductSimplexTests

/-! The literal classifier of the original compact index pulls back over the
whole presheaf parameter, giving one coherent classifier of the entire pointed
degree-core arrow in the original spaces universe. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Over the product site, the opposite of the actual parameterized index has
the original Cartesian classifier pulled back along the original first projection. -/
theorem classifiesLargeCartesianFibration_parameterizedPresheafIndex_op
    {S J X : SSet.{u + 1}} {χ : S ⟶ catInfinity.{u}} {q : J ⟶ S}
    (hq : ClassifiesLargeCocartesianFibration q χ) :
    ClassifiesLargeCartesianFibration (opFunctor.map (q ▷ X))
      (opFunctor.map (fst S X) ≫ largeOppositeClassifier χ) := by
  let : opFunctor.{u + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
  have h := ((isPullback_whiskerRight_fst (T := X) q).flip.map opFunctor)
  let b := opFunctor.map (fst S X)
  let Q := ambientUniversalProjection.{u}.hom
  let c := largeOppositeClassifier χ
  have hc := hq.2.2.pullback_snd hq.2.1 (isCartesianFibration_ambientPullback c) b
  exact ⟨isCartesianFibration_of_isPullback h hq.2.1,
    (CartesianFibrationsEquivalent.of_iso h.isoPullback h.isoPullback_hom_snd).trans
      (hc.trans (.of_iso (pullbackLeftPullbackSndIso Q c b) (pullbackLeftPullbackSndIso_hom_snd Q c b)))⟩

set_option backward.isDefEq.respectTransparency false in
/-- One small coherent arrow classifier simultaneously compares the original
parameterized pointed total and the original compact index in every degree. -/
theorem exists_smallCoherentCovariantClassifier_parameterizedPresheafDiagonalArrow
    {S J X : SSet.{u + 1}} [S.Quasicategory] [X.Quasicategory]
    {χ : S ⟶ catInfinity.{u}} {q : J ⟶ S}
    (hq : ClassifiesLargeCocartesianFibration q χ) (R : X ⟶ functorSimplicialSet S spaces.{u}) :
    let B := (S ⊗ X).op
    let D := (AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2
    let Q := q ▷ X
    let b := uncurry R
    let p := pullback.snd pointedSpacesProjection (Q ≫ b)
    let g := opFunctor.map p
    let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq.1 X
    let hT := isCartesianFibration_pointedPresheafDiagonalRelativeProjection Q b hQ
    ∃ hg : IsRightFibration g,
      let F := relativeDiagramDegreeCoresRightFibrationArrow
        ((isRightFibration_iff_rightFibrations _).1 hg) hQ hT
      let U := SSet.uliftFunctor.{u + 2, u + 1}
      ∃ c : B.op ⊗ nerve D ⟶ spaces.{u},
        (∃ (G : D ⥤ Over B.op) (η : F ⟶ G), (∀ d, covariantHEquivalences B.op (η.app d)) ∧
          leftFibrations (relativeNerveOverProjection G) ∧
          LeftFibrationCovariantZigzag (Over.mk (U.map (relativeNerveOverProjection G)))
            (Over.mk (pullback.snd pointedSpacesProjection (U.map c ≫ spacesValueUniverseLift.{u})))) ∧
        ∀ d, let c' := lift (𝟙 B.op) (SSet.const (nerveEquiv.symm d)) ≫ c
             LeftFibrationCovariantZigzag (F.obj d) (Over.mk (pullback.snd pointedSpacesProjection c')) := by
  intro B D Q b p g hQ hT
  let : (S ⊗ X).Quasicategory := quasicategory_of_innerFibration (snd S X)
  let : B.Quasicategory := quasicategory_op
  have hg : IsRightFibration g :=
    (isRightFibration_iff_rightFibrations _).2 ((leftFibrations_iff_op_rightFibrations _).1
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection))
  have hOp : IsPullback (opFunctorCompOpFunctorIso.app _).hom (opFunctor.map g) p
      (opFunctorCompOpFunctorIso.app (J ⊗ X)).hom :=
    IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality p).symm⟩
  refine ⟨hg, ?_⟩
  exact exists_smallCoherentCovariantClassifier_relativeDegreeCoreRightFibrationArrow
    (classifiesLargeCartesianFibration_parameterizedPresheafIndex_op (X := X) hq) hg
    (hOp.paste_horiz (IsPullback.of_hasPullback pointedSpacesProjection (Q ≫ b)))

end
end HigherToposTheory
