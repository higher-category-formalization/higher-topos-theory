module

public import HigherToposTheory.Chapter7.CoherentCovariantClassifierSmallFibres
public import HigherToposTheory.Chapter7.RelativeDiagramCoreProduct
import all HigherToposTheory.Chapter2.ProductSimplexTests
import all HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks

/-! The presheaf diagonal of the original compact comma is classified over the
whole site and parameter in the original coefficient universe. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The actual parameterized pointed total of the original compact index has
one small coherent relative degree classifier over the whole parameter. -/
theorem exists_smallCoherentCovariantClassifier_parameterizedPresheafDiagonal
    {S J X : SSet.{u + 1}} [S.Quasicategory] [X.Quasicategory]
    {χ : S ⟶ catInfinity.{u}} {q : J ⟶ S} (hq : ClassifiesLargeCocartesianFibration q χ)
    (R : X ⟶ functorSimplicialSet S spaces.{u}) :
    let D := (AsSmall.{u + 1} SimplexCategory)ᵒᵖ
    let b := uncurry R
    let Q := q ▷ X
    let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq.1 X
    let hp := isCartesianFibration_pointedPresheafDiagonalRelativeProjection Q b hQ
    let F := relativeDiagramDegreeCoresOverOpposite hp
    ∃ c : (S ⊗ X).op.op ⊗ nerve D ⟶ spaces.{u},
      ∀ d, let c' := lift (𝟙 ((S ⊗ X).op.op)) (SSet.const (nerveEquiv.symm d)) ≫ c
           LeftFibrationCovariantZigzag (F.obj d) (Over.mk (pullback.snd pointedSpacesProjection c')) := by
  intro D b Q hQ hp F
  let B := (S ⊗ X).op
  let E := (J ⊗ X).op
  let q₀ := opFunctor.map Q
  let π := pullback.snd pointedSpacesProjection (Q ≫ b)
  let g := opFunctor.map π
  let : (S ⊗ X).Quasicategory := quasicategory_of_innerFibration (snd S X)
  let : B.Quasicategory := quasicategory_op
  let : S.op.Quasicategory := quasicategory_op
  let : opFunctor.{u + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
  let hCart : IsCartesianFibration q₀ := hQ
  let hIso := (opFunctorCompOpFunctorIso.app (J ⊗ X))
  have hQSmall (v : Δ[0] ⟶ B) :
      IsEssentiallySmallQuasicategory.{u} (pullback q₀ v) := by
    have hPB := ((isPullback_whiskerRight_fst (T := X) q).flip.map opFunctor)
    have h := (IsPullback.of_hasPullback q₀ v).paste_horiz hPB
    let e := h.isoPullback
    have hqSmall := (exists_classifiesLargeCartesianFibration_iff hq.2.1).1
      ⟨largeOppositeClassifier χ, hq.2⟩ (v ≫ opFunctor.map (fst S X))
    let : InnerFibration q₀ := hCart.innerFibration
    let : (pullback q₀ v).Quasicategory := quasicategory_of_innerFibration (pullback.snd q₀ v)
    let : InnerFibration (opFunctor.map q) := hq.2.1.innerFibration
    let : (pullback (opFunctor.map q) (v ≫ opFunctor.map (fst S X))).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd _ _)
    exact essentiallySmall_of_categoricalEquivalence (categoricalEquivalences.of_isIso e.inv) hqSmall
  have hg : IsRightFibration g :=
    (isRightFibration_iff_rightFibrations _).2 ((leftFibrations_iff_op_rightFibrations _).1
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection))
  have hGSmall (x : E _⦋0⦌) :
      IsEssentiallySmallSpace.{u} (pullback g (SSet.const x : Δ[0] ⟶ E)) := by
    have hOp : IsPullback (opFunctorCompOpFunctorIso.app _).hom (opFunctor.map g) π hIso.hom :=
      IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality π).symm⟩
    exact isEssentiallySmallSpace_strictFiber_of_pointedClassifiedRightFibration hg
      (hOp.paste_horiz (IsPullback.of_hasPullback pointedSpacesProjection (Q ≫ b))) x
  apply exists_smallCoherentCovariantClassifier_relativeDiagramDegreeCores_of_smallFibres hp
  intro n v
  have hN : FunctorToTypes.Small.{u} (stdSimplex.obj n : SSet.{u + 1}) := by
    intro d
    let : Finite ((stdSimplex.obj n : SSet.{u + 1}).obj d) :=
      Finite.of_injective _ stdSimplex.objEquiv.injective
    infer_instance
  exact isEssentiallySmallSpace_relativeDiagramCoreFiber hp hN v
    (isEssentiallySmallQuasicategory_comp_strictFiber_of_rightFibration hg hCart hGSmall v (hQSmall v))

end
end HigherToposTheory
