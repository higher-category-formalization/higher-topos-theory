module

public import HigherToposTheory.Chapter7.RelativeDiagramCoreRightFibrationRealization
public import HigherToposTheory.Chapter7.RelativeDiagramDiagonalRecognition
public import HigherToposTheory.Chapter7.RelativeDiagramDiagonalProduct
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter2.CovariantSimplicialModel
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import all HigherToposTheory.Chapter7.RelativeDiagramCoreProduct
import all HigherToposTheory.Chapter7.RelativeDiagramCoreRightFibration
import all HigherToposTheory.Chapter7.CompactArrowCommaDegrees
import all HigherToposTheory.Chapter7.RelativeDiagramDiagonalProduct
import all HigherToposTheory.Chapter7.RelativeDiagramCoreRightFibrationRealization
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit

/-! The relative-core diagonal of a right fibration over a Cartesian index
compares to the actual pullback along diagonal evaluation. -/

public section

open CategoryTheory Limits MonoidalClosed SSet
open HigherToposTheory.BisimplicialDiagonal LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

noncomputable section

variable {T E B : SSet.{u}} {g : T ⟶ E} {q : E ⟶ B}

/-- The comparison to the actual pullback, induced by naturality of diagonal evaluation. -/
def relativeDiagramCoreDiagonalRightFibrationPullbackMap
    (hg : rightFibrations g) (hq : IsCartesianFibration q) :
    diagonal.obj (relativeDiagramCoreSimplicialDiagram (isCartesianFibration_composite_rightFibration hg hq)) ⟶
      pullback g (relativeDiagramCoreDiagonalEvaluation hq) :=
  pullback.lift (relativeDiagramCoreDiagonalEvaluation (isCartesianFibration_composite_rightFibration hg hq))
    (diagonal.map (relativeDiagramCoreSimplicialRightFibrationMap hg hq _))
    (relativeDiagramCoreDiagonalEvaluation_rightFibrationMap hg hq _).symm

/-- The first projection of the comparison is evaluation into the original total space. -/
@[reassoc (attr := simp)]
theorem relativeDiagramCoreDiagonalRightFibrationPullbackMap_fst
    (hg : rightFibrations g) (hq : IsCartesianFibration q) :
    relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq ≫
      pullback.fst g (relativeDiagramCoreDiagonalEvaluation hq) =
        relativeDiagramCoreDiagonalEvaluation (isCartesianFibration_composite_rightFibration hg hq) :=
  pullback.lift_fst _ _ _

/-- The second projection of the comparison is the actual map to the original diagonal. -/
@[reassoc (attr := simp)]
theorem relativeDiagramCoreDiagonalRightFibrationPullbackMap_snd
    (hg : rightFibrations g) (hq : IsCartesianFibration q) :
    relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq ≫
      pullback.snd g (relativeDiagramCoreDiagonalEvaluation hq) =
        diagonal.map (relativeDiagramCoreSimplicialRightFibrationMap hg hq
          (isCartesianFibration_composite_rightFibration hg hq)) :=
  pullback.lift_snd _ _ _

/-- The comparison is a categorical equivalence over an arbitrary simplicial base. -/
theorem categoricalEquivalences_relativeDiagramCoreDiagonalRightFibrationPullbackMap
    (hg : rightFibrations g) (hq : IsCartesianFibration q) :
    categoricalEquivalences (relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq) := by
  have hgCart : IsCartesianFibration g :=
    (isCartesianFibration_iff_shared g).2 (cartesianFibrations_of_rightFibrations g hg)
  have he := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_relativeDiagramCoreDiagonalEvaluation hq)
  have hf := (hgCart.isCategoricalEquivalence_pullback_fst he).categoricalEquivalences
  apply categoricalEquivalences.of_postcomp _ _ hf
  rw [relativeDiagramCoreDiagonalRightFibrationPullbackMap_fst]
  exact categoricalEquivalences_relativeDiagramCoreDiagonalEvaluation _

/-- The same comparison as a map in the slice over the original relative-core diagonal. -/
def relativeDiagramCoreDiagonalRightFibrationPullbackOverMap
    (hg : rightFibrations g) (hq : IsCartesianFibration q) :
    Over.mk (diagonal.map (relativeDiagramCoreSimplicialRightFibrationMap hg hq
        (isCartesianFibration_composite_rightFibration hg hq))) ⟶
      Over.mk (pullback.snd g (relativeDiagramCoreDiagonalEvaluation hq)) :=
  Over.homMk (relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq)
    (relativeDiagramCoreDiagonalRightFibrationPullbackMap_snd hg hq)

/-- The comparison is a contravariant weak equivalence over the original diagonal. -/
theorem contravariantHEquivalences_relativeDiagramCoreDiagonalRightFibrationPullbackOverMap
    (hg : rightFibrations g) (hq : IsCartesianFibration q) :
    contravariantHEquivalences _ (relativeDiagramCoreDiagonalRightFibrationPullbackOverMap hg hq) := by
  rw [contravariantHEquivalences_iff]
  apply covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence
  change categoricalEquivalences (opFunctor.map (relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq))
  exact (categoricalEquivalences_op_iff _).2
    (categoricalEquivalences_relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq)

section Product

variable {P : SSet.{u}} {p : P ⟶ B} {f : T ⟶ P}

set_option backward.isDefEq.respectTransparency false in
private theorem relativeDiagramCoreProductMap_comp_rightFibrationMap
    (h : IsPullback f g p q) (hp : rightFibrations p) (hq : IsCartesianFibration q)
    (K : SSet.{u}) :
    relativeDiagramCoreProductMap h hp hq K ≫
      relativeDiagramCoreRightFibrationMap (rightFibrations.of_isPullback h hp) hq K =
      pullback.snd p (relativeDiagramCoreBase q K) := by
  apply (cancel_mono (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q K)).ι).1
  rw [Category.assoc, relativeDiagramCoreRightFibrationMap_ι, ← Category.assoc,
    relativeDiagramCoreProductMap_ι]
  apply pullback.hom_ext
  · change (productCoreToCotensor h K ≫ relativeCotensorRightFibrationMap g q K) ≫
      relativeDiagramForgetBase q K = productCoreRightDiagram p q K
    rw [Category.assoc, relativeCotensorRightFibrationMap_fst, ← Category.assoc,
      show productCoreToCotensor h K ≫ relativeDiagramForgetBase (g ≫ q) K =
        curry (productCoreTotalEval h K) from pullback.lift_fst _ _ _,
      ← curry_natural_right, productCoreTotalEval_g, curry_uncurry]
  · change (productCoreToCotensor h K ≫ relativeCotensorRightFibrationMap g q K) ≫
      leftFibrationCotensorProjection q K =
        pullback.snd p (relativeDiagramCoreBase q K) ≫ relativeDiagramCoreBase q K
    rw [Category.assoc, relativeCotensorRightFibrationMap_snd,
      show productCoreToCotensor h K ≫ leftFibrationCotensorProjection (g ≫ q) K =
        pullback.fst p (relativeDiagramCoreBase q K) ≫ p from pullback.lift_snd _ _ _]
    exact pullback.condition

set_option backward.isDefEq.respectTransparency false in
/-- When the right fibration is pulled back from the site, the product-core
comparison followed by the general diagonal comparison is the isomorphism
to the original pointed pullback. -/
theorem isIso_relativeDiagramCoreProductDiagonal_toRightFibrationPullback
    (h : IsPullback f g p q) (hp : rightFibrations p) (hq : IsCartesianFibration q) :
    let hg := rightFibrations.of_isPullback h hp
    let hT := isCartesianFibration_composite_rightFibration hg hq
    let m := diagonal.map (Functor.whiskerRight (Functor.whiskerLeft SSet.stdSimplex.op
      (relativeDiagramCoreProductsComparison h hp hq hT)) (Over.forget B))
    IsIso (m ≫ relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq) := by
  intro hg hT m
  obtain ⟨v, hv, hvApp⟩ := exists_isPullback_relativeDiagramCoreProductDiagonalEvaluation h hp hq hT
  have hRight : m ≫ diagonal.map (relativeDiagramCoreSimplicialRightFibrationMap hg hq hT) = v := by
    apply NatTrans.ext
    funext n
    rw [hvApp]
    change (relativeDiagramCoreProductMap h hp hq (stdSimplex.obj n.unop) ≫
      relativeDiagramCoreRightFibrationMap hg hq (stdSimplex.obj n.unop)).app n = _
    rw [relativeDiagramCoreProductMap_comp_rightFibrationMap]
  have hi : m ≫ relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq = hv.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, relativeDiagramCoreDiagonalRightFibrationPullbackMap_fst,
        hv.isoPullback_hom_fst]
      rfl
    · rw [Category.assoc, relativeDiagramCoreDiagonalRightFibrationPullbackMap_snd,
        hv.isoPullback_hom_snd]
      exact hRight
  rw [hi]
  infer_instance

end Product

end
end HigherToposTheory
