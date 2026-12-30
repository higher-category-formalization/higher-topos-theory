module

public import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
public import HigherToposTheory.Chapter6.ArrowClassColimitDescent
import all HigherToposTheory.Chapter6.ArrowClassColimitDescent
import all HigherToposTheory.Chapter4.ClassifiedRightFibrationColimits
import all HigherToposTheory.Chapter3.CartesianClassifierSectionLimit

/-!
# Categorical section recognition for the original arrow-class cone

This is the consumer of HTT Proposition 3.3.3.1 in the proof of
[HTT Lemma 6.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=564).
It uses the supplied opposite categorical classifier composed with the
lifted original cone and the pullback of the actual marked arrow fibration.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.ArrowClassColimitDescent

noncomputable section

variable {K X : SSet.{u}} {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}

/-- The naturally marked lift of the actual restricted arrow fibration,
pulled back to the lifted original right cone. -/
abbrev liftedMarkedArrowClassOnCone [X.Quasicategory]
    (q : simplicialRightCone K ⟶ X)
    (hp : IsCartesianFibration (arrowClassTarget S)) :
    MarkedSSetOver (simplicialRightCone ((SSet.uliftFunctor.{max u v + 1, u}).obj K)) :=
  (Over.pullback (MarkedSSet.sharp.map (uliftRightConeDiagram.{u, max u v + 1} q))).obj
    (MarkedSSetOver.mk (MarkedSSet.natural _ (isCartesianFibration_ulift hp))
      ((SSet.uliftFunctor.{max u v + 1, u}).map (arrowClassTarget S)))

set_option backward.isDefEq.respectTransparency false in
/-- Exact transport for the native-universe consumer. The comparison uses
the right-cone lift isomorphism and the marked pullback adjunction. -/
def arrowClassSectionLiftComparison [X.Quasicategory]
    (q : simplicialRightCone K ⟶ X) (hp : IsCartesianFibration (arrowClassTarget S)) :
    Arrow.mk ((SSet.uliftFunctor.{max u v + 1, u}).map (MarkedSSet.flatMapOverPrecomp
      (markedDiagramRestriction (simplicialRightConeDiagram.app K) q) (markedArrowClass S hp))) ≅
    Arrow.mk (MarkedSSet.flatMapOverPrecomp (MarkedSSet.sharpDiagramRestriction
      (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{max u v + 1, u}).obj K)) (𝟙 _))
      (liftedMarkedArrowClassOnCone q hp)) := by
  let L := SSet.uliftFunctor.{max u v + 1, u}
  let e := uliftJoinStdIso.{u, max u v + 1} K ⦋0⦌
  let q' := uliftRightConeDiagram.{u, max u v + 1} q
  let j := simplicialRightConeDiagram.app K
  let j' := simplicialRightConeDiagram.app (L.obj K)
  let jMarked := MarkedSSet.sharpDiagramRestriction j' (𝟙 _)
  let Z := MarkedSSetOver.mk (MarkedSSet.natural _ (isCartesianFibration_ulift hp))
    (L.map (arrowClassTarget S))
  have w : L.map q = e.hom ≫ q' := by
    change L.map q = e.hom ≫ e.inv ≫ L.map q
    rw [e.hom_inv_id_assoc]
  have wj : L.map j ≫ e.hom = (Iso.refl (L.obj K)).hom ≫ j' := by
    rw [Iso.refl_hom, Category.id_comp]
    exact uliftJoinStdIso_inl.{u, max u v + 1} K ⦋0⦌
  have hj : markedDiagramRestriction j q = MarkedSSet.sharpDiagramRestriction j q :=
    Over.OverMorphism.ext rfl
  rw [hj]
  exact MarkedSSet.uliftFlatSectionRestrictionIso (arrowClassTarget S) hp q (Iso.refl _)
    e q' w j j' wj ≪≫ MarkedSSet.forget.mapArrow.mapIso
      (MarkedSSet.markedMapPullbackArrowIso q' jMarked Z)

set_option maxHeartbeats 1000000 in
/-- The coefficient provider discharges the categorical section criterion of
HTT Lemma 6.1.3.5 for the classified actual fibration over the lifted original
cone. -/
theorem cartesianClassifierSectionCriterion_of_provider [X.Quasicategory]
    (provider : CartesianClassifierCoefficientProvider.{max u v})
    (q : simplicialRightCone K ⟶ X)
    (f : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ catInfinity.{max u v}.op)
    (hp : IsCartesianFibration (arrowClassTarget S))
    (hf : CartesianFibrationClassifiedBy (liftedMarkedArrowClassOnCone q hp)
      (uliftRightConeDiagram.{u, max u v + 1} q ≫ f)) :
    CartesianClassifierSectionCriterion q f hp := by
  let Z := liftedMarkedArrowClassOnCone q hp
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom :=
    MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ (MarkedSSet.rlp_markedAnodyne_naturalHom (isCartesianFibration_ulift hp))
  let e := arrowClassSectionLiftComparison.{u, v} q hp
  unfold CartesianClassifierSectionCriterion
  exact (isColimitDiagram_iff_cartesianSectionRestriction_of_provider provider _ Z hZ hf).trans
    ((categoricalEquivalences.arrow_mk_iso_iff e).symm.trans
      (categoricalEquivalences_uliftFunctor_map_iff _))

/-- The three original conditions of HTT Lemma 6.1.3.5 with the categorical
section condition discharged through the actual cone restriction. -/
theorem tfae_of_original_classifier_comparisons [X.Quasicategory]
    (provider : CartesianClassifierCoefficientProvider.{max u v})
    (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
    (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUniversal : HasUniversalColimitsOfShape K X)
    (f : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ catInfinity.{max u v}.op)
    (f' : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ spaces.{max u v}.op)
    (hf : CartesianFibrationClassifiedBy
      (liftedMarkedArrowClassOnCone q (isCartesianFibration_arrowClassTarget hS hX))
      (uliftRightConeDiagram.{u, max u v + 1} q ≫ f))
    (hf' : RightFibrationClassifiedBy ((SSet.uliftFunctor.{max u v + 1, u}).map (arrowClassPullbackTarget S)) f') :
    List.TFAE [IsColimitDiagram (uliftRightConeDiagram.{u, max u v + 1} q ≫ f),
      IsColimitDiagram (uliftRightConeDiagram.{u, max u v + 1} q ≫ f'), Descends S q] :=
  tfae_of_cartesianClassifierSectionCriterion q hq hS hX hColimits hUniversal f f'
    (cartesianClassifierSectionCriterion_of_provider provider q f _ hf) hf'

end
end HigherToposTheory.ArrowClassColimitDescent
