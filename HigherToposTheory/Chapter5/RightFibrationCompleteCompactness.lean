module

public import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
public import HigherToposTheory.Chapter4.RightAnodyneJoins

import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.ProperModelCategories

/-!
# Completely compact objects and right fibrations

Let `q : E ⟶ D` be a right fibration of quasicategories and let `y` be an object of `E`. The
undercategory of `y` maps to the pullback of the undercategory of `q y` along `q`, and this map is
a Kan fibration. Hence the space of maps from `y` into a cone in `E` is a Kan fibration over the
space of maps from `q y` into the image of that cone. Weak equivalences are stable under pullback
along Kan fibrations, so `y` is completely compact as soon as `q y` is and `q` preserves small
colimits.

For the projection of an overcategory this is
[HTT Lemma 5.1.6.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=348), as
specialized by `IsCompletelyCompact.overcategory`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe s v

namespace HigherToposTheory

noncomputable section

private local instance : ModelCategory SSet.{v} := kanQuillenModelCategory

private theorem geometric_counit_iff {B T : SSet.{v}} {P Q : Over B}
    (h : LeftFibrationCovariantZigzag P Q) (i : T ⟶ B) :
    simplicialGeometricWeakEquivalences (pullback.fst P.hom i) ↔
      simplicialGeometricWeakEquivalences (pullback.fst Q.hom i) := by
  have hh := h.geometric_restriction_iff i
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at hh
  exact hh

/-- The undercategory of a diagram in the source of a map, as an object over the pullback of the
undercategory of the image diagram. -/
def undercategoryPullbackComparison {K E D : SSet.{v}} (p : K ⟶ E) (q : E ⟶ D) :
    simplicialUndercategory p ⟶ pullback q (simplicialUndercategoryProjection (p ≫ q)) :=
  pullback.lift (simplicialUndercategoryProjection p)
    (simplicialUndercategoryChange (r := p ≫ q) p (𝟙 K) q (by simp))
    (simplicialUndercategoryChange_projection _ _ _ _).symm

/-- The first component of the comparison map is the projection of the undercategory. -/
@[reassoc (attr := simp)]
theorem undercategoryPullbackComparison_fst {K E D : SSet.{v}} (p : K ⟶ E) (q : E ⟶ D) :
    undercategoryPullbackComparison p q ≫ pullback.fst _ _ = simplicialUndercategoryProjection p :=
  pullback.lift_fst _ _ _

/-- Over a right fibration the comparison of undercategories is a Kan fibration. -/
theorem fibration_undercategoryPullbackComparison {K E D : SSet.{v}} (p : K ⟶ E) {q : E ⟶ D}
    (hq : IsRightFibration q) : Fibration (undercategoryPullbackComparison p q) := by
  let k := initial.to K
  let : Mono k := by dsimp [k]; infer_instance
  have h := fibration_simplicialUndercategoryRelativeComparison_of_isRightFibration k p q hq
  let : IsIso (simplicialUndercategoryProjection (k ≫ p)) :=
    isIso_simplicialUndercategoryProjection_of_isInitial (initialIsInitial (C := SSet.{v})) _
  let : IsIso (simplicialUndercategoryProjection (k ≫ p ≫ q)) :=
    isIso_simplicialUndercategoryProjection_of_isInitial (initialIsInitial (C := SSet.{v})) _
  let e : relativeSimplicialUndercategory k p q ⟶
      pullback q (simplicialUndercategoryProjection (p ≫ q)) :=
    pullback.map _ _ _ _ (simplicialUndercategoryProjection (k ≫ p)) (𝟙 _)
      (simplicialUndercategoryProjection (k ≫ p ≫ q))
      (simplicialUndercategoryChange_projection _ _ _ _)
      (by rw [simplicialUndercategoryChange_projection, Category.comp_id, Category.id_comp])
  have : IsIso e := inferInstance
  have he : undercategoryPullbackComparison p q =
      simplicialUndercategoryRelativeComparison k p q ≫ e := by
    apply pullback.hom_ext
    · simp only [undercategoryPullbackComparison, e, Category.assoc, pullback.lift_fst]
      rw [simplicialUndercategoryRelativeComparison_fst_assoc,
        simplicialUndercategoryChange_projection, Category.comp_id]
    · simp only [undercategoryPullbackComparison, e, Category.assoc, pullback.lift_snd,
        Category.comp_id]
      exact (simplicialUndercategoryRelativeComparison_snd k p q).symm
  rw [he]
  infer_instance

/-- If `q` is a right fibration then restriction of a cone along its diagram is a weak equivalence
on spaces of maps out of `p`, provided that it is one after composition with `q`. -/
theorem geometric_undercategory_restriction_of_isRightFibration {K E D S T : SSet.{v}}
    (p : K ⟶ E) {q : E ⟶ D} (hq : IsRightFibration q) (c : T ⟶ E) (i : S ⟶ T)
    (h : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (simplicialUndercategoryProjection (p ≫ q)) (c ≫ q)) i)) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (simplicialUndercategoryProjection p) c) i) := by
  let πP := simplicialUndercategoryProjection p
  let πQ := simplicialUndercategoryProjection (p ≫ q)
  let m := undercategoryPullbackComparison p q
  have hm : Fibration m := fibration_undercategoryPullbackComparison p hq
  let b : pullback πQ (c ≫ q) ⟶ pullback q πQ :=
    pullback.lift (pullback.snd _ _ ≫ c) (pullback.fst _ _)
      ((Category.assoc _ _ _).trans pullback.condition.symm)
  have hb : IsPullback b (pullback.snd πQ (c ≫ q)) (pullback.fst q πQ) c := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback q πQ).flip
    rw [show b ≫ pullback.snd q πQ = pullback.fst _ _ from pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback πQ (c ≫ q)
  let n : pullback πP c ⟶ pullback πQ (c ≫ q) :=
    hb.lift (pullback.fst πP c ≫ m) (pullback.snd πP c)
      (by rw [Category.assoc, undercategoryPullbackComparison_fst]; exact pullback.condition)
  have hn : IsPullback (pullback.fst πP c) n m b := by
    refine IsPullback.of_bot (h₁₁ := pullback.fst πP c) (v₁₁ := n) (v₁₂ := m) (h₂₁ := b)
      (v₂₁ := pullback.snd πQ (c ≫ q)) (v₂₂ := pullback.fst q πQ) (h₃₁ := c) ?_
      (hb.lift_fst _ _ _).symm hb
    rw [hb.lift_snd, undercategoryPullbackComparison_fst]
    exact IsPullback.of_hasPullback πP c
  have hnf : Fibration n := by
    rw [SSet.modelCategoryQuillen.fibration_iff] at hm ⊢
    exact MorphismProperty.of_isPullback hn hm
  let r : pullback (pullback.snd πP c) i ⟶ pullback (pullback.snd πQ (c ≫ q)) i :=
    pullback.lift (pullback.fst _ _ ≫ n) (pullback.snd _ _)
      (by rw [Category.assoc, hb.lift_snd]; exact pullback.condition)
  have hr : IsPullback r (pullback.fst _ _) (pullback.fst _ _) n := by
    have H := IsPullback.of_hasPullback (pullback.snd πP c) i
    refine IsPullback.of_right (h₁₂ := pullback.snd (pullback.snd πQ (c ≫ q)) i)
      (h₂₂ := pullback.snd πQ (c ≫ q)) (v₁₃ := i) ?_
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ i).flip
    rw [hb.lift_snd, show r ≫ pullback.snd _ _ = pullback.snd _ _ from pullback.lift_snd _ _ _]
    exact H.flip
  exact (weakEquivalence_iff _).1
    ((isRightProper_iff _).1 KanModelStructure.rightProper hr hnf ((weakEquivalence_iff _).2 h))

/-- **Complete compactness along a right fibration.** Let `q` be a right fibration of
quasicategories which preserves small colimits. An object over a completely compact object is
completely compact. -/
theorem IsCompletelyCompact.of_isRightFibration {E D : SSet.{v}} [E.Quasicategory]
    [D.Quasicategory] {q : E ⟶ D} (hq : IsRightFibration q)
    (hcolim : PresheafAmbient.PreservesSmallColimits.{s} q) {y : E _⦋0⦌}
    (hy : IsCompletelyCompact.{s, v} (q.app (op ⦋0⦌) y)) : IsCompletelyCompact.{s, v} y := by
  intro K _ c hc
  let i := simplicialRightConeDiagram.app K
  have h := (geometric_counit_iff (zigzag_pullback (c ≫ q) (fixedSource_zigzag_pointUnder _)) i).1
    (hy (c ≫ q) (hcolim c hc))
  refine (geometric_counit_iff (zigzag_pullback c (fixedSource_zigzag_pointUnder _)) i).2 ?_
  apply geometric_undercategory_restriction_of_isRightFibration _ hq c i
  rw [SSet.const_comp]
  exact h

end

end HigherToposTheory
