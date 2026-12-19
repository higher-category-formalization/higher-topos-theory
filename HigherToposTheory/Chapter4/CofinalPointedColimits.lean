module

public import HigherToposTheory.Chapter4.ColimitSpaceTotalHomotopyType
public import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter4.Idempotents

/-!
# Colimit tests after a cofinal change of index

The actual pointed-spaces pullback gives a commutative square of total
spaces over an indexing map and its right cone. For a cofinal indexing
map, both vertical arrows are geometric weak equivalences by smooth
base change. Thus the colimit and geometric criteria transport across
this change of index as in the proof of
[HTT Proposition 3.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=238).
A small cofinal presentation suffices for these criteria and for the
homotopy-type comparison of HTT Corollary 3.3.4.6.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Any induced map of right cones is cofinal, since it identifies the
two distinguished cone points and their inclusions are right anodyne. -/
theorem isCofinal_simplicialRightCone_map {L K : SSet.{u}} (t : L ⟶ K) :
    IsCofinal (simplicialRightConeFunctor.map t) := by
  apply (isCofinal_comp_iff_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint L) _).1
  rw [← simplicialRightConePoint.naturality t]
  change IsCofinal (𝟙 _ ≫ simplicialRightConePoint.app K)
  rw [Category.id_comp]
  exact isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint K)

private theorem geometric_pullbackMap_of_cofinal {E S : SSet.{u}} (p : E ⟶ S)
    (hp : leftFibrations p) {A B : Over S} (f : A ⟶ B) (hf : IsCofinal f.left) :
    simplicialGeometricWeakEquivalences ((Over.pullback p).map f).left := by
  let q := pullback.fst B.hom p
  have hq : leftFibrations q := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback B.hom p).flip hp
  exact simplicialGeometricWeakEquivalences_of_isCofinal
    (hf.of_isPullback_isSmooth (isPullback_overPullbackMap p f).flip
      (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations q).2 hq)))

/-- A cofinal change of index preserves and reflects the geometric
condition on the actual pointed-spaces base inclusion. -/
theorem geometric_pointedBaseInclusion_iff_cofinal_restriction {L K : SSet.{u + 1}}
    {t : L ⟶ K} (ht : IsCofinal t) (q : simplicialRightCone K ⟶ spaces.{u}) :
    simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K)) ↔
      simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd pointedSpacesProjection (simplicialRightConeFunctor.map t ≫ q))
          (simplicialRightConeDiagram.app L)) := by
  let p := pointedSpacesProjection.{u}
  let r := simplicialRightConeFunctor.map t
  let a := simplicialRightConeDiagram.app L
  let b := simplicialRightConeDiagram.app K
  let F := Over.pullback p
  let W := simplicialGeometricWeakEquivalences.{u + 1}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have h : t ≫ b = a ≫ r := simplicialRightConeDiagram.naturality t
  let top : Over.mk (a ≫ r ≫ q) ⟶ Over.mk (r ≫ q) := Over.homMk a rfl
  let bottom : Over.mk (b ≫ q) ⟶ Over.mk q := Over.homMk b rfl
  let left : Over.mk (a ≫ r ≫ q) ⟶ Over.mk (b ≫ q) :=
    Over.homMk t (by
      change t ≫ b ≫ q = a ≫ r ≫ q
      rw [← Category.assoc, h, Category.assoc])
  let right : Over.mk (r ≫ q) ⟶ Over.mk q := Over.homMk r rfl
  have hs : left ≫ bottom = top ≫ right := Over.OverMorphism.ext h
  have hF := congrArg (fun (f : Over.mk (a ≫ r ≫ q) ⟶ Over.mk q) ↦ (F.map f).left) hs
  simp only [F.map_comp, Over.comp_left] at hF
  have hl : W (F.map left).left :=
    geometric_pullbackMap_of_cofinal p leftFibrations_pointedSpacesProjection left ht
  have hr : W (F.map right).left :=
    geometric_pullbackMap_of_cofinal p leftFibrations_pointedSpacesProjection right
      (isCofinal_simplicialRightCone_map t)
  rw [geometric_rightConePullbackBaseInclusion_iff p q,
    geometric_rightConePullbackBaseInclusion_iff p (r ≫ q)]
  change W (F.map bottom).left ↔ W (F.map top).left
  calc
    W (F.map bottom).left ↔ W ((F.map left).left ≫ (F.map bottom).left) :=
      (W.precomp_iff _ _ hl).symm
    _ ↔ W ((F.map top).left ≫ (F.map right).left) := by rw [hF]
    _ ↔ W (F.map top).left := W.postcomp_iff _ _ hr

/-- A small cofinal presentation suffices for the geometric criterion
for the canonical pointed-spaces pullback. -/
theorem isColimitDiagram_iff_geometric_pointedBaseInclusion_of_small_cofinal
    {L K : SSet.{u + 1}} [FunctorToTypes.Small.{u} L]
    {t : L ⟶ K} (ht : IsCofinal t) (q : simplicialRightCone K ⟶ spaces.{u}) :
    IsColimitDiagram q ↔ simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K)) :=
  (isColimitDiagram_restrict_iff ht q).trans
    ((isColimitDiagram_iff_geometric_pointedBaseInclusion
      (simplicialRightConeFunctor.map t ≫ q)).trans
      (geometric_pointedBaseInclusion_iff_cofinal_restriction ht q).symm)

/-- The three tests of HTT Proposition 3.3.4.5 for a supplied classified
left fibration when the index admits a small cofinal presentation. -/
theorem classifiedLeftFibrationColimitConditions_tfae_of_small_cofinal
    {L K E : SSet.{u + 1}} [FunctorToTypes.Small.{u} L]
    {t : L ⟶ K} (ht : IsCofinal t) (q : simplicialRightCone K ⟶ spaces.{u})
    (p : E ⟶ simplicialRightCone K) (hp : leftFibrations p)
    (classified : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection q))) :
    List.TFAE [
      IsColimitDiagram q,
      covariantHEquivalences (simplicialRightCone K)
        ((Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.app (Over.mk p)),
      simplicialGeometricWeakEquivalences
        (pullback.fst p (simplicialRightConeDiagram.app K))] := by
  let i := simplicialRightConeDiagram.app K
  have h : simplicialGeometricWeakEquivalences (pullback.fst p i) ↔
      simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd pointedSpacesProjection q) i) :=
    classified.geometric_restriction_iff i
  tfae_have 1 ↔ 3 := (isColimitDiagram_iff_geometric_pointedBaseInclusion_of_small_cofinal ht q).trans h.symm
  tfae_have 2 ↔ 3 := covariantHEquivalences_rightConeBaseInclusion_iff_geometric p hp
  tfae_finish

/-- The homotopy-type comparison of HTT Corollary 3.3.4.6 for an index
admitting a small cofinal presentation. -/
theorem nonempty_classifiedColimitApexTotalIso_of_small_cofinal
    {L K : SSet.{u + 1}} [FunctorToTypes.Small.{u} L] {t : L ⟶ K} (ht : IsCofinal t)
    (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q) (P : Over K)
    (classified : LeftFibrationCovariantZigzag P (Over.mk (pointedColimitDiagramProjection q))) :
    Nonempty (toKanHomotopyCategory.obj P.left ≅ toKanHomotopyCategory.obj (liftedColimitApex q)) := by
  obtain ⟨e⟩ := classified.nonempty_totalIso
  have h := (isColimitDiagram_iff_geometric_pointedBaseInclusion_of_small_cofinal ht q).1 hq
  exact ⟨e ≪≫ (pointedApexTotalIso_of_geometric q h).symm⟩

end HigherToposTheory
