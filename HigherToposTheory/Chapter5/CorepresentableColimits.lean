module

public import HigherToposTheory.Chapter4.ColimitSpaceTotalHomotopyType
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.SmoothMaps
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Colimits of corepresentable functors

[HTT Lemma 5.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412).
The comparison with the point undercategory makes the total space over the
diagram weakly contractible. The section test with target the apex fibre
then contracts the given colimit space for any index in the universe of the
classifier.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalClosed MorphismProperty SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

noncomputable section

private theorem isWeaklyContractible_of_totalIso {B C : SSet.{v}}
    (e : toKanHomotopyCategory.obj B ≅ toKanHomotopyCategory.obj C)
    (hB : IsWeaklyContractible B) : IsWeaklyContractible C := by
  let L := toKanHomotopyCategory.{v}
  let t := stdSimplex.isTerminalObj₀.{v}
  let : PreservesFiniteProducts L := toKanHomotopyCategory_preservesFiniteProducts
  let hT := t.isTerminalObj L
  let : IsIso (L.map (t.from B)) := (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map B).1 hB
  apply (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map C).2
  change IsIso (L.map (t.from C))
  rw [hT.hom_ext (L.map (t.from C)) (e.inv ≫ L.map (t.from B))]
  infer_instance

private theorem isWeaklyContractible_of_apex_test {B C Z : SSet.{v}} [Z.KanComplex]
    (j : B ⟶ C) (a : Z ⟶ C) (hB : IsWeaklyContractible B)
    (hj : simplicialGeometricWeakEquivalences ((pre j).app Z))
    (ha : simplicialGeometricWeakEquivalences a) : IsWeaklyContractible Z := by
  let T := hoFunctor ⋙ isomorphismClasses
  let t := stdSimplex.isTerminalObj₀.{v}
  have test {X Y : SSet.{v}} {f : X ⟶ Y} (hf : simplicialGeometricWeakEquivalences f) :
      IsIso (T.map ((pre f).app Z)) :=
    (CategoryTheory.isIso_iff_bijective _).2
      ((isIso_toKanHomotopyCategory_map_iff_kanTests f).1
        (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf) Z)
  have hC : IsIso (T.map ((pre (t.from C)).app Z)) := by
    have : IsIso (T.map ((pre j).app Z)) :=
      (CategoryTheory.isIso_iff_bijective _).2
        (bijective_hoIsoClasses_of_kanHomotopyInverse
          ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1
            (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hj)))
    have h := test hB
    rw [t.hom_ext (t.from B) (j ≫ t.from C), pre_map, NatTrans.comp_app, Functor.map_comp] at h
    exact IsIso.of_isIso_comp_right _ (T.map ((pre j).app Z))
  have hZ : Function.Surjective (T.map ((pre (t.from Z)).app Z)) := by
    have := test ha
    rw [t.hom_ext (t.from Z) (a ≫ t.from C), pre_map, NatTrans.comp_app, Functor.map_comp]
    exact ((CategoryTheory.isIso_iff_bijective _).1 inferInstance).surjective
  obtain ⟨z, hz⟩ := hZ (functionSpaceIsoClass (𝟙 Z))
  obtain ⟨s, rfl⟩ := functionSpaceIsoClass_surjective _ Z z
  rw [pre_functionSpaceIsoClass] at hz
  apply (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map Z).2
  let : (Δ[0] : SSet.{v}).KanComplex := (isFibrant_iff_of_isTerminal (𝟙 (Δ[0] : SSet.{v})) t).2 inferInstance
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
  refine ⟨s, (functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).1 hz, ?_⟩
  rw [t.hom_ext (s ≫ t.from Z) (𝟙 _)]
  exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isWeaklyContractible_pointedSpaceFiber_of_colimit
    {K : SSet.{u + 1}} (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q)
    (hB : IsWeaklyContractible (pullback pointedSpacesProjection (simplicialRightConeDiagram.app K ≫ q))) :
    IsWeaklyContractible (pointedSpaceFiber (colimitConeApex q)) := by
  let i := simplicialRightConeDiagram.app K
  let p := pointedSpacesProjection.{u}
  let y := colimitConeApex (K := K) q
  let Z := pointedSpaceFiber y
  let Y := pullback q p
  let j := ((Over.pullback p).map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ Over.mk q)).left
  change IsWeaklyContractible Z
  let : Z.KanComplex := pointedSpaceFiber_kan y
  let e : pullback (pullback.snd p q) (simplicialRightConePoint.app K) ≅ Z :=
    pullbackLeftPullbackSndIso p q (simplicialRightConePoint.app K) ≪≫
      pullbackSymmetry p (simplicialRightConePoint.app K ≫ q) ≪≫
      eqToIso (congrArg (fun t : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} ↦ pullback t p)
        (colimitConeApex_const (K := K) q).symm)
  let a : Z ⟶ Y :=
    e.inv ≫ pullback.fst (pullback.snd p q) (simplicialRightConePoint.app K) ≫ (pullbackSymmetry p q).hom
  refine isWeaklyContractible_of_apex_test j a
    ((isWeaklyContractible_iff_of_iso (pullbackSymmetry (i ≫ q) p)).2 hB) ?_ ?_
  · have ht := simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((isColimitDiagram_iff_pointedMappingSectionRestriction q).1 hq y)
    rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso (mappingRightSectionIso p Z q).hom,
      ← mappingRightSectionIso_restriction p Z q i,
      simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact ht
  · change simplicialGeometricWeakEquivalences
      (e.inv ≫ pullback.fst (pullback.snd p q) (simplicialRightConePoint.app K) ≫ (pullbackSymmetry p q).hom)
    have hp : leftFibrations (pullback.snd p q) :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback p q) leftFibrations_pointedSpacesProjection
    rw [simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
      simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _
        (rightAnodyneExtensions_leftFibration_rightCone_apexInclusion _ hp))

private theorem isWeaklyContractible_colimitApex_of_classifiedTotal
    {K : SSet.{u + 1}} (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q)
    (P R : Over K) (classified : LeftFibrationCovariantZigzag P (Over.mk (pointedColimitDiagramProjection q)))
    (comparison : LeftFibrationCovariantZigzag R P) (hR : IsWeaklyContractible R.left) :
    IsWeaklyContractible (spaces.vertexEquiv (colimitConeApex q)).obj := by
  have zigzag : LeftFibrationCovariantZigzag R (Over.mk (pointedColimitDiagramProjection q)) :=
    Relation.EqvGen.trans _ _ _ comparison classified
  obtain ⟨e⟩ := zigzag.nonempty_totalIso
  have hB : IsWeaklyContractible (pullback pointedSpacesProjection (simplicialRightConeDiagram.app K ≫ q)) :=
    isWeaklyContractible_of_totalIso e hR
  let y := colimitConeApex (K := K) q
  let X := spaces.vertexEquiv y
  have hZ : IsWeaklyContractible (pointedSpaceFiber y) :=
    isWeaklyContractible_pointedSpaceFiber_of_colimit q hq hB
  rw [← spaces.ofKan_vertexEquiv y] at hZ
  have hX : IsWeaklyContractible ((SSet.uliftFunctor.{u + 1, u}).obj X.obj) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_homotopyInverse (liftedSpaceToPointedFiber_inverse X))).2 hZ
  let L := SSet.uliftFunctor.{u + 1, u}
  let t := stdSimplex.isTerminalObj₀.{u}
  let ht := t.isTerminalObj L
  apply (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff (t.from X.obj)).1
  rw [ht.hom_ext (L.map (t.from X.obj))
    (stdSimplex.isTerminalObj₀.from (L.obj X.obj) ≫ (stdSimplex.isTerminalObj₀.uniqueUpToIso ht).hom),
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact hX

/-- HTT Lemma 5.3.3.2. A left fibration classified by the base of a given
colimit cone represents a vertex of the covariant Yoneda image when it is
covariantly equivalent over the index to that vertex’s undercategory. The
actual apex is a weakly contractible Kan complex, hence contractible. -/
theorem isWeaklyContractible_colimitApex_of_corepresentable
    {K : SSet.{u + 1}} [K.Quasicategory] (q : simplicialRightCone K ⟶ spaces.{u})
    (hq : IsColimitDiagram q) (P : Over K)
    (classified : LeftFibrationCovariantZigzag P (Over.mk (pointedColimitDiagramProjection q)))
    (x : K _⦋0⦌)
    (corepresented : LeftFibrationCovariantZigzag P
      (Over.mk (simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ K)))) :
    IsWeaklyContractible (spaces.vertexEquiv (colimitConeApex q)).obj := by
  exact isWeaklyContractible_colimitApex_of_classifiedTotal q hq P _ classified
    (Relation.EqvGen.symm _ _ corepresented) (isWeaklyContractible_simplicialUndercategory_vertex x)

/-- HTT Lemma 5.3.3.2 for a simplicial indexing set. Corepresentability
is witnessed in a quasicategory presentation of the index. The given
left fibration is compared over the original index to the pullback of
the point undercategory in that presentation. -/
theorem isWeaklyContractible_colimitApex_of_corepresentable_of_categoricalEquivalence
    {K C : SSet.{u + 1}} [C.Quasicategory] (i : K ⟶ C) (hi : SimplicialMap.IsCategoricalEquivalence i)
    (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q) (P : Over K)
    (classified : LeftFibrationCovariantZigzag P (Over.mk (pointedColimitDiagramProjection q)))
    (x : C _⦋0⦌)
    (corepresented : LeftFibrationCovariantZigzag P
      (Over.mk (pullback.snd (simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ C)) i))) :
    IsWeaklyContractible (spaces.vertexEquiv (colimitConeApex q)).obj := by
  let p := simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ C)
  have hp : HigherToposTheory.IsLeftFibration p := isLeftFibration_simplicialUndercategoryProjection _
  have h : IsCofinal (pullback.fst p i) :=
    (isCofinal_of_isCategoricalEquivalence hi).of_isPullback_isSmooth
      (IsPullback.of_hasPullback p i).flip (isSmooth_of_isLeftFibration hp)
  exact isWeaklyContractible_colimitApex_of_classifiedTotal q hq P _ classified
    (Relation.EqvGen.symm _ _ corepresented)
    ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_isCofinal h)).2 (isWeaklyContractible_simplicialUndercategory_vertex x))

end

end HigherToposTheory
