module

public import HigherToposTheory.Chapter4.PointedColimitSectionCriterion
public import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
public import Mathlib.CategoryTheory.ShrinkYoneda
public import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalGluing

/-!
# The geometric criterion for colimit cones of small spaces

For a small diagram, the total spaces over the diagram and over its cone
admit models in the universe of the spaces. The section test for a
colimit then inverts restriction into the lift of every small Kan complex.
These tests detect the geometric weak equivalence of the total-space
inclusion, the converse of the geometric implication in
[HTT Proposition 3.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237).
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev universeLift := SSet.uliftFunctor.{u + 1, u}

private def shrinkLiftIso (X : SSet.{u + 1}) [FunctorToTypes.Small.{u} X] :
    universeLift.obj (FunctorToTypes.shrink.{u} X) ≅ X :=
  NatIso.ofComponents (fun d ↦ (Equiv.ulift.trans (equivShrink (X.obj d)).symm).toIso) (by
    intro d e f
    ext x
    exact (Equiv.symm_apply_apply (equivShrink (X.obj e)) _))

private theorem small_simplicialRightCone (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} (simplicialRightCone K) := by
  let e : universeLift.obj (simplicialRightCone (FunctorToTypes.shrink.{u} K)) ≅
      simplicialRightCone K :=
    (uliftJoinStdIso.{u, u + 1} (FunctorToTypes.shrink.{u} K) ⦋0⦌) ≪≫
      simplicialRightConeFunctor.mapIso (shrinkLiftIso K)
  intro d
  let : Small.{u} ((universeLift.obj (simplicialRightCone (FunctorToTypes.shrink.{u} K))).obj d) := by
    change Small.{u} (ULift.{u + 1} ((simplicialRightCone (FunctorToTypes.shrink.{u} K)).obj d))
    infer_instance
  exact small_of_injective (e.app d).symm.toEquiv.injective

private theorem geometric_of_liftedKanTests {A B : SSet.{u + 1}} (f : A ⟶ B)
    [FunctorToTypes.Small.{u} A] [FunctorToTypes.Small.{u} B]
    (h : ∀ Q : KanCat.{u}, simplicialGeometricWeakEquivalences
      ((pre f).app (universeLift.obj Q.obj))) :
    simplicialGeometricWeakEquivalences f := by
  let A' := FunctorToTypes.shrink.{u} A
  let B' := FunctorToTypes.shrink.{u} B
  let eA := shrinkLiftIso A
  let eB := shrinkLiftIso B
  let F := universeLift
  let g : A' ⟶ B' := fullyFaithfulSSetULift.preimage (eA.hom ≫ f ≫ eB.inv)
  have hg : F.map g ≫ eB.hom = eA.hom ≫ f := by
    simp only [g, Functor.FullyFaithful.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hlarge (Q : KanCat.{u}) :
      simplicialGeometricWeakEquivalences ((pre (F.map g)).app (F.obj Q.obj)) := by
    let Y := F.obj Q.obj
    let G := internalHom (C := SSet.{u + 1})
    let : IsIso ((pre eA.hom).app Y) := inferInstanceAs (IsIso ((G.map eA.hom.op).app Y))
    let : IsIso ((pre eB.hom).app Y) := inferInstanceAs (IsIso ((G.map eB.hom.op).app Y))
    have hs := congrArg (fun r ↦ (pre r).app Y) hg
    simp only [pre_map, NatTrans.comp_app] at hs
    rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso ((pre eB.hom).app Y),
      hs, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact h Q
  have hsmall : simplicialGeometricWeakEquivalences g := by
    apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    apply (isIso_toKanHomotopyCategory_map_iff_kanTests _).2
    intro Q hQ
    have hpre : simplicialGeometricWeakEquivalences ((pre g).app Q) := by
      apply (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).1
      have : IsIso (simplicialULiftExpComparison.{u, u + 1} A' Q) :=
        isIso_simplicialULiftExpComparison A' Q
      have : IsIso (simplicialULiftExpComparison.{u, u + 1} B' Q) :=
        isIso_simplicialULiftExpComparison B' Q
      rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
        (simplicialULiftExpComparison.{u, u + 1} A' Q), simplicialULiftExpComparison_pre,
        simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
      exact hlarge ⟨Q, hQ⟩
    let : IsIso (toKanHomotopyCategory.map ((pre g).app Q)) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hpre
    have hi := (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      (show IsIso (toKanHomotopyCategory.map ((pre g).app Q)) from inferInstance)
    exact bijective_hoIsoClasses_of_kanHomotopyInverse hi
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso eA.hom, ← hg,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2 hsmall

private theorem colimitCone_totalRestriction_geometric {K : SSet.{u + 1}} [hK : FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q) :
    simplicialGeometricWeakEquivalences
      (((Over.pullback pointedSpacesProjection).map
        (Over.homMk (simplicialRightConeDiagram.app K) rfl :
          Over.mk (simplicialRightConeDiagram.app K ≫ q) ⟶ Over.mk q)).left) := by
  let i := simplicialRightConeDiagram.app K
  let p := pointedSpacesProjection.{u}
  let X := pullback (i ≫ q) p
  let Y := pullback q p
  let j : X ⟶ Y := ((Over.pullback p).map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ Over.mk q)).left
  let : FunctorToTypes.Small.{u} (simplicialRightCone K) := small_simplicialRightCone K
  let : FunctorToTypes.Small.{u} X := fun d ↦ @small_pointedSpacesPullback_degree _ (i ≫ q) d (hK d)
  let : FunctorToTypes.Small.{u} Y := fun d ↦ small_pointedSpacesPullback_degree q d
  apply geometric_of_liftedKanTests j
  intro Q
  let y := spaces.ofKan Q
  let Z := pointedSpaceFiber y
  let W := universeLift.obj Q.obj
  let e := liftedSpaceToPointedFiber Q
  let : Z.KanComplex := pointedSpaceFiber_kan y
  let t := sectionSpaceRestriction i (mappingRightFibration p Z).hom q
  let eX := mappingRightSectionIso p Z (i ≫ q)
  let eY := mappingRightSectionIso p Z q
  have ht : simplicialGeometricWeakEquivalences t :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((isColimitDiagram_iff_pointedMappingSectionRestriction q).1 hq y)
  have hZ : simplicialGeometricWeakEquivalences ((pre j).app Z) := by
    rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso eY.hom,
      ← mappingRightSectionIso_restriction p Z q i,
      simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact ht
  let L := toKanHomotopyCategory.{u + 1}
  have : IsIso (L.map ((ihom X).map e)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_ihom_map X (liftedSpaceToPointedFiber_inverse Q)))
  have : IsIso (L.map ((ihom Y).map e)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_ihom_map Y (liftedSpaceToPointedFiber_inverse Q)))
  have : IsIso (L.map ((pre j).app Z)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hZ
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  rw [← isIso_comp_right_iff (L.map ((pre j).app W)) (L.map ((ihom X).map e)),
    ← Functor.map_comp, ← (pre j).naturality e, Functor.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The geometric implication (1) → (3) for the pointed-spaces pullback over
a right cone on a simplicial set with small degrees. -/
theorem geometric_pointedBaseInclusion_of_isColimitDiagram {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K)) := by
  let i := simplicialRightConeDiagram.app K
  let p := pointedSpacesProjection.{u}
  have sq := isPullback_mappingRightBaseRestriction p q i
  have hj := colimitCone_totalRestriction_geometric q hq
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso sq.isoPullback.hom,
    sq.isoPullback_hom_fst, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact hj

/-- The colimit property and the geometric total-space criterion of HTT
Proposition 3.3.4.5 are equivalent for the canonical classifier and a
degreewise small indexing simplicial set. -/
theorem isColimitDiagram_iff_geometric_pointedBaseInclusion {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ spaces.{u}) :
    IsColimitDiagram q ↔ simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K)) :=
  ⟨geometric_pointedBaseInclusion_of_isColimitDiagram q, isColimitDiagram_of_geometric_pointedBaseInclusion q⟩

/-- The three conditions of HTT Proposition 3.3.4.5 for the canonical
pointed-spaces pullback over a degreewise small index. -/
theorem pointedColimitConditions_tfae {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ spaces.{u}) :
    List.TFAE [
      IsColimitDiagram q,
      covariantHEquivalences (simplicialRightCone K)
        ((Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.app
          (Over.mk (pullback.snd pointedSpacesProjection q))),
      simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K))] := by
  have hp : leftFibrations (pullback.snd pointedSpacesProjection q) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection q)
      leftFibrations_pointedSpacesProjection
  tfae_have 1 ↔ 3 := isColimitDiagram_iff_geometric_pointedBaseInclusion q
  tfae_have 2 ↔ 3 := covariantHEquivalences_rightConeBaseInclusion_iff_geometric _ hp
  tfae_finish

/-- An ordinary filtered strict Kan cocone induces a colimit cone in spaces
exactly when its simplicial colimit comparison is a geometric weak equivalence. -/
theorem isColimitDiagram_strictKanCoconeNerve_iff_geometric {D : Type u} [SmallCategory D]
    [CategoryTheory.IsFiltered D] {F : D ⥤ SSet.{u}}
    (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    IsColimitDiagram (strictKanCoconeNerve c hF hc) ↔
      simplicialGeometricWeakEquivalences (colimit.desc F c) := by
  let K := universeLift.obj (nerve D)
  let : FunctorToTypes.Small.{u} K := fun d ↦ by
    change Small.{u} (ULift.{u + 1} ((nerve D).obj d))
    infer_instance
  exact (isColimitDiagram_iff_geometric_pointedBaseInclusion (K := K) (strictKanCoconeNerve c hF hc)).trans
    (simplicialGeometricWeakEquivalences_strictKanCoconePointedBase_iff_colimit_desc c hF hc)

end

end HigherToposTheory
