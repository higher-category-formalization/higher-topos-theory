module

import HigherToposTheory.Chapter4.StrictFilteredRightCones
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter4.FilteredPointedRightCones
import HigherToposTheory.Chapter4.NativeColimitSpaceTotalHomotopyType

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace StrictFilteredRightConeExamples

noncomputable section

private abbrev Two := (SimplicialObject.const Type).obj Bool
private abbrev Point := (SimplicialObject.const Type).obj PUnit

private def collapse : Two ⟶ Point := SSet.const PUnit.unit

private def truncateStage (n : ℕ) : Fin 2 :=
  ⟨min n 1, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private def stages : ℕ ⥤ SSet.{0} :=
  (show Monotone truncateStage from fun _ _ h ↦ min_le_min_right _ h).functor ⋙
    ComposableArrows.mk₁ collapse

private theorem stages_kan (n : ℕ) : (stages.obj n).KanComplex := by
  change SSet.KanComplex ((ComposableArrows.mk₁ collapse).obj (truncateStage n))
  generalize truncateStage n = j
  fin_cases j
  · exact kanComplex_const Bool
  · exact kanComplex_const PUnit

-- The first stage is a discrete two-point space. The transition to the
-- next stage identifies both vertices in the discrete one-point space.
example : (stages.map (homOfLE (show (0 : ℕ) ≤ 1 by decide))).app (op ⦋0⦌) false = PUnit.unit :=
  rfl

private abbrev c := colimit.cocone stages

example : leftAnodyneExtensions (pullback.fst (relativeNerveRightConeProjection c)
    (simplicialRightConeDiagram.app (nerve ℕ))) :=
  leftAnodyneExtensions_relativeNerveRightConeBase_colimit stages stages_kan

-- The actual apex fiber is the simplicial colimit, and the map there from
-- the actual base pullback is a geometric weak equivalence.
example : colimit stages ≅ pullback (relativeNerveRightConeProjection c)
    (simplicialRightConePoint.app (nerve ℕ)) :=
  relativeNerveRightConeApexIso c

example : simplicialGeometricWeakEquivalences (relativeNerveRightConeBaseToApex c) :=
  simplicialGeometricWeakEquivalences_relativeNerveRightConeBaseToApex_colimit stages

private theorem cocone_kan : c.pt.KanComplex :=
  kanComplex_colimit_of_filtered stages stages_kan

private abbrev nativeProjection :=
  coherentUnstraighteningRightConeProjection (opFunctor.mapCocone c)

private abbrev q := strictKanCoconeNerve c stages_kan cocone_kan

private theorem nativeProjection_leftFibration : leftFibrations nativeProjection := by
  apply leftFibrations_coherentUnstraighteningRightConeProjection
  · intro a
    let : (stages.obj a).KanComplex := stages_kan a
    change (stages.obj a).op.KanComplex
    infer_instance
  · let : c.pt.KanComplex := cocone_kan
    change c.pt.op.KanComplex
    infer_instance

set_option backward.isDefEq.respectTransparency false in
private def nativeClassifierIso :
    Over.mk (uliftRightConeProjection.{0, 1} nativeProjection) ≅
      Over.mk (strictKanCoconePointedProjection c stages_kan cocone_kan) :=
  Over.isoMk (strictKanCoconePointedIso c stages_kan cocone_kan)
    (strictKanCoconePointedIso_projection c stages_kan cocone_kan)

private theorem nativeClassifier :
    LeftFibrationCovariantZigzag (Over.mk (uliftRightConeProjection.{0, 1} nativeProjection))
      (Over.mk (strictKanCoconePointedProjection c stages_kan cocone_kan)) :=
  LeftFibrationCovariantZigzag.of_vertexFibres nativeClassifierIso.hom
    (leftFibrations_uliftRightConeProjection nativeProjection nativeProjection_leftFibration)
    (leftFibrations_strictKanCoconePointedProjection c stages_kan cocone_kan)
    (fun v ↦ simplicialGeometricWeakEquivalences.of_isIso ((Over.pullback v).map nativeClassifierIso.hom).left)

private theorem nativeCone_colimit : IsColimitDiagram q := by
  apply (isColimitDiagram_strictKanCoconeNerve_iff_geometric c stages_kan cocone_kan).2
  change simplicialGeometricWeakEquivalences (colimit.desc stages c)
  have h : colimit.desc stages c = 𝟙 _ := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc, Category.comp_id]
    rfl
  rw [h]
  exact simplicialGeometricWeakEquivalences.id_mem _

-- The inclusion of the actual restriction of the native projection is a
-- geometric weak equivalence for this nonconstant cone.
example : simplicialGeometricWeakEquivalences
    (pullback.fst nativeProjection (simplicialRightConeDiagram.app (nerve ℕ))) :=
  ((classifiedLeftFibrationColimitConditions_native_tfae q nativeProjection
    nativeProjection_leftFibration nativeClassifier).out 1 3).1 nativeCone_colimit

-- Both actual inclusion maps land in the native total space over the cone.
-- The apex-to-base comparison in the working universe commutes with them.
example :
    (nativeClassifiedRightConeApexBaseIso q nativeCone_colimit nativeProjection
      nativeProjection_leftFibration nativeClassifier).hom ≫
      toKanHomotopyCategory.map
        (pullback.fst nativeProjection (simplicialRightConeDiagram.app (nerve ℕ))) =
    toKanHomotopyCategory.map
      (pullback.fst nativeProjection (simplicialRightConePoint.app (nerve ℕ))) :=
  nativeClassifiedRightConeApexBaseIso_hom_comp q nativeCone_colimit nativeProjection
    nativeProjection_leftFibration nativeClassifier

private abbrev indexInclusion := simplicialRightConeDiagram.app (nerve ℕ)
private abbrev originalBaseFibration := pullback.snd nativeProjection indexInclusion
private abbrev L := SSet.uliftFunctor.{1, 0}
private abbrev liftedIndexInclusion := simplicialRightConeDiagram.app (L.obj (nerve ℕ))

set_option backward.isDefEq.respectTransparency false in
private def nativeBaseClassifierIso :
    Over.mk (L.map originalBaseFibration) ≅ Over.mk (pointedColimitDiagramProjection q) := by
  let : PreservesLimitsOfShape WalkingCospan L := by
    unfold L SSet.uliftFunctor
    infer_instance
  have h : IsPullback (L.map (pullback.fst nativeProjection indexInclusion))
      (L.map originalBaseFibration) (uliftRightConeProjection.{0, 1} nativeProjection)
      liftedIndexInclusion := by
    apply ((IsPullback.of_hasPullback nativeProjection indexInclusion).map L).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (uliftJoinStdIso.{0, 1} (nerve ℕ) ⦋0⦌)
    · simp
    · simp
    · rfl
    · rw [Iso.refl_hom, Category.id_comp]
      exact uliftJoinStdIso_inl.{0, 1} (nerve ℕ) ⦋0⦌
  let pull := Over.pullback liftedIndexInclusion
  let e₁ : Over.mk (L.map originalBaseFibration) ≅
      pull.obj (Over.mk (uliftRightConeProjection.{0, 1} nativeProjection)) :=
    Over.isoMk h.isoPullback h.isoPullback_hom_snd
  let e₂ : pull.obj (Over.mk (strictKanCoconePointedProjection c stages_kan cocone_kan)) ≅
      Over.mk (pointedColimitDiagramProjection q) :=
    Over.isoMk (pullbackLeftPullbackSndIso pointedSpacesProjection q liftedIndexInclusion)
      (pullbackLeftPullbackSndIso_hom_snd pointedSpacesProjection q liftedIndexInclusion)
  exact e₁ ≪≫ pull.mapIso nativeClassifierIso ≪≫ e₂

-- The same nonconstant diagram has its colimit compared to the original
-- restricted total space in the native Kan homotopy category.
example : toKanHomotopyCategory.obj (pullback nativeProjection indexInclusion) ≅
    toKanHomotopyCategory.obj (nativeColimitApex q) := by
  have : IsIso nativeBaseClassifierIso.hom.left :=
    ((Over.forget _).mapIso nativeBaseClassifierIso).isIso_hom
  exact nativeClassifiedColimitTotalIso q nativeCone_colimit nativeBaseClassifierIso.hom
    (covariantHEquivalences_of_rlp_monomorphisms _ (MorphismProperty.rlp_of_isIso _ _))

private abbrev emptyStages : ℕ ⥤ SSet.{0} :=
  (Functor.const ℕ).obj ((SimplicialObject.const Type).obj Empty)

private def pointIsTerminal : IsTerminal Point :=
  IsTerminal.ofUniqueHom (fun _ ↦ SSet.const PUnit.unit) fun _ f ↦ by
    ext d x
    exact Subsingleton.elim (_ : PUnit) _

private def emptyToPoint : Cocone emptyStages where
  pt := Point
  ι.app _ := pointIsTerminal.from _
  ι.naturality _ _ _ := pointIsTerminal.hom_ext _ _

-- A cocone from empty stages to a point fails the same right-cone test.
example : ¬ leftAnodyneExtensions (pullback.fst (relativeNerveRightConeProjection emptyToPoint)
    (simplicialRightConeDiagram.app (nerve ℕ))) := by
  intro h
  have hW := (leftAnodyneExtensions_relativeNerveRightConeBase_iff emptyToPoint
    (fun _ ↦ kanComplex_const Empty) (kanComplex_const PUnit)).1 h
  have hp : HigherToposTheory.IsWeaklyContractible Point :=
    (HigherToposTheory.isWeaklyContractible_iff_of_iso
      (stdSimplex.isTerminalObj₀.uniqueUpToIso pointIsTerminal)).1
        (isWeaklyContractible_stdSimplex ⦋0⦌)
  obtain ⟨x⟩ := ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hW).2 hp).nonempty
  let x : RelativeNerve.Simplex emptyStages 0 := x
  exact (SSet.yonedaEquiv (x.value (Fin.last 0)) : Empty).elim

end

end StrictFilteredRightConeExamples
