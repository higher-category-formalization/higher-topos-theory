module

import HigherToposTheory.Chapter1.SingularCoveringLifts
import HigherToposTheory.Chapter5.FiniteKanFundamentalGroupModels
import HigherToposTheory.Chapter5.FundamentalGroupHomotopy
import HigherToposTheory.Chapter5.WallRetargetedStageTransition
import LeanFormalizations.Quasicategories.KanReplacement

/-!
# Retargeting two triangles

Attach two triangles along the actual boundary inclusion of the original triangle.
The original map is the unit into its Kan replacement.
-/

open CategoryTheory Convexity HomologicalComplex SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.WallStagePiOneRetargetingExample

open RelativeDiskAttachment WallBoundary

noncomputable section

private abbrev triangle : SSet.{0} := Δ[2]

private abbrev target := kanReplacement.obj triangle

private abbrev f : triangle ⟶ target := kanReplacementUnit.app triangle

private def disks : Bool → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) 2 :=
  fun _ ↦ Arrow.homMk (toTop.map (simplexDiskPair 2).hom)
    (RealizedMappingCylinder.source f) rfl

private def fromEdge (i : Fin 2) : toTop.obj (simplexDiskPair.{0} 2).left :=
  toTop.map (SSet.boundary.ι (0 : Fin 3))
    ((SimplexCategory.toTopHomeo.{0} ⦋1⦌).symm (StdSimplex.single i))

private def a : toTop.obj triangle :=
  (SimplexCategory.toTopHomeo.{0} ⦋2⦌).symm (StdSimplex.single 0)

private theorem disks_boundary_moves : (disks false).left (fromEdge 0) ≠ (disks false).left (fromEdge 1) := by
  intro h
  have hEdge (i : Fin 2) : (disks false).left (fromEdge i) =
      toTop.map (stdSimplex.δ (0 : Fin 3))
        ((SimplexCategory.toTopHomeo.{0} ⦋1⦌).symm (StdSimplex.single i)) := by
    change toTop.map (SSet.boundary 2).ι
      (toTop.map (SSet.boundary.ι (0 : Fin 3)) _) = _
    rw [← toTop.map_comp_apply, SSet.boundary.ι_ι]
  rw [hEdge, hEdge] at h
  exact (by decide : (0 : Fin 2) ≠ 1)
    (StdSimplex.single_injective ((SimplexCategory.toTopHomeo.{0} ⦋1⦌).symm.injective
      ((isClosedEmbedding_realization (stdSimplex.δ (0 : Fin 3))).injective h)))

/-- The attaching map distinguishes both ends of an edge. The actual two-disk
attachment has a finite retargeting that preserves the based bijection and
the section. The same retargeting identifies the homology of the covering
cones in every degree. -/
theorem twoTriangleRetargetingWithCover
    (β : TopCat.toSSet.obj (toTop.obj target) ⟶ BG (Multiplicative ℤ)) :
    let extendToCyl : attachment disks ⟶ toTop.obj (mappingCylinder f) := extend disks
    let attach := TopCat.toSSet.map extendToCyl
    let project := TopCat.toSSet.map (RealizedMappingCylinder.projection f)
    let η := sSetTopAdj.unit.app target
    (disks false).left (fromEdge 0) ≠ (disks false).left (fromEdge 1) ∧
      ∃ K : SSet.{0}, K.Finite ∧ PathConnectedSpace (toTop.obj K) ∧
        ∃ (e : ContinuousMap.HomotopyEquiv (toTop.obj K) (attachment disks)) (g : K ⟶ target),
          Function.Bijective
            (FundamentalGroup.map (toTop.map g).hom (e.symm (oldIn disks a))) ∧
          (∃ s : C(toTop.obj target, toTop.obj K),
            ((toTop.map g).hom.comp s).Homotopic (ContinuousMap.id _)) ∧
          ∀ k : ℕ, Nonempty
            ((homotopyCofiber (coverNormalizedChainComplexMap g (η ≫ β))).homology k ≅
              (homotopyCofiber (coverNormalizedChainComplexMap attach (project ≫ β))).homology k) := by
  constructor
  · exact disks_boundary_moves
  · let : target.KanComplex := kanComplex_kanReplacement _
    let := standardSimplex_simplyConnected 2
    let : PathConnectedSpace (toTop.obj triangle) :=
      (SimplexCategory.toTopHomeo.{0} ⦋2⦌).symm.pathConnectedSpace
    have hf : simplicialGeometricWeakEquivalences f :=
      simplicialGeometricWeakEquivalences_of_anodyneExtensions
        (anodyneExtensions_kanReplacementUnit _)
    let hF := realizedWhitehead (toTop.map f) hf
    have hFmap : hF.toFun = (toTop.map f).hom := realizedWhitehead_toFun _ _
    have hπ := fundamentalGroup_map_bijective_of_homotopyEquiv hF a
    have hsection := hF.right_inv
    rw [hFmap] at hπ hsection
    let cw := realizationCW triangle
    let : Finite cw.Cells := finite_realizationCWCells triangle
    let hModel := FiniteCWSimplicialModels.exists_finite_poset_model_of_cwComplex cw
    obtain ⟨K, hK, hconn, e, g, _, _, hπ, hs, q, hq⟩ :=
      exists_retargetedDiskAttachment_stage (by decide) disks hModel β
        a (Path.refl _) hπ hF.invFun hsection
    let _ := hq
    exact ⟨K, hK, hconn, e, g, hπ, ⟨_, hs⟩, fun k ↦ ⟨isoOfQuasiIsoAt q k⟩⟩

/-- The retargeted normalized cover is chain homotopy equivalent to the actual
simplicial pushout for two triangles with moving boundaries. -/
theorem twoTriangleRetargetingCoverChainHomotopyEquiv
    (β : TopCat.toSSet.obj (toTop.obj target) ⟶ BG (Multiplicative ℤ)) :
    (disks false).left (fromEdge 0) ≠ (disks false).left (fromEdge 1) ∧
      ∃ K : SSet.{0}, K.Finite ∧ ∃ g : K ⟶ target,
        Nonempty (HomotopyEquiv
          (coverNormalizedChainComplex (g ≫ sSetTopAdj.unit.app target ≫ β))
          (coverNormalizedChainComplex (classifyingMapOfTarget disks
            (TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β)))) := by
  let : target.KanComplex := kanComplex_kanReplacement _
  let cw := realizationCW triangle
  let : Finite cw.Cells := finite_realizationCWCells triangle
  have hModel := FiniteCWSimplicialModels.exists_finite_poset_model_of_cwComplex cw
  obtain ⟨K, hK, e, g, hg, _, _⟩ := exists_finiteAttachmentCoveredConeQuasiIso disks hModel β
  exact ⟨disks_boundary_moves, K, hK, g,
    exists_retargetedAttachmentCoverChainHomotopyEquiv disks hModel β e g hg⟩

/-- The two actual triangles preserve the based bijection and the section. -/
theorem twoTriangleRetargeting :
    (disks false).left (fromEdge 0) ≠ (disks false).left (fromEdge 1) ∧
      ∃ K : SSet.{0}, K.Finite ∧ PathConnectedSpace (toTop.obj K) ∧
        ∃ (e : ContinuousMap.HomotopyEquiv (toTop.obj K) (attachment disks)) (g : K ⟶ target),
          Function.Bijective
            (FundamentalGroup.map (toTop.map g).hom (e.symm (oldIn disks a))) ∧
          ∃ s : C(toTop.obj target, toTop.obj K),
            ((toTop.map g).hom.comp s).Homotopic (ContinuousMap.id _) := by
  let β : TopCat.toSSet.obj (toTop.obj target) ⟶ BG (Multiplicative ℤ) :=
    SSet.const (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ)))
  obtain ⟨hMoving, K, hK, hconn, e, g, hπ, hs, _⟩ :=
    twoTriangleRetargetingWithCover β
  exact ⟨hMoving, K, hK, hconn, e, g, hπ, hs⟩

end

end HigherToposTheory.WallStagePiOneRetargetingExample
