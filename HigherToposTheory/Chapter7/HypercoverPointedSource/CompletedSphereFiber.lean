module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.CompactSphere
import all HigherToposTheory.Chapter7.HypercoverPointedSource.RectifiedSphereClasses
import all HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.KanQuillenCriterion

/-! Restriction along the actual sphere completion preserves the strict
based mapping fibre at its prescribed last vertex. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

private abbrev completedSpherePoint (n : ℕ) :
    (Δ[0] : SSet.{u}) ⟶ (sourceSphere.{u} n).obj :=
  spherePoint (n + 1) ≫ exInfinityUnit.app (∂Δ[n + 2] : SSet.{u})

private abbrev meet {Z : SSet.{u}} (n : ℕ) :=
  (MonoidalClosed.pre (exInfinityUnit.app (∂Δ[n + 2] : SSet.{u}))).app Z

private theorem meet_comp_point (Z : SSet.{u}) (n : ℕ) :
    meet (Z := Z) n ≫ (MonoidalClosed.pre (spherePoint (n + 1))).app Z =
      (MonoidalClosed.pre (completedSpherePoint n)).app Z := by
  rw [completedSpherePoint, MonoidalClosed.pre_map, NatTrans.comp_app]

private def completedSphereFiberRestriction {Z : SSet.{u}} (n : ℕ) (b : (Δ[0] : SSet.{u}) ⟶ Z) :
    simplicialRestrictionFiber (completedSpherePoint n) b ⟶ simplicialRestrictionFiber (spherePoint (n + 1)) b :=
  pullback.lift (pullback.fst _ _ ≫ meet (Z := Z) n) (pullback.snd _ _)
    (by rw [Category.assoc, meet_comp_point]; exact pullback.condition)

private theorem completedSphereFiberRestriction_pullback
    {Z : SSet.{u}} (n : ℕ) (b : (Δ[0] : SSet.{u}) ⟶ Z) :
    IsPullback (pullback.fst _ _) (completedSphereFiberRestriction n b) (meet (Z := Z) n)
      (pullback.fst ((MonoidalClosed.pre (spherePoint (n + 1))).app Z) (functionSpaceDiagramPoint b)) := by
  let p := (MonoidalClosed.pre (spherePoint (n + 1))).app Z
  let P := functionSpaceDiagramPoint b
  let q := (MonoidalClosed.pre (completedSpherePoint n)).app Z
  let d := completedSphereFiberRestriction n b
  have out : IsPullback (pullback.fst q P) (d ≫ pullback.snd p P) (meet (Z := Z) n ≫ p) P := by
    rw [show d ≫ pullback.snd p P = pullback.snd q P from pullback.lift_snd _ _ _, meet_comp_point]
    exact IsPullback.of_hasPullback q P
  exact IsPullback.of_bot out (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback p P)

theorem completedSphereFiberRestriction_trivial {Z : SSet.{u}} [Z.KanComplex]
    (n : ℕ) (b : (Δ[0] : SSet.{u}) ⟶ Z) :
    trivialKanFibrations (completedSphereFiberRestriction n b) :=
  trivialKanFibrations.of_isPullback (completedSphereFiberRestriction_pullback n b)
    (exponentRestriction_trivial (anodyneExtensions_exInfinityUnit _))

/-- The based group is computed by the completed sphere with the literal
last vertex. Restriction of any representative is the actual Ex∞ unit. -/
def completedSphereFiberGroupEquiv {Z : SSet.{u}} [Z.KanComplex]
    (n : ℕ) (b : (Δ[0] : SSet.{u}) ⟶ Z) :
    π₀ (simplicialRestrictionFiber (completedSpherePoint n) b) ≃
      SimplicialHomotopyGroup Z (n + 1) (SSet.yonedaEquiv b) :=
  (Equiv.ofBijective (mapπ₀ (completedSphereFiberRestriction n b))
      (bijective_mapπ₀_of_localized_isIso simplicialGeometricWeakEquivalences.Q _
        (Localization.inverts simplicialGeometricWeakEquivalences.Q simplicialGeometricWeakEquivalences _
          (simplicialGeometricWeakEquivalences_of_trivialKanFibrations (completedSphereFiberRestriction_trivial n b))))).trans
    (restrictionClassesHomotopyGroupEquiv Z (n + 1) b)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
