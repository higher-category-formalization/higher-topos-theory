module

import HigherToposTheory.Chapter7.WielandLoopNonEquivalence
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter6.ConnectedObjects
import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
import all Examples.ConnectiveMorphisms
import all Examples.GerbesCohomologicalDimension

/-!
# Constant loops on a disconnected discrete space and on K(ℤ/2, 2)

The latter test reuses the unfilled 3-simplex boundary of
`Examples.GerbesCohomologicalDimension`. These examples concern the
presheaf edge and do not assume descent of the constant presheaf.
-/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory HigherToposTheory.WielandProfiniteSite
open HigherToposTheory.SimplicialEilenbergMacLane
open HigherToposTheory.Examples.GerbesCohomologicalDimension
open scoped Simplicial

namespace HigherToposTheory.Examples.WielandLoopNonEquivalence

noncomputable section

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev twoPoints : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool

/-- Two components are allowed. The actual presheaf edge is invertible. -/
example : IsIso (homMk (circleLoopConstantEdge 2
    (cgForgetToTop.obj (cgGeometricRealization.obj twoPoints)))) := by
  apply (isIso_circleLoopConstantEdge_iff 2 (cgGeometricRealization.obj twoPoints)).2
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences_unit twoPoints) 0).1 (isHomotopyTruncated_zero_const Bool)

private abbrev K₂ : SSet.{0} := cocycles (ZMod 2) 2

private theorem not_truncated_K₂ :
    ¬ IsHomotopyTruncated 0 (TopCat.toSSet.obj (cgForgetToTop.obj (cgGeometricRealization.obj K₂))) := by
  intro h
  have hK : IsHomotopyTruncated 0 K₂ := (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences_unit K₂) 0).2 h
  have hc : IsConnectedObject xK2 :=
    isConnectedObject_iff.2 (isGerbe_two_xK2.2.mono (by decide))
  exact not_isFinal_xK2 (ConnectiveMorphisms.spacesAmbient.isFinal_of_isTruncatedObject_zero hc
    ((isTruncatedObject_spaces_iff 0 K₂).2 hK))

/-- A higher obstruction already prevents a weak equivalence over the
level-zero quotient, even though the simplicial model before realization
has just one edge. -/
example : Subsingleton (K₂ _⦋1⦌) ∧ ¬ simplicialGeometricWeakEquivalences
    ((circleLoopConstantSingular 2 (cgForgetToTop.obj (cgGeometricRealization.obj K₂))).app
      (op ⟨0⟩)) :=
  ⟨subsingleton_cocycles_obj (by decide : 1 < 2),
    fun h ↦ not_truncated_K₂ ((circleLoopConstantSingular_weak_iff 2
      (cgGeometricRealization.obj K₂) (op ⟨0⟩)).1 h)⟩

/-- The same obstruction makes the original presheaf edge non-invertible. -/
example : ¬ IsIso (homMk (circleLoopConstantEdge 2
    (cgForgetToTop.obj (cgGeometricRealization.obj K₂)))) :=
  fun h ↦ not_truncated_K₂ ((isIso_circleLoopConstantEdge_iff 2 (cgGeometricRealization.obj K₂)).1 h)

end

end HigherToposTheory.Examples.WielandLoopNonEquivalence
