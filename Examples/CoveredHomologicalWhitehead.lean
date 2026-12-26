module

import HigherToposTheory.Chapter1.SingularCoveringLifts
import HigherToposTheory.Chapter5.CoveredHomologicalWhitehead
import HigherToposTheory.Chapter5.SimplicialCoverMappingCylinder
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
The lifted initial vertex inclusion into the interval is a weak equivalence.
The lifted terminal vertex is outside its image.
-/

open CategoryTheory Limits HomologicalComplex Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.CoveredHomologicalWhitehead

open RelativeDiskAttachment WallBoundary
open LeanFormalizations.Quasicategories

noncomputable section

private abbrev endpoint : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ 1
private abbrev α : (Δ[1] : SSet.{0}) ⟶ BG PUnit :=
  SSet.const (nerveEquiv.symm (SingleObj.star PUnit))

private theorem simplyConnectedCover (n : ℕ) (β : (Δ[n] : SSet.{0}) ⟶ BG PUnit) :
    SimplyConnectedSpace (toTop.obj (simplicialCover β)) := by
  have (k : SimplexCategoryᵒᵖ) : IsIso ((simplicialCover.projection β).app k) := by
    apply (CategoryTheory.isIso_iff_bijective _).2
    exact ⟨fun a b h ↦ Prod.ext h (Subsingleton.elim _ _), fun s ↦ ⟨(s, 1), rfl⟩⟩
  let : IsIso (simplicialCover.projection β) := NatIso.isIso_of_isIso_app _
  let := standardSimplex_simplyConnected n
  let : SimplyConnectedSpace (toTop.obj (Δ[n] : SSet.{0})) :=
    (SimplexCategory.toTopHomeo ⦋n⦌).toHomotopyEquiv.simplyConnectedSpace
  let e := TopCat.homeoOfIso (toTop.mapIso (asIso (simplicialCover.projection β)))
  exact e.toHomotopyEquiv.simplyConnectedSpace

private theorem liftedEndpoint_quasiIso :
    QuasiIso (SSet.chainComplexMap (simplicialCover.map endpoint α)
      (AddCommGrpCat.of (ULift.{0} ℤ))) :=
  quasiIso_chainComplexMap_of_anodyneExtensions _
    (simplicialCover.anodyneExtensions_map
      (leftAnodyneExtensions_le_anodyneExtensions _ leftAnodyneExtensions_initialEndpoint) α)

/-- The actual lifted vertex inclusion is a geometric weak equivalence with
a vertex outside its image. -/
theorem liftedEndpoint :
    simplicialGeometricWeakEquivalences (simplicialCover.map endpoint α) ∧
      ∃ v : (simplicialCover α) _⦋0⦌, ∀ x : (simplicialCover (endpoint ≫ α)) _⦋0⦌,
        (simplicialCover.map endpoint α).app (op ⦋0⦌) x ≠ v := by
  let P := SSetPair.of endpoint
  let R := AddCommGrpCat.of (ULift.{0} ℤ)
  refine ⟨coveredPair_geometricWeakEquivalence_of_isZero_homology P α
    (simplyConnectedCover 0 _) (simplyConnectedCover 1 _) ?_, ?_⟩
  · intro n
    exact (exactAt_iff_isZero_homology _ n).1
      (((coveredAttachmentPair P α).shortExact_chainComplexShortComplex R).acyclic_X₃ liftedEndpoint_quasiIso n)
  · refine ⟨(stdSimplex.obj₀Equiv.symm 1, 1), fun x h ↦ ?_⟩
    have hx := congrArg Prod.fst h
    change endpoint.app _ x.1 = stdSimplex.obj₀Equiv.symm 1 at hx
    rw [show endpoint = SSet.const (stdSimplex.obj₀Equiv.symm 0) from
      stdSimplex.δ_one_eq_const] at hx
    exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hx)

end
end HigherToposTheory.Examples.CoveredHomologicalWhitehead
