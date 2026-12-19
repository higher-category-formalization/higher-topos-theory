module

import HigherToposTheory.Chapter5.CoherentBoundaryAttachment
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.CoherentBoundaryAttachment HigherToposTheory.RealizedCoherentBoundary
open LeanFormalizations.Quasicategories.SimplicialWalkingArrow
open scoped Simplicial

-- The edge attaches a nonempty forward Hom to a boundary with empty forward Hom.
example : Nonempty (IsInitial (boundaryHom.{0} 0)) ∧ Nonempty ((simplexHom.{0} 0) _⦋0⦌) := by
  have h : IsInitial (simplicialCubeBoundary.{0} 0 : SSet) := by
    rw [show simplicialCubeBoundary.{0} 0 = ⊥ by simp [simplicialCubeBoundary]]
    exact Subcomplex.isInitialBot
  exact ⟨⟨h.ofIso (boundaryHomIso 0).symm⟩,
    ⟨(simplexHomIso 0).inv.app (op ⦋0⦌) (nerveEquiv.symm ∅)⟩⟩

private def diagonal : (simplicialCube.{0} 1) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show (∅ : Set (ULift.{0} (Fin 1))) ≤ Set.univ from
    Set.empty_subset _))

-- The triangle pushout adds a 1-simplex to the actual endpoint Hom:
-- the edge of the cube joining its two distinct vertices.
example : IsPushout (walkingSimplicialArrow.map (endpointInclusion.{0} 1))
    (boundaryAttachment 1) (simplexAttachment 1) (inclusion 1) ∧
    ∃ t : (simplexHom.{0} 1) _⦋1⦌,
      ¬ ∃ s : (boundaryHom.{0} 1) _⦋1⦌, (endpointInclusion 1).app (op ⦋1⦌) s = t := by
  let e := simplexHomIso.{0} 1
  refine ⟨isPushout_realizedBoundaryHomAttachment 1, e.inv.app (op ⦋1⦌) diagonal, ?_⟩
  rintro ⟨s, hs⟩
  let v := (boundaryHomIso.{0} 1).hom.app (op ⦋1⦌) s
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (boundaryHomIso_ι.{0} 1) (op ⦋1⦌)) s
  change v.val = e.hom.app (op ⦋1⦌) ((endpointInclusion 1).app (op ⦋1⦌) s) at h
  rw [hs] at h
  have he : e.hom.app (op ⦋1⦌) (e.inv.app (op ⦋1⦌) diagonal) = diagonal :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋1⦌)) diagonal
  have hv := v.prop
  rw [h, he] at hv
  simp only [diagonal, simplicialCubeBoundary, Subfunctor.max_obj, Subfunctor.iSup_obj] at hv
  rcases hv with ⟨_, ⟨i, rfl⟩, hi⟩ | ⟨_, ⟨i, rfl⟩, hi⟩
  · exact (Set.notMem_empty (ULift.up.{0} i)) hi
  · exact hi (Set.mem_univ (ULift.up.{0} i))
