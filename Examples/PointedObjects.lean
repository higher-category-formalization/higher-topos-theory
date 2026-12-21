module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter7.PointedObjects

/-! The fixed-source inclusion for the walking isomorphism is an equivalence
and misses the identity at the other final vertex on vertices. -/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev Walk := coherentIso.{0}

private theorem walk_final (x : Walk _⦋0⦌) : IsFinal Walk x := by
  obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective x
  exact (isFinal_nerve_iff_nonempty_isTerminal w).2
    ⟨IsTerminal.ofUniqueHom (fun a ↦ default) (fun _ _ ↦ Subsingleton.elim _ _)⟩

private def identityArrows : Walk ⟶ (ihom (Δ[1] : SSet.{0})).obj Walk :=
  curry (snd Δ[1] Walk)

private theorem identityArrows_endpoint (i : Fin 2) :
    identityArrows ≫ arrowEndpoint Walk i = 𝟙 Walk := by
  rw [identityArrows, curry_arrowEndpoint, leftCylinderEndpoint, lift_snd]

private def walkEdge : (Δ[1] : SSet.{0}) ⟶ Walk :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

private def movingIdentities : (Δ[1] : SSet.{0}) ⟶ (pointedObjects Walk : SSet.{0}) :=
  (pointedObjects Walk).lift (walkEdge ≫ identityArrows) (by
    rw [pointedObjects_eq_fullSubcategory]
    apply range_le_fullSubcategory_of_vertices
    intro x
    apply (stronglyFinal_iff_isFinal _).2
    exact walk_final _)

private theorem movingIdentities_endpoint (i : Fin 2) :
    movingIdentities ≫ (pointedObjects Walk).ι ≫ arrowEndpoint Walk i = walkEdge := by
  change (walkEdge ≫ identityArrows) ≫ arrowEndpoint Walk i = _
  rw [Category.assoc, identityArrows_endpoint, Category.comp_id]

private theorem walkingEdge_other_end :
    stdSimplex.δ (0 : Fin 2) ≫ walkEdge = SSet.const coherentIso.x₁ := by
  rw [walkEdge, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq,
    SSet.yonedaEquiv_symm_zero]

-- The evaluated target of the same pointed identity family moves along the original edge.
example : movingIdentities ≫ pointedObjectsTarget Walk = walkEdge :=
  movingIdentities_endpoint 1

example :
    SimplicialMap.IsCategoricalEquivalence
      (finalUndercategoryToPointed (walk_final coherentIso.x₀)) ∧
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ movingIdentities) ∉
      Set.range ((finalUndercategoryToPointed (walk_final coherentIso.x₀)).app (op ⦋0⦌)) := by
  refine ⟨isCategoricalEquivalence_finalUndercategoryToPointed _, ?_⟩
  rintro ⟨z, hz⟩
  have hz' : SSet.yonedaEquiv.symm z ≫ finalUndercategoryToPointed (walk_final coherentIso.x₀) =
      stdSimplex.δ (0 : Fin 2) ≫ movingIdentities := by
    apply SSet.yonedaEquiv.injective
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have h := congrArg (fun f ↦ f ≫ (pointedObjects Walk).ι ≫ arrowEndpoint Walk 0) hz'
  simp only [Category.assoc, finalUndercategoryToPointed_source, SSet.comp_const,
    movingIdentities_endpoint, walkingEdge_other_end] at h
  have hv : coherentIso.x₀ = coherentIso.x₁ := by
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  exact Bool.false_ne_true (congrArg (fun v : Walk _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) hv)

end

end HigherToposTheory.Examples
