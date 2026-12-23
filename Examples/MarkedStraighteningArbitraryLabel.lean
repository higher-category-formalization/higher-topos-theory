module

import HigherToposTheory.Chapter3.MarkedStraighteningQuillenEquivalence
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import LeanFormalizations.Quasicategories.CategoricalEquivalences

/-!
The realized inclusion of the source point into the coherent interval is an
equivalence of simplicial categories. The target vertex lies outside its
object image, so the change-of-label comparison applies to a moving label.
-/

section

open CategoryTheory HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev sourceLabel :
    coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ coherentRealization.obj coherentIso.{u} :=
  coherentRealization.map coherentIso.sourceInclusion.{u}

private theorem sourceLabel_geometricEquivalence :
    SimplicialFunctor.IsGeometricEquivalence sourceLabel.{u} :=
  (SimplicialMap.isCategoricalEquivalence_iff_simplicial _).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      coherentIso.categoricalEquivalence_sourceInclusion)

private theorem sourceLabel_target_not_in_image :
    ¬ ∃ a, sourceLabel.{u}.obj a =
      vertex coherentRealization coherentRealizationObjectsIso coherentIso.x₁ := by
  rintro ⟨a, ha⟩
  obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective (Δ[0] : SSet.{u}) a
  have h :=
    (vertex_map coherentRealization coherentRealizationObjectsIso coherentIso.sourceInclusion x).symm.trans ha
  have hv := (ConcreteCategory.bijective_of_isIso
    (coherentRealizationObjectsIso.inv.app coherentIso.{u})).1 h
  have hx : coherentIso.x₀ = coherentIso.x₁ := by
    simpa [coherentIso.sourceInclusion_eq_const, SSet.const] using hv
  exact Bool.false_ne_true (congrArg
    (fun v : coherentIso.{u} _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) hx)

private theorem movingSourceLabel_quillenEquivalence :
    (¬ ∃ a, sourceLabel.{u}.obj a =
      vertex coherentRealization coherentRealizationObjectsIso coherentIso.x₁) ∧
      ∃ (slice : ModelCategory (MarkedSSetOver (Δ[0] : SSet.{u})))
        (projective : ModelCategory (MarkedSimplicialPresheafDiagram
          (coherentRealization.obj coherentIso.{u}))),
        letI := slice; letI := projective
        ∃ q : IsQuillenAdjunction (coherentMarkedStraighteningAdjunction sourceLabel.{u}),
          q.leftDerived.IsEquivalence := by
  obtain ⟨slice, projective, quillen, _, _, _, _, _, _, _, hEquiv⟩ :=
    exists_originalMarkedStraighteningQuillenEquivalence.{u}
  let S := (Δ[0] : SSet.{u})
  let B := coherentRealization.obj coherentIso.{u}
  exact ⟨sourceLabel_target_not_in_image, slice S, projective B, quillen S B sourceLabel.{u},
    hEquiv S B sourceLabel.{u} sourceLabel_geometricEquivalence⟩

end
end HigherToposTheory
