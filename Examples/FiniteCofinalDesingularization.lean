module

import HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.Adhesive.Basic

/-! The simplicial circle is resolved by attaching over the pullback of its
collapsed boundary. The model separates the endpoints of the lifted edge. -/

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.FiniteCofinalDesingularization

noncomputable section

universe u

private abbrev point := (Δ[0] : SSet.{u})
private abbrev interval := (Δ[1] : SSet.{u})
private abbrev rim := (boundary 1 : SSet.{u})
private abbrev inclusion : rim.{u} ⟶ interval.{u} := (boundary 1).ι
private abbrev attachment : rim.{u} ⟶ point.{u} := stdSimplex.isTerminalObj₀.from _
private abbrev circle := pushout attachment.{u} inclusion.{u}
private abbrev circlePoint : point.{u} ⟶ circle.{u} := pushout.inl _ _
private abbrev circleEdge : interval.{u} ⟶ circle.{u} := pushout.inr _ _

private instance : circle.{u}.Finite :=
  finite_of_epi (coprod.desc circlePoint circleEdge)

example : ¬ Mono attachment.{u} := by
  intro h
  have he := stdSimplex.isTerminalObj₀.hom_ext (boundary.ι (0 : Fin 2) ≫ attachment.{u})
    (boundary.ι (1 : Fin 2) ≫ attachment.{u})
  have hw := congrArg (fun f : point.{u} ⟶ rim.{u} ↦ f ≫ inclusion) ((cancel_mono attachment).1 he)
  rw [boundary.ι_ι, boundary.ι_ι] at hw
  exact Fin.zero_ne_one (SimplexCategory.δ_injective (stdSimplex.fullyFaithful.map_injective hw))

private theorem circleVertex_from_point (v : circle.{u} _⦋0⦌) :
    ∃ x : point.{u} _⦋0⦌, circlePoint.app (op ⦋0⦌) x = v := by
  let q := (IsPushout.of_hasPushout attachment.{u} inclusion.{u}).map
    ((evaluation _ _).obj (op ⦋0⦌))
  obtain h | ⟨y, hy⟩ := Types.eq_or_eq_of_isPushout q v
  · exact h
  · have hy' : y ∈ (boundary 1).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 1]
      exact Set.mem_univ _
    let w : rim.{u} _⦋0⦌ := ⟨y, hy'⟩
    refine ⟨attachment.app (op ⦋0⦌) w, ?_⟩
    exact (ConcreteCategory.congr_hom (congr_app
      (pushout.condition (f := attachment.{u}) (g := inclusion.{u})) (op ⦋0⦌)) w).trans hy

private theorem circleEdge_nondegenerate :
    SSet.yonedaEquiv circleEdge.{u} ∈ circle.{u}.nonDegenerate 1 := by
  change SSet.yonedaEquiv circleEdge.{u} ∉ circle.{u}.degenerate 1
  rw [degenerate_eq_iUnion_range_σ]
  intro h
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 h
  obtain rfl : i = 0 := Fin.eq_zero i
  obtain ⟨x, rfl⟩ := circleVertex_from_point y
  rw [← SSet.σ_naturality_apply circlePoint (n := 0) 0 x] at hy
  let q := (Adhesive.isPullback_of_isPushout_of_mono_right
    (IsPushout.of_hasPushout attachment.{u} inclusion.{u})).map ((evaluation _ _).obj (op ⦋1⦌))
  obtain ⟨w, _, hw⟩ := Types.exists_of_isPullback q (point.{u}.σ 0 x)
    (stdSimplex.objMk (m := op ⦋1⦌) .id) hy
  exact stdSimplex.notMem_boundary 1 (hw ▸ w.property)

private theorem circleEdge_endpoints :
    stdSimplex.δ (0 : Fin 2) ≫ circleEdge.{u} = stdSimplex.δ (1 : Fin 2) ≫ circleEdge.{u} := by
  have he (i : Fin 2) : stdSimplex.δ i ≫ circleEdge.{u} =
      boundary.ι i ≫ attachment ≫ circlePoint := by
    rw [← boundary.ι_ι, Category.assoc, ← pushout.condition]
  rw [he 0, he 1]
  simpa only [Category.assoc] using congrArg (· ≫ circlePoint)
    (stdSimplex.isTerminalObj₀.hom_ext (boundary.ι (0 : Fin 2) ≫ attachment)
      (boundary.ι (1 : Fin 2) ≫ attachment))

example : ¬ circle.{u}.Nonsingular := by
  intro h
  have M := Nonsingular.mono' _ circleEdge_nondegenerate.{u}
  rw [Equiv.symm_apply_apply] at M
  have he := (cancel_mono circleEdge.{u}).1 circleEdge_endpoints
  exact Fin.zero_ne_one (SimplexCategory.δ_injective (stdSimplex.fullyFaithful.map_injective he))

private abbrev resolution :=
  CofinalAttachment.Model attachment.{u} inclusion.{u} (𝟙 point.{u})

private abbrev compare : resolution.{u} ⟶ circle.{u} :=
  CofinalAttachment.comparison attachment inclusion (𝟙 point)

private abbrev edgeSection : interval.{u} ⟶ interval.{u} ⊗
    simplicialRightCone (CofinalAttachment.Boundary attachment.{u} (𝟙 point.{u})) :=
  lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ simplicialRightConePoint.app _)

private abbrev liftedEdge : interval.{u} ⟶ resolution.{u} := edgeSection ≫ pushout.inr _ _

example : stdSimplex.δ (0 : Fin 2) ≫ liftedEdge.{u} ≠
    stdSimplex.δ (1 : Fin 2) ≫ liftedEdge.{u} := by
  have : Mono (pushout.inr (CofinalAttachment.oldGraph attachment.{u} (𝟙 point.{u}))
      (CofinalAttachment.newGraph attachment inclusion (𝟙 point))) :=
    Adhesive.mono_of_isPushout_of_mono_left (IsPushout.of_hasPushout _ _)
  have : Mono edgeSection.{u} := mono_of_mono_fac (lift_fst _ _)
  have : Mono liftedEdge.{u} := inferInstanceAs (Mono (edgeSection.{u} ≫ _))
  intro h
  have he := (cancel_mono liftedEdge.{u}).1 h
  exact Fin.zero_ne_one (SimplexCategory.δ_injective (stdSimplex.fullyFaithful.map_injective he))

example : liftedEdge.{u} ≫ compare = circleEdge := by
  rw [Category.assoc, CofinalAttachment.comparison_inr, lift_fst_assoc, Category.id_comp]

example : resolution.{u}.Finite ∧ resolution.{u}.Nonsingular ∧
    IsUniversallyCofinal compare.{u} :=
  ⟨inferInstance, inferInstance, CofinalAttachment.universallyCofinal_comparison _ _ _
    (isUniversallyCofinal_of_isIso _)⟩

example : ∃ (P : Type u) (_ : PartialOrder P) (_ : Finite P) (f : nerve P ⟶ circle.{u}), IsCofinal f := by
  obtain ⟨P, hP, hf, _, f, h⟩ := exists_isCofinal_nerve_finite_poset circle.{u}
  exact ⟨P, hP, hf, f, h⟩

end
end HigherToposTheory.Examples.FiniteCofinalDesingularization
