module

public import HigherToposTheory.Chapter6.LimitsInSlices
public import HigherToposTheory.Chapter6.PresheafConnectivity
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter6.PresheafConnectivity
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Evaluating the sphere cones in the presheaf slice

For HTT 6.5.3.10, use the joined base `K ⋆ Δ[0]`, not the diagram in
presheaves obtained by forgetting the augmentation. The comparison on
slices is the one carrying `overcategoryVertex f` to the vertex of the
evaluated edge. The sphere leg is taken at the last vertex, as in
`HasTrivialHomotopyGroup`.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex)

universe u

namespace HigherToposTheory.presheaves

noncomputable section

variable {C : SSet.{u}} {K : SSet.{u + 1}} (b : (presheaves C) _⦋0⦌)

local notation "P" => Δ[0]
local notation "z" => (SSet.const b : P ⟶ presheaves C)

/-- Small limits in the original slice are detected by the functors on
point slices induced by presheaf evaluation. -/
theorem isLimitDiagram_slice_iff [FunctorToTypes.Small.{u} K]
    (c : simplicialJoin P K ⟶ simplicialOvercategory z) :
    IsLimitDiagram c ↔ ∀ x : C _⦋0⦌, IsLimitDiagram (c ≫ pointSliceMap (evaluation x) b) := by
  have : FunctorToTypes.Small.{u} (simplicialJoin K P) := smallJoin inferInstance (smallStdSimplex 0)
  rw [isLimitDiagram_overcategory_iff]
  refine (isLimitDiagram_functorSpaces_iff (K := simplicialJoin K P) (S := index C) _).trans ?_
  refine Equiv.forall_congr (opLift C).symm fun s ↦ ?_
  rw [isLimitDiagram_overcategory_iff, pointSliceMap, overcategoryAmbientCone_change,
    evaluation, Equiv.apply_symm_apply]
  rfl

/-- A joint limit exists over the specified slice diagram, with no need
to choose its componentwise cones coherently. -/
theorem exists_limitDiagram_slice [FunctorToTypes.Small.{u} K]
    (p : K ⟶ simplicialOvercategory z) :
    ∃ c : simplicialJoin P K ⟶ simplicialOvercategory z,
      simplicialJoinInr _ _ ≫ c = p ∧ IsLimitDiagram c := by
  let d := overcategoryJoinDiagram z p
  have : FunctorToTypes.Small.{u} (simplicialJoin K P) := smallJoin inferInstance (smallStdSimplex 0)
  obtain ⟨q, hq, hl⟩ := exists_limitDiagram_functorSpaces (S := index C) d
  obtain ⟨c, hc, -, hlim⟩ := exists_limitDiagram_overcategory z p hq hl
  exact ⟨c, hc, hlim⟩

private theorem smallSphere (k : ℕ) : FunctorToTypes.Small.{u} (∂Δ[k + 1] : SSet.{u + 1}) := by
  intro d
  let := smallStdSimplex.{u, u + 1} (k + 1) d
  exact small_of_injective (f := (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u + 1}).Subcomplex).ι.app d)
    Subtype.val_injective

/-- Construct the sphere test simultaneously in the presheaf slice and
all the evaluated slices, with the same last-vertex edge. -/
theorem exists_pointwise_sphereCone (v : (simplicialOvercategory z) _⦋0⦌) (k : ℕ) :
    ∃ q : simplicialJoin P (∂Δ[k + 1] : SSet.{u + 1}) ⟶ simplicialOvercategory z,
      simplicialJoinInr _ _ ≫ q = SSet.const v ∧ IsLimitDiagram q ∧
      ∃ (a : (simplicialOvercategory z) _⦋0⦌) (ev : Edge a v),
        SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge k ≫ q ∧
        ∀ x : C _⦋0⦌, let F := pointSliceMap (evaluation x) b
          simplicialJoinInr _ _ ≫ (q ≫ F) = SSet.const (F.app (op ⦋0⦌) v) ∧
          IsLimitDiagram (q ≫ F) ∧
          SSet.yonedaEquiv.symm (ev.map F).edge = sphereEvaluationEdge k ≫ (q ≫ F) := by
  let := smallSphere.{u} k
  obtain ⟨q, hq, hl⟩ := exists_limitDiagram_slice b (K := (∂Δ[k + 1] : SSet.{u + 1})) (SSet.const v)
  let leg := sphereEvaluationEdge k ≫ q
  have ht : stdSimplex.δ (0 : Fin 2) ≫ leg = SSet.const v := by
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ sphereEvaluationEdge.{u + 1} k =
        SSet.const (boundaryLastVertex k) ≫ simplicialJoinInr P _ := by
      let i := simplicialJoinStdIso.{u + 1} 0 0
      have hi : stdSimplex.δ (0 : Fin 2) ≫ i.inv = simplicialJoinInr P P :=
        (Iso.comp_inv_eq i).2
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.symm
      change _ ≫ i.inv ≫ simplicialJoinBifunctor.map
        (𝟙 P ×ₘ SSet.const (boundaryLastVertex k)) = _
      rw [← Category.assoc, hi, simplicialJoinInr_naturality]
    unfold leg
    rw [← Category.assoc, hδ, Category.assoc, hq, SSet.comp_const]
  let ev : Edge _ v := Edge.mk (SSet.yonedaEquiv leg) rfl (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ht, SSet.yonedaEquiv_const])
  have he : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge k ≫ q :=
    SSet.yonedaEquiv.symm_apply_apply leg
  refine ⟨q, hq, hl, _, ev, he, fun x ↦ ⟨?_, (isLimitDiagram_slice_iff b q).mp hl x, ?_⟩⟩
  · rw [← Category.assoc, hq, SSet.const_comp]
  · rw [← Category.assoc, ← he, SSet.yonedaEquiv_symm_comp]
    rfl

end

end HigherToposTheory.presheaves
