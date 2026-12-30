module

import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.UnitIdentification
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.EffectiveSteps

/-!
Attach the edge `[1] ↪ [2]` omitting the first vertex after already
including the distinct edge that omits the last vertex. Their common
vertex is incident to the two different original injections. For this moving
attachment, the right leg of the opposite pushout span is the actual horn edge
`0 → 2` of the join map from the boundary, whose two ends are the boundary cone and
the restricted face cone.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
open scoped Simplicial

namespace HigherToposTheory.Examples.CoskeletalHypercoverFiniteMatching

noncomputable section

private def subedge (i : Fin 3) : ⦋1⦌ₛ ⟶ ⦋2⦌ₛ :=
  @SemiSimplexCategory.homOfMono ⦋1⦌ₛ ⦋2⦌ₛ (SimplexCategory.δ i)
    (SimplexCategory.mono_iff_injective.2 (Fin.succAbove_right_injective (p := i)))

private abbrev lower := subedge 2

private abbrev upper := subedge 0

private theorem lower_upper : topFace (k := 0) lower ≠ topFace upper := by
  intro h
  have h₁ := congrArg (SemiSimplexCategory.toSimplexCategory.map) (topFace_injective 0 2 h)
  simp only [lower, upper, subedge] at h₁
  exact (by decide : (2 : Fin 3) ≠ 0) (SimplexCategory.δ_injective h₁)

open Classical in
/-- Both genuine moving faces occur in the named dimension-two slice. The
new face is attached along exactly the original dimension-zero matching slice. -/
theorem movingFaceAttachment :
    ∃ old new : TopFace 0 2, old ≠ new ∧
      (faceBoundary.{1} new).BicartSq (stage {old}) (closedFace new) (stage {new, old}) := by
  exact ⟨topFace lower, topFace upper, lower_upper,
    faceAttachment (by simpa only [Finset.mem_singleton] using Ne.symm lower_upper)⟩

open Classical in
/-- On the moving attachment, the span's right leg is the horn edge `0 → 2` of the
actual join map from the original matching boundary. -/
theorem movingSpanRightLeg :
    ∃ (old new : TopFace 0 2) (hf : new ∉ ({old} : Finset (TopFace 0 2))), old ≠ new ∧
      simplicialJoinInr _ Δ[1] ≫ spanRightLegShape (oppositeAttachment.{1} hf) =
        spanRightHornEdge ≫ spanHornInclusion (oppositeAttachment hf) ∧
      spanRightHornEdge = SSet.yonedaEquiv.symm (SSet.horn.edge 2 0 0 2 (by decide) (by decide)) :=
  ⟨topFace lower, topFace upper,
    by simpa only [Finset.mem_singleton] using Ne.symm lower_upper, lower_upper,
    spanRightLegShape_edge _, spanRightHornEdge_eq⟩

/-- The apex vertex of the matching slice moves with the degree. For `k = 1` the apex `[1]`
lies in the `1`-truncation, so the edge there is an identity, while for `k = 0` there are
top faces `[1] → [2]`, so the edge at `[2]` is a finite composite of base changes. -/
theorem movingApexVertex :
    sliceApexVertex.{1} 0 2 ≠ sliceApexVertex 0 1 ∧ Nonempty (TopFace 0 2) ∧
      sliceApexVertex.{1} 1 1 =
        SSet.const (nerveVertex (op (AsSmall.up.obj ⟨⦋1⦌, le_rfl⟩) :
          (AsSmall.{1} (SimplexCategory.Truncated 1))ᵒᵖ)) ≫
          nerveMap (SemiSimplexCoskeletal.raisedFunctor.{1}
            (SimplexCategory.Truncated.inclusion 1)).op := by
  refine ⟨fun h ↦ ?_, exists_topFace (by decide), sliceApexVertex_eq_of_le le_rfl⟩
  rw [sliceApexVertex_eq_const, sliceApexVertex_eq_const] at h
  have h₁ := congrArg (fun f ↦ (AsSmall.down.obj (nerveEquiv (SSet.yonedaEquiv f)).unop).len) h
  simp only [SSet.yonedaEquiv_const, nerveEquiv_nerveVertex] at h₁
  exact absurd h₁ (by decide)

end

end HigherToposTheory.Examples.CoskeletalHypercoverFiniteMatching
