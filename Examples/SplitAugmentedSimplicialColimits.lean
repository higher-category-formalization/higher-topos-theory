module

import HigherToposTheory.Chapter6.SplitAugmentedSimplicialColimits
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples

open EndpointSimplexCategory

noncomputable section

/-- Restrict the identity diagram of the opposite endpoint category. Each ordinary degree
has one more point than the previous degree in the underlying marked ordinal. -/
private def splitObject : AugmentedSimplicialObjectIn index.{0} := augmentationInclusion

example : IsGeometricRealization splitObject.forget splitObject := by
  let : index.{0}.Quasicategory :=
    inferInstanceAs (nerve (AsSmall.{0} EndpointSimplexCategory)ᵒᵖ).Quasicategory
  exact splitObject.isGeometricRealization_of_endpointExtension (𝟙 _) (Category.comp_id _)

example : splitObject.augmentationVertex =
    SSet.const (nerveVertex (op ⟨empty⟩ : (AsSmall.{0} EndpointSimplexCategory)ᵒᵖ)) :=
  augmentationInclusion_point

private theorem splitObject_degree (n : ℕ) : splitObject.forget.degree n =
    SSet.const (nerveVertex
      (op ⟨⟨n + 1⟩⟩ : (AsSmall.{0} EndpointSimplexCategory)ᵒᵖ)) := by
  rw [AugmentedSimplicialObjectIn.forget_degree]
  let point : (AsSmall.{0} AugmentedSimplexCategory)ᵒᵖ :=
    op (AsSmall.up.obj (WithInitial.of ⦋n⦌))
  refine (SSet.const_comp (nerveVertex point) augmentationInclusion).trans ?_
  apply congrArg (SSet.const (X := Δ[0]))
  exact ComposableArrows.ext₀ rfl

example : splitObject.forget.degree 0 ≠ splitObject.forget.degree 1 := by
  intro h
  rw [splitObject_degree, splitObject_degree] at h
  have he := congrArg (fun f : Δ[0] ⟶ nerve (AsSmall.{0} EndpointSimplexCategory)ᵒᵖ ↦
    SSet.yonedaEquiv f) h
  simp only [SSet.yonedaEquiv_const] at he
  have hObj := nerveEquiv.symm.injective he
  have hs := congrArg (fun x ↦ (AsSmall.down.obj x.unop).size) hObj
  nomatch (show 1 = 2 from hs)

example : inclusion.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)) =
    emptyHom ⟨1⟩ := rfl

/-- The extra map used by the split structure sends the ordinary vertex to the endpoint. -/
private def collapse : (⟨1⟩ : EndpointSimplexCategory) ⟶ empty :=
  extendLast (n := 1) (m := 0) ⟨fun _ ↦ Fin.last 0, fun _ _ _ ↦ le_rfl⟩

example : emptyHom ⟨1⟩ ≫ collapse = 𝟙 empty :=
  isInitialEmpty.hom_ext _ _

example : collapse ≫ emptyHom ⟨1⟩ ≠ 𝟙 (⟨1⟩ : EndpointSimplexCategory) := by
  intro h
  have he := congrArg (fun f : Hom ⟨1⟩ ⟨1⟩ ↦ (f.val 0).val) h
  exact Nat.noConfusion (show 1 = 0 from he)

end

end HigherToposTheory.Examples
