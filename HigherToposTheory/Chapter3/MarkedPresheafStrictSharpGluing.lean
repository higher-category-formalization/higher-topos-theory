module

public import HigherToposTheory.Chapter3.MarkedEnrichedObjectTransport
public import HigherToposTheory.Chapter3.MarkedSharpEnrichedReconstruction
import all HigherToposTheory.Chapter3.MarkedSmallSharpImage
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEnrichedAction
import all HigherToposTheory.Chapter3.MarkedSharpActionNaturality
import Mathlib.Logic.Small.Set

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.NativeCoherentOpposite

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram
open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

variable {A B C P : SmallSimplicialCategory.{u}} {i : A ⟶ B} {j : A ⟶ C}
  {l : B ⟶ P} {r : C ⟶ P}

/-- Strictly matching original marked sharp actions glue along the
original enriched pushout. The universal property is applied in the
original small universe by restricting the large target to the small
full subcategory on the two images. -/
private theorem exists_sharpEnrichedPushoutDesc (s : IsPushout i j l r)
    (F : EnrichedFunctor SSet.{u} Bᵒᵖ SharpEnrichment.{u})
    (G : EnrichedFunctor SSet.{u} Cᵒᵖ SharpEnrichment.{u})
    (h : (opHom i).comp SSet.{u} F = (opHom j).comp SSet.{u} G) :
    ∃ H : EnrichedFunctor SSet.{u} Pᵒᵖ SharpEnrichment.{u},
      (opHom l).comp SSet.{u} H = F ∧ (opHom r).comp SSet.{u} H = G := by
  let a : Bᵒᵖ ⊕ Cᵒᵖ → SharpEnrichment.{u} := Sum.elim F.obj G.obj
  let V := Set.range a
  let e : V ≃ Shrink.{u} V := equivShrink V
  let v (x : Shrink.{u} V) : SharpEnrichment.{u} := (e.symm x).val
  have hv : Function.Injective v := Subtype.val_injective.comp e.symm.injective
  let f (x : Bᵒᵖ) := e ⟨F.obj x, ⟨Sum.inl x, rfl⟩⟩
  let g (x : Cᵒᵖ) := e ⟨G.obj x, ⟨Sum.inr x, rfl⟩⟩
  have hf (x : Bᵒᵖ) : F.obj x = v (f x) :=
    (congrArg Subtype.val (e.symm_apply_apply ⟨F.obj x, ⟨Sum.inl x, rfl⟩⟩)).symm
  have hg (x : Cᵒᵖ) : G.obj x = v (g x) :=
    (congrArg Subtype.val (e.symm_apply_apply ⟨G.obj x, ⟨Sum.inr x, rfl⟩⟩)).symm
  let M : O B ⟶ EnrichedCat.of SSet.{u} (FullEnrichment v) := factorEnrichedThroughFull v F f hf
  let N : O C ⟶ EnrichedCat.of SSet.{u} (FullEnrichment v) := factorEnrichedThroughFull v G g hg
  let U := fullEnrichmentInclusion v
  have hM : M.comp SSet.{u} U = F := factorEnrichedThroughFull_inclusion v F f hf
  have hN : N.comp SSet.{u} U = G := factorEnrichedThroughFull_inclusion v G g hg
  have hMN : opHom i ≫ M = opHom j ≫ N := by
    apply fullEnrichmentInclusion_cancel v hv
    change ((opHom i).comp SSet.{u} M).comp SSet.{u} U = ((opHom j).comp SSet.{u} N).comp SSet.{u} U
    have h₁ : ((opHom i).comp SSet.{u} M).comp SSet.{u} U =
        (opHom i).comp SSet.{u} (M.comp SSet.{u} U) := comp_enrichedFunctor_assoc _ _ _
    have h₂ : ((opHom j).comp SSet.{u} N).comp SSet.{u} U =
        (opHom j).comp SSet.{u} (N.comp SSet.{u} U) := comp_enrichedFunctor_assoc _ _ _
    rw [h₁, h₂, hM, hN]
    exact h
  let t := s.map enrichedOp
  let L := t.desc M N hMN
  have hL : opHom l ≫ L = M := t.inl_desc M N hMN
  have hR : opHom r ≫ L = N := t.inr_desc M N hMN
  refine ⟨L.comp SSet.{u} U, ?_, ?_⟩
  · exact (comp_enrichedFunctor_assoc (opHom l) L U).symm.trans
      ((congrArg (fun q ↦ q.comp SSet.{u} U) hL).trans hM)
  · exact (comp_enrichedFunctor_assoc (opHom r) L U).symm.trans
      ((congrArg (fun q ↦ q.comp SSet.{u} U) hR).trans hN)

/-- Original diagrams whose given restrictions agree glue along the
actual enriched pushout. The equalities retain all original markings. -/
theorem exists_markedPushoutDesc (s : IsPushout i j l r)
    (F : MarkedSimplicialPresheafDiagram B) (G : MarkedSimplicialPresheafDiagram C)
    (h : (restrict i).obj F = (restrict j).obj G) :
    ∃ H : MarkedSimplicialPresheafDiagram P,
      (restrict l).obj H = F ∧ (restrict r).obj H = G := by
  have hs := congrArg toSharpEnrichedFunctor h
  rw [toSharpEnrichedFunctor_restrict, toSharpEnrichedFunctor_restrict] at hs
  obtain ⟨K, hK₁, hK₂⟩ := exists_sharpEnrichedPushoutDesc s
    (toSharpEnrichedFunctor F) (toSharpEnrichedFunctor G) hs
  refine ⟨ofSharpEnrichedFunctor K, toSharpEnrichedFunctor_injective ?_,
    toSharpEnrichedFunctor_injective ?_⟩
  · rw [toSharpEnrichedFunctor_restrict, to_ofSharpEnrichedFunctor]
    exact hK₁
  · rw [toSharpEnrichedFunctor_restrict, to_ofSharpEnrichedFunctor]
    exact hK₂

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
