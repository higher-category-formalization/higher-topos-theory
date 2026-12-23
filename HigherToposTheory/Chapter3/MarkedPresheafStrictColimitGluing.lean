module

public import HigherToposTheory.Chapter3.MarkedPresheafStrictSharpGluing
import all HigherToposTheory.Chapter3.MarkedSmallSharpImage
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEnrichedAction
import Mathlib.Logic.Small.Set

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.NativeCoherentOpposite

universe u v w

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private theorem exists_sharpEnrichedColimitDesc {J : Type v} [Category.{w} J] [Small.{u} J]
    {E : J ⥤ SmallSimplicialCategory.{u}} {c : Cocone E} (hc : IsColimit c)
    (F : ∀ j, EnrichedFunctor SSet.{u} (E.obj j)ᵒᵖ SharpEnrichment.{u})
    (h : ∀ {j k} (e : j ⟶ k), (opHom (E.map e)).comp SSet.{u} (F k) = F j) :
    ∃ H : EnrichedFunctor SSet.{u} c.ptᵒᵖ SharpEnrichment.{u},
      ∀ j, (opHom (c.ι.app j)).comp SSet.{u} H = F j := by
  let a : (Σ j, (E.obj j)ᵒᵖ) → SharpEnrichment.{u} := fun s ↦ (F s.1).obj s.2
  let V := Set.range a
  let e : V ≃ Shrink.{u} V := equivShrink V
  let v (x : Shrink.{u} V) : SharpEnrichment.{u} := (e.symm x).val
  have hv : Function.Injective v := Subtype.val_injective.comp e.symm.injective
  let f (j : J) (x : (E.obj j)ᵒᵖ) := e ⟨(F j).obj x, ⟨⟨j, x⟩, rfl⟩⟩
  have hf (j : J) (x : (E.obj j)ᵒᵖ) : (F j).obj x = v (f j x) :=
    (congrArg Subtype.val (e.symm_apply_apply ⟨(F j).obj x, ⟨⟨j, x⟩, rfl⟩⟩)).symm
  let M (j : J) : O (E.obj j) ⟶ EnrichedCat.of SSet.{u} (FullEnrichment v) :=
    factorEnrichedThroughFull v (F j) (f j) (hf j)
  let U := fullEnrichmentInclusion v
  have hM (j : J) : (M j).comp SSet.{u} U = F j :=
    factorEnrichedThroughFull_inclusion v (F j) (f j) (hf j)
  let q : Cocone (E ⋙ enrichedOp) :=
    ⟨EnrichedCat.of SSet.{u} (FullEnrichment v), {
      app := M
      naturality := fun {j k} p ↦ by
        change opHom (E.map p) ≫ M k = M j ≫ 𝟙 (EnrichedCat.of SSet.{u} (FullEnrichment v))
        refine Eq.trans ?_ (Category.comp_id (M j)).symm
        apply fullEnrichmentInclusion_cancel v hv
        change ((opHom (E.map p)).comp SSet.{u} (M k)).comp SSet.{u} U = (M j).comp SSet.{u} U
        rw [comp_enrichedFunctor_assoc, hM, hM]
        exact h p }⟩
  let d := isColimitOfPreserves enrichedOp hc
  let L := d.desc q
  refine ⟨L.comp SSet.{u} U, fun j ↦ ?_⟩
  have hL : opHom (c.ι.app j) ≫ L = M j := d.fac q j
  exact (comp_enrichedFunctor_assoc (opHom (c.ι.app j)) L U).symm.trans
    ((congrArg (fun k ↦ k.comp SSet.{u} U) hL).trans (hM j))

/-- A compatible family of original marked diagrams on a small diagram
of enriched labels descends to the actual enriched colimit. Its exact
restrictions include the original markings and enriched actions. -/
theorem exists_markedColimitDesc {J : Type v} [Category.{w} J] [Small.{u} J]
    {E : J ⥤ SmallSimplicialCategory.{u}} {c : Cocone E} (hc : IsColimit c)
    (F : ∀ j, MarkedSimplicialPresheafDiagram (E.obj j))
    (h : ∀ {j k} (e : j ⟶ k), (restrict (E.map e)).obj (F k) = F j) :
    ∃ H : MarkedSimplicialPresheafDiagram c.pt, ∀ j, (restrict (c.ι.app j)).obj H = F j := by
  have hn {j k : J} (e : j ⟶ k) :
      (opHom (E.map e)).comp SSet.{u} (toSharpEnrichedFunctor (F k)) = toSharpEnrichedFunctor (F j) := by
    rw [← toSharpEnrichedFunctor_restrict, h e]
  obtain ⟨K, hK⟩ := exists_sharpEnrichedColimitDesc hc (fun j ↦ toSharpEnrichedFunctor (F j)) hn
  refine ⟨ofSharpEnrichedFunctor K, fun j ↦ toSharpEnrichedFunctor_injective ?_⟩
  rw [toSharpEnrichedFunctor_restrict, to_ofSharpEnrichedFunctor]
  exact hK j

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
