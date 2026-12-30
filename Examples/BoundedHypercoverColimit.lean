module

import HigherToposTheory.Chapter7.BoundedHypercoverColimit
import all HigherToposTheory.Chapter7.BoundedSplitHypercover
import all Examples.CompletedStrictCocone
import all Examples.CoherentHypercoverIndex
import LeanFormalizations.Quasicategories.ExInfinityUnitMonomorphism

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial Cardinal

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex CoherentHypercoverIndex DerivedHypercoverColimit HypercoverInitiality
open HypercoverFiniteRefinement SplitHypercoverResolution
open BoundedSplitHypercover (Carrier decodePresheaf decode_essImage split_of_iso)

noncomputable section

private abbrev splitClass := ObjectClass.split J base

private theorem finite_resolution_stage (k : ℕ) (T : Siteᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    Finite (((stage Y k).X.obj T).obj m) := by
  induction k generalizing T m with
  | zero => exact inferInstanceAs (Finite PEmpty)
  | succ k ih =>
    have hβ (V : Site) : Finite ((∂Δ[k] : SSet) ⟶ (stage Y k).X.obj (op V)) := by
      cases k with
      | zero =>
        have : Subsingleton ((∂Δ[0] : SSet) ⟶ (stage Y 0).X.obj (op V)) :=
          ⟨fun _ _ ↦ SSet.boundary.hom_ext₀⟩
        infer_instance
      | succ n =>
        let := ih (op V) (op ⦋n⦌)
        exact Finite.of_injective _ (BoundedSplitHypercover.faceValues_injective n)
    have hb (V : Site) : Finite ((Δ[k] : SSet) ⟶ Y.obj (op V)) := by
      have : Finite (Y.obj (op V) _⦋k⦌) := inferInstanceAs (Finite PUnit)
      exact Finite.of_injective SSet.yonedaEquiv SSet.yonedaEquiv.injective
    have hCell : Finite (Cell (stage Y k) k) := by
      change Finite (Σ (V : Site) (β : (∂Δ[k] : SSet) ⟶ (stage Y k).X.obj (op V)),
        {b : (Δ[k] : SSet) ⟶ Y.obj (op V) // _})
      let : Finite Site := Finite.of_injective Codiscrete.as (fun a b h ↦ by cases a; cases b; cases h; rfl)
      let := hβ
      let := hb
      infer_instance
    let := ih T m
    change Finite ((((stage Y k).X.obj T).obj m) ⊕ CellSimplex (fun c : Cell (stage Y k) k ↦ c.1) k T m)
    unfold CellSimplex
    infer_instance

private theorem finite_resolution_level (T : Siteᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    Finite ((resolution Y).obj T |>.obj m) :=
  letI := finite_resolution_stage (m.unop.len + 1) T m
  Finite.of_surjective _ (stageι_surjective (B := Y) _ T m (Nat.lt_succ_self _))

private theorem exists_coded_copy (a : Index objectClass)
    (ha : IsSplitHypercover J a.obj.hom)
    (hFin : ∀ T n, Finite ((a.obj.left.obj (op T)).obj (op ⦋n⦌))) :
    ∃ (i : BoundedSplitHypercover.Index J base)
      (e : (decode splitClass i).obj.left ≅ a.obj.left), e.hom ≫ a.obj.hom = (decode splitClass i).obj.hom := by
  have h := decode_essImage (A := Carrier Site) a.obj.left (fun T n ↦ by
    let := hFin T n
    rw [Carrier, Cardinal.mk_out, BoundedSplitHypercover.siteCardinal]
    exact Cardinal.mk_le_aleph0.trans (le_max_left _ _))
  obtain ⟨code, ⟨e⟩⟩ := h
  exact ⟨⟨⟨code, e.hom ≫ a.obj.hom⟩, split_of_iso J e ha⟩, e, rfl⟩

private theorem colimMap_injective {U V : (Codiscrete Bool)ᵒᵖ ⥤ SSet.{0}} :
    Function.Injective (fun f : U ⟶ V ↦ colimMap f) := by
  intro f g h
  apply NatTrans.ext
  funext j
  let tj : IsTerminal j := IsTerminal.ofUniqueHom (fun _ ↦ ⟨()⟩)
    (fun _ _ ↦ Subsingleton.elim _ _)
  let d := colimit.desc V (coconeOfDiagramTerminal tj V)
  have hi : colimit.ι V j ≫ d = 𝟙 _ := by
    rw [colimit.ι_desc]
    change V.map (tj.from j) = 𝟙 _
    rw [show tj.from j = 𝟙 _ from Subsingleton.elim _ _, V.map_id]
  have he := congrArg (colimit.ι U j ≫ ·) h
  rw [ι_colimMap, ι_colimMap] at he
  simpa only [Category.assoc, hi, Category.comp_id] using congrArg (· ≫ d) he

/-- Two original refinements of coded split hypercovers give different edges after
restriction to the bounded index. The two endpoints come from distinct cells on the
two-object codiscrete site. -/
private theorem bounded_moving_refinements :
    ∃ (i j : BoundedSplitHypercover.Index (⊥ : GrothendieckTopology (Codiscrete Bool)) ⟨false⟩)
      (r s : decode splitClass i ⟶ decode splitClass j),
      (boundedToSpaces _ _).app (op ⦋1⦌) (boundedRefinement _ _ r) ≠
        (boundedToSpaces _ _).app (op ⦋1⦌) (boundedRefinement _ _ s) := by
  obtain ⟨r, s, _, hj⟩ := completedStrictCocone_moves
  have hrs : r ≠ s := fun h ↦ hj (by rw [h])
  have hs := HypercoverFiniteRefinementExample.Split.id_isSplitHypercover base J
  have ht := isSplitHypercover_toBase_comp J (𝟙 Y) StrictLocalLifting.StrictLocalAcyclic.id
  obtain ⟨i, e, he⟩ := exists_coded_copy source hs (fun _ _ ↦ inferInstanceAs (Finite PUnit))
  obtain ⟨k, f, hf⟩ := exists_coded_copy target ht
    (fun T n ↦ finite_resolution_level (op T) (op ⦋n⦌))
  let liftRefinement (g : source ⟶ target) : decode splitClass i ⟶ decode splitClass k :=
    ObjectProperty.homMk (Over.homMk (e.hom ≫ g.hom.left ≫ f.inv) (by
      rw [← hf]; simp only [Category.assoc, Iso.inv_hom_id_assoc, g.hom.w]; exact he))
  refine ⟨i, k, liftRefinement r, liftRefinement s, ?_⟩
  rw [boundedToSpaces_refinement, boundedToSpaces_refinement]
  intro h
  have hEdge : spacesEdgeOfHom (refinementMap (liftRefinement r)) =
      spacesEdgeOfHom (refinementMap (liftRefinement s)) := Edge.ext h
  have hm := congrArg spacesHom hEdge
  rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at hm
  apply hrs
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  apply (cancel_epi e.hom).1
  apply (cancel_mono f.inv).1
  simp only [Category.assoc]
  apply colimMap_injective
  let := mono_exInfinityUnit_app (colimit (decode splitClass k).obj.left)
  apply (cancel_mono (exInfinityUnit.app (colimit (decode splitClass k).obj.left))).1
  exact (exInfinityUnit.naturality (colimMap (liftRefinement r).hom.left)).trans
    ((congrArg (fun g ↦ exInfinityUnit.app (colimit (decode splitClass i).obj.left) ≫ g.hom) hm).trans
      (exInfinityUnit.naturality (colimMap (liftRefinement s).hom.left)).symm)

end
end HigherToposTheory.HypercoverIndexExample
