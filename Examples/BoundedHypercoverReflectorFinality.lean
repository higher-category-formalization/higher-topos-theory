module

import HigherToposTheory.Chapter7.BoundedHypercoverReflectorFinality
import all HigherToposTheory.Chapter7.BoundedHypercoverStrictCocone
import all HigherToposTheory.Chapter7.BoundedSplitHypercover
import all HigherToposTheory.Chapter7.DerivedHypercoverColimit
import HigherToposTheory.Chapter6.NToposRemarks
import HigherToposTheory.Chapter7.HypercompletionExistence
import all Examples.SplitHypercoverResolution

open CategoryTheory Limits Opposite SSet TopologicalSpace Cardinal
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HypercoverReflectorFinalityExample

open HypercoverFiniteRefinement HypercoverFiniteRefinementExample SplitHypercoverResolutionExample
open HoyoisTestSpaceNaturality HypercoverIndex HypercoverInitiality LocalModelStructure
open CoherentHypercoverIndex DerivedHypercoverColimit HypercoverExInfinity
open SSet.HomotopyCategory (homMk)

local notation "X" => (⊤ : Opens Bool)
local notation "J" => Opens.grothendieckTopology Bool
local notation "H" => ObjectClass.split J X
local notation "Code" => BoundedSplitHypercover.Index J X
local notation "Shv" => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology J))
local notation "Hyp" => SSet.Subcomplex.toSSet (hypercompletion Shv)

/-- On the two-open site there is a strict refinement from a stage without
a global section to a distinct decoded copy of the terminal representable. -/
private theorem decodedTwoOpenRefinement :
    ∃ (i j : Code) (r : decode H i ⟶ decode H j),
      Nonempty ((decode H j).obj.left ≅ G) ∧
      IsEmpty (G ⟶ (decode H i).obj.left) ∧ i ≠ j ∧
      r.hom.left ≫ (decode H j).obj.hom = (decode H i).obj.hom := by
  have hsize (T : Opens Bool) (m : ℕ) :
      #((G.obj (op T)).obj (op ⦋m⦌)) ≤ #(BoundedSplitHypercover.Carrier (Opens Bool)) := by
    change #(T ⟶ X) ≤ #(BoundedSplitHypercover.Carrier (Opens Bool))
    simpa only [BoundedSplitHypercover.Carrier, Cardinal.mk_out] using
      BoundedSplitHypercover.hom_le_bound T X
  obtain ⟨code, ⟨e⟩⟩ := BoundedSplitHypercover.decode_essImage G hsize
  let j : Code := ⟨⟨code, e.hom ≫ 𝟙 G⟩,
    BoundedSplitHypercover.split_of_iso J e (Split.id_isSplitHypercover X J)⟩
  obtain ⟨i, r, hr⟩ := BoundedSplitHypercover.exists_representative_refinement J X
    HypercoverFiniteRefinementExample.f f_strictLocalAcyclic
  have hno : IsEmpty (G ⟶ (decode H i).obj.left) :=
    ⟨fun s ↦ no_global_vertex (SSet.const (𝟙 X) ≫ (s ≫ r).app (op X))⟩
  let t : decode H i ⟶ decode H j :=
    ObjectProperty.homMk (Over.homMk (r ≫ HypercoverFiniteRefinementExample.f ≫ e.inv) (by
      change (r ≫ HypercoverFiniteRefinementExample.f ≫ e.inv) ≫ (e.hom ≫ 𝟙 G) = i.val.aug
      simpa only [Category.assoc, Category.comp_id, Iso.inv_hom_id] using hr))
  refine ⟨i, j, t, ⟨e⟩, hno, ?_, t.hom.w⟩
  intro hij
  exact hno.false (hij.symm ▸ e.inv)

/-- The two ends of the original strict refinement have the completed
presheaf vertices of their respective decoded stages. -/
private theorem boundedProjection_moves :
    ∃ (i j : Code) (r : decode H i ⟶ decode H j),
      i ≠ j ∧
      r.hom.left ≫ (decode H j).obj.hom = (decode H i).obj.hom ∧
      ∀ k ∈ ({i, j} : Set Code),
        (smallInclusion H ≫ completedPresheafProjection).app (op ⦋0⦌) (boundedVertex J X k) =
          completedHypercoverPresheaf (decode H k).obj.left := by
  obtain ⟨i, j, r, _, _, hij, hr⟩ := decodedTwoOpenRefinement
  refine ⟨i, j, r, hij, hr, fun k _ ↦ ?_⟩
  rw [boundedCompletedPresheafProjection_vertex, originalStage_boundedVertex]

/-- Apply the two named reflectors at both ends of the actual bounded
refinement simplex and check the original source augmentation. -/
private theorem reflectedBoundedRefinement :
    ∃ (i j : Code) (r : decode H i ⟶ decode H j)
      (a : presheaves (nerve (Opens Bool)) ⟶ Shv) (L : Shv ⟶ Hyp),
      i ≠ j ∧ r.hom.left ≫ (decode H j).obj.hom = (decode H i).obj.hom ∧
      let edge := boundedRefinement J X r
      let source := (boundedNerve J X).δ 1 edge
      let target := (boundedNerve J X).δ 0 edge
      let reflected := SSet.opFunctor.map (smallInclusion H ≫ completedPresheafProjection) ≫
        SSet.opFunctor.map (a ≫ L)
      originalStage J X source = decode H i ∧ originalStage J X target = decode H j ∧
      IsInitial (Hyp).op (reflected.app (op ⦋0⦌) (opObjEquiv.symm source)) ∧
      IsInitial (Hyp).op (reflected.app (op ⦋0⦌) (opObjEquiv.symm target)) ∧
      IsIso (homMk ((completedHypercoverAugmentation (decode H i).obj.hom).map (a ≫ L))) := by
  obtain ⟨i, j, r, hij, hr, _⟩ := boundedProjection_moves
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology J)
  let : (Shv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology J)).exists_accessibleLeftExactLocalization_hypercompletion
  let hX : IsTerminal X := isTerminalTop
  have hFinal := boundedProjectedHypercoversAreFinal J X hX ha.adjunction hL.adjunction
    ha.leftExact hL.leftExact
  refine ⟨i, j, r, a, L, hij, hr, ?_, ?_, hFinal _, hFinal _, ?_⟩
  · unfold originalStage
    rw [SSet.δ_naturality_apply, smallInclusion_boundedRefinement]
    let e := simplicialNerveEdge (show complete (decode H i) ⟶ complete (decode H j) from r)
    change (simplicialNerveVertexEquiv (KanIndex H)) ((IndexNerve H).δ 1 e.edge) = _
    rw [e.src_eq]
    exact (simplicialNerveVertexEquiv (KanIndex H)).apply_symm_apply _
  · unfold originalStage
    rw [SSet.δ_naturality_apply, smallInclusion_boundedRefinement]
    let e := simplicialNerveEdge (show complete (decode H i) ⟶ complete (decode H j) from r)
    change (simplicialNerveVertexEquiv (KanIndex H)) ((IndexNerve H).δ 0 e.edge) = _
    rw [e.tgt_eq]
    exact (simplicialNerveVertexEquiv (KanIndex H)).apply_symm_apply _
  · exact isIso_completedHypercoverAugmentation J hX i.property.1 ha.adjunction hL.adjunction
      ha.leftExact hL.leftExact

end HigherToposTheory.HypercoverReflectorFinalityExample
