module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.SuccessorRealization
public import HigherToposTheory.Chapter6.CoequalizerSimplicialResolution

import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter5.ColimitDiagramRestriction
import all HigherToposTheory.Chapter1.FunctorSimplicialSets
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import all HigherToposTheory.Chapter6.SemiSimplexCoskeletal
import HigherToposTheory.Chapter4.RelativeColimitConeKan

/-!
# A colimit choice for the semisimplicial diagrams

The right cone on the semisimplicial index is countable. Pointwise left
Kan extension from the cone base therefore gives an actual section of
the Book's colimit-diagram restriction.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open SemiSimplexCoskeletal PointwiseKanExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem countablySmall_semiSimplexRightCone :
    IsKappaSmall (simplicialJoin SemiSimplexIndex.{u} (Δ[0] : SSet.{u})) (Cardinal.aleph.{u} 1) := by
  let i := semiSimplexInclusion.{u}
  let F := (raisedFunctor.{u} SemiSimplexCategory.toSimplexCategory).op
  let : F.Faithful := by
    let : (AsSmall.down : AsSmall.{u} SemiSimplexCategory ⥤ _).IsEquivalence :=
      (AsSmall.equiv (C := SemiSimplexCategory)).isEquivalence_inverse
    let : (AsSmall.up : SimplexCategory ⥤ AsSmall.{u} SimplexCategory).IsEquivalence :=
      (AsSmall.equiv (C := SimplexCategory)).isEquivalence_functor
    dsimp only [F, raisedFunctor]
    infer_instance
  let : Mono i := nerveMap_mono_of_injective F (by
    intro a b h
    apply Opposite.unop_injective
    apply ULift.ext
    exact congrArg (fun z : (AsSmall.{u} SimplexCategory)ᵒᵖ ↦
      (⟨(AsSmall.down.obj z.unop).len⟩ : SemiSimplexCategory)) h)
  let j := i ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).hom
  let : Mono j := inferInstanceAs (Mono (i ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).hom))
  let : Mono (simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u}))) :=
    simplicialJoin_map_mono j _
  exact IsKappaSmall.of_mono (f := simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    simplicialObjectAugmentationIso.hom) AugmentedParallelPair.countablySmall_augmentedIndex

/-- The colimit-diagram restriction on the original semisimplicial index
admits a section in any target admitting countable colimits. -/
theorem exists_semisimplicialColimitSection {X : SSet.{u}} [X.Quasicategory]
    (hX : AugmentedParallelPair.AdmitsCountableColimits X) :
    ∃ s : functorSimplicialSet SemiSimplexIndex.{u} X ⟶ (colimitDiagrams SemiSimplexIndex.{u} X : SSet.{u}),
      s ≫ colimitDiagramRestriction SemiSimplexIndex.{u} X = 𝟙 _ := by
  let K := SemiSimplexIndex.{u}
  let B := simplicialJoin K (Δ[0] : SSet.{u})
  let P := rightConeBaseObjects K
  let i := (fullSubcategory B P).ι
  let e := rightConeBaseIso K
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : B.Quasicategory := quasicategory_simplicialJoin K _
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from X) := (quasicategory_iff_innerFibration X).1 inferInstance
  obtain ⟨L, _, hL, hPoint⟩ := SimplicialCoskeleton.exists_leftSection P countablySmall_semiSimplexRightCone hX
  let T := (pre e.inv).app X ≫ L
  have hR : T ≫ (pre (simplicialJoinInl K Δ[0])).app X = 𝟙 _ := by
    change ((pre e.inv).app X ≫ L) ≫ (pre (simplicialJoinInl K Δ[0])).app X = 𝟙 _
    rw [← rightConeBaseIso_hom_ι, pre_map, NatTrans.comp_app, Category.assoc, ← Category.assoc L,
      hL, Category.id_comp, ← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]
    rfl
  have hRange : Subcomplex.range T ≤ colimitDiagrams K X := by
    unfold colimitDiagrams
    apply range_le_fullSubcategory_of_vertices
    intro v
    let w := ((pre e.inv).app X).app (op ⦋0⦌) v
    let c := (functionSpaceVertexEquiv B X).symm (L.app (op ⦋0⦌) w)
    have hp := hPoint w
    change IsPointwiseRelativeLeftKanExtension P (i ≫ c) (terminal.from X) (terminal.from B) c at hp
    have hi : e.inv ≫ simplicialJoinInl K Δ[0] = i := rightConeBaseIso_inv_diagram K
    rw [← hi, Category.assoc] at hp
    have hC := (isPointwiseRelativeLeftKanExtension_rightCone_iff (terminal.from X)
      (simplicialJoinInl K Δ[0] ≫ c) (terminal.from B) c rfl (terminal.hom_ext _ _)).1 hp
    rw [isRelativeColimitDiagram_terminal_iff] at hC
    have hIso := functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv B X c
    have hV : (functorSimplicialSetVertexEquiv B X).symm c = T.app (op ⦋0⦌) v :=
      hIso.trans (Equiv.apply_symm_apply _ _)
    change IsColimitDiagram (functorSimplicialSetVertexEquiv B X (T.app (op ⦋0⦌) v))
    rwa [← hV, Equiv.apply_symm_apply]
  refine ⟨Subcomplex.lift T hRange, ?_⟩
  rw [colimitDiagramRestriction, ← Category.assoc, Subcomplex.lift_ι]
  exact hR

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
