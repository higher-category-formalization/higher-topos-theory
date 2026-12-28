module

import HigherToposTheory.Chapter7.HypercoverSpaceDiagram
import all Examples.CoherentHypercoverIndex
import LeanFormalizations.Quasicategories.ExInfinityUnitMonomorphism

/-!
The interval in the strict mapping fiber of the two-object site has distinct
endpoints in the split diagram and in its image in the full diagram.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverFiniteRefinement SplitHypercoverResolution
open HypercoverIndex CoherentHypercoverIndex DerivedHypercoverColimit

noncomputable section

private abbrev splitClass := ObjectClass.split J base

private def splitSource : Index splitClass :=
  ofAugmentation splitClass (𝟙 Y)
    (HypercoverFiniteRefinementExample.Split.id_isSplitHypercover base J)

private def splitTarget : Index splitClass :=
  ofAugmentation splitClass (toBase Y ≫ 𝟙 Y)
    (isSplitHypercover_toBase_comp J (𝟙 Y) StrictLocalLifting.StrictLocalAcyclic.id)

private theorem split_refinements_move :
    ∃ (r s : splitSource ⟶ splitTarget),
      ((splitNerveInclusion (J := J) (X := base)) ≫ toSpaces).app
        (op ⦋1⦌) (refinementSimplex r) ≠
      ((splitNerveInclusion (J := J) (X := base)) ≫ toSpaces).app
        (op ⦋1⦌) (refinementSimplex s) := by
  obtain ⟨h, hh⟩ := moving
  let r := (vertexEquiv splitSource splitTarget).symm
    (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ h))
  let s := (vertexEquiv splitSource splitTarget).symm
    (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ h))
  refine ⟨r, s, ?_⟩
  rw [toSpaces_restrict_split, toSpaces_refinement, toSpaces_refinement]
  intro hEdge
  have hm := congrArg spacesHom (Edge.ext hEdge : spacesEdgeOfHom (refinementMap r) =
    spacesEdgeOfHom (refinementMap s))
  rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at hm
  let : Mono (exInfinityUnit.app (colimit splitTarget.obj.left)) := mono_exInfinityUnit_app _
  have hcol : colimMap r.hom.left = colimMap s.hom.left :=
    (cancel_mono (exInfinityUnit.app (colimit splitTarget.obj.left))).1 <|
      (exInfinityUnit.naturality (colimMap r.hom.left)).trans <|
        (congrArg (fun f ↦ exInfinityUnit.app _ ≫ f.hom) hm).trans
          (exInfinityUnit.naturality (colimMap s.hom.left)).symm
  apply hh
  apply SSet.yonedaEquiv.injective
  apply (vertexEquiv splitSource splitTarget).symm.injective
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext j
  let tj : IsTerminal j := IsTerminal.ofUniqueHom (fun _ ↦ ⟨()⟩)
    (fun _ _ ↦ Subsingleton.elim _ _)
  let : IsIso (colimit.ι splitTarget.obj.left j) :=
    (colimit.isColimit _).isIso_ι_app_of_isTerminal j tj
  change r.hom.left.app j = s.hom.left.app j
  apply (cancel_mono (colimit.ι splitTarget.obj.left j)).1
  simpa only [ι_colimMap] using congrArg (colimit.ι splitSource.obj.left j ≫ ·) hcol

end

end HigherToposTheory.HypercoverIndexExample
