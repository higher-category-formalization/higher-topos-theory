module

import HigherToposTheory.Chapter5.CompactPresheaves
import HigherToposTheory.Chapter5.SmallPosetNerve
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-! The walking arrow has two distinct literal representable presheaves.
The colimit of its Yoneda diagram gives a compact presheaf, and the raw
density stage supplies its actual retraction. -/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheoryExamples.CompactPresheaves

private abbrev A : SSet.{0} := nerve (Fin 2)
private abbrev K : SSet.{1} := (SSet.uliftFunctor.{1,0}).obj A
private abbrev κ := Cardinal.aleph0.{2}
private abbrev source : A _⦋0⦌ := nerveEquiv.symm 0
private abbrev target : A _⦋0⦌ := nerveEquiv.symm 1

set_option backward.isDefEq.respectTransparency false in
private theorem distinct_representables :
    printedYonedaVertex source ≠ printedYonedaVertex target := by
  intro h
  let : K.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let F := SSet.mapHomotopyCategory (printedYonedaEmbedding A)
  obtain ⟨hF⟩ := SimplicialMap.IsFullyFaithful.ordinary
    (printedYonedaEmbedding_isFullyFaithful A)
  let m : F.obj (HomotopyCategory.mk (ULift.up target : K _⦋0⦌)) ⟶
      F.obj (HomotopyCategory.mk (ULift.up source : K _⦋0⦌)) :=
    eqToHom (congrArg HomotopyCategory.mk h.symm)
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom (hF.preimage m)
  let f := e.edge.down
  have hsrc : f.obj 0 = (1 : Fin 2) := congrArg (fun z : K _⦋0⦌ ↦ z.down.obj 0) e.src_eq
  have htgt : f.obj 1 = (0 : Fin 2) := congrArg (fun z : K _⦋0⦌ ↦ z.down.obj 0) e.tgt_eq
  have hn := leOfHom (f.map' 0 1)
  change f.obj (0 : Fin 2) ≤ f.obj (1 : Fin 2) at hn
  rw [hsrc, htgt] at hn
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hn

set_option backward.isDefEq.respectTransparency false in
example : ∃ (q : simplicialRightCone K ⟶ printedPresheaves A),
    IsColimitDiagram q ∧ simplicialRightConeDiagram.app K ≫ q = printedYonedaEmbedding A ∧
    (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) (ULift.up source) ≠
      (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) (ULift.up target) ∧
    IsSmallKappaCompact.{1,2,0} (simplicialRightConePoint.app K ≫ q) κ ∧
    ∃ (a : K _⦋0⦌)
      (s : (printedPresheaves A).Edge (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q))
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) a)),
      HomotopyCategory.homMk s ≫ HomotopyCategory.homMk (rightConeLegEdge q a) = 𝟙 _ := by
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ spaces.{0}
  let : FunctorToTypes.Small.{0} K := fun _ ↦ inferInstanceAs (Small.{0} (ULift.{1} _))
  obtain ⟨q, hb, hq⟩ := exists_colimitDiagram_functorSpaces (printedYonedaEmbedding A)
  let x := SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)
  have hx : simplicialRightConePoint.app K ≫ q = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  have hCompact : IsSmallKappaCompact.{1,2,0} (SSet.const x) κ := by
    apply (isSmallKappaCompact_printedPresheaf_iff_exists_small_diagram A x Cardinal.isRegular_aleph0).2
    refine ⟨A, 𝟙 A, q, ?_, hq, ?_, ⟨Retract.refl _⟩⟩
    · exact (hasCardinalLT_nonDegenerate_posetNerve_iff (le_refl κ)).2
        (hasCardinalLT_of_finite _ _ (le_refl κ))
    · rw [(SSet.uliftFunctor.{1,0}).map_id, Category.id_comp]
      exact hb
  have hK : HigherToposTheory.IsKappaFiltered K κ := by
    apply (isKappaFiltered_iff_shared K κ).2
    apply (isKappaFiltered_ulift_iff A κ).2
    exact isKappaFiltered_nerve_of_upperBounds Cardinal.isRegular_aleph0
      (fun _ _ ↦ ⟨1, fun a _ ↦ Fin.le_last a⟩)
  exact ⟨q, hq, hb, by rw [hb]; exact distinct_representables, hx.symm ▸ hCompact,
    exists_factor_identity_of_isSmallKappaCompact (C := printedPresheaves A) (K := K) hK q hq hCompact⟩

end HigherToposTheoryExamples.CompactPresheaves
