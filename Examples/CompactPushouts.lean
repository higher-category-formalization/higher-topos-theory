module

import HigherToposTheory.Chapter5.CompactPushouts
import HigherToposTheory.Chapter5.CompactSmallColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.FiniteColimits
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
The original pushout span in the walking isomorphism has one edge with
distinct vertices and one constant edge. The colimit cones on the span and
on its nonconstant edge lift to the native full compact subcategory. The
filtered indexing shapes are small in universe 0, the ambient category is
in universe 1, and the cardinal is in universe 2.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactPushouts

noncomputable section

private abbrev Point := (Δ[0] : SSet.{1})

private abbrev I := coherentIso.{1}

private abbrev Arrow := (Δ[1] : SSet.{1})

private def originalEdge : Arrow ⟶ I := SSet.yonedaEquiv.symm coherentIso.hom.edge

/-- The same edge with its target repeated as the cone point. -/
private def originalCone : simplicialRightCone Arrow ⟶ I :=
  (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2) ≫ originalEdge

private theorem diagram_restriction :
    simplicialRightConeDiagram.app Arrow ≫ originalCone = originalEdge := by
  change simplicialJoinInl Arrow Δ[0] ≫ ((simplicialJoinStdIso 1 0).hom ≫
    SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ originalEdge) = _
  rw [← Category.assoc, ← Category.assoc, simplicialJoinStdIso_inl]
  rw [← Functor.map_comp]
  change SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫
    SimplexCategory.σ (1 : Fin 2)) ≫ originalEdge = _
  rw [show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫
      SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ by decide]
  exact (congrArg (fun f : Arrow ⟶ Arrow ↦ f ≫ originalEdge) (SSet.stdSimplex.map_id _)).trans
    (Category.id_comp _)

private theorem apex_eq :
    simplicialRightConePoint.app Arrow ≫ originalCone = (SSet.const coherentIso.x₁ : Point ⟶ I) := by
  change simplicialJoinInr Arrow Δ[0] ≫ ((simplicialJoinStdIso 1 0).hom ≫
    SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ originalEdge) = _
  rw [← Category.assoc, ← Category.assoc, simplicialJoinStdIso_inr, ← Functor.map_comp]
  rw [show AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ ≫
      SimplexCategory.σ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) by decide]
  exact coherentIso.hom.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)

private abbrev collapse : I ⟶ Point := stdSimplex.isTerminalObj₀.from _

private theorem collapse_equivalence : categoricalEquivalences collapse := by
  apply categoricalEquivalences.of_precomp coherentIso.sourceInclusion collapse
    coherentIso.categoricalEquivalence_sourceInclusion
  rw [stdSimplex.isTerminalObj₀.hom_ext (coherentIso.sourceInclusion ≫ collapse) (𝟙 _)]
  exact categoricalEquivalences.id_mem _

private def terminalUndercategory {L : SSet.{1}} (p : L ⟶ Point) :
    IsTerminal (simplicialUndercategory p) :=
  IsTerminal.ofUniqueHom
    (fun T ↦ (simplicialUndercategoryHomEquiv p T).symm
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    (fun T _ ↦ (simplicialUndercategoryHomEquiv p T).injective
      (Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)))

private theorem pointCone_colimit {L : SSet.{1}} (c : simplicialRightCone L ⟶ Point) :
    IsColimitDiagram c := by
  apply (isColimitDiagram_iff_trivialKanFibrations_coneRestriction c).2
  let e := simplicialUndercategoryChange (r := colimitConeDiagram c) c
    (simplicialJoinInl L Δ[0]) (𝟙 Point) (congrArg (simplicialJoinInl L Δ[0] ≫ ·) (Category.comp_id c))
  change trivialKanFibrations e
  let : IsIso e := isIso_of_isTerminal (terminalUndercategory c) (terminalUndercategory (colimitConeDiagram c)) e
  exact trivialKanFibrations.of_isIso e

private theorem givenCone_colimit {L : SSet.{1}} (c : simplicialRightCone L ⟶ I) :
    IsColimitDiagram c :=
  (isColimitDiagram_comp_iff_of_categoricalEquivalences collapse_equivalence c).1 (pointCone_colimit _)

private theorem walkingIso_filteredColimits :
    HasSmallKappaFilteredColimits.{1,2,0} I Cardinal.aleph0.{2} where
  quasicategory := inferInstance
  isRegular := Cardinal.isRegular_aleph0
  exists_colimit {L} _ _ p := by
    let j := simplicialRightConeDiagram.app L
    let t : CommSq p j (terminal.from I) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    have hj : Mono j := (isPullback_simplicialJoinInl_color L Point).mono_fst_of_mono
    let : HasLiftingProperty j (terminal.from I) := coherentIso.rlp_terminal_from j hj
    exact ⟨t.lift, t.fac_left, givenCone_colimit t.lift⟩

private theorem walkingIso_vertex_compact (z : Point ⟶ I) :
    IsKappaCompactObject.{1,2,0} Cardinal.aleph0.{2} (SSet.yonedaEquiv z) := by
  apply (isKappaCompactObject_iff_undercategoryConeComparison walkingIso_filteredColimits z).2
  let y : WalkingIso.{1} := (SSet.yonedaEquiv z).obj 0
  have hv : SSet.yonedaEquiv z = nerveVertex y := ComposableArrows.ext₀ rfl
  have hz : z = SSet.const (nerveVertex y) :=
    (SSet.yonedaEquiv.symm_apply_apply z).symm.trans
      ((congrArg SSet.yonedaEquiv.symm hv).trans (SSet.yonedaEquiv_symm_zero _))
  have hp : IsIso (simplicialUndercategoryProjection z) := by
    rw [hz]
    exact isIso_simplicialUndercategoryProjection_nerve_of_isInitial
      (IsInitial.ofUniqueHom (fun y' : WalkingIso.{1} ↦ (Codiscrete.iso y y').hom)
        (fun _ _ ↦ Subsingleton.elim _ _))
  intro L _ hL c _
  let a := simplicialRightConeDiagram.app L
  let E := Over.mk (pullback.snd (simplicialUndercategoryProjection z) c)
  let : IsIso E.hom := (IsPullback.of_hasPullback (simplicialUndercategoryProjection z) c).isIso_snd_of_isIso
  let : IsIso (pullback.snd E.hom a) := (IsPullback.of_hasPullback E.hom a).isIso_snd_of_isIso
  let W := simplicialGeometricWeakEquivalences.{1}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{1}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  change W (pullback.fst E.hom a)
  apply (W.postcomp_iff _ _ (W.of_isIso E.hom)).1
  rw [pullback.condition]
  exact W.comp_mem _ _ (W.of_isIso _) (simplicialGeometricWeakEquivalences_of_isWeaklyContractible a
    hL.isWeaklyContractible (isWeaklyContractible_simplicialRightCone L))

private abbrev Span : SSet.{1} := Λ[2, 0]

private abbrev start : Point ⟶ Arrow := SSet.stdSimplex.δ (1 : Fin 2)

private def spanToArrow : Span ⟶ Arrow :=
  horn₂₀.isPushout.desc (𝟙 Arrow) (SSet.const (SSet.yonedaEquiv start)) (by
    rw [Category.comp_id, SSet.comp_const, ← SSet.yonedaEquiv_symm_zero,
      SSet.yonedaEquiv.symm_apply_apply])

private def pushoutCone : simplicialRightCone Span ⟶ I :=
  simplicialRightConeFunctor.map spanToArrow ≫ originalCone

private theorem pushoutLeg (f : Arrow ⟶ Span) :
    f ≫ simplicialRightConeDiagram.app Span ≫ pushoutCone = (f ≫ spanToArrow) ≫ originalEdge := by
  rw [pushoutCone, ← Category.assoc (simplicialRightConeDiagram.app Span),
    ← simplicialRightConeDiagram.naturality]
  simp only [Functor.id_map, Category.assoc, diagram_restriction]

private theorem span_nonconstant :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app Span ≫ pushoutCone ≠
      SSet.stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app Span ≫ pushoutCone := by
  have h : horn₂₀.ι₀₁ ≫ spanToArrow = 𝟙 Arrow := horn₂₀.isPushout.inl_desc _ _ _
  rw [pushoutLeg, h, Category.id_comp]
  intro h
  have hv : coherentIso.x₀.{1} = coherentIso.x₁.{1} := by
    apply SSet.yonedaEquiv.symm.injective
    exact coherentIso.hom.δ_one_yonedaEquiv_symm.symm.trans
      (h.trans coherentIso.hom.δ_zero_yonedaEquiv_symm)
  exact Bool.false_ne_true (congrArg (fun z : I _⦋0⦌ ↦ WalkingIso.equivBool (z.obj 0)) hv)

example :
    IsColimitDiagram pushoutCone ∧
    (SSet.stdSimplex.δ (1 : Fin 2) ≫ horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app Span ≫ pushoutCone ≠
      SSet.stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app Span ≫ pushoutCone) ∧
    (horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app Span ≫ pushoutCone =
      SSet.const (SSet.yonedaEquiv start) ≫ originalEdge) ∧
    (simplicialRightConePoint.app Span ≫ pushoutCone = SSet.const coherentIso.x₁) ∧
    ∃ q : simplicialRightCone Span ⟶
        (kappaCompactObjectSubcategory.{1,2,0} I Cardinal.aleph0.{2} : SSet.{1}),
      q ≫ (kappaCompactObjectSubcategory.{1,2,0} I Cardinal.aleph0.{2}).ι = pushoutCone ∧
        IsColimitDiagram q := by
  have hq := givenCone_colimit pushoutCone
  let p := simplicialRightConeDiagram.app Span ≫ pushoutCone
  have hp (x : Span _⦋0⦌) : IsKappaCompactObject.{1,2,0} Cardinal.aleph0.{2}
      (p.app (op ⦋0⦌) x) := by
    have h := walkingIso_vertex_compact (SSet.const x ≫ p)
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  have hZ := hq.isKappaCompactObject_pushout walkingIso_filteredColimits hp
  refine ⟨hq, span_nonconstant, ?_, ?_, hq.lift_to_kappaCompactObjectSubcategory ?_ hZ⟩
  · have h : horn₂₀.ι₀₂ ≫ spanToArrow = SSet.const (SSet.yonedaEquiv start) :=
      horn₂₀.isPushout.inr_desc _ _ _
    rw [pushoutLeg, h]
  · rw [pushoutCone, ← Category.assoc, ← simplicialRightConePoint.naturality]
    change (𝟙 Point ≫ simplicialRightConePoint.app Arrow) ≫ originalCone = _
    rw [Category.id_comp, apex_eq]
  · exact range_le_fullSubcategory_of_vertices _ p hp

/-- The general closure theorem lifts the original interval cone and retains its edge and apex. -/
example :
    IsColimitDiagram originalCone ∧
    IsKappaCompactObject.{1,2,0} Cardinal.aleph0.{2} coherentIso.x₁ ∧
    ∃ c : simplicialRightCone Arrow ⟶
        (kappaCompactObjectSubcategory.{1,2,0} I Cardinal.aleph0.{2} : SSet.{1}),
      let i := (kappaCompactObjectSubcategory.{1,2,0} I Cardinal.aleph0.{2}).ι
      c ≫ i = originalCone ∧ IsColimitDiagram c ∧
        simplicialRightConeDiagram.app Arrow ≫ c ≫ i = originalEdge ∧
        simplicialRightConePoint.app Arrow ≫ c ≫ i = SSet.const coherentIso.x₁ := by
  have hq := givenCone_colimit originalCone
  have hK : IsKappaSmall Arrow Cardinal.aleph0.{2} := hasCardinalLT_of_finite Arrow.N _ le_rfl
  let p := simplicialRightConeDiagram.app Arrow ≫ originalCone
  have hp (x : Arrow _⦋0⦌) : IsKappaCompactObject.{1,2,0} Cardinal.aleph0.{2}
      (p.app (op ⦋0⦌) x) := by
    have h := walkingIso_vertex_compact (SSet.const x ≫ p)
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  obtain ⟨hz, c, hc, hcolim⟩ := hq.isKappaCompactObject_and_lift_of_vertexwise
    walkingIso_filteredColimits hK hp
  rw [apex_eq, SSet.yonedaEquiv_const] at hz
  exact ⟨hq, hz, c, hc, hcolim, by rw [hc, diagram_restriction], by rw [hc, apex_eq]⟩

end

end HigherToposTheory.Examples.CompactPushouts
