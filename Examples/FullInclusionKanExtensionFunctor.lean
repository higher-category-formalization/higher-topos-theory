module

import HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

/-!
The proper full subcategory on the initial vertex of Δ[1] admits a section of
restriction given by constant diagrams into the walking isomorphism. A
nonidentity morphism between such diagrams is lifted to the left Kan diagram
family on the chosen correspondence, then evaluated on the entire cylinder
and its time-one face.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (snd)
open HigherToposTheory HigherToposTheory.LeftKanExtension
open HigherToposTheory.FullInclusionKanExtension
open LeanFormalizations.Quasicategories (mono_rightConeInclusion
  rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms stdSimplex_hom_ext_on_vertices)
open scoped Simplicial

namespace FullInclusionKanExtensionFunctorExamples

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev D := coherentIso.{0}

private def initialOnly : ObjectProperty I.HomotopyCategory :=
  fun x ↦ SSet.HomotopyCategory.objEquiv x = timeVertex 0

private abbrev A := source initialOnly
private abbrev δ := sourceInclusion initialOnly

private def a : A _⦋0⦌ :=
  ⟨timeVertex 0, (mem_fullSubcategory_obj_zero initialOnly _).2 rfl⟩

private def r : I ⟶ A := SSet.const a

private theorem retract : δ ≫ r = 𝟙 A := by
  apply (cancel_mono δ).1
  rw [Category.assoc, r, SSet.const_comp, SSet.comp_const, Category.id_comp]
  apply stdSimplex_hom_ext_on_vertices
  intro x
  have hx := (mem_fullSubcategory_obj_zero initialOnly x.val).1 x.property
  change x.val = timeVertex 0 at hx
  change (SSet.const (timeVertex 0) : A ⟶ I).app (op ⦋0⦌) x = x.val
  rw [SSet.const_app, SimplexCategory.const_eq_id, op_id]
  change I.map (𝟙 (op ⦋0⦌)) (timeVertex 0) = x.val
  rw [I.map_id]
  exact hx.symm

private def constantSection : (ihom A).obj D ⟶ (ihom I).obj D := (pre r).app D

private theorem constantSection_restriction : constantSection ≫ (pre δ).app D = 𝟙 _ := by
  rw [constantSection, ← NatTrans.comp_app, ← pre_map, retract, pre_id, NatTrans.id_app]

private theorem constantSection_pointwise (x : ((ihom A).obj D) _⦋0⦌) :
    IsPointwiseLeftKan initialOnly ((functionSpaceVertexEquiv I D).symm
      (constantSection.app (op ⦋0⦌) x)) := by
  intro y
  let : Mono (simplicialJoinInl (PointwiseKanExtension.commaLink initialOnly y) (Δ[0] : SSet.{0})) :=
    mono_rightConeInclusion _
  apply (isRelativeColimitDiagram_terminal_iff _).1
  apply (isRelativeColimitDiagram_iff_shared (terminal.from D) _).2
  exact rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms
    _ _ _ coherentIso.rlp_terminal_from

private def walkingIsoEdge : I ⟶ D := SSet.yonedaEquiv.symm coherentIso.hom.edge

private def varyingDiagrams : I ⟶ (ihom A).obj D :=
  curry (snd A I ≫ walkingIsoEdge)

private theorem walkingIsoEdge_distinct :
    walkingIsoEdge.app (op ⦋0⦌) (timeVertex 0) ≠
      walkingIsoEdge.app (op ⦋0⦌) (timeVertex 1) := by
  have h (i : Fin 2) :
      SSet.yonedaEquiv ((SSet.const (timeVertex i) : Δ[0] ⟶ I) ≫ walkingIsoEdge) =
        walkingIsoEdge.app (op ⦋0⦌) (timeVertex i) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [← h 0, ← h 1]
  simp only [← stdSimplex.δ_one_eq_const, ← stdSimplex.δ_zero_eq_const, walkingIsoEdge,
    stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
    coherentIso.hom.src_eq, coherentIso.hom.tgt_eq]
  exact fun e ↦ (by decide : WalkingIso.zero.{0} ≠ WalkingIso.one) (congrArg nerveEquiv e)

example :
    letI : I.Quasicategory := quasicategory_stdSimplex 1
    letI : D.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
    let j := (cylinderFactorization initialOnly).i
    let p := kanShapeTime initialOnly
    let F := leftKanDiagramSection initialOnly constantSection constantSection_pointwise
    innerAnodyneExtensions j ∧
      (¬ ∃ x : A _⦋0⦌, δ.app (op ⦋0⦌) x = timeVertex 1) ∧
      F ≫ diagramRestriction p D j = 𝟙 _ ∧
      uncurry (varyingDiagrams ≫ F ≫ cylinderFamily p D j) =
        snd (LeftExtensionCylinder δ) I ≫ walkingIsoEdge ∧
      uncurry (varyingDiagrams ≫ F ≫ cylinderFamily p D j ≫
          (pre (LeftExtensionCylinder.targetIn δ)).app D) = snd I I ≫ walkingIsoEdge ∧
      walkingIsoEdge.app (op ⦋0⦌) (timeVertex 0) ≠
        walkingIsoEdge.app (op ⦋0⦌) (timeVertex 1) := by
  dsimp only
  refine ⟨(cylinderFactorization initialOnly).hi, ?_,
    leftKanDiagramSection_diagramRestriction _ _ _ constantSection_restriction,
    ?_, ?_, walkingIsoEdge_distinct⟩
  · rintro ⟨x, hx⟩
    have h0 := (mem_fullSubcategory_obj_zero initialOnly x.val).1 x.property
    change x.val = timeVertex 0 at h0
    exact (by decide : (0 : Fin 2) ≠ 1)
      (stdSimplex.obj₀Equiv.symm.injective (h0.symm.trans hx))
  · rw [leftKanDiagramSection_cylinderFamily, identityExtensionFamily_uncurry,
      constantSection, uncurry_pre_app, varyingDiagrams, uncurry_curry]
    simp only [CartesianMonoidalCategory.whiskerRight_snd_assoc]
  · rw [leftKanDiagramSection_target,
      constantSection, uncurry_pre_app, varyingDiagrams, uncurry_curry]
    simp only [CartesianMonoidalCategory.whiskerRight_snd_assoc]

end

end FullInclusionKanExtensionFunctorExamples
