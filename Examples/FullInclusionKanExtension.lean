module

import HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

/-!
The inclusion contains the initial vertex of the walking arrow and omits its
terminal vertex. The identity-edge comparison applies to the nonconstant
diagram into the walking coherent isomorphism. An alternative cylinder moves
between the two isomorphic vertices and yields a strict extension by the
existence assertion.
-/

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.FullInclusionKanExtension
open HigherToposTheory.PointwiseKanExtension (inducedCommaCone linkPostcomp)
open scoped Simplicial

namespace FullInclusionKanExtensionExamples

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})

private def initialOnly : ObjectProperty I.HomotopyCategory :=
  fun x ↦ SSet.HomotopyCategory.objEquiv x = timeVertex 0

private def walk : I ⟶ coherentIso.{0} := SSet.yonedaEquiv.symm coherentIso.hom.edge

private theorem cone_colimit {K : SSet.{0}} (c : simplicialJoin K Δ[0] ⟶ coherentIso.{0}) :
    IsColimitDiagram c := by
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{0})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  apply (isRelativeColimitDiagram_terminal_iff c).1
  apply (isRelativeColimitDiagram_iff_shared (terminal.from coherentIso) c).2
  exact LeanFormalizations.Quasicategories.rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms
    _ c _ coherentIso.rlp_terminal_from

example :
    (identityLeftExtension initialOnly walk).IsLeftKan ∧
      walk.app (op ⦋0⦌) (timeVertex 0) ≠ walk.app (op ⦋0⦌) (timeVertex 1) ∧
      (¬ ∃ p : (source initialOnly) _⦋0⦌,
        (sourceInclusion initialOnly).app (op ⦋0⦌) p = timeVertex 1) ∧
      IsColimitDiagram (inducedCommaCone initialOnly walk (timeVertex 1)) := by
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let : coherentIso.{0}.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
  have hKan := (identityLeftExtension_isLeftKan_iff initialOnly walk).2 (fun _ ↦ cone_colimit _)
  refine ⟨hKan, ?_, ?_, (identityLeftExtension_isLeftKan_iff initialOnly walk).1 hKan _⟩
  · have h (i : Fin 2) :
        SSet.yonedaEquiv ((SSet.const (timeVertex i) : Δ[0] ⟶ I) ≫ walk) =
          walk.app (op ⦋0⦌) (timeVertex i) := by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rw [← h 0, ← h 1]
    simp only [← stdSimplex.δ_one_eq_const, ← stdSimplex.δ_zero_eq_const, walk,
      stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
      coherentIso.hom.src_eq, coherentIso.hom.tgt_eq]
    exact fun e ↦ (by decide : WalkingIso.zero.{0} ≠ WalkingIso.one) (congrArg nerveEquiv e)
  · rintro ⟨p, hp⟩
    have he := (mem_fullSubcategory_obj_zero initialOnly p.val).1 p.property
    change p.val = timeVertex 0 at he
    exact (by decide : (0 : Fin 2) ≠ 1)
      (stdSimplex.obj₀Equiv.symm.injective (he.symm.trans hp))

private abbrev δ := sourceInclusion initialOnly

private def movingCylinder : LeftExtensionCylinder δ ⟶ coherentIso.{0} :=
  LeftExtensionCylinder.projection δ ≫ walk

example :
    ∃ f : I ⟶ coherentIso.{0},
      δ ≫ f = LeftExtensionCylinder.sourceIn δ ≫ movingCylinder ∧
      IsColimitDiagram (inducedCommaCone initialOnly f (timeVertex 1)) := by
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let : coherentIso.{0}.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
  let : InnerFibration (time initialOnly) :=
    ⟨((isCocartesianFibration_iff_shared _).1 (isCocartesianFibration_time initialOnly)).1⟩
  have hAlong : IsLeftKanExtensionAlong movingCylinder :=
    ⟨⟨mixed initialOnly, quasicategory_of_innerFibration (time initialOnly),
      time initialOnly, cylinderIn initialOnly, categoricalEquivalences_cylinderIn initialOnly,
      cylinderIn_time initialOnly, time initialOnly ≫ walk, by
        rw [← Category.assoc, cylinderIn_time]
        rfl,
      fun _ ↦ cone_colimit _⟩⟩
  obtain ⟨f, hf, hKan⟩ := (exists_leftKanExtensionAlong_iff initialOnly _).1
    ⟨movingCylinder, rfl, hAlong⟩
  exact ⟨f, hf, hKan _⟩

/-- The original nonconstant edge 0 → 1 includes into the walking 2-simplex. -/
private def firstTwoEdge : nerve (Fin 2) ⟶ nerve (Fin 3) :=
  nerveMap ((show Fin 2 →o Fin 3 from
    ⟨fun i ↦ ⟨i.val, i.isLt.trans (by decide)⟩, fun _ _ h ↦ h⟩).monotone.functor)

private def firstTwoProperty : ObjectProperty (nerve (Fin 3)).HomotopyCategory :=
  fun x ↦ HomotopyCategory.objEquiv x ∈ Set.range (firstTwoEdge.app (op ⦋0⦌))

private def firstTwoInclusion :
    nerve (Fin 2) ⟶ (fullSubcategory (nerve (Fin 3)) firstTwoProperty : SSet.{0}) :=
  Subcomplex.lift firstTwoEdge
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ ⟨x, rfl⟩)

private theorem firstTwoInclusion_ι :
    firstTwoInclusion ≫ (fullSubcategory (nerve (Fin 3)) firstTwoProperty).ι =
      𝟙 (nerve (Fin 2)) ≫ firstTwoEdge := by
  unfold firstTwoInclusion
  rw [Subcomplex.lift_ι, Category.id_comp]

private abbrev firstTwoTarget :
    (Δ[0] : SSet.{0}) ⟶ (fullSubcategory (nerve (Fin 3)) firstTwoProperty : SSet.{0}) :=
  SSet.const (firstTwoInclusion.app (op ⦋0⦌) (ComposableArrows.mk₀ (1 : Fin 2)))

-- Test the actual link over the target vertex 1, with a moving source and a proper full subcategory.
example :
    IsIso (linkPostcomp (i := firstTwoInclusion) (i' := firstTwoEdge) (g₀ := 𝟙 _)
      (σ := firstTwoTarget) (τ := firstTwoTarget ≫ (fullSubcategory (nerve (Fin 3)) firstTwoProperty).ι)
      firstTwoInclusion_ι rfl) ∧
      firstTwoEdge.app (op ⦋0⦌) (ComposableArrows.mk₀ (0 : Fin 2)) ≠
        firstTwoEdge.app (op ⦋0⦌) (ComposableArrows.mk₀ (1 : Fin 2)) ∧
      ¬ firstTwoProperty (SSet.HomotopyCategory.mk (ComposableArrows.mk₀ (2 : Fin 3))) := by
  refine ⟨isIso_linkPostcomp_fullSubcategory firstTwoProperty firstTwoInclusion_ι rfl, ?_, ?_⟩
  · intro h
    have h' := congrArg (fun x : (nerve (Fin 3)) _⦋0⦌ ↦ x.obj (0 : Fin 1)) h
    change (0 : Fin 3) = 1 at h'
    exact (by decide : (0 : Fin 3) ≠ 1) h'
  · change ¬ ComposableArrows.mk₀ (2 : Fin 3) ∈ Set.range (firstTwoEdge.app (op ⦋0⦌))
    rintro ⟨x, hx⟩
    have h := congrArg (fun y : (nerve (Fin 3)) _⦋0⦌ ↦ (y.obj (0 : Fin 1)).val) hx
    change (x.obj (0 : Fin 1)).val = 2 at h
    exact (ne_of_lt (x.obj (0 : Fin 1)).isLt) h

end

end FullInclusionKanExtensionExamples
