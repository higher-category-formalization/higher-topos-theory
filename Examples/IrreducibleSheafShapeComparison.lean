module

import HigherToposTheory.Chapter7.IrreducibleSheafShapeComparison
import Mathlib.Topology.NoetherianSpace

/-!
# Moving sections on a compact irreducible space

The natural numbers with the cofinite topology are compact and irreducible.
The comparison of sheaf models transports the open subterminal of the complement
of zero. It has a section on that complement and none on the complement of one.
-/

open CategoryTheory MonoidalClosed Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.IrreducibleSpaceShape
open scoped Simplicial

noncomputable section

private abbrev X := CofiniteTopology ℕ
private abbrev Y := ULift.{1} X
private abbrev e : Y ≃ₜ X := Homeomorph.ulift

private def away (n : ℕ) : Opens Y :=
  ⟨({ULift.up (CofiniteTopology.of n)} : Set Y)ᶜ, isOpen_compl_singleton⟩

private abbrev F := openSubterminal.{0} (away 0)

private abbrev oldF :=
  (sheafSiteIso e).inv.app (op ⦋0⦌) F

private abbrev oldValue (U : Opens Y) : spaces.{0} _⦋0⦌ :=
  (((OpenSheaves X).ι ≫ evalAtVertex
    (SSet.opObjEquiv.symm (nerveVertex (ULift.up (e.opensCongr U)))) spaces.{0}).app (op ⦋0⦌)) oldF

private theorem oldValue_eq (U : Opens Y) : oldValue U = sheafValue F U := by
  have h :
      (sheafSiteIso e).inv ≫ ((OpenSheaves X).ι ≫ evalAtVertex
        (SSet.opObjEquiv.symm (nerveVertex (ULift.up (e.opensCongr U)))) spaces.{0}) =
        sheafEvaluation spaces.{0} U := by
    rw [← sheafSiteIso_hom_sheafEvaluation e U, Iso.inv_hom_id_assoc]
  exact (congrArg (fun f ↦ f.app (op ⦋0⦌) F) h).trans (sheafEvaluation_app_vertex F U)

private theorem movingCofiniteShape :
    CompactSpace Y ∧ HasTrivialSheafShape Y ∧
    Nonempty ((spaces.vertexEquiv (oldValue (away 0))).obj _⦋0⦌) ∧
    ¬ Nonempty ((spaces.vertexEquiv (oldValue (away 1))).obj _⦋0⦌) := by
  refine ⟨e.symm.compactSpace, hasTrivialSheafShape_of_homeomorph e, ?_, ?_⟩
  · rw [oldValue_eq]
    exact nonempty_sheafSections_openSubterminal_iff.2 le_rfl
  · rw [oldValue_eq]
    intro h
    have hz : ULift.up (CofiniteTopology.of 0) ∈ away 1 := by simp [away]
    exact (show ULift.up (CofiniteTopology.of 0) ∉ away 0 by simp [away])
      (nonempty_sheafSections_openSubterminal_iff.1 h hz)
