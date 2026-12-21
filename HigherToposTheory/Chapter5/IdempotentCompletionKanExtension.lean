module

public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter5.IdempotentCompletionSlice
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.PointedMappingFibration
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertex
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.IdempotentCompletionCofinality
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne

/-!
# Left Kan extension from a full subcategory by idempotent completion

[HTT Lemma 5.1.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=341)
(April 2017, printed p. 323). The evaluation cocone on `C_{/x}` is colimiting
after applying any functor, as its restriction to the final identity vertex
is constant. The original comma slice maps cofinally into `C_{/x}` by
Lemmas 5.1.4.4 and 5.1.4.6, so the restricted evaluation cocone is colimiting too.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (isFinal_pointOvercategoryIdentity pointOvercategoryIdentity
  rightFibrations rightFibrations_le_innerFibrations)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

private theorem isColimitDiagram_overcategoryEvaluation {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) (σ : (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram ((simplicialOvercategoryHomEquiv σ _ (𝟙 _)).val ≫ F) := by
  obtain ⟨x, rfl⟩ : ∃ x, (SSet.const x : Δ[0] ⟶ C) = σ :=
    ⟨SSet.yonedaEquiv σ, (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)⟩
  have h : IsCofinal (actualPointOvercategoryIdentity x) := by
    have h := (isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      (isFinal_pointOvercategoryIdentity x).rightAnodyneExtensions_point)).comp
      (isCofinal_of_isIso (simplicialOvercategoryIsoShared (SSet.const x : Δ[0] ⟶ C)).inv)
    rw [← actualPointOvercategoryIdentity_shared x, Category.assoc, Iso.hom_inv_id,
      Category.comp_id] at h
    exact h
  apply (isColimitDiagram_restrict_iff h _).2
  rw [← Category.assoc, ← simplicialOvercategoryHomEquiv_naturality, Category.comp_id,
    actualPointOvercategoryIdentity_evaluation, SSet.const_comp]
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
  rw [← isRelativeColimitDiagram_terminal_iff, isRelativeColimitDiagram_iff_shared,
    ← PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp]
  exact isRelativeColimitDiagram_constantPoint (terminal.from D) _

/-- **HTT Lemma 5.1.4.7, pointwise form.** The original comma cocone at each
vertex is a colimit for the restriction of `F` along the given full inclusion. -/
theorem isPointwiseLeftKan_of_idempotentCompletion {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (P : ObjectProperty C.HomotopyCategory) (F : C ⟶ D)
    (hC : ∀ I : Idempotent C, ∃ R : StrongRetractionDiagram C, idemToIdemPlus ≫ R = I)
    (hdense : ∀ y : C _⦋0⦌, ∃ x : (fullSubcategory C P : SSet.{u}) _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y)
        (HomotopyCategory.mk ((fullSubcategory C P).ι.app (op ⦋0⦌) x)))) :
    FullInclusionKanExtension.IsPointwiseLeftKan P F := by
  intro x
  let i := (fullSubcategory C P).ι
  let σ : (Δ[0] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm x
  let q := simplicialOvercategoryProjection σ
  let : (simplicialOvercategory σ).Quasicategory := quasicategory_simplicialOvercategory σ
  let : SSet.InnerFibration (linkProjection i σ) := (SSet.innerFibration_iff _).2
    (rightFibrations_le_innerFibrations _ (rightFibrations.of_isPullback
      (IsPullback.of_hasPullback q i)
      ((isRightFibration_iff_rightFibrations q).1 (isRightFibration_simplicialOvercategoryProjection σ))))
  let : (relativeLink i σ).Quasicategory := SSet.quasicategory_of_innerFibration (linkProjection i σ)
  obtain ⟨_, hff, hd⟩ := idempotentCompletion_simplicialOvercategory i σ
    (isFullyFaithful_fullSubcategory_ι P) hC hdense
  have h := isCofinal_of_fullyFaithful_of_retractDense (pullback.fst q i) hff hd
  have hc := (isColimitDiagram_restrict_iff h _).1 (isColimitDiagram_overcategoryEvaluation F σ)
  rw [← Category.assoc, ← simplicialOvercategoryHomEquiv_naturality, Category.comp_id] at hc
  have he := linkEvaluation_on_probe i σ (𝟙 (relativeLink i σ))
  simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at he
  change IsColimitDiagram (linkEvaluation i σ ≫ F)
  rw [he]
  exact hc

/-- **HTT Lemma 5.1.4.7.** When the full inclusion exhibits `C` as its
idempotent completion, `F` is a left Kan extension of its literal restriction,
with the identity as the extension's comparison edge. -/
theorem isLeftKanExtension_of_idempotentCompletion {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (P : ObjectProperty C.HomotopyCategory) (F : C ⟶ D)
    (hC : ∀ I : Idempotent C, ∃ R : StrongRetractionDiagram C, idemToIdemPlus ≫ R = I)
    (hdense : ∀ y : C _⦋0⦌, ∃ x : (fullSubcategory C P : SSet.{u}) _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y)
        (HomotopyCategory.mk ((fullSubcategory C P).ι.app (op ⦋0⦌) x)))) :
    (FullInclusionKanExtension.identityLeftExtension P F).IsLeftKan :=
  (FullInclusionKanExtension.identityLeftExtension_isLeftKan_iff P F).2
    (isPointwiseLeftKan_of_idempotentCompletion P F hC hdense)

end HigherToposTheory
