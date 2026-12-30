module

public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.ProductColimits
public import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

/-!
# Limits in products of quasicategories

This is the dual of `Chapter5/ProductColimits.lean`. A cone in a strict product of quasicategories
is a limit cone exactly when each projected cone is, as used in the proof of
[HTT Proposition 6.3.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=621).
A vertex is final
exactly when each component is, and left exact functors have left exact products.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal IsInitial quasicategory_op)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {ι : Type u} {C : ι → SSet.{u}}

private instance : (SSet.opFunctor.{u}).IsEquivalence :=
  inferInstanceAs SSet.opEquivalence.{u}.functor.IsEquivalence

/-- The opposite of a product is the product of the opposites. -/
private def piOpIso (C : ι → SSet.{u}) : (∏ᶜ C).op ≅ ∏ᶜ fun i ↦ (C i).op :=
  PreservesProduct.iso SSet.opFunctor C

private theorem piOpIso_hom_π (C : ι → SSet.{u}) (i : ι) :
    (piOpIso C).hom ≫ Pi.π (fun i ↦ (C i).op) i = SSet.opFunctor.map (Pi.π C i) := by
  rw [piOpIso, PreservesProduct.iso_hom]
  exact piComparison_comp_π SSet.opFunctor C i

set_option backward.isDefEq.respectTransparency false in
/-- **Limit cones in a product are detected in the factors.** -/
theorem isLimitDiagram_pi_iff (hC : ∀ i, (C i).Quasicategory) {K : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ ∏ᶜ C) :
    IsLimitDiagram q ↔ ∀ i, IsLimitDiagram (q ≫ Pi.π C i) := by
  have := quasicategory_pi_of_factors hC
  have : (∏ᶜ C).op.Quasicategory := quasicategory_op
  have hop (i : ι) : (C i).op.Quasicategory := by have := hC i; exact quasicategory_op
  have := quasicategory_pi_of_factors hop
  refine (isLimitDiagram_iff_isColimitDiagram_opposite q).trans ?_
  rw [← isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (piOpIso C).hom), isColimitDiagram_pi_iff]
  refine forall_congr' fun i ↦ ?_
  refine Iff.trans ?_ (isLimitDiagram_iff_isColimitDiagram_opposite (q ≫ Pi.π C i)).symm
  rw [Category.assoc, piOpIso_hom_π]
  unfold oppositeLimitConeDiagram
  rw [Category.assoc, ← SSet.opFunctor.map_comp]

/-- **Final vertices of a product are detected in the factors.** -/
theorem isFinal_pi_iff (x : (∏ᶜ C) _⦋0⦌) :
    IsFinal (∏ᶜ C) x ↔ ∀ i, IsFinal (C i) ((Pi.π C i).app (op ⦋0⦌) x) := by
  rw [isFinal_iff_isInitial_op, isInitial_iff_of_iso (piOpIso C), isInitial_pi_iff]
  refine forall_congr' fun i ↦ ?_
  rw [isFinal_iff_isInitial_op]
  change IsInitial _ (((piOpIso C).hom ≫ Pi.π (fun i ↦ (C i).op) i).app (op ⦋0⦌) _) ↔ _
  rw [piOpIso_hom_π]
  rfl

/-- A product of quasicategories has the limits which exist in every factor. -/
theorem exists_isLimitDiagram_pi (hC : ∀ i, (C i).Quasicategory) {K : SSet.{u}} (p : K ⟶ ∏ᶜ C)
    (h : ∀ i, ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C i,
      simplicialJoinInr _ _ ≫ q = p ≫ Pi.π C i ∧ IsLimitDiagram q) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ ∏ᶜ C,
      simplicialJoinInr _ _ ≫ q = p ∧ IsLimitDiagram q := by
  choose q hq hlim using h
  refine ⟨Pi.lift q, ?_, (isLimitDiagram_pi_iff hC _).2 fun i ↦ by
    rw [Pi.lift_comp_π]; exact hlim i⟩
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, Pi.lift_comp_π, hq]

/-- A functor into a product is left exact if and only if its components are, for a source with
finite limits. -/
theorem isLeftExact_pi_iff {A : SSet.{u}} [A.Quasicategory] (hC : ∀ i, (C i).Quasicategory)
    (hA : AdmitsFiniteColimits A.op) (F : A ⟶ ∏ᶜ C) :
    IsLeftExact F ↔ ∀ i, IsLeftExact (F ≫ Pi.π C i) := by
  have := quasicategory_pi_of_factors hC
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hA]
  simp only [isLimitDiagram_pi_iff hC, isLeftExact_iff_preservesFiniteLimitDiagrams hA,
    Category.assoc]
  exact ⟨fun h i K _ q hq ↦ h K q hq i, fun h K _ q hq i ↦ h i K q hq⟩

/-- A product of quasicategories with finite limits has finite limits. -/
theorem admitsFiniteLimits_pi (hC : ∀ i, (C i).Quasicategory)
    (h : ∀ i, AdmitsFiniteColimits (C i).op) : AdmitsFiniteColimits (∏ᶜ C).op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨q, hq, hlim⟩ := exists_isLimitDiagram_pi hC p fun i ↦ by
    obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 (h i) K (p ≫ Pi.π C i)
    exact ⟨_, (simplicialOvercategoryVertexEquiv _ c).property,
      (isInfinityLimit_iff_isLimitDiagram _ _).1 hc⟩
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

end

end HigherToposTheory
