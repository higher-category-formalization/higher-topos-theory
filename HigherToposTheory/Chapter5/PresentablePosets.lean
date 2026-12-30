module

public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter7.SheafKSheafEquivalence
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Presentable partially ordered sets (HTT Remark 5.5.2.5)

[HTT Remark 5.5.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=482)
(April 9, 2017, printed p. 464). For a small partially ordered set `A`, the ∞-category
`nerve A` is presentable if and only if every subset of `A` has a least upper bound.
In that case every subset of `A` also has a greatest lower bound, namely a least upper
bound of the set of its lower bounds. This is HTT Corollary 5.5.2.4 (a presentable
∞-category has small limits) for the ∞-category `nerve A`.

Accessibility is `IsAccessibleQuasicategory`: local smallness and generation under filtered colimits
by a small set of compact objects, as in HTT Proposition 5.4.2.2(3). HTT Definition 5.4.2.1 asks for
an equivalence with an ∞-category of Ind-objects. The two forms are compared in
`Chapter6/LiteralAccessibility`, which also states HTT Remark 5.5.2.5 in the second form.

## Main statements

* `isAccessibleQuasicategory_nerve_poset`: the nerve of every small partially ordered set is
  accessible, so only the existence of colimits is a condition.
* `isPresentableQuasicategory_nerve_iff_isLUB`: the remark, with `nerve A` in the universe
  of `A`; `isPresentableQuasicategory_ulift_nerve_iff_isLUB` is the form for `nerve A` lifted
  to the next universe, where the large presentable ∞-categories live, and
  `isPresentableQuasicategory_nerve_ulift_iff_isLUB` is the form for the nerve of the lifted poset.
* `isPresentableQuasicategory_nerve_completeLattice`: nerves of complete lattices.
* `admitsSmallLimits_nerve_iff_isGLB`: `nerve A` has all small limits if and only if every subset
  of `A` has a greatest lower bound.
* `isLimitDiagram_nerve_iff_isLUB_lowerBounds`: a limit of a diagram in `nerve A` is a least
  upper bound of the lower bounds of its vertices.
* `IsPresentableQuasicategory.admitsSmallLimits_nerve`: Corollary 5.5.2.4 for `nerve A`;
  for posets the converse also holds:
  `isPresentableQuasicategory_nerve_iff_admitsSmallLimits`.
-/

public section

open CategoryTheory Opposite Order SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {A : Type u} [PartialOrder A]

/-! ### Accessibility -/

variable (A) in
/-- The nerve of a small partially ordered set is accessible. At a regular cardinal above the
size of `A`, every object is compact. -/
theorem isAccessibleQuasicategory_nerve_poset :
    IsAccessibleQuasicategory.{u, u} (nerve A) := by
  refine ⟨fun x y ↦ ?_, Order.succ (max Cardinal.aleph0 (Cardinal.mk A)), ?_⟩
  · exact ⟨_, fun _ ↦ inferInstance, rightMappingSpace_kanComplex x y, 𝟙 _,
      simplicialGeometricWeakEquivalences.id_mem _⟩
  · have : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve A)).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
    refine (isKappaAccessibleQuasicategory_ulift_iff.{u, u, u} (nerve A) _).1
      (isKappaAccessibleQuasicategory_of_smallPoset
        (Cardinal.isRegular_succ (le_max_left _ _)) ?_
        (categoricalEquivalences.of_isIso (EndpointChain.posetNerveULiftIso A).hom))
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    exact Order.lt_succ_of_le (le_max_right _ _)

/-! ### Presentability and least upper bounds -/

/-- A diagram in the nerve of a poset has a colimit if and only if the set of its vertices has a
least upper bound. -/
theorem exists_isColimitDiagram_nerve_iff_isLUB {K : SSet.{u}} (p : K ⟶ nerve A) :
    (∃ c : simplicialRightCone K ⟶ nerve A,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c) ↔
      ∃ a, IsLUB (Set.range (posetNerveEval p)) a := by
  constructor
  · rintro ⟨c, rfl, hc⟩
    exact ⟨rightConeApex c, (isColimitDiagram_nerve_iff c).1 hc⟩
  · rintro ⟨a, ha⟩
    let q : (Δ[0] : SSet.{u}) ⟶ nerve A := SSet.const (ComposableArrows.mk₀ a)
    let c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ nerve A :=
      (nervePosetJoinHomEquiv K Δ[0] A).symm ⟨(p, q), fun k _ ↦ ha.1 ⟨k, rfl⟩⟩
    have hp : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ c = p := nervePosetJoinHomEquiv_symm_inl _
    have hq : simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ c = q := nervePosetJoinHomEquiv_symm_inr _
    have hApex : rightConeApex c = a := by
      change nerveEquiv ((simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ c).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = a
      rw [hq]
      rfl
    refine ⟨c, hp, (isColimitDiagram_nerve_iff c).2 ?_⟩
    rw [hp, hApex]
    exact ha

/-- **HTT Remark 5.5.2.5.** The nerve of a small partially ordered set `A` is presentable if
and only if every subset of `A` has a least upper bound. -/
theorem isPresentableQuasicategory_nerve_iff_isLUB :
    IsPresentableQuasicategory.{u, u} (nerve A) ↔ ∀ s : Set A, ∃ a, IsLUB s a := by
  rw [← hasSmallColimits_nerve_iff]
  exact ⟨fun h K p ↦ h.2 p, fun h ↦ ⟨isAccessibleQuasicategory_nerve_poset A, fun p ↦ h _ p⟩⟩

/-- **HTT Remark 5.5.2.5**, for the nerve of `A` viewed in the universe that contains the large
presentable ∞-categories. -/
theorem isPresentableQuasicategory_ulift_nerve_iff_isLUB :
    IsPresentableQuasicategory.{u, u + 1} ((SSet.uliftFunctor.{u + 1, u}).obj (nerve A)) ↔
      ∀ s : Set A, ∃ a, IsLUB s a :=
  (IsPresentableQuasicategory.ulift_iff.{u, u} (nerve A)).trans
    isPresentableQuasicategory_nerve_iff_isLUB

/-- **HTT Remark 5.5.2.5**, for the nerve of the poset `A` lifted to the next universe. -/
theorem isPresentableQuasicategory_nerve_ulift_iff_isLUB :
    IsPresentableQuasicategory.{u, u + 1} (nerve (ULift.{u + 1} A)) ↔
      ∀ s : Set A, ∃ a, IsLUB s a := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve A)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact (isPresentableQuasicategory_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (EndpointChain.posetNerveULiftIso A).hom)).symm.trans
      isPresentableQuasicategory_ulift_nerve_iff_isLUB

/-- The nerve of a small complete lattice is presentable. -/
theorem isPresentableQuasicategory_nerve_completeLattice (L : Type u) [CompleteLattice L] :
    IsPresentableQuasicategory.{u, u} (nerve L) :=
  isPresentableQuasicategory_nerve_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

/-! ### Limits and greatest lower bounds -/

/-- A diagram in the nerve of a poset has a limit if and only if the set of its vertices has a
greatest lower bound. -/
theorem exists_isLimitDiagram_nerve_iff_isGLB {K : SSet.{u}} (p : K ⟶ nerve A) :
    (∃ c : simplicialLeftCone K ⟶ nerve A,
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c) ↔
      ∃ a, IsGLB (Set.range (posetNerveEval p)) a := by
  constructor
  · rintro ⟨c, rfl, hc⟩
    exact ⟨leftConeApex c, (isLimitDiagram_nerve_iff c).1 hc⟩
  · rintro ⟨a, ha⟩
    let q : (Δ[0] : SSet.{u}) ⟶ nerve A := SSet.const (ComposableArrows.mk₀ a)
    let c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ nerve A :=
      (nervePosetJoinHomEquiv Δ[0] K A).symm ⟨(q, p), fun _ k ↦ ha.1 ⟨k, rfl⟩⟩
    have hp : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c = p := nervePosetJoinHomEquiv_symm_inr _
    have hq : simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ c = q := nervePosetJoinHomEquiv_symm_inl _
    have hApex : leftConeApex c = a := by
      change nerveEquiv ((simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ c).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = a
      rw [hq]
      rfl
    refine ⟨c, hp, (isLimitDiagram_nerve_iff c).2 ?_⟩
    rw [hp, hApex]
    exact ha

/-- The nerve of a poset has all small limits if and only if every subset has a greatest lower
bound. -/
theorem admitsSmallLimits_nerve_iff_isGLB :
    AdmitsSmallLimits.{u, u} (nerve A) ↔ ∀ s : Set A, ∃ a, IsGLB s a := by
  constructor
  · intro h s
    let p : nerve s ⟶ nerve A := nerveMap (Monotone.functor (f := ((↑) : s → A)) fun _ _ h ↦ h)
    have hp : Set.range (posetNerveEval p) = s := by
      ext a
      constructor
      · rintro ⟨k, rfl⟩
        exact (nerveEquiv k).2
      · intro ha
        exact ⟨nerveEquiv.symm ⟨a, ha⟩, rfl⟩
    simpa only [hp] using (exists_isLimitDiagram_nerve_iff_isGLB p).1 (h p)
  · intro h K _ p
    exact (exists_isLimitDiagram_nerve_iff_isGLB p).2 (h _)

/-- A cone in the nerve of a poset is a limit diagram if and only if its cone point is a least
upper bound of the set of lower bounds of the diagram. -/
theorem isLimitDiagram_nerve_iff_isLUB_lowerBounds {K : SSet.{u}}
    (c : simplicialLeftCone K ⟶ nerve A) :
    IsLimitDiagram c ↔
      IsLUB (lowerBounds (Set.range (posetNerveEval (simplicialLeftConeDiagram.app K ≫ c))))
        (leftConeApex c) :=
  (isLimitDiagram_nerve_iff c).trans isLUB_lowerBounds.symm

/-- The nerve of a small poset is presentable if and only if it has all small limits. For
`←`, a greatest lower bound of `upperBounds s` is a least upper bound of `s`. -/
theorem isPresentableQuasicategory_nerve_iff_admitsSmallLimits :
    IsPresentableQuasicategory.{u, u} (nerve A) ↔ AdmitsSmallLimits.{u, u} (nerve A) := by
  rw [isPresentableQuasicategory_nerve_iff_isLUB, admitsSmallLimits_nerve_iff_isGLB]
  exact ⟨fun h s ↦ (h (lowerBounds s)).imp fun _ ↦ isLUB_lowerBounds.1,
    fun h s ↦ (h (upperBounds s)).imp fun _ ↦ isGLB_upperBounds.1⟩

/-- **HTT Corollary 5.5.2.4 for posets** (the last part of Remark 5.5.2.5). If the nerve of a
small poset `A` is presentable, then it has all small limits: a greatest lower bound of `s` is
a least upper bound of `lowerBounds s`. -/
theorem IsPresentableQuasicategory.admitsSmallLimits_nerve
    (h : IsPresentableQuasicategory.{u, u} (nerve A)) : AdmitsSmallLimits.{u, u} (nerve A) :=
  isPresentableQuasicategory_nerve_iff_admitsSmallLimits.1 h

end

end HigherToposTheory
