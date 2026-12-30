module

public import HigherToposTheory.Chapter5.IdempotentCompletion
public import HigherToposTheory.Chapter5.KappaClosed
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter5.IdempotentCompleteness
import HigherToposTheory.Chapter5.IndIdempotentCompletion
import HigherToposTheory.Chapter6.SlicePresentability

/-!
# Small colimits split idempotents

[HTT Remark 5.5.7.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=522), April 2017
edition, printed p. 504. Let `κ` be a regular cardinal with `κ > ω`. An ∞-category with `κ`-small
colimits is idempotent complete, so that idempotent completeness can be dropped from the
description of the essential image in HTT Proposition 5.5.7.8 (2): among the ∞-categories with
`κ`-small colimits, the essentially small and idempotent complete ones are the essentially small
ones.

HTT refers to Remark 5.3.1.10, whose statement assumes colimits of all small `κ`-filtered
diagrams. An ∞-category with `κ`-small colimits need not have those. The argument given there
applies, because it uses the colimits of the diagrams indexed by `Idem` only. The simplicial set
`Idem` has one nondegenerate simplex in each dimension, so it is `κ`-small if and only if
`κ > ω`.

For `κ = ω` the assertion fails, see `Examples/FiniteColimitsNotIdempotentComplete.lean`.

The last part concerns the observation in the proof of HTT Proposition 5.5.7.10, that the
idempotent completion of an ∞-category with `κ`-small colimits has `κ`-small colimits. For
`κ > ω` it holds because the completion is an equivalence. The case `κ = ω` is not treated here.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories (Idem simplicialJoinInl)
open scoped Simplicial Cardinal

universe u v w

namespace HigherToposTheory

/-- The nondegenerate simplices of `Idem` correspond to their dimensions. -/
private theorem bijective_idem_N_dim : Function.Bijective fun x : (Idem.{u}).N ↦ x.dim := by
  constructor
  · intro x y h
    obtain ⟨n, ⟨s, hs⟩, rfl⟩ := x.mk_surjective
    obtain ⟨m, ⟨t, ht⟩, rfl⟩ := y.mk_surjective
    obtain rfl : n = m := h
    obtain rfl : s = t := (existsUnique_idem_nonDegenerate n).unique hs ht
    rfl
  · intro n
    obtain ⟨s, hs, -⟩ := existsUnique_idem_nonDegenerate.{u} n
    exact ⟨SSet.N.mk s hs, rfl⟩

/-- The simplicial set `Idem` is `κ`-small if and only if `κ` is uncountable. -/
theorem hasCardinalLT_idem_N_iff {κ : Cardinal.{v}} : HasCardinalLT (Idem.{u}).N κ ↔ ℵ₀ < κ := by
  rw [hasCardinalLT_iff_of_equiv (Equiv.ofBijective _ bijective_idem_N_dim.{u}) κ]
  simp [HasCardinalLT]

/-- **HTT Remark 5.5.7.9.** For `κ > ω`, an ∞-category with `κ`-small colimits is idempotent
complete. -/
theorem IsKappaClosed.isIdempotentComplete {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (hκ : ℵ₀ < κ) : IsIdempotentComplete C := by
  have := hC.quasicategory
  exact ((isIdempotentComplete_tfae (C := C)).out 2 1).1 fun F ↦
    hC.exists_colimitDiagram (hasCardinalLT_idem_N_iff.2 hκ) F

/-- **HTT Remark 5.5.7.9**, in the form used for HTT Proposition 5.5.7.8 (2). For `κ > ω`, an
∞-category with `κ`-small colimits is essentially small and idempotent complete if and only if it
is essentially small. -/
theorem IsKappaClosed.essentiallySmall_and_isIdempotentComplete_iff {C : SSet.{u}}
    {κ : Cardinal.{v}} (hC : IsKappaClosed C κ) (hκ : ℵ₀ < κ) :
    IsEssentiallySmallQuasicategory.{w} C ∧ IsIdempotentComplete C ↔
      IsEssentiallySmallQuasicategory.{w} C :=
  and_iff_left (hC.isIdempotentComplete hκ)

/-! ### Idempotent completions -/

/-- The existence of `κ`-small colimits is invariant under categorical equivalence. -/
theorem IsKappaClosed.of_categoricalEquivalences {C D : SSet.{u}} [D.Quasicategory]
    {κ : Cardinal.{v}} (hC : IsKappaClosed C κ) {f : C ⟶ D} (hf : categoricalEquivalences f) :
    IsKappaClosed D κ := by
  have := hC.quasicategory
  refine ⟨inferInstance, hC.isRegular, fun {K} hK p ↦ ?_⟩
  obtain ⟨q, hq, hcol⟩ :=
    exists_colimitDiagram_of_categoricalEquivalences hf (hC.exists_colimitDiagram hK) p
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]

/-- For `κ > ω`, an idempotent completion of an ∞-category with `κ`-small colimits is a
categorical equivalence. -/
theorem IsIdempotentCompletion.categoricalEquivalences_of_isKappaClosed {C D : SSet.{u}}
    [D.Quasicategory] {f : C ⟶ D} (hf : IsIdempotentCompletion f) {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (hκ : ℵ₀ < κ) : categoricalEquivalences f :=
  have := hC.quasicategory
  hf.categoricalEquivalences_of_isIdempotentComplete (hC.isIdempotentComplete hκ)

/-- The observation in the proof of HTT Proposition 5.5.7.10, for `κ > ω`: the idempotent
completion of an ∞-category with `κ`-small colimits has `κ`-small colimits. -/
theorem IsIdempotentCompletion.isKappaClosed {C D : SSet.{u}} [D.Quasicategory] {f : C ⟶ D}
    (hf : IsIdempotentCompletion f) {κ : Cardinal.{v}} (hC : IsKappaClosed C κ) (hκ : ℵ₀ < κ) :
    IsKappaClosed D κ :=
  hC.of_categoricalEquivalences (hf.categoricalEquivalences_of_isKappaClosed hC hκ)

end HigherToposTheory
