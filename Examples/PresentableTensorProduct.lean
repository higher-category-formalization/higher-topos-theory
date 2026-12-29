module

import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.PresentableTensorProduct
import HigherToposTheory.Chapter5.PresheafPresentability

/-!
# Universal tensor products of non-presheaf presentable ∞-categories

Non-vacuous instantiations of `HigherToposTheory.PresentableTensorProduct` (the tensor-product
clause of [HTT Remark 5.5.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=487),
April 9, 2017, printed p. 469) using genuinely non-presheaf presentable inputs and a genuinely
non-presheaf cocomplete target:

* `boolCat := nerve (ULift.{1} Bool)` (the two-element complete lattice `false ≤ true`) and
  `boolSqCat := nerve (ULift.{1} (Bool × Bool))` (the four-element Boolean complete lattice).
  Neither is equivalent to any presheaf ∞-category `P(C)`: each has at least two inequivalent
  objects and only empty or contractible mapping spaces, whereas `P(∅) ≃ Δ⁰` has a single object
  and for nonempty `C` the mapping space `Map(*, * ⊔ *)` in `P(C)` has at least two connected
  components. (This non-presheaf argument is on paper; Lean verifies presentability via
  `isPresentableQuasicategory_nerve_ulift_iff_isLUB`.)
* Existence of a presentable universal tensor product `boolCat ⊗ boolSqCat`, tested against both
  the non-presheaf cocomplete target `boolCat` and `spaces.{0}`, together with recovery of the
  universal bifunctor from `𝟙` via `tensorPrecomp_vertex`.
* Literal `Ind_κ`-presentability (`IsIndPresentableQuasicategory` and
  `IsIndAccessible ∧ AdmitsSmallColimits`) of `boolCat ⊗ boolCat`.
* Curried universal property `Fun^L(boolCat ⊗ boolSqCat, boolCat) ≃ Fun^L(boolSqCat, Fun^L(boolCat, boolCat))`.
* Symmetry `boolCat ⊗ boolSqCat ≃ boolSqCat ⊗ boolCat` and unitality
  `spaces.{0} ⊗ boolCat ≃ boolCat`, `boolCat ⊗ spaces.{0} ≃ boolCat`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.ColimitPreservingBifunctors
open HigherToposTheory.PresentableTensorProduct
open scoped Simplicial

namespace HigherToposTheoryExamples.PresentableTensorProduct

noncomputable section

/-- The nerve of the lifted two-element complete lattice `Bool` (a non-presheaf presentable
∞-category). -/
private abbrev boolCat : SSet.{1} := nerve (ULift.{1} Bool)

/-- The nerve of the lifted four-element complete lattice `Bool × Bool` (a second non-presheaf
presentable ∞-category). -/
private abbrev boolSqCat : SSet.{1} := nerve (ULift.{1} (Bool × Bool))

private theorem boolCat_presentable : IsPresentableQuasicategory.{0, 1} boolCat :=
  (isPresentableQuasicategory_nerve_ulift_iff_isLUB (A := Bool)).2
    (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)

private theorem boolSqCat_presentable : IsPresentableQuasicategory.{0, 1} boolSqCat :=
  (isPresentableQuasicategory_nerve_ulift_iff_isLUB (A := Bool × Bool)).2
    (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem preservesSmallColimits_id (X : SSet.{1}) :
    PresheafAmbient.PreservesSmallColimits.{0} (𝟙 X) := by
  intro K _ q hq
  rw [Category.comp_id]
  exact hq

/-- Two non-presheaf presentable ∞-categories `N(Bool)` and `N(Bool × Bool)` admit a presentable
universal tensor product `E`, tested against both the non-presheaf cocomplete target `N(Bool)`
and `spaces.{0}`, with `tensorPrecomp` recovering `μ` from `𝟙 E`. -/
example :
    ∃ (E : SSet.{1}) (_ : E.Quasicategory) (μ : boolCat ⊗ boolSqCat ⟶ E)
      (hμ : PreservesSmallColimitsSeparately.{0, 1} μ),
      IsPresentableQuasicategory.{0, 1} E ∧
        categoricalEquivalences (tensorPrecomp.{0, 1} hμ boolCat) ∧
        categoricalEquivalences (tensorPrecomp.{0, 1} hμ spaces.{0}) ∧
        ((tensorPrecomp.{0, 1} hμ E).app (op ⦋0⦌)
          ⟨functionSpaceVertexEquiv E E (𝟙 E),
            (functionSpaceVertexEquiv_mem_funL (𝟙 E)).2 (preservesSmallColimits_id E)⟩).val =
          functionSpaceVertexEquiv (boolCat ⊗ boolSqCat) E μ := by
  obtain ⟨E, hEq, μ, hμ, hE, hUniv⟩ :=
    exists_universal_tensorProduct.{0} boolCat_presentable boolSqCat_presentable
  refine ⟨E, hEq, μ, hμ, hE, hUniv boolCat_presentable.2, hUniv admitsSmallColimits_spaces, ?_⟩
  rw [tensorPrecomp_vertex hμ (𝟙 E) (preservesSmallColimits_id E), Category.comp_id]

/-- Literal `Ind_κ`-accessibility form for `N(Bool) ⊗ N(Bool)`, producing both
`IsIndPresentableQuasicategory` and `IsIndAccessible ∧ AdmitsSmallColimits`. -/
example :
    ∃ (E : SSet.{1}) (_ : E.Quasicategory) (μ : boolCat ⊗ boolCat ⟶ E)
      (hμ : PreservesSmallColimitsSeparately.{0, 1} μ),
      IsIndPresentableQuasicategory.{0, 0} E ∧
        (IsIndAccessible.{0} E ∧ PresheafAmbient.AdmitsSmallColimits.{0} E) ∧
        categoricalEquivalences (tensorPrecomp.{0, 1} hμ boolSqCat) := by
  have hBoolInd : IsIndPresentableQuasicategory.{0, 0} boolCat :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory boolCat).1 boolCat_presentable
  obtain ⟨E, hEq, μ, hμ, hEInd, hEAcc, hUniv⟩ :=
    exists_universal_tensorProduct_isIndPresentable.{0} hBoolInd hBoolInd
  exact ⟨E, hEq, μ, hμ, hEInd, hEAcc, hUniv boolSqCat_presentable.2⟩

/-- Curried universal property `Fun^L(N(Bool) ⊗ N(Bool × Bool), N(Bool)) ≃
Fun^L(N(Bool × Bool), Fun^L(N(Bool), N(Bool)))`. -/
example :
    ∃ (E : SSet.{1}) (_ : E.Quasicategory) (μ : boolCat ⊗ boolSqCat ⟶ E)
      (hμ : PreservesSmallColimitsSeparately.{0, 1} μ),
      categoricalEquivalences (tensorCurriedPrecomp.{0, 1} hμ boolCat_presentable.2) := by
  obtain ⟨E, hEq, μ, hμ, _, hUniv⟩ :=
    exists_universal_tensorProduct_curried.{0} boolCat_presentable boolSqCat_presentable
  exact ⟨E, hEq, μ, hμ, hUniv boolCat_presentable.2⟩

/-- Symmetry `N(Bool) ⊗ N(Bool × Bool) ≃ N(Bool × Bool) ⊗ N(Bool)` intertwining the two
universal bifunctors up to homotopy. -/
example :
    ∃ (E E' : SSet.{1}) (_ : E.Quasicategory) (_ : E'.Quasicategory)
      (μ : boolCat ⊗ boolSqCat ⟶ E) (μ' : boolSqCat ⊗ boolCat ⟶ E') (e : E ⟶ E'),
      PresheafAmbient.PreservesSmallColimits.{0} e ∧
        categoricalEquivalences e ∧
        AreHomotopic ((β_ boolSqCat boolCat).hom ≫ μ ≫ e) μ' := by
  obtain ⟨E, hEq, μ, hμ, hE, hUniv⟩ :=
    exists_universal_tensorProduct.{0} boolCat_presentable boolSqCat_presentable
  obtain ⟨E', hEq', μ', hμ', hE', hUniv'⟩ :=
    exists_universal_tensorProduct.{0} boolSqCat_presentable boolCat_presentable
  obtain ⟨e, hePres, heEquiv, hHom⟩ :=
    exists_symmetry_equivalence_of_universal_tensorBifunctor hμ hμ'
      (fun {D} _ hD ↦ by rcases hD with rfl | rfl; exact hUniv hE.2; exact hUniv hE'.2)
      (fun {D} _ hD ↦ by rcases hD with rfl | rfl; exact hUniv' hE.2; exact hUniv' hE'.2)
  exact ⟨E, E', hEq, hEq', μ, μ', e, hePres, heEquiv, hHom⟩

/-- Left and right unitality `spaces.{0} ⊗ N(Bool) ≃ N(Bool)` and `N(Bool) ⊗ spaces.{0} ≃ N(Bool)`
for universal tensor products constructed via `exists_universal_tensorProduct`. -/
example :
    (∃ (E : SSet.{1}) (_ : E.Quasicategory) (e : E ⟶ boolCat),
        IsPresentableQuasicategory.{0, 1} E ∧
          PresheafAmbient.PreservesSmallColimits.{0} e ∧
          categoricalEquivalences e) ∧
      (∃ (E' : SSet.{1}) (_ : E'.Quasicategory) (e' : E' ⟶ boolCat),
        IsPresentableQuasicategory.{0, 1} E' ∧
          PresheafAmbient.PreservesSmallColimits.{0} e' ∧
          categoricalEquivalences e') := by
  obtain ⟨E, hEq, μ, hμ, hE, hUniv⟩ :=
    exists_universal_tensorProduct.{0} isPresentableQuasicategory_spaces.{0} boolCat_presentable
  obtain ⟨e, hePres, heEquiv, _⟩ :=
    exists_leftUnit_equivalence_of_universal_tensorBifunctor boolCat_presentable.2 hE.2 hμ hUniv
  obtain ⟨E', hEq', μ', hμ', hE', hUniv'⟩ :=
    exists_universal_tensorProduct.{0} boolCat_presentable isPresentableQuasicategory_spaces.{0}
  obtain ⟨e', hePres', heEquiv', _⟩ :=
    exists_rightUnit_equivalence_of_universal_tensorBifunctor boolCat_presentable.2 hE'.2 hμ' hUniv'
  exact ⟨⟨E, hEq, e, hE, hePres, heEquiv⟩, ⟨E', hEq', e', hE', hePres', heEquiv'⟩⟩

end

end HigherToposTheoryExamples.PresentableTensorProduct
