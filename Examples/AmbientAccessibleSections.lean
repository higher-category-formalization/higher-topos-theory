module

import HigherToposTheory.Chapter5.AmbientAccessibleSections
import HigherToposTheory.Chapter5.PresheafPresentabilityUniversal
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

/-!
# Examples for HTT Corollary 5.4.7.17 at the universe of `Pr^R`

The presheaf ∞-category `𝒫(A) = PresheafAmbient.presheaves.{u, u + 2} A` of a small simplicial
set `A` is a presentable quasicategory in `SSet.{u + 2}`, the universe of `Pr^R`.

1. **HTT Lemma 5.4.7.2.** A `u`-small product of presheaf ∞-categories in `SSet.{u + 2}` is
   accessible.
2. **HTT Corollary 5.4.7.17.** For a `u`-small simplicial set `S` in `SSet.{u + 2}`, the
   projection `snd : 𝒫(A) × S ⟶ S` is a presentable fibration, and its ∞-category of sections is
   accessible.
3. **HTT Proposition 5.5.3.17**, which now holds outright at the universe of `Pr^R`: the same
   ∞-category of sections is presentable, and its Cartesian sections form a strongly reflective
   subcategory.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.PresentableSectionLocalization
open HigherToposTheory.CartesianSections
open scoped Simplicial

universe u

namespace HigherToposTheory.AmbientAccessibleSectionsExamples

noncomputable section

/-- The presheaf ∞-category `𝒫(A)` in `SSet.{u + 2}`. -/
abbrev presheaves (A : SSet.{u}) : SSet.{u + 2} := PresheafAmbient.presheaves.{u, u + 2} A

theorem isPresentable_presheaves (A : SSet.{u}) :
    IsPresentableQuasicategory.{u, u + 2} (presheaves A) :=
  PresheafPresentabilityUniversal.isPresentableQuasicategory_ambientPresheaves.{u, u + 2} A

/-- HTT Lemma 5.4.7.2 in `SSet.{u + 2}`: the product `𝒫(A) × 𝒫(B)`, indexed by a type in
`Type (u + 2)`, is accessible. -/
example (A B : SSet.{u}) :
    IsAccessibleQuasicategory.{u, u + 2}
      (∏ᶜ fun b : ULift.{u + 2} Bool ↦ if b.down then presheaves A else presheaves B) := by
  have : Small.{u} (ULift.{u + 2} Bool) :=
    small_of_injective (f := fun b : ULift.{u + 2} Bool ↦ ULift.up.{u} b.down)
      (fun a b h ↦ by cases a; cases b; simp at h; rw [h])
  refine AccessibleProducts.isAccessibleQuasicategory_pi_ambient.{u, u + 2} fun ⟨b⟩ ↦ ?_
  cases b
  · exact (isPresentable_presheaves B).1
  · exact (isPresentable_presheaves A).1

private theorem isPullback_snd {C S : SSet.{u + 2}} :
    IsPullback (fst C S) (snd C S) (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.from _) :=
  IsPullback.of_is_product' (tensorProductIsBinaryProduct C S) stdSimplex.isTerminalObj₀

private def productFiberIso (C S : SSet.{u + 2}) (s : S _⦋0⦌) :
    pullback (snd C S) (SSet.const (X := (Δ[0] : SSet.{u + 2})) s) ≅ C where
  hom := pullback.fst _ _ ≫ fst C S
  inv := pullback.lift (lift (𝟙 C) (SSet.const s)) (stdSimplex.isTerminalObj₀.from _)
    (by rw [lift_snd, SSet.comp_const])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [Category.assoc, lift_snd, SSet.comp_const, Category.id_comp, pullback.condition,
          SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    rw [pullback.lift_fst_assoc, lift_fst]

/-- For a presentable quasicategory `C` in `SSet.{u + 2}` and any `S`, the projection
`snd : C × S ⟶ S` is a presentable fibration: it is Cartesian and coCartesian, being a base change
of `C ⟶ Δ⁰`, and each fiber is isomorphic to `C`. -/
theorem isPresentableFibration_snd {C : SSet.{u + 2}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 2} C) (S : SSet.{u + 2}) :
    IsPresentableFibration.{u, u + 2} (snd C S) where
  isCartesian := isCartesianFibration_of_isPullback isPullback_snd
    (MarkedSSet.isCartesianFibration_toPoint C)
  isCocartesian := by
    let : C.op.Quasicategory := quasicategory_op
    have hOpPb : IsPullback (SSet.opFunctor.map (fst C S)) (SSet.opFunctor.map (snd C S))
        (stdSimplex.isTerminalObj₀.from C.op) (stdSimplex.isTerminalObj₀.from S.op) := by
      refine ((isPullback_snd (C := C) (S := S)).map SSet.opEquivalence.functor).of_iso
        (Iso.refl _) (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌)
        (by ext d x; rfl) (by ext d x; rfl)
        (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    exact isCartesianFibration_of_isPullback hOpPb (MarkedSSet.isCartesianFibration_toPoint C.op)
  fiberPresentable := fun s ↦ by
    let : (pullback (snd C S) (SSet.const (X := (Δ[0] : SSet.{u + 2})) s)).Quasicategory :=
      quasicategory_strictFiber_of_isCartesianFibration (isCartesianFibration_of_isPullback
        isPullback_snd (MarkedSSet.isCartesianFibration_toPoint C)) s
    exact hC.of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (productFiberIso C S s).inv)

/-- HTT Corollary 5.4.7.17 in `SSet.{u + 2}`: the ∞-category of sections of the presentable
fibration `𝒫(A) × S ⟶ S` over a `u`-small simplicial set `S` is accessible. -/
example (A : SSet.{u}) (S : SSet.{u + 2}) (hS : FunctorToTypes.Small.{u} S) :
    IsAccessibleQuasicategory.{u, u + 2} (sectionSpace (snd (presheaves A) S) (𝟙 S)) := by
  have hC := isPresentable_presheaves A
  let : (presheaves A).Quasicategory := hC.1.2.choose_spec.1.quasicategory
  have hp := isPresentableFibration_snd hC S
  exact ambientAccessibleSectionsStatement.{u, u + 2} _ hS hp.isCocartesian
    (fun s ↦ (hp.fiberPresentable s).1)
    (fun e _ hF ↦ isAccessibleFunctorInAmbient_of_isAssociatedLeft hp.isCartesian e hF)

/-- HTT Proposition 5.5.3.17 in `SSet.{u + 2}`, with no hypotheses left: the ∞-category of
sections of `𝒫(A) × S ⟶ S` is presentable and its Cartesian sections form a strongly reflective
subcategory. -/
example (A : SSet.{u}) (S : SSet.{u + 2}) (hS : FunctorToTypes.Small.{u} S) :
    IsPresentableQuasicategory.{u, u + 2} (sectionSpace (snd (presheaves A) S) (𝟙 S)) ∧
      IsStronglyReflectiveSubcategory.{u, u + 2}
        (cartesianSectionsProperty (snd (presheaves A) S)) := by
  have hC := isPresentable_presheaves A
  let : (presheaves A).Quasicategory := hC.1.2.choose_spec.1.quasicategory
  exact sectionPresentability _ (isPresentableFibration_snd hC S) hS

end

end HigherToposTheory.AmbientAccessibleSectionsExamples
