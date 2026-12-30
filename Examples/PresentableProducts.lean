module

import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.PresentableProducts
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.AccessibleDiagramCategories

/-!
# Examples: small products of presentable quasicategories

The factors vary with the index: the `n`-th factor is the quasicategory of presheaves of spaces
on the standard simplex `Δ[n]`. Products indexed by `Bool` mix different presentable
quasicategories, and the empty product is presentable. A walking arrow moves in both factors of a
product in `SSet.{2}` with smallness fixed at `0`.
-/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

noncomputable section

/-- The factors of the moving family: presheaves of spaces on `Δ[n]`. -/
abbrev simplexPresheaves (n : ℕ) : SSet.{1} := printedPresheaves (Δ[n] : SSet.{0})

/-- An infinite product of pairwise different presentable quasicategories is presentable. -/
example : IsPresentableQuasicategory.{0, 1} (∏ᶜ simplexPresheaves) :=
  isPresentableQuasicategory_pi fun n ↦ isPresentableQuasicategory_printedPresheaves Δ[n]

/-- A small diagram in the moving product has a colimit, and each projection of the colimit cone
is a colimit in the corresponding factor. -/
example {K : SSet.{1}} [FunctorToTypes.Small.{0} K] (p : K ⟶ ∏ᶜ simplexPresheaves) :
    ∃ c : simplicialRightCone K ⟶ ∏ᶜ simplexPresheaves,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
        ∀ n, IsColimitDiagram (c ≫ Pi.π simplexPresheaves n) :=
  exists_colimitDiagram_pi_of_smallIndex p fun n ↦
    (isPresentableQuasicategory_printedPresheaves Δ[n]).2 (p ≫ Pi.π simplexPresheaves n)

/-- Spaces times presheaves on `Δ[1]`, as a product indexed by `Bool`. -/
abbrev spacesOrPresheaves (b : Bool) : SSet.{1} :=
  if b then spaces.{0} else printedPresheaves (Δ[1] : SSet.{0})

/-- A product of two different presentable quasicategories is presentable. -/
example : IsPresentableQuasicategory.{0, 1} (∏ᶜ spacesOrPresheaves) :=
  isPresentableQuasicategory_pi fun b ↦ by
    cases b
    · exact isPresentableQuasicategory_printedPresheaves _
    · exact isPresentableQuasicategory_spaces

/-- The empty product, the point, is presentable. -/
example (C : PEmpty.{1} → SSet.{1}) : IsPresentableQuasicategory.{0, 1} (∏ᶜ C) :=
  isPresentableQuasicategory_pi fun a ↦ a.elim

/-- Each factor is accessible in the literal `Ind_κ` sense of Definition 5.4.2.1. -/
theorem isIndAccessible_simplexPresheaves (n : ℕ) : IsIndAccessible.{0} (simplexPresheaves n) := by
  obtain ⟨-, κ, hκ⟩ := (isPresentableQuasicategory_printedPresheaves (Δ[n] : SSet.{0})).1
  exact ⟨κ, hκ.1.isRegular, hκ.exists_categoricalEquivalence_indObjects⟩

/-- The moving product, with accessibility in the literal `Ind_κ` sense of Definition 5.4.2.1. -/
example : IsIndAccessible.{0} (∏ᶜ simplexPresheaves) ∧
    PresheafAmbient.AdmitsSmallColimits.{0, 1} (∏ᶜ simplexPresheaves) :=
  IsIndAccessible.pi_admitsSmallColimits isIndAccessible_simplexPresheaves fun n ↦
    (isPresentableQuasicategory_printedPresheaves Δ[n]).2

/-- The powerset lattices on one and two points, placed in the common ambient universe. -/
private abbrev ambientPoset (b : Bool) := ULift.{2} (ULift.{1} (Set (Fin (b.toNat + 1))))

private abbrev ambientFactor (b : Bool) : SSet.{2} := nerve (ambientPoset b)

private theorem ambientFactor_presentable (b : Bool) :
    IsPresentableQuasicategory.{0, 2} (ambientFactor b) := by
  let P := ULift.{1} (Set (Fin (b.toNat + 1)))
  have hP : IsPresentableQuasicategory.{0, 1} (nerve P) :=
    (isPresentableQuasicategory_nerve_ulift_iff_isLUB (A := Set (Fin (b.toNat + 1)))).2
      fun s ↦ ⟨sSup s, isLUB_sSup s⟩
  let e := EndpointChain.posetNerveULiftIso P
  let := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff (nerve P)).2 inferInstance
  exact ((IsPresentableQuasicategory.ulift_iff.{0, 1} (nerve P)).2 hP).of_categoricalEquivalences
    (categoricalEquivalences.of_isIso e.hom)

private def ambientCoordinate (b : Bool) : (Δ[1] : SSet.{2}) ⟶ ambientFactor b :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : ambientPoset b) ≤ ⊤)))

private def ambientDiagram : (Δ[1] : SSet.{2}) ⟶ ∏ᶜ ambientFactor := Pi.lift ambientCoordinate

private theorem ambientCoordinate_moves (b : Bool) :
    (ambientFactor b).δ 1 (SSet.yonedaEquiv (ambientCoordinate b)) ≠
      (ambientFactor b).δ 0 (SSet.yonedaEquiv (ambientCoordinate b)) := by
  let e : (ambientFactor b) _⦋1⦌ :=
    ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : ambientPoset b) ≤ ⊤))
  have he : SSet.yonedaEquiv (X := ambientFactor b) (ambientCoordinate b) = e :=
    Equiv.apply_symm_apply (SSet.yonedaEquiv (X := ambientFactor b)) e
  rw [he]
  intro h
  have h' := congrArg (fun x : ComposableArrows (ambientPoset b) 0 ↦ (nerveEquiv x).down.down) h
  change (∅ : Set (Fin (b.toNat + 1))) = Set.univ at h'
  exact Set.empty_ne_univ h'

example : IsPresentableQuasicategory.{0, 2} (∏ᶜ ambientFactor) :=
  isPresentableQuasicategory_pi_ambient.{0, 2} ambientFactor_presentable

/-- The colimit cone projects to cones over the actual moving arrow in each supplied factor. -/
example : ∃ c : simplicialRightCone (Δ[1] : SSet.{2}) ⟶ ∏ᶜ ambientFactor,
    simplicialRightConeDiagram.app _ ≫ c = ambientDiagram ∧ IsColimitDiagram c ∧
      ∀ b, let p := simplicialRightConeDiagram.app _ ≫ (c ≫ Pi.π ambientFactor b)
        p = ambientCoordinate b ∧ IsColimitDiagram (c ≫ Pi.π ambientFactor b) ∧
          (ambientFactor b).δ 1 (SSet.yonedaEquiv p) ≠
            (ambientFactor b).δ 0 (SSet.yonedaEquiv p) := by
  let : FunctorToTypes.Small.{0} (Δ[1] : SSet.{2}) := fun d ↦ by
    let : Finite ((Δ[1] : SSet.{2}).obj d) := Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  let : ∀ b, (ambientFactor b).Quasicategory := fun b ↦
    inferInstanceAs (nerve (ambientPoset b)).Quasicategory
  obtain ⟨c, hc, hcol, hπ⟩ := exists_colimitDiagram_pi_of_smallIndex_ambient.{0, 2}
    ambientDiagram fun b ↦ (ambientFactor_presentable b).2 (ambientDiagram ≫ Pi.π ambientFactor b)
  refine ⟨c, hc, hcol, fun b ↦ ?_⟩
  have hp : simplicialRightConeDiagram.app _ ≫ (c ≫ Pi.π ambientFactor b) = ambientCoordinate b := by
    rw [← Category.assoc, hc, ambientDiagram, Pi.lift_comp_π]
  exact ⟨hp, hπ b, hp.symm ▸ ambientCoordinate_moves b⟩
