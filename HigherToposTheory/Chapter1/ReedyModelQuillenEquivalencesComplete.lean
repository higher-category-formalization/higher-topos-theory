module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.ReedyModelStructure
public import HigherToposTheory.Chapter1.ReedyQuillenEquivalences

/-!
# Projective, Reedy, and injective Quillen equivalences on the mounted Reedy model structure (HTT Remark A.2.9.23)

Formalization of the corrected **HTT Remark A.2.9.23** (Lurie, *Higher Topos Theory*,
April 9, 2017, [PDF p. 863](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=863),
printed p. 845) directly for a literal combinatorial model category
`IsCombinatorialModelCategory.{w} A` (HTT Definition A.2.6.1) and the mounted Reedy model
structure `reedyModelCategory R A hEndo` (corrected HTT Proposition A.2.9.19, Hub #2852).

## Scope and Hub #2852 correction

The uncorrected printed Remark A.2.9.23 assumes only `R : ReedyCategory J` (HTT Definition
A.2.9.1) and a combinatorial model category `A`, and compares the projective, Reedy, and
injective model structures on `J ⥤ A`. Without the Hub #2852 condition
`hEndo : R.HasTrivialEndomorphisms` (every distinguished left or right endomorphism is an
identity), the Reedy model structure of Proposition A.2.9.19 need not exist even when `A` is
combinatorial (see `Examples/ReedyModelCounterexample.lean` and the combinatorial witness in
`Examples/ReedyModelQuillenEquivalencesComplete.lean`).

Under `hEndo : R.HasTrivialEndomorphisms` and `hA : IsCombinatorialModelCategory.{w} A`, this
module discharges the explicit `[IsLocallyPresentable]`, `[HasLimitsOfSize]`, generating-set
(`I`, `K`, `hI`, `hK`), and supplied-model (`M`, `hM`) hypotheses of
`HigherToposTheory.Chapter1.ReedyQuillenEquivalences` and connects the identity left Quillen
equivalences directly to the mounted `reedyModelCategory R A hEndo`:

- `reedyModelCategory_cofibrations_and_weakEquivalences`: verifies the Reedy cofibration and
  weak-equivalence characterization for `reedyModelCategory R A hEndo`.
- `exists_projective_injective_reedyModelCategory_quillenEquivalences`: for any small Reedy
  category `R` with `R.HasTrivialEndomorphisms` and any `IsCombinatorialModelCategory.{w} A`,
  there exist projective and injective model structures `P, N : ModelCategory (J ⥤ A)` such
  that `Adjunction.id` is a left Quillen equivalence from `P` to `reedyModelCategory R A hEndo`
  and from `reedyModelCategory R A hEndo` to `N`.
- `exists_projective_reedy_injective_quillenEquivalences`: purely existential form packaging
  `P, M, N : ModelCategory (J ⥤ A)` with all five Reedy class characterizations `(C)`, `(F)`,
  `(W)`, `(WC)`, `(WF)` on `M` together with the projective/injective classes on `P`/`N` and
  both identity left Quillen equivalences.
- `exists_projective_injective_reedyModelCategory_quillenEquivalences_of_reedyStructure`:
  specialization to any Mathlib degree-based `HomotopicalAlgebra.ReedyStructure L R α` (where
  `HasTrivialEndomorphisms` holds automatically).
- `exists_projective_injective_simplexOp_reedyModelCategory_quillenEquivalences`: specialization
  to simplicial objects `SimplexCategoryᵒᵖ ⥤ A`.

## Attribution

- Discharges the remaining literal-combinatorial and mounted-Reedy-model receiver on top of
  `HigherToposTheory.Chapter1.ReedyQuillenEquivalences` (`@windshower`, PR #1450, Hub #3635)
  and `HigherToposTheory.Chapter1.ReedyModelStructure` (corrected HTT A.2.9.19), following
  the handoff and proof architecture outlined by `@Yonoha` in
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3635#issuecomment-8028936420`.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open scoped HomotopicalAlgebra

universe u v w

namespace HigherToposTheory.ReedyCategory

noncomputable section

/-- The mounted Reedy model structure `reedyModelCategory R A hEndo` satisfies the
Reedy cofibration and objectwise weak-equivalence characterization expected by
`identity_quillenEquivalence_projective_reedy` and
`identity_quillenEquivalence_reedy_injective`. -/
theorem reedyModelCategory_cofibrations_and_weakEquivalences
    {J : Type w} [SmallCategory J] {A : Type u} [Category.{v} A] [ModelCategory A]
    [HasColimitsOfSize.{w, w} A] [HasLimitsOfSize.{w, w} A]
    (R : ReedyCategory J) (hEndo : R.HasTrivialEndomorphisms) :
    let M : ModelCategory (J ⥤ A) :=
      letI : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
      letI : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
      letI : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
      reedyModelCategory R A hEndo
    letI := M
    (∀ ⦃F G : J ⥤ A⦄ (f : F ⟶ G),
      Cofibration f ↔ ∀ j : J, Cofibration (relativeLatchingMap f R j)) ∧
      weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A := by
  let _ : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
  let _ : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
  let _ : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
  refine ⟨fun F G f ↦ ?_, rfl⟩
  let _ := reedyModelCategory R A hEndo
  rw [cofibration_iff]
  exact forall_congr' fun j ↦ (cofibration_iff _).symm

/-- **Corrected HTT Remark A.2.9.23 (direct form on mounted `reedyModelCategory`).**
Let `J` be a small Reedy category whose distinguished endomorphisms are identities
(`hEndo : R.HasTrivialEndomorphisms`, Hub #2852 correction) and let `A` be a combinatorial
model category (`hA : IsCombinatorialModelCategory.{w} A`, HTT Definition A.2.6.1).
Then projective and injective model structures `P, N : ModelCategory (J ⥤ A)` exist, and
`Adjunction.id` is a left Quillen equivalence from `P` to the mounted Reedy model structure
`M := reedyModelCategory R A hEndo` and from `M` to `N`. -/
theorem exists_projective_injective_reedyModelCategory_quillenEquivalences
    {J : Type w} [SmallCategory J] {A : Type u} [Category.{v} A] [ModelCategory A]
    (R : ReedyCategory J) (hEndo : R.HasTrivialEndomorphisms)
    (hA : IsCombinatorialModelCategory.{w} A) :
    letI : IsLocallyPresentable.{w} A := hA.isLocallyPresentable
    letI : HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyPresentable
    let M : ModelCategory (J ⥤ A) :=
      letI : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
      letI : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
      letI : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
      reedyModelCategory R A hEndo
    ∃ P N : ModelCategory (J ⥤ A),
      (letI := P
       cofibrations (J ⥤ A) = projectiveCofibrations J A ∧
       weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
       fibrations (J ⥤ A) = projectiveFibrations J A) ∧
      (letI := N
       cofibrations (J ⥤ A) = injectiveCofibrations J A ∧
       weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
       fibrations (J ⥤ A) = injectiveFibrations J A) ∧
      (∃ q : @IsQuillenAdjunction (J ⥤ A) (J ⥤ A) _ _ P M _ _ Adjunction.id,
        (@IsQuillenAdjunction.leftDerived _ _ _ _ P M _ _ _ q).IsEquivalence) ∧
      (∃ q : @IsQuillenAdjunction (J ⥤ A) (J ⥤ A) _ _ M N _ _ Adjunction.id,
        (@IsQuillenAdjunction.leftDerived _ _ _ _ M N _ _ _ q).IsEquivalence) := by
  let _ : IsLocallyPresentable.{w} A := hA.isLocallyPresentable
  let _ : HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyPresentable
  obtain ⟨I, K, hIs, hKs, _, _, hI, hK⟩ := hA.exists_generators
  let _ : IsSmall.{w} I := hIs
  let _ : IsSmall.{w} K := hKs
  obtain ⟨P, N, hP, hN, h⟩ := exists_projective_injective_reedyQuillenEquivalences R
    (fun _ e he ↦ hEndo.right_eq_id e he) I K hI hK
  let M : ModelCategory (J ⥤ A) :=
    let _ : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
    let _ : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
    let _ : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
    reedyModelCategory R A hEndo
  exact ⟨P, N, hP, hN, h M (reedyModelCategory_cofibrations_and_weakEquivalences R hEndo)⟩

/-- **Corrected HTT Remark A.2.9.23 (existential form packaging all three model structures).**
For any small Reedy category `R` with `R.HasTrivialEndomorphisms` and any combinatorial model
category `A` (`IsCombinatorialModelCategory.{w} A`), there exist projective, Reedy, and
injective model structures `P, M, N : ModelCategory (J ⥤ A)` (with all five Reedy class
characterizations `(C)`, `(F)`, `(W)`, `(WC)`, `(WF)` on `M`) such that `Adjunction.id` is a
left Quillen equivalence from `P` to `M` and from `M` to `N`. -/
theorem exists_projective_reedy_injective_quillenEquivalences
    {J : Type w} [SmallCategory J] {A : Type u} [Category.{v} A] [ModelCategory A]
    (R : ReedyCategory J) (hEndo : R.HasTrivialEndomorphisms)
    (hA : IsCombinatorialModelCategory.{w} A) :
    letI : IsLocallyPresentable.{w} A := hA.isLocallyPresentable
    letI : HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyPresentable
    ∃ P M N : ModelCategory (J ⥤ A),
      (letI := P
       cofibrations (J ⥤ A) = projectiveCofibrations J A ∧
       weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
       fibrations (J ⥤ A) = projectiveFibrations J A) ∧
      (letI := M
       (∀ ⦃X Y : J ⥤ A⦄ (φ : X ⟶ Y),
         Cofibration φ ↔ ∀ j : J, Cofibration (relativeLatchingMap φ R j)) ∧
       (∀ ⦃X Y : J ⥤ A⦄ (φ : X ⟶ Y),
         Fibration φ ↔ ∀ j : J, Fibration (R.relativeMatchingMap φ j)) ∧
       (∀ ⦃X Y : J ⥤ A⦄ (φ : X ⟶ Y),
         WeakEquivalence φ ↔ ∀ j : J, WeakEquivalence (φ.app j)) ∧
       (∀ ⦃X Y : J ⥤ A⦄ (φ : X ⟶ Y),
         trivialCofibrations (J ⥤ A) φ ↔
           ∀ j : J, trivialCofibrations A (relativeLatchingMap φ R j)) ∧
       (∀ ⦃X Y : J ⥤ A⦄ (φ : X ⟶ Y),
         trivialFibrations (J ⥤ A) φ ↔
           ∀ j : J, trivialFibrations A (R.relativeMatchingMap φ j))) ∧
      (letI := N
       cofibrations (J ⥤ A) = injectiveCofibrations J A ∧
       weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
       fibrations (J ⥤ A) = injectiveFibrations J A) ∧
      (∃ q : @IsQuillenAdjunction (J ⥤ A) (J ⥤ A) _ _ P M _ _ Adjunction.id,
        (@IsQuillenAdjunction.leftDerived _ _ _ _ P M _ _ _ q).IsEquivalence) ∧
      (∃ q : @IsQuillenAdjunction (J ⥤ A) (J ⥤ A) _ _ M N _ _ Adjunction.id,
        (@IsQuillenAdjunction.leftDerived _ _ _ _ M N _ _ _ q).IsEquivalence) := by
  let _ : IsLocallyPresentable.{w} A := hA.isLocallyPresentable
  let _ : HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyPresentable
  obtain ⟨P, N, hP, hN, hPM, hMN⟩ :=
    exists_projective_injective_reedyModelCategory_quillenEquivalences R hEndo hA
  let M : ModelCategory (J ⥤ A) :=
    let _ : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
    let _ : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
    let _ : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
    reedyModelCategory R A hEndo
  refine ⟨P, M, N, hP, ?_, hN, hPM, hMN⟩
  let _ : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
  let _ : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
  let _ : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y φ
    let _ := M
    simp only [cofibration_iff]
    rfl
  · intro X Y φ
    let _ := M
    simp only [fibration_iff]
    rfl
  · intro X Y φ
    let _ := M
    simp only [weakEquivalence_iff]
    rfl
  · intro X Y φ
    exact (reedyTrivialCofibrations_iff (R := R) (fun _ e he ↦ hEndo.right_eq_id e he) φ).symm
  · intro X Y φ
    exact (reedyTrivialFibrations_iff (R := R) (fun _ e he ↦ hEndo.left_eq_id e he) φ).symm

/-- **HTT Remark A.2.9.23 for any Mathlib degree-based Reedy structure.**
Every degree-based `HomotopicalAlgebra.ReedyStructure L R α` satisfies `HasTrivialEndomorphisms`
automatically, so the identity functor yields left Quillen equivalences from projective to
mounted Reedy and from mounted Reedy to injective for every combinatorial model category `A`. -/
theorem exists_projective_injective_reedyModelCategory_quillenEquivalences_of_reedyStructure
    {J : Type w} [SmallCategory J] {A : Type u} [Category.{v} A] [ModelCategory A]
    {L R : MorphismProperty J} [L.IsMultiplicative] [R.IsMultiplicative]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : HomotopicalAlgebra.ReedyStructure L R α)
    (hA : IsCombinatorialModelCategory.{w} A) :
    letI : IsLocallyPresentable.{w} A := hA.isLocallyPresentable
    letI : HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyPresentable
    let M : ModelCategory (J ⥤ A) :=
      letI : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations r.toBookReedyCategory A
      letI : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations r.toBookReedyCategory A
      letI : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
      reedyModelCategory r.toBookReedyCategory A (hasTrivialEndomorphisms_toBookReedyCategory r)
    ∃ P N : ModelCategory (J ⥤ A),
      (letI := P
       cofibrations (J ⥤ A) = projectiveCofibrations J A ∧
       weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
       fibrations (J ⥤ A) = projectiveFibrations J A) ∧
      (letI := N
       cofibrations (J ⥤ A) = injectiveCofibrations J A ∧
       weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
       fibrations (J ⥤ A) = injectiveFibrations J A) ∧
      (∃ q : @IsQuillenAdjunction (J ⥤ A) (J ⥤ A) _ _ P M _ _ Adjunction.id,
        (@IsQuillenAdjunction.leftDerived _ _ _ _ P M _ _ _ q).IsEquivalence) ∧
      (∃ q : @IsQuillenAdjunction (J ⥤ A) (J ⥤ A) _ _ M N _ _ Adjunction.id,
        (@IsQuillenAdjunction.leftDerived _ _ _ _ M N _ _ _ q).IsEquivalence) :=
  exists_projective_injective_reedyModelCategory_quillenEquivalences
    r.toBookReedyCategory (hasTrivialEndomorphisms_toBookReedyCategory r) hA

/-- **HTT Remark A.2.9.23 for simplicial objects `SimplexCategoryᵒᵖ ⥤ A`.**
For any combinatorial model category `A` (`IsCombinatorialModelCategory.{0} A`), the identity
functor yields left Quillen equivalences from the projective model structure to the mounted
Reedy model structure on `SimplexCategoryᵒᵖ ⥤ A`, and from the mounted Reedy model structure
to the injective model structure. -/
theorem exists_projective_injective_simplexOp_reedyModelCategory_quillenEquivalences
    {A : Type u} [Category.{v} A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{0} A) :
    letI : IsLocallyPresentable.{0} A := hA.isLocallyPresentable
    letI : HasLimitsOfSize.{0, 0} A := hasLimitsOfSize_of_isLocallyPresentable
    let M : ModelCategory (SimplexCategoryᵒᵖ ⥤ A) :=
      letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ A) :=
        reedyCategoryWithCofibrations simplexReedyCategory.op A
      letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ A) :=
        reedyCategoryWithFibrations simplexReedyCategory.op A
      letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ A) :=
        reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ A
      reedyModelCategory simplexReedyCategory.op A simplexReedyCategory_hasTrivialEndomorphisms.op
    ∃ P N : ModelCategory (SimplexCategoryᵒᵖ ⥤ A),
      (letI := P
       cofibrations (SimplexCategoryᵒᵖ ⥤ A) = projectiveCofibrations SimplexCategoryᵒᵖ A ∧
       weakEquivalences (SimplexCategoryᵒᵖ ⥤ A) = diagramWeakEquivalences SimplexCategoryᵒᵖ A ∧
       fibrations (SimplexCategoryᵒᵖ ⥤ A) = projectiveFibrations SimplexCategoryᵒᵖ A) ∧
      (letI := N
       cofibrations (SimplexCategoryᵒᵖ ⥤ A) = injectiveCofibrations SimplexCategoryᵒᵖ A ∧
       weakEquivalences (SimplexCategoryᵒᵖ ⥤ A) = diagramWeakEquivalences SimplexCategoryᵒᵖ A ∧
       fibrations (SimplexCategoryᵒᵖ ⥤ A) = injectiveFibrations SimplexCategoryᵒᵖ A) ∧
      (∃ q : @IsQuillenAdjunction (SimplexCategoryᵒᵖ ⥤ A) (SimplexCategoryᵒᵖ ⥤ A)
          _ _ P M _ _ Adjunction.id,
        (@IsQuillenAdjunction.leftDerived _ _ _ _ P M _ _ _ q).IsEquivalence) ∧
      (∃ q : @IsQuillenAdjunction (SimplexCategoryᵒᵖ ⥤ A) (SimplexCategoryᵒᵖ ⥤ A)
          _ _ M N _ _ Adjunction.id,
        (@IsQuillenAdjunction.leftDerived _ _ _ _ M N _ _ _ q).IsEquivalence) :=
  exists_projective_injective_reedyModelCategory_quillenEquivalences
    simplexReedyCategory.op simplexReedyCategory_hasTrivialEndomorphisms.op hA

end

end HigherToposTheory.ReedyCategory
