module

public import HigherToposTheory.Chapter5.AccessibleCoproducts
public import HigherToposTheory.Chapter6.LiteralAccessibility

/-!
# Literal `Ind_κ` accessibility of small coproducts of ∞-categories (HTT Lemma 5.4.7.1)

This module proves [HTT Lemma 5.4.7.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=467)
(April 9, 2017, printed p. 449) in the literal `Ind_κ`-presentation form of
[HTT Definition 5.4.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441)
(`IsIndAccessible`, `IsIndKappaAccessible`, and `AccessibleFunctorsDefinition.IsAccessible`):

Let `{C_α}_{α ∈ A}` be a family of ∞-categories in `SSet.{u + 1}` indexed by a `u`-small set `A`
(possibly empty), and let `∐ C` be their coproduct. Then `∐ C` is accessible if and only if each
`C α` is accessible.

It combines `isAccessibleQuasicategory_sigmaObj_iff` and
`isKappaAccessibleQuasicategory_sigmaObj_iff` from `Chapter5/AccessibleCoproducts` with the
equivalences `isIndAccessible_iff` and `isIndKappaAccessible_iff` from
`Chapter6/LiteralAccessibility`.

## Main statements

* `isIndAccessible_sigmaObj_iff`: HTT Lemma 5.4.7.1 for a `u`-small index type `A : Type u` and
  literal accessibility `IsIndAccessible` (allowing arbitrary varying regular cardinals `κ_α`
  across summands, and including empty `A`).
* `isIndKappaAccessible_sigmaObj_iff`: fixed-cardinal form of HTT Lemma 5.4.7.1 for a `u`-small
  regular cardinal `κ` and `IsIndKappaAccessible`.
* `isIndAccessible_empty`, `isIndKappaAccessible_empty`: empty-index specializations.
* `isIndAccessible_sigmaObj_of_smallIndex_iff`,
  `isIndKappaAccessible_sigmaObj_of_smallIndex_iff`: variants indexed by `I : Type (u + 1)` with
  `Small.{u} I`.
* `AccessibleFunctorsDefinition.isAccessible_sigmaObj_iff`,
  `AccessibleFunctorsDefinition.isKappaAccessible_sigmaObj_iff`: equivalent forms in the
  predicates of `Chapter5/AccessibleFunctorsDefinition`.
-/

public section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory

noncomputable section

/-- Fixed-cardinal form of **HTT Lemma 5.4.7.1** in the literal `Ind_κ`-presentation sense of
HTT Definition 5.4.2.1: for any `u`-small regular cardinal `κ`, any `u`-small index type
`A : Type u` (possibly empty), and any family `C : A → SSet.{u + 1}` of quasicategories, `∐ C`
is `κ`-accessible if and only if each `C α` is `κ`-accessible. -/
theorem isIndKappaAccessible_sigmaObj_iff {A : Type u} (C : A → SSet.{u + 1})
    [∀ α : A, (C α).Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsIndKappaAccessible.{u} (∐ C) κ ↔ ∀ α : A, IsIndKappaAccessible.{u} (C α) κ := by
  let : (∐ C).Quasicategory := quasicategory_sigmaObj.{u, u + 1} C
  rw [isIndKappaAccessible_iff, isKappaAccessibleQuasicategory_sigmaObj_iff.{u, u + 1} C hκ]
  exact forall_congr' fun _ ↦ isIndKappaAccessible_iff.symm

/-- **HTT Lemma 5.4.7.1** (literal `Ind_κ`-presentation form of HTT Definition 5.4.2.1).
Let `{C_α}_{α ∈ A}` be a family of ∞-categories in `SSet.{u + 1}` indexed by a `u`-small set
`A : Type u` (possibly empty), and let `∐ C` be their coproduct. Then `∐ C` is accessible if and
only if each `C α` is accessible.

In the reverse direction, the accessibility cardinals `κ_α` may vary arbitrarily across `α : A`;
they are raised to a common regular cardinal via `isAccessibleQuasicategory_sigmaObj_iff` and
transferred to `Ind_τ`-presentations via `isIndAccessible_iff`. -/
theorem isIndAccessible_sigmaObj_iff {A : Type u} (C : A → SSet.{u + 1})
    [∀ α : A, (C α).Quasicategory] :
    IsIndAccessible.{u} (∐ C) ↔ ∀ α : A, IsIndAccessible.{u} (C α) := by
  let : (∐ C).Quasicategory := quasicategory_sigmaObj.{u, u + 1} C
  rw [isIndAccessible_iff, isAccessibleQuasicategory_sigmaObj_iff.{u, u + 1} C]
  exact forall_congr' fun _ ↦ isIndAccessible_iff.symm

/-- Empty-index specialization of **HTT Lemma 5.4.7.1** (fixed regular cardinal): an empty
coproduct of quasicategories in `SSet.{u + 1}` is `κ`-accessible in the literal `Ind_κ` sense for
every `u`-small regular cardinal `κ`. -/
theorem isIndKappaAccessible_empty {A : Type u} [IsEmpty A] (C : A → SSet.{u + 1})
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsIndKappaAccessible.{u} (∐ C) κ := by
  let : ∀ α : A, (C α).Quasicategory := fun α ↦ IsEmpty.elim ‹IsEmpty A› α
  exact (isIndKappaAccessible_sigmaObj_iff C hκ).2 (fun α ↦ IsEmpty.elim ‹IsEmpty A› α)

/-- Empty-index specialization of **HTT Lemma 5.4.7.1**: an empty coproduct of quasicategories in
`SSet.{u + 1}` is accessible in the literal `Ind_κ` sense of HTT Definition 5.4.2.1. -/
theorem isIndAccessible_empty {A : Type u} [IsEmpty A] (C : A → SSet.{u + 1}) :
    IsIndAccessible.{u} (∐ C) := by
  let : ∀ α : A, (C α).Quasicategory := fun α ↦ IsEmpty.elim ‹IsEmpty A› α
  exact (isIndAccessible_sigmaObj_iff C).2 (fun α ↦ IsEmpty.elim ‹IsEmpty A› α)

private def sigmaSmallIndexIso {I : Type (u + 1)} [Small.{u} I] (C : I → SSet.{u + 1}) :
    (∐ C) ≅ ∐ fun a : Shrink.{u} I ↦ C ((equivShrink.{u} I).symm a) where
  hom := Sigma.desc fun i ↦
    eqToHom (congrArg C ((equivShrink.{u} I).symm_apply_apply i).symm) ≫
      Sigma.ι (fun a : Shrink.{u} I ↦ C ((equivShrink.{u} I).symm a)) (equivShrink.{u} I i)
  inv := Sigma.desc fun a ↦ Sigma.ι C ((equivShrink.{u} I).symm a)
  hom_inv_id := by
    apply Sigma.hom_ext
    intro i
    simp
  inv_hom_id := by
    apply Sigma.hom_ext
    intro a
    simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.comp_id]
    have h : ∀ {x y : Shrink.{u} I} (hxy : y = x)
        (hC : C ((equivShrink.{u} I).symm x) = C ((equivShrink.{u} I).symm y)),
        eqToHom hC ≫ Sigma.ι (fun z : Shrink.{u} I ↦ C ((equivShrink.{u} I).symm z)) y =
          Sigma.ι (fun z : Shrink.{u} I ↦ C ((equivShrink.{u} I).symm z)) x := by
      rintro x _ rfl hC
      simp
    exact h ((equivShrink.{u} I).apply_symm_apply a) _

private theorem isIndKappaAccessible_iff_of_iso {X Y : SSet.{u + 1}} (e : X ≅ Y)
    {κ : Cardinal.{u}} :
    IsIndKappaAccessible.{u} X κ ↔ IsIndKappaAccessible.{u} Y κ := by
  constructor
  · rintro ⟨hκ, C₀, hC₀, f, hf⟩
    exact ⟨hκ, C₀, hC₀, f ≫ e.hom,
      SSet.categoricalEquivalences.comp_mem _ _ hf (SSet.categoricalEquivalences.of_isIso e.hom)⟩
  · rintro ⟨hκ, C₀, hC₀, f, hf⟩
    exact ⟨hκ, C₀, hC₀, f ≫ e.inv,
      SSet.categoricalEquivalences.comp_mem _ _ hf (SSet.categoricalEquivalences.of_isIso e.inv)⟩

/-- Fixed-cardinal form of **HTT Lemma 5.4.7.1** for a `u`-small index type `I : Type (u + 1)`. -/
theorem isIndKappaAccessible_sigmaObj_of_smallIndex_iff {I : Type (u + 1)} [Small.{u} I]
    (C : I → SSet.{u + 1}) [∀ i : I, (C i).Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsIndKappaAccessible.{u} (∐ C) κ ↔ ∀ i : I, IsIndKappaAccessible.{u} (C i) κ := by
  rw [isIndKappaAccessible_iff_of_iso (sigmaSmallIndexIso C),
    isIndKappaAccessible_sigmaObj_iff _ hκ]
  exact ⟨fun h i ↦ by simpa using h (equivShrink.{u} I i), fun h a ↦ h _⟩

/-- **HTT Lemma 5.4.7.1** for a `u`-small index type `I : Type (u + 1)`. -/
theorem isIndAccessible_sigmaObj_of_smallIndex_iff {I : Type (u + 1)} [Small.{u} I]
    (C : I → SSet.{u + 1}) [∀ i : I, (C i).Quasicategory] :
    IsIndAccessible.{u} (∐ C) ↔ ∀ i : I, IsIndAccessible.{u} (C i) := by
  rw [show IsIndAccessible.{u} (∐ C) ↔
      IsIndAccessible.{u} (∐ fun a : Shrink.{u} I ↦ C ((equivShrink.{u} I).symm a)) from
    exists_congr fun _ ↦ isIndKappaAccessible_iff_of_iso (sigmaSmallIndexIso C)]
  rw [isIndAccessible_sigmaObj_iff]
  exact ⟨fun h i ↦ by simpa using h (equivShrink.{u} I i), fun h a ↦ h _⟩

/-- Fixed-cardinal form of **HTT Lemma 5.4.7.1** in the predicate
`AccessibleFunctorsDefinition.IsKappaAccessible`. -/
theorem AccessibleFunctorsDefinition.isKappaAccessible_sigmaObj_iff {A : Type u}
    (C : A → SSet.{u + 1}) [∀ α : A, (C α).Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    AccessibleFunctorsDefinition.IsKappaAccessible.{u, u} (∐ C) κ ↔
      ∀ α : A, AccessibleFunctorsDefinition.IsKappaAccessible.{u, u} (C α) κ := by
  let : (∐ C).Quasicategory := quasicategory_sigmaObj.{u, u + 1} C
  rw [AccessibleFunctorsDefinition.isKappaAccessible_iff_isIndKappaAccessible,
    and_iff_right ‹(∐ C).Quasicategory›, isIndKappaAccessible_sigmaObj_iff C hκ]
  refine forall_congr' fun α ↦ ?_
  rw [AccessibleFunctorsDefinition.isKappaAccessible_iff_isIndKappaAccessible,
    and_iff_right (‹∀ α, (C α).Quasicategory› α)]

/-- **HTT Lemma 5.4.7.1** in the predicate `AccessibleFunctorsDefinition.IsAccessible`. -/
theorem AccessibleFunctorsDefinition.isAccessible_sigmaObj_iff {A : Type u}
    (C : A → SSet.{u + 1}) [∀ α : A, (C α).Quasicategory] :
    AccessibleFunctorsDefinition.IsAccessible.{u} (∐ C) ↔
      ∀ α : A, AccessibleFunctorsDefinition.IsAccessible.{u} (C α) := by
  let : (∐ C).Quasicategory := quasicategory_sigmaObj.{u, u + 1} C
  rw [AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible,
    isIndAccessible_sigmaObj_iff C]
  exact forall_congr' fun _ ↦ AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.symm

end

end HigherToposTheory
