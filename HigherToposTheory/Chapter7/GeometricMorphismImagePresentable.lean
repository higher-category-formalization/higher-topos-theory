module

public import HigherToposTheory.Chapter6.GeometricMorphismImageFactorization
public import HigherToposTheory.Chapter6.PresentableFullSubcategories
public import HigherToposTheory.Chapter7.KappaFilteredColimitPullbacks

import HigherToposTheory.Chapter1.AccessibleSubcategoryCriterion
import HigherToposTheory.Chapter5.IndNCategories
import HigherToposTheory.Chapter6.CompactSubobjectStability
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.ToposFilteredColimits

/-!
# The image of a geometric morphism is presentable

Let `f : X ⟶ Z` be a geometric morphism of ∞-topoi. Its image `Y ⊆ X` is the smallest full
subcategory which contains `f^* Z` and is stable under small colimits and finite limits. This file
proves the main step of [HTT Proposition
6.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=653):

* `GeometricMorphism.isPresentableQuasicategory_image`: `Y` is presentable.
* `GeometricMorphism.exists_imageObjects_eq_kappaFilteredColimitObjects`: more precisely, there is
  a regular cardinal `τ` and a small family of objects of `Y` which are `τ`-compact in `X`, such
  that `Y` consists of the `τ`-filtered colimits of objects of this family.

Presentability is `IsPresentableQuasicategory`: local smallness, small colimits, and generation by
a small full subcategory of `κ`-compact objects under `κ`-filtered colimits, which is the form (3)
of accessibility in [HTT Proposition
5.4.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441).

## The proof

The cardinal `τ` is chosen in
`IsKappaAccessibleQuasicategory.exists_compact_family_and_finiteLimits`: `X` is `τ`-accessible, its
`τ`-compact objects are stable under finite limits, and `f^*` sends a small set of generators of
`Z` to `τ`-compact objects. Let `Y₀` be the class of the objects of `Y` which are `τ`-compact in
`X`, and let `Y'` be the class of the `τ`-filtered colimits of objects of `Y₀`. Then `Y' ⊆ Y`. As
in the source, `Y'` is stable under small colimits, contains `f^* Z`, and is stable under finite
limits, since filtered colimits in `X` are left exact. So `Y' = Y`.

The source describes `Y'` as `Ind_τ(Y₀)` with [HTT Propositions 5.3.5.10 and
5.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=424). This is not needed here: `Y'`
is defined as a class of objects of `X`.

What remains of the proposition is that `Y` is an ∞-topos in the sense of `IsInfinityTopos`. The
source deduces this from the presentability of `Y` with Giraud's axioms ([HTT Theorem
6.1.0.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547)). See
`GeometricMorphism.exists_factorization_of_isInfinityTopos` for the factorization of `f`.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Let `X` be an accessible ∞-category and let `s` be a small family of objects of `X`. There is an
uncountable regular cardinal `τ` such that `X` is `τ`-accessible, every object of the family is
`τ`-compact, and the `τ`-compact objects are stable under finite limits. -/
theorem IsKappaAccessibleQuasicategory.exists_compact_family_and_finiteLimits {X : SSet.{u + 1}}
    {κ : Cardinal.{u}} (hX : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    {I : Type (u + 1)} [Small.{u} I] (s : I → X _⦋0⦌) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ Cardinal.aleph0 < τ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ ∧
      (∀ i, IsKappaCompactObject.{u + 1, u, u} τ (s i)) ∧
      ∀ {K : SSet.{u + 1}} [K.Finite] (c : simplicialLeftCone K ⟶ X), IsLimitDiagram c →
        (∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
          ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) →
        IsKappaCompactObject.{u + 1, u, u} τ (c.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
  have hX' := hX
  obtain ⟨hcol, B, _, hBs, f, hf, hcomp, hgen⟩ := hX'
  have := hcol.quasicategory
  obtain ⟨σ, -, -, hBσ⟩ := exists_isKappaSmall_of_small B
  choose ρ hρ using fun i ↦ hX.exists_compact_rank (s i)
  let ρ' : Cardinal.{u} := ⨆ j : Shrink.{u} I, ρ ((equivShrink.{u} I).symm j)
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max κ (max σ ρ'))
  let τ : Cardinal.{u} := Order.succ (2 ^ μ)
  have hμ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hμτ : μ < τ := (Cardinal.cantor μ).trans (Order.lt_succ _)
  have hκμ : κ ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hσμ : σ ≤ μ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hρμ : ρ' ≤ μ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hτ : τ.IsRegular := Cardinal.isRegular_succ (hμ.trans (Cardinal.cantor μ).le)
  have hκτ : HasSharpCardinalBound κ τ := hasSharpCardinalBound_succ_two_pow hκμ hμ
  have hτ₀ : Cardinal.aleph0 < τ := hμ.trans_lt hμτ
  refine ⟨τ, hτ, hτ₀, hX.of_hasSharpCardinalBound hτ hκτ, fun i ↦ ?_, fun {K} _ c hc hK ↦
    IsKappaCompactObject.of_isLimitDiagram_finite hcol hτ hτ₀ hκτ
      (lt_of_lt_of_le hBσ (Cardinal.lift_le.2 (hσμ.trans hμτ.le))) f hf hcomp hgen c hc hK⟩
  have h : ρ i ≤ ρ' := by
    have h := le_ciSup (f := fun j : Shrink.{u} I ↦ ρ ((equivShrink.{u} I).symm j))
      Cardinal.bddAbove_of_small (equivShrink.{u} I i)
    rwa [Equiv.symm_apply_apply] at h
  exact (hρ i).2.2.of_le hτ (h.trans (hρμ.trans hμτ.le))

namespace GeometricMorphism

variable {X Z : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Z)

/-- There are a regular cardinal `τ` and a fully faithful functor `g : B ⟶ X` from a small
∞-category with values in the `τ`-compact objects of the image of `f`, such that the image consists
of the `τ`-filtered colimits of values of `g`. -/
theorem exists_imageObjects_eq_kappaFilteredColimitObjects :
    ∃ (τ : Cardinal.{u}) (_ : τ.IsRegular) (B : SSet.{u + 1}) (_ : B.Quasicategory)
      (_ : FunctorToTypes.Small.{u} B) (g : B ⟶ X), SimplicialMap.IsFullyFaithful g ∧
        (∀ b : B _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ (g.app (op ⦋0⦌) b)) ∧
        f.imageObjects = kappaFilteredColimitObjects.{u} g τ := by
  have := f.sourceTopos.quasicategory_ambient
  have hC : AdmitsSmallColimits.{u} X := f.sourceTopos.admitsSmallColimits
  have hstable : IsStableUnderSmallColimits.{u} f.imageObjects :=
    f.isStableUnderSmallColimits_imageObjects
  obtain ⟨⟨hloc, κ, hX⟩, -⟩ := f.sourceTopos.isPresentableQuasicategory
  obtain ⟨⟨-, κ', -, B', _, hB', g', -, -, hgen⟩, -⟩ := f.targetTopos.isPresentableQuasicategory
  have : Small.{u} (B' _⦋0⦌) := hB' (op ⦋0⦌)
  obtain ⟨τ, hτ, hτ₀, hXτ, hB'τ, hfin⟩ := hX.exists_compact_family_and_finiteLimits
    ((g' ≫ f.inverseImage).app (op ⦋0⦌))
  -- the `τ`-compact objects of the image
  obtain ⟨I, r, hr, hrep⟩ := small_compactIsoClasses hXτ
  obtain ⟨B, _, hB, g, hg, hgS⟩ := hloc.exists_isFullyFaithful_essentialImageProperty
    (Set.range fun i : { i : I // f.imageObjects (HomotopyCategory.mk (r i)) } ↦ r i)
  have hgx (x : X _⦋0⦌) : essentialImageProperty g (HomotopyCategory.mk x) ↔
      IsKappaCompactObject.{u + 1, u, u} τ x ∧ f.imageObjects (HomotopyCategory.mk x) := by
    rw [hgS]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, ⟨e⟩⟩
      exact ⟨(hr i).of_iso e, f.imageObjects.prop_of_iso e i.2⟩
    · rintro ⟨h, hx⟩
      obtain ⟨i, ⟨e⟩⟩ := hrep x h
      exact ⟨_, ⟨⟨i, f.imageObjects.prop_of_iso e hx⟩, rfl⟩, ⟨e.symm⟩⟩
  have hgb (b : B _⦋0⦌) := (hgx (g.app (op ⦋0⦌) b)).1 ⟨HomotopyCategory.mk b, ⟨Iso.refl _⟩⟩
  have hsmall : ∀ ⦃V : SSet.{u + 1}⦄, LeanFormalizations.Quasicategories.IsKappaSmall V τ →
      ∀ c : simplicialRightCone V ⟶ X, IsColimitDiagram c →
        (∀ k : V _⦋0⦌, essentialImageProperty g (HomotopyCategory.mk
          ((simplicialRightConeDiagram.app V ≫ c).app (op ⦋0⦌) k))) →
        essentialImageProperty g (HomotopyCategory.mk (colimitConeApex c)) := fun V hV c hc hk ↦ by
    have := small_of_isKappaSmall hτ hV
    exact (hgx _).2 ⟨IsKappaCompactObject.of_isColimitDiagram_smallCardinal hXτ.1 hV c hc
      fun k ↦ ((hgx _).1 (hk k)).1,
      isStableUnderSmallColimits_iff.1 hstable c hc fun k ↦ ((hgx _).1 (hk k)).2⟩
  have hfin' : IsStableUnderFiniteLimits (essentialImageProperty g) := fun K _ c hc hk ↦
    (hgx _).2 ⟨hfin c hc fun k ↦ ((hgx _).1 (hk k)).1,
      f.isStableUnderFiniteLimits_imageObjects c hc fun k ↦ ((hgx _).1 (hk k)).2⟩
  have hclass : IsStableUnderSmallColimits.{u} (kappaFilteredColimitObjects.{u} g τ) :=
    isStableUnderSmallColimits_kappaFilteredColimitObjects.{u, u + 1, u} hC hτ hg
      (fun b ↦ (hgb b).1) hsmall
  refine ⟨τ, hτ, B, inferInstance, hB, g, hg, fun b ↦ (hgb b).1, le_antisymm
    (imageObjects_le (fun z ↦ ?_) hclass ?_) ?_⟩
  · obtain ⟨K, hK, -, d, c, hd, hc, ⟨i⟩⟩ := hgen z
    refine kappaFilteredColimitObjects_of_iso
      ((mapHomotopyCategory f.inverseImage).mapIso i) ?_
    refine isStableUnderSmallColimits_iff.1 hclass (c ≫ f.inverseImage)
      (f.preservesSmallColimits_inverseImage c hc) fun k ↦ ?_
    have hk : (simplicialRightConeDiagram.app K ≫ c ≫ f.inverseImage).app (op ⦋0⦌) k =
        (g' ≫ f.inverseImage).app (op ⦋0⦌) (d.app (op ⦋0⦌) k) :=
      congrArg (fun q : K ⟶ Z ↦ (q ≫ f.inverseImage).app (op ⦋0⦌) k) hd
    rw [hk]
    obtain ⟨b, i⟩ := (hgx _).2 ⟨hB'τ (d.app (op ⦋0⦌) k), f.imageObjects_inverseImage _⟩
    exact kappaFilteredColimitObjects_of_iso i.some
      (kappaFilteredColimitObjects_apply hτ (HomotopyCategory.objEquiv b))
  · exact isStableUnderFiniteLimits_kappaFilteredColimitObjects hC
      f.sourceTopos.admitsFiniteColimits_op f.sourceTopos.hasSmallUniversalColimits
      (fun J _ hJ ↦ f.sourceTopos.hasLeftExactFilteredColimits J hJ.isFiltered) hτ hg
      (fun b ↦ (hgb b).1) hsmall hfin'
  · rintro x ⟨K, hK, -, d, c, hd, hc, ⟨i⟩⟩
    refine f.imageObjects.prop_of_iso i (isStableUnderSmallColimits_iff.1 hstable c hc fun k ↦ ?_)
    rw [hd]
    exact (hgb (d.app (op ⦋0⦌) k)).2

/-- **[HTT Proposition 6.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=653).** The
image of a geometric morphism of ∞-topoi is presentable. -/
theorem isPresentableQuasicategory_image :
    IsPresentableQuasicategory.{u, u + 1} (f.image : SSet.{u + 1}) := by
  have := f.sourceTopos.quasicategory_ambient
  obtain ⟨τ, hτ, B, _, _, g, hg, hgc, h⟩ := f.exists_imageObjects_eq_kappaFilteredColimitObjects
  obtain ⟨⟨hloc, -⟩, hC⟩ := f.sourceTopos.isPresentableQuasicategory
  refine isPresentableQuasicategory_fullSubcategory_of_isStableUnderSmallColimits hτ hloc hC
    f.isStableUnderSmallColimits_imageObjects hg hgc (fun b ↦ ?_) h.le
  exact h ▸ kappaFilteredColimitObjects_apply hτ b

end GeometricMorphism

end

end HigherToposTheory
