module

public import HigherToposTheory.Chapter6.NToposCechInduction
import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherToposTheory.Chapter6.EfficientGroupoidRelations
import HigherToposTheory.Chapter6.ZeroToposTheorem

/-!
# The values of `G` are truncated, toward HTT Proposition 6.4.3.6

[HTT Proposition 6.4.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=664) (April 9, 2017,
printed pp. 646–648) assumes in (iv) that the effective groupoid objects of `X` are precisely the
`n`-efficient groupoids. The first paragraph of the printed proof on p. 647 reads: "Since `X` is
equivalent to an `n`-category (Proposition 6.4.3.4) and `G` is left exact, we conclude that `G`
factors through `P≤n−1(C)`."

This file proves that step. One half of (iv), every effective groupoid object of `X` is
`n`-efficient, makes `X` equivalent to an `n`-category by HTT Proposition 6.4.3.4
(`categoricallyEquivalentToNCategory_iff_forall_effectiveGroupoid_isNEfficient`). So every mapping
space of `X` is `(n - 1)`-truncated (HTT Proposition 2.3.4.18,
`tfae_categoricalEquivalence_isNCategory`), and every object of `X` is `(n - 1)`-truncated. A right
adjoint preserves `k`-truncated objects, through `Map(d, G x) ≃ Map(F d, x)`
(`isTruncatedObject_rightAdjoint_of_isQuasicategoryLeftAdjoint`), so `G` takes `(n - 1)`-truncated
values. The argument uses the adjunction rather than left exactness, and does not need the pointwise
description of truncation in `P(C)`.

## Main results

* `isTruncatedObject_of_forall_isNEfficientGroupoid`: if every effective groupoid object of a
  quasicategory `D` is `n`-efficient, every object of `D` is `(n - 1)`-truncated.
* `isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid`: under the same hypothesis on `D`,
  a right adjoint `R : D → C` takes `(n - 1)`-truncated values.
* `SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff`: the
  conclusion `SiteSheaves.essentialImageProperty_of_isTruncatedObject` of the Čech induction, with
  hypothesis (iv) of the printed proposition in place of `heff` and `hGtrunc`.

## Boundary

The base theorem `SiteSheaves.essentialImageProperty_of_isTruncatedObject` assumes only the half
`heff` of (iv): every `n`-efficient groupoid object of `X` is effective. That half alone does not
give `hGtrunc`: in the ∞-category `𝒮` of spaces every groupoid object is effective, so `heff` holds
for every `n`, yet `𝒮` is not equivalent to an `n`-category and the right adjoint
`𝒮 → P(Δ⁰) ≃ 𝒮` of the identity has values that are not truncated. The corollary therefore
assumes all of (iv), as the printed proposition does, and uses its other half here. The hypotheses
`hcover` and `hker` of the base theorem remain hypotheses.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (arrowEndpoint)

universe u

namespace HigherToposTheory

/-- **HTT Proposition 6.4.3.4, the forward step in the proof of 6.4.3.6.** If every effective
groupoid object of `D` is `n`-efficient, then `D` is equivalent to an `n`-category, so every object
of `D` is `(n - 1)`-truncated. -/
theorem isTruncatedObject_of_forall_isNEfficientGroupoid {D : SSet.{u}} [D.Quasicategory] {n : ℕ}
    (h : ∀ Q : SimplicialObjectIn D, IsEffectiveGroupoid Q → IsNEfficientGroupoid n Q)
    (y : D _⦋0⦌) : IsTruncatedObject ((n : ℤ) - 1) y := by
  have hT := (tfae_categoricalEquivalence_isNCategory (C := D) (by omega : -1 ≤ (n : ℤ))).out 2 3
  exact fun d ↦ hT.1
    ((categoricallyEquivalentToNCategory_iff_forall_effectiveGroupoid_isNEfficient n).2 h) d y

/-- **The values of a right adjoint out of an `n`-category are `(n - 1)`-truncated.** If every
effective groupoid object of `D` is `n`-efficient and `R : D → C` is right adjoint to `L`, then
`R(y)` is `(n - 1)`-truncated for every `y`. -/
theorem isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint L R) {n : ℕ}
    (h : ∀ Q : SimplicialObjectIn D, IsEffectiveGroupoid Q → IsNEfficientGroupoid n Q)
    (y : D _⦋0⦌) : IsTruncatedObject ((n : ℤ) - 1) (R.app (op ⦋0⦌) y) :=
  isTruncatedObject_rightAdjoint_of_isQuasicategoryLeftAdjoint adj _
    (isTruncatedObject_of_forall_isNEfficientGroupoid h y)

namespace SiteSheaves

variable {C : SSet.{u}} [C.Quasicategory]
variable {X : SSet.{u + 1}} [X.Quasicategory] {F : presheaves C ⟶ X} {G : X ⟶ presheaves C}

/-- **HTT Proposition 6.4.3.6, the Čech induction with `hGtrunc` discharged.** In the setting of
`essentialImageProperty_of_isTruncatedObject`, assume hypothesis (iv) of the printed proposition:
a groupoid object of `X` is effective exactly when it is `n`-efficient. Then the values of `G` are
`(n - 1)`-truncated (`isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid`), and every
`(n - 1)`-truncated canonical sheaf lies in the essential image of `G`, given the remaining inputs
`hcover` and `hker`. -/
theorem essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff
    (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F))
    (hgen : MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F))
    (hGff : SimplicialMap.IsFullyFaithful G) (hX : AdmitsFiniteColimits X.op) {n : ℕ}
    (hiv : ∀ Q : SimplicialObjectIn X, IsEffectiveGroupoid Q ↔ IsNEfficientGroupoid n Q)
    (hcover : ∀ A : (presheaves C) _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) A →
      A ∈ (sheavesOnSite
        (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌) →
      ∃ (U : X _⦋0⦌) (p : (presheaves C).Edge (G.app (op ⦋0⦌) U) A), IsEffectiveEpimorphism p)
    (hker : ∀ {k : ℤ}, -1 ≤ k → ∀ {A : (presheaves C) _⦋0⦌} {Y U : X _⦋0⦌}
      (f : (presheaves C).Edge A (G.app (op ⦋0⦌) Y)), IsTruncatedMorphism k f →
      ∀ (p : (presheaves C).Edge (G.app (op ⦋0⦌) U) A)
        (V : AugmentedSimplicialObjectIn (presheaves C)), IsCechNerveOf V p →
        ∃ (Y' : X _⦋0⦌) (g : (presheaves C).Edge (SSet.yonedaEquiv (V.forget.degree 1))
          (G.app (op ⦋0⦌) Y')), IsTruncatedMorphism (k - 1) g)
    {A : (presheaves C) _⦋0⦌} (hA : IsTruncatedObject ((n : ℤ) - 1) A)
    (hAsh : A ∈ (sheavesOnSite
      (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌)) :
    essentialImageProperty G (HomotopyCategory.mk A) :=
  essentialImageProperty_of_isTruncatedObject adj hC hf hUniv hColim hff hgen hGff hX
    (fun Q hQ ↦ (hiv Q).2 hQ)
    (isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid adj fun Q hQ ↦ (hiv Q).1 hQ)
    hcover hker hA hAsh

end SiteSheaves

end HigherToposTheory
