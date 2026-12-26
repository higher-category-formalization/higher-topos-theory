module

public import HigherToposTheory.Chapter6.ArrowClassLocalityCatClassifier
public import HigherToposTheory.Chapter6.TruncatedLocalClasses

/-!
# HTT Theorem 6.4.4.5 with the `Cat_∞`-valued classifier

[HTT Theorem 6.4.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=669)
(April 9, 2017, printed p. 651):

> Let `𝒳` be a presentable `∞`-category in which colimits are universal and coproducts are
> disjoint. The following conditions are equivalent:
> 1. For every pushout diagram in `𝒪_𝒳^n` whose two sides out of the first corner are Cartesian
>    transformations, the other two sides are Cartesian transformations.
> 2. The class of `(n - 2)`-truncated morphisms in `𝒳` is local.
> 3. The Cartesian fibration `𝒪_𝒳^n → 𝒳` is classified by a limit-preserving functor
>    `𝒳ᵒᵖ → Cat_∞`.
> 4. The right fibration `𝒪_𝒳^(n) → 𝒳` is classified by a limit-preserving functor `𝒳ᵒᵖ → 𝒮`.
> 5. Let `K` be small and `ᾱ : p̄ → q̄` a transformation of colimit diagrams `K▷ → 𝒳`. If
>    `ᾱ|K` is Cartesian with `(n - 2)`-truncated components, then `ᾱ` is Cartesian and its
>    component at the cone point is `(n - 2)`-truncated.

`TruncatedMorphismDescent.truncatedMorphismDescent_tfae` proves the equivalence of (1), (2),
(4) and (5), with (2) stated as `TruncatedMorphismDescent.IsLocalArrowClass`. This file adds
clause (3) and the root locality predicate of HTT Definition 6.1.3.8.

Here `𝒪_𝒳^n` is the full subcategory `arrowClassTarget (truncatedMorphismClass k 𝒳)` of
`Fun(Δ¹, 𝒳)` on the `k`-truncated morphisms, `k = n - 2` (HTT Notation 6.4.4.2). Clause (3) is
`HTT Lemma 6.1.3.7` (1) for this class (`arrowClassLocality_limit_tfae`), and clause (2) in
either form is condition (3) of Lemma 6.1.3.7 (`TruncatedLocalClasses`).

The results are stated for every integer `k ≥ -2`, and at the printed `k = n - 2` for `n : ℕ`.
For `n = ∞` the class is that of all morphisms; this case is `truncatedMorphismDescent_top_tfae`,
which needs neither disjoint coproducts nor the results of this section. Instead of presentability, the hypothesis is that `𝒳`
has small colimits, which every presentable `∞`-category has.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory.BicartesianDualClassification (ClassifiesAsCartesian)
open scoped Simplicial

universe u v

namespace HigherToposTheory.TruncatedMorphismDescent

noncomputable section

-- The smallness universe `u` occurs alone only in the body, as in `arrowClassLocality_limit_tfae`.
set_option linter.checkUnivs false in
/-- **HTT Theorem 6.4.4.5, clause (3).** The Cartesian fibration `𝒪_𝒳^n → 𝒳` of `k`-truncated
morphisms (`k = n - 2`) is classified by a small-limit-preserving functor `𝒳ᵒᵖ → Cat_∞`. -/
def TruncatedCartesianFibrationClassifiedByLimitPreserving (k : ℤ) (X : SSet.{max u v})
    [X.Quasicategory] : Prop :=
  ∃ F : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X.op ⟶ catInfinity.{max u v},
    ClassifiesAsCartesian (arrowClassTarget (truncatedMorphismClass k X))
        (catClassifierOfOpposite (X := (SSet.uliftFunctor.{max u v + 1, max u v}).obj X) F) ∧
      PreservesSmallLimits.{u, max u v + 1} F

/-- **HTT Theorem 6.4.4.5, (2) ⇔ (3).** In an `∞`-category with small colimits and universal
small colimits, the class of `k`-truncated morphisms is local (HTT Definition 6.1.3.8) if and
only if the Cartesian fibration `𝒪_𝒳^n → 𝒳` is classified by a limit-preserving functor
`𝒳ᵒᵖ → Cat_∞`. -/
theorem isLocalMorphismClass_iff_truncatedCartesianFibrationClassifiedByLimitPreserving
    {X : SSet.{max u v}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{max u v, u} X) (k : ℤ) :
    HigherToposTheory.IsLocalMorphismClass.{max u v, u} (truncatedMorphismClass k X) ↔
      TruncatedCartesianFibrationClassifiedByLimitPreserving.{u, v} k X := by
  have hS := isPullbackStableArrowClass_truncatedMorphismClass k X
  refine (LocalMorphismClasses.rootIsLocalMorphismClass_iff_coproductAndPushoutDescent hColim
    _).trans ?_
  exact (and_iff_right hS).trans ((arrowClassLocality_limit_tfae.{u, v} hColim hUniv hS).out 3 1)

/-- **HTT Theorem 6.4.4.5** (every integer truncation degree `k ≥ -2`). Let `𝒳` be an
`∞`-category with small colimits, in which small colimits are universal and coproducts are
disjoint. The following are equivalent:
1. pushout descent for `k`-truncated morphisms (`HasTruncatedPushoutDescent`);
2. the class of `k`-truncated morphisms is local (HTT Definition 6.1.3.8);
3. the Cartesian fibration `𝒪_𝒳^n → 𝒳` is classified by a limit-preserving functor
   `𝒳ᵒᵖ → Cat_∞`;
4. the canonical functor classifying the right fibration `𝒪_𝒳^(n) → 𝒳` preserves small limits;
5. small-colimit descent for `k`-truncated morphisms (`HasSmallTruncatedDescent`);
6. its biconditional form (`HasSmallTruncatedDescentIff`). -/
theorem truncatedMorphismDescent_classifier_tfae {X : SSet.{max u v}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{max u v, u} X)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X) {k : ℤ} (hk : -2 ≤ k) :
    List.TFAE
      [ HasTruncatedPushoutDescent k X
      , HigherToposTheory.IsLocalMorphismClass.{max u v, u} (truncatedMorphismClass k X)
      , TruncatedCartesianFibrationClassifiedByLimitPreserving.{u, v} k X
      , RightFibrationClassifierPreservesSmallLimits.{max u v, u} k X
      , HasSmallTruncatedDescent.{max u v, u} k X
      , HasSmallTruncatedDescentIff.{max u v, u} k X ] := by
  have h := truncatedMorphismDescent_tfae.{max u v, u} hColim hUniv hDis hk
  have h12 : IsLocalArrowClass.{max u v, u} (truncatedMorphismClass k X) ↔
      HigherToposTheory.IsLocalMorphismClass.{max u v, u} (truncatedMorphismClass k X) :=
    TruncatedLocalClasses.isLocalArrowClass_iff hColim _
  tfae_have 1 ↔ 2 := (h.out 1 2).trans h12
  tfae_have 2 ↔ 3 :=
    isLocalMorphismClass_iff_truncatedCartesianFibrationClassifiedByLimitPreserving hColim hUniv k
  tfae_have 1 ↔ 4 := h.out 1 3
  tfae_have 1 ↔ 5 := h.out 1 4
  tfae_have 1 ↔ 6 := h.out 1 5
  tfae_finish

/-- **HTT Theorem 6.4.4.5** (printed form, `k = n - 2` for `n : ℕ`). -/
theorem truncatedMorphismDescent_classifier_nat_tfae {X : SSet.{max u v}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{max u v, u} X)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X) (n : ℕ) :
    List.TFAE
      [ HasTruncatedPushoutDescent ((n : ℤ) - 2) X
      , HigherToposTheory.IsLocalMorphismClass.{max u v, u} (truncatedMorphismClass ((n : ℤ) - 2) X)
      , TruncatedCartesianFibrationClassifiedByLimitPreserving.{u, v} ((n : ℤ) - 2) X
      , RightFibrationClassifierPreservesSmallLimits.{max u v, u} ((n : ℤ) - 2) X
      , HasSmallTruncatedDescent.{max u v, u} ((n : ℤ) - 2) X
      , HasSmallTruncatedDescentIff.{max u v, u} ((n : ℤ) - 2) X ] :=
  truncatedMorphismDescent_classifier_tfae hColim hUniv hDis (by omega)

/-! ### The case `n = ∞` -/

/-- **HTT Theorem 6.4.4.5** (`n = ∞`). For `n = ∞` every morphism is `(n - 2)`-truncated, so
`𝒪_𝒳^∞ = 𝒪_𝒳` and the class in question is `Set.univ`. Let `𝒳` be an `∞`-category with small
colimits in which small colimits are universal. The following are equivalent:
1. for every pushout square in `Fun(Δ¹, 𝒳)` whose two sides out of the first corner are
   Cartesian transformations, the other two sides are Cartesian transformations;
2. the class of all morphisms is local (HTT Definition 6.1.3.8);
3. the Cartesian fibration `𝒪_𝒳 → 𝒳` is classified by a limit-preserving functor
   `𝒳ᵒᵖ → Cat_∞`;
4. the canonical functor classifying the right fibration `𝒪_𝒳^(∞) → 𝒳` preserves small limits;
5. for every transformation of small colimit diagrams whose restriction away from the cone point
   is Cartesian, the transformation is Cartesian.

Disjointness of coproducts is not needed in this case. -/
theorem truncatedMorphismDescent_top_tfae {X : SSet.{max u v}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{max u v, u} X) :
    List.TFAE
      [ LocalMorphismClasses.IsStableUnderCartesianArrowPushouts
          (Set.univ : Set ((Δ[1] : SSet.{max u v}) ⟶ X))
      , HigherToposTheory.IsLocalMorphismClass.{max u v, u}
          (Set.univ : Set ((Δ[1] : SSet.{max u v}) ⟶ X))
      , ∃ F : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X.op ⟶ catInfinity.{max u v},
          ClassifiesAsCartesian (arrowClassTarget (Set.univ : Set ((Δ[1] : SSet.{max u v}) ⟶ X)))
              (catClassifierOfOpposite (X := (SSet.uliftFunctor.{max u v + 1, max u v}).obj X) F) ∧
            PreservesSmallLimits.{u, max u v + 1} F
      , PreservesSmallLimits.{u, max u v + 1}
          (arrowClassPresheaf (Set.univ : Set ((Δ[1] : SSet.{max u v}) ⟶ X)))
      , LocalMorphismClasses.IsColimitDescentArrowClass.{max u v, u}
          (Set.univ : Set ((Δ[1] : SSet.{max u v}) ⟶ X)) ] := by
  have hS : IsPullbackStableArrowClass (Set.univ : Set ((Δ[1] : SSet.{max u v}) ⟶ X)) :=
    fun _ _ _ ↦ trivial
  have hCop : LocalMorphismClasses.IsStableUnderSmallCoproducts.{max u v, u}
      (Set.univ : Set ((Δ[1] : SSet.{max u v}) ⟶ X)) := fun _ _ _ _ _ _ ↦ trivial
  have hp : IsCartesianFibration (arrowEndpoint X 1) :=
    arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits hUniv
  have hRoot := LocalMorphismClasses.rootIsLocalMorphismClass_iff_coproductAndPushoutDescent
    hColim (Set.univ : Set ((Δ[1] : SSet.{max u v}) ⟶ X))
  have h3 : LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass.{max u v, u}
        (Set.univ : Set ((Δ[1] : SSet.{max u v}) ⟶ X)) ↔
      LocalMorphismClasses.IsStableUnderCartesianArrowPushouts
        (Set.univ : Set ((Δ[1] : SSet.{max u v}) ⟶ X)) :=
    and_iff_right hCop
  have hLim := arrowClassLocality_limit_tfae.{u, v} hColim hUniv hS
  tfae_have 2 ↔ 1 := (hRoot.trans (and_iff_right hS)).trans h3
  tfae_have 3 ↔ 1 := (hLim.out 1 3).trans h3
  tfae_have 4 ↔ 1 := (hLim.out 2 3).trans h3
  tfae_have 5 ↔ 1 :=
    (and_iff_right hS).symm.trans
      (((LocalMorphismClasses.isLocalMorphismClass_iff_coproductAndPushoutDescent hp hColim hUniv
        _).trans (and_iff_right hS)).trans h3)
  tfae_finish

end

end HigherToposTheory.TruncatedMorphismDescent
