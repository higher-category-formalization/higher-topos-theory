module

public import HigherToposTheory.Chapter6.RealizationConnectivityLocalization
public import HigherToposTheory.Chapter6.RealizationPrismDegree
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

/-!
# Connectivity of geometric realizations in an ∞-topos

[HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697),
printed pp. 679–680.

Combining the localization reduction of `RealizationConnectivityLocalization`
with the direct weighted comparison and degreewise slice transfer of
`RealizationPrismDegree` discharges `RecognizesRealizations` unconditionally
and proves **HTT Lemma 6.5.3.10** for an arbitrary ∞-topos `X`.

The presheaf case uses `InfinityToposIsSemitopos.isInfinityTopos_presheaves`.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
  (arrowEndpoint fullyFaithfulSSetULift isKappaSmall_aleph0_iff simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

namespace RealizationLocalization

open RealizationConnectivity RealizationConnectivity.PrismSupply

/-- Unconditional discharge of `RecognizesRealizations` in spaces via the
relative-nerve strict arrow on pointed prism totals and degreewise slice
transfer. -/
theorem recognizesRealizations (n : ℕ) : RecognizesRealizations.{u} n :=
  fun a ha h ↦ exists_weightedComparison_augmented a ha n h

/-- **HTT Lemma 6.5.3.10.** Let `X` be an ∞-topos and let `a` be an augmented
simplicial object in the arrow ∞-category `Fun(Δ¹, X)` whose two endpoints
exhibit geometric realizations (`Realizes a`). If for each `k ≤ n` the
degree-`k` component `term a k` is an equivalence in `X`, then the induced
augmentation morphism `|U_•| → |V_•|` at the empty ordinal is `n`-connective. -/
theorem isNConnective_augmentation {X : SSet.{max (u+1) v}}
    (hX : IsInfinityTopos.{u,v} X) (n : ℕ)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X))
    (ha : Realizes a) (h : ∀ k ≤ n, IsEquivalenceEdge (term a k)) :
    IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap (augmentation a)) :=
  isNConnective_augmentation_of_comparison hX n (recognizesRealizations n) a ha h

/-- Degree-zero specialization of **HTT Lemma 6.5.3.10**: an equivalence on
zeroth components induces a `0`-connective morphism on geometric realizations
in any ∞-topos. -/
theorem isNConnective_zero_augmentation {X : SSet.{max (u+1) v}}
    (hX : IsInfinityTopos.{u,v} X)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X))
    (ha : Realizes a) (h : IsEquivalenceEdge (term a 0)) :
    IsNConnective 0 (edgeOfMap (augmentation a)) :=
  isNConnective_augmentation hX 0 a ha (fun _ hk ↦ (Nat.eq_zero_of_le_zero hk).symm ▸ h)

/-- An equivalence on zeroth components of a transformation of simplicial
objects in an ∞-topos induces an effective epimorphism on realizations. -/
theorem isEffectiveEpimorphism_augmentation {X : SSet.{max (u+1) v}}
    (hX : IsInfinityTopos.{u,v} X)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X))
    (ha : Realizes a) (h : IsEquivalenceEdge (term a 0)) :
    IsEffectiveEpimorphism (edgeOfMap (augmentation a)) :=
  (isNConnective_zero_iff _).1 (isNConnective_zero_augmentation hX a ha h)

private theorem yonedaEquiv_symm_arrowVertexEdge_any {C : SSet.{w}}
    (z : ((ihom (Δ[1] : SSet.{w})).obj C) _⦋0⦌) :
    SSet.yonedaEquiv.symm (arrowVertexEdge z).edge =
      (functionSpaceVertexEquiv (Δ[1] : SSet.{w}) C).symm z := by
  obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv (Δ[1] : SSet.{w}) C).surjective z
  rw [Equiv.symm_apply_apply]
  have hf : functionSpaceVertexEquiv (Δ[1] : SSet.{w}) C f =
      SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{w}) Δ[0] ≫ f)) := by
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry', ← curry_natural_left,
      CartesianMonoidalCategory.rightUnitor_hom, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ _ f)))) = f
  rw [Equiv.symm_apply_apply, hf, Equiv.symm_apply_apply, uncurry_curry,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

/-- **HTT Lemma 6.5.3.10** formulated directly on the `arrowVertexEdge` of
`a.augmentationVertex`. -/
theorem isNConnective_augmentation_arrowVertexEdge {X : SSet.{max (u+1) v}}
    (hX : IsInfinityTopos.{u,v} X) (n : ℕ)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X))
    (ha : Realizes a) (h : ∀ k ≤ n, IsEquivalenceEdge (term a k)) :
    IsNConnective (↑(n : WithTop ℕ))
      (arrowVertexEdge (SSet.yonedaEquiv a.augmentationVertex)) := by
  have ⟨_, _, _, _, _, _, lex, _⟩ := hX
  let : X.Quasicategory := lex.2.1
  refine (isNConnective_iff_of_areHomotopic
    (f := edgeOfMap (augmentation a))
    (g := arrowVertexEdge (SSet.yonedaEquiv a.augmentationVertex)) ?_ _).1
      (isNConnective_augmentation.{u,v} hX n a ha h)
  have he₁ : SSet.yonedaEquiv.symm (edgeOfMap (augmentation a)).edge = augmentation a :=
    Equiv.symm_apply_apply _ _
  have he₂ : SSet.yonedaEquiv.symm (arrowVertexEdge (SSet.yonedaEquiv a.augmentationVertex)).edge =
      augmentation a :=
    yonedaEquiv_symm_arrowVertexEdge_any (SSet.yonedaEquiv a.augmentationVertex)
  rw [he₁, he₂]
  exact AreHomotopic.refl _

/-- **HTT Lemma 6.5.3.10** specialized to presheaves `PresheafAmbient.presheaves.{u,v} C`
on any small ∞-category `C : SSet.{u}`. -/
theorem isNConnective_augmentation_presheaves (C : SSet.{u}) [C.Quasicategory] (n : ℕ)
    (a : AugmentedSimplicialObjectIn
      ((ihom (Δ[1] : SSet.{max (u+1) v})).obj (PresheafAmbient.presheaves.{u,v} C)))
    (ha : Realizes a) (h : ∀ k ≤ n, IsEquivalenceEdge (term a k)) :
    IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap (augmentation a)) :=
  isNConnective_augmentation (InfinityToposIsSemitopos.isInfinityTopos_presheaves C) n a ha h

end RealizationLocalization

end HigherToposTheory
