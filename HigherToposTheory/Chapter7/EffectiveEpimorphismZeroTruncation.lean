module

public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.DescentToDiscreteObjects
import HigherToposTheory.Chapter6.DiscreteObjectLimits
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.OrdinaryEffectiveEpimorphisms
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.InfinityToposTruncatedLocality
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter6.SlicePullbackSquares

/-!
# Effective epimorphisms and the `0`-truncation

Let `X` be an ∞-topos and let `τ≤0 X` be its full subcategory of `0`-truncated objects. We prove
[HTT Proposition
7.2.1.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=741) (April 9, 2017,
printed p. 723): a morphism `f` of `X` is an effective epimorphism if and only if `τ≤0 f` is an
effective epimorphism of the ordinary category `h(τ≤0 X)`.

* `IsInfinityTopos.isEffectiveEpimorphism_iff_effectiveEpi_homMk_map` is the statement for any left
  adjoint `L` of the inclusion. Such an `L` exists by
  `IsInfinityTopos.isReflectiveSubcategory_truncated`.
* `IsInfinityTopos.isEffectiveEpimorphism_iff_effectiveEpi_homMk` is the statement for a morphism
  between any `0`-truncations of the two objects.
* `IsInfinityTopos.isEffectiveEpimorphism_iff_exists_isKernelPair` writes out the ordinary notion:
  `L f` has a kernel pair in `h(τ≤0 X)` and is a coequalizer of it. The other statements use
  Mathlib's `EffectiveEpi`. The two agree since `h(τ≤0 X)` has small limits
  (`IsInfinityTopos.hasLimitsOfSize_homotopyCategory_truncatedObjects_zero`).

The proof does not use HTT Lemma 7.2.1.13. A morphism of `X` is an effective epimorphism exactly
when composition with it is injective on morphisms to discrete objects. These morphisms factor
uniquely through the `0`-truncations, so `f` is an effective epimorphism exactly when `τ≤0 f` is an
effective epimorphism of `X`. It remains to compare the two notions for a morphism `g` of discrete
objects (`IsInfinityTopos.effectiveEpi_homMk_iff_isEffectiveEpimorphism`). If `g` is an effective
epimorphism of `h(τ≤0 X)`, then it is an epimorphism there, which is the criterion above. The
converse is the descent of morphisms to discrete objects along effective epimorphisms.

We also show that subobjects descend along the `0`-truncation `τ : x ⟶ t`: every subobject of `x` is
the pullback of its image in `t` (`IsInfinityTopos.exists_iso_pullback_image` and
`IsInfinityTopos.exists_isPullbackSquare_of_isLocalizationMorphism`). This uses that `τ` is
`1`-connective.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.LocalEquivalences
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **Base change of truncated morphisms.** In a pullback square, the left side is `k`-truncated if
the right side is. -/
theorem IsPullbackSquare.isTruncatedMorphism_left {C : SSet.{u}} [C.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s) {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) {k : ℤ} (hbc : IsTruncatedMorphism k bc) :
    IsTruncatedMorphism k xa := by
  obtain ⟨v₀, v₁, F, hF, h₁, -, -, h₄⟩ :=
    exists_edge_of_square h.left h.top h.bottom h.right
  have hC : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F.edge) := by
    rw [hF, isCartesianEdge_arrowTarget_iff_isPullbackSquare, MonoidalClosed.uncurry_curry]
    exact hs
  have ht := ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
    hC).isTruncatedMorphism_of_pullback (k := k) (by
      rw [edgeMap_target F]
      exact (isTruncatedMorphism_iff_of_edge h₄).1 hbc)
  rw [edgeMap_source F] at ht
  exact (isTruncatedMorphism_iff_of_edge h₁).2 ht

namespace IsInfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- The nerve of a small category is small. -/
private theorem small_nerve_asSmall (J : Type u) [SmallCategory J] :
    FunctorToTypes.Small.{u} (nerve (AsSmall.{u + 1} J)) := by
  rintro ⟨⟨n⟩⟩
  refine small_of_injective (β := ComposableArrows J n)
    (f := fun z : ComposableArrows (AsSmall.{u + 1} J) n ↦ z ⋙ AsSmall.down) fun z z' h ↦ ?_
  exact congrArg (fun t : ComposableArrows J n ↦ t ⋙ AsSmall.up) h

/-- The category `h(τ≤0 X)` of discrete objects of an ∞-topos has small limits. -/
theorem hasLimitsOfSize_homotopyCategory_truncatedObjects_zero
    (hX : IsInfinityTopos.{u, u + 1} X) :
    HasLimitsOfSize.{u, u} (truncatedObjects 0 X : SSet.{u + 1}).HomotopyCategory := by
  refine ⟨fun J _ ↦ ?_⟩
  have := small_nerve_asSmall J
  have := hasLimitsOfShape_homotopyCategory_truncatedObjects (I := AsSmall.{u + 1} J) (C := X)
    fun d ↦ hX.exists_isLimitDiagram d
  exact hasLimitsOfShape_of_equivalence (AsSmall.equiv (C := J)).symm

/-- **Effective epimorphisms of discrete objects.** Let `g` be a morphism between `0`-truncated
objects of an ∞-topos `X`. Then `g` is an effective epimorphism of the ordinary category
`h(τ≤0 X)` if and only if it is an effective epimorphism of `X`. -/
theorem effectiveEpi_homMk_iff_isEffectiveEpimorphism (hX : IsInfinityTopos.{u, u + 1} X)
    {a b : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌} (g : Edge a b) :
    EffectiveEpi (homMk g) ↔ IsEffectiveEpimorphism (g.map (truncatedObjects 0 X).ι) := by
  let I := mapHomotopyCategory (truncatedObjects 0 X).ι
  obtain ⟨ff⟩ : Nonempty I.FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 X)).ordinary
  have hT (c : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌) :
      IsTruncatedObject 0 ((truncatedObjects 0 X).ι.app (op ⦋0⦌) c) :=
    (mem_fullSubcategory_obj_zero _ _).1 c.2
  constructor
  · intro h
    refine (hX.connectivityAmbient.isEffectiveEpimorphism_iff_injective _).2 fun T hT' φ ψ h' ↦ ?_
    let c : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌ :=
      ⟨T, (mem_fullSubcategory_obj_zero _ _).2 hT'⟩
    obtain ⟨φ, rfl⟩ := ff.map_surjective (X := HomotopyCategory.mk b) (Y := HomotopyCategory.mk c) φ
    obtain ⟨ψ, rfl⟩ := ff.map_surjective (X := HomotopyCategory.mk b) (Y := HomotopyCategory.mk c) ψ
    refine congrArg I.map ((cancel_epi (homMk g)).1 (ff.map_injective ?_))
    rw [I.map_comp, I.map_comp]
    exact h'
  · intro h
    have key {W : (truncatedObjects 0 X : SSet.{u + 1}).HomotopyCategory}
        (e : HomotopyCategory.mk a ⟶ W)
        (he : ∀ {Z : (truncatedObjects 0 X : SSet.{u + 1}).HomotopyCategory}
          (g₁ g₂ : Z ⟶ HomotopyCategory.mk a), g₁ ≫ homMk g = g₂ ≫ homMk g → g₁ ≫ e = g₂ ≫ e) :
        ∃ χ : HomotopyCategory.mk b ⟶ W, homMk g ≫ χ = e := by
      obtain ⟨w, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective W
      obtain ⟨χ, hχ⟩ := h.exists_homMk_comp_eq (hT w) (I.map e) fun z s₁ s₂ hs ↦ by
        -- Morphisms to `a` factor through the `0`-truncation of their source.
        obtain ⟨t, τ, hτ, -⟩ := hX.exists_isLocalizationMorphism_truncated (n := 0) (by norm_num) z
        have ht := ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ).1 hτ).1
        let c : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌ :=
          ⟨t, (mem_fullSubcategory_obj_zero _ _).2 ht⟩
        obtain ⟨s₁, rfl⟩ := (hτ.bijective_homMk_comp (hT a)).2 s₁
        obtain ⟨s₂, rfl⟩ := (hτ.bijective_homMk_comp (hT a)).2 s₂
        obtain ⟨s₁, rfl⟩ :=
          ff.map_surjective (X := HomotopyCategory.mk c) (Y := HomotopyCategory.mk a) s₁
        obtain ⟨s₂, rfl⟩ :=
          ff.map_surjective (X := HomotopyCategory.mk c) (Y := HomotopyCategory.mk a) s₂
        have hs' : I.map s₁ ≫ I.map (homMk g) = I.map s₂ ≫ I.map (homMk g) :=
          (hτ.bijective_homMk_comp (hT b)).1
            ((Category.assoc _ _ _).symm.trans (hs.trans (Category.assoc _ _ _)))
        rw [← I.map_comp, ← I.map_comp] at hs'
        have hs₁ : I.map s₁ ≫ I.map e = I.map s₂ ≫ I.map e := by
          rw [← I.map_comp, ← I.map_comp, he _ _ (ff.map_injective hs')]
        exact (Category.assoc _ _ _).trans
          ((congrArg (homMk τ ≫ ·) hs₁).trans (Category.assoc _ _ _).symm)
      obtain ⟨χ, rfl⟩ :=
        ff.map_surjective (X := HomotopyCategory.mk b) (Y := HomotopyCategory.mk w) χ
      exact ⟨χ, ff.map_injective ((I.map_comp _ _).trans hχ)⟩
    refine ⟨⟨{ desc := fun e he ↦ (key e he).choose
               fac := fun e he ↦ (key e he).choose_spec
               uniq := fun {W} e he m hm ↦ ?_ }⟩⟩
    obtain ⟨w, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective W
    refine ff.map_injective (h.injective_homMk_comp (hT w) ?_)
    exact (I.map_comp _ _).symm.trans
      ((congrArg I.map (hm.trans (key e he).choose_spec.symm)).trans (I.map_comp _ _))

omit [X.Quasicategory] in
/-- A morphism `x → y` and a morphism `t → t'` of `h(X)` are compared by a square whose other sides
have the universal property of `0`-truncations on Hom sets. -/
private theorem isEffectiveEpimorphism_iff_of_bijective (hX : IsInfinityTopos.{u, u + 1} X)
    {x y t t' : X _⦋0⦌} {f : Edge x y} {f₀ : Edge t t'}
    (τ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk t)
    (τ' : HomotopyCategory.mk y ⟶ HomotopyCategory.mk t')
    (hτ : ∀ T : X _⦋0⦌, IsTruncatedObject 0 T →
      Function.Bijective fun φ : HomotopyCategory.mk t ⟶ HomotopyCategory.mk T ↦ τ ≫ φ)
    (hτ' : ∀ T : X _⦋0⦌, IsTruncatedObject 0 T →
      Function.Bijective fun φ : HomotopyCategory.mk t' ⟶ HomotopyCategory.mk T ↦ τ' ≫ φ)
    (h : τ ≫ homMk f₀ = homMk f ≫ τ') :
    IsEffectiveEpimorphism f ↔ IsEffectiveEpimorphism f₀ := by
  rw [hX.connectivityAmbient.isEffectiveEpimorphism_iff_injective,
    hX.connectivityAmbient.isEffectiveEpimorphism_iff_injective]
  refine forall₂_congr fun T hT ↦ ?_
  rw [← (hτ T hT).injective.of_comp_iff, ← Function.Injective.of_comp_iff' _ (hτ' T hT)]
  refine iff_of_eq (congrArg _ (funext fun φ ↦ ?_))
  simp only [Function.comp_apply, ← Category.assoc, h]

/-- Let `τ : x ⟶ t` and `τ' : y ⟶ t'` be `0`-truncations of objects of an ∞-topos `X`, and let
`f₀ : t ⟶ t'` be the `0`-truncation of `f : x ⟶ y`. Then `f` is an effective epimorphism of `X` if
and only if `f₀` is. -/
theorem isEffectiveEpimorphism_iff_of_isLocalizationMorphism (hX : IsInfinityTopos.{u, u + 1} X)
    {x y t t' : X _⦋0⦌} {f : Edge x y} {f₀ : Edge t t'} {τ : Edge x t} {τ' : Edge y t'}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm τ.edge))
    (hτ' : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm τ'.edge))
    (h : homMk τ ≫ homMk f₀ = homMk f ≫ homMk τ') :
    IsEffectiveEpimorphism f ↔ IsEffectiveEpimorphism f₀ :=
  hX.isEffectiveEpimorphism_iff_of_bijective _ _ (fun _ hT ↦ hτ.bijective_homMk_comp hT)
    (fun _ hT ↦ hτ'.bijective_homMk_comp hT) h

/-! ### HTT Proposition 7.2.1.14 -/

/-- **HTT Proposition 7.2.1.14.** Let `X` be an ∞-topos and let `L : X ⟶ τ≤0 X` be a left adjoint
to the inclusion of the full subcategory of `0`-truncated objects. A morphism `f` of `X` is an
effective epimorphism if and only if `L f` is an effective epimorphism of the ordinary category
`h(τ≤0 X)`. -/
theorem isEffectiveEpimorphism_iff_effectiveEpi_homMk_map (hX : IsInfinityTopos.{u, u + 1} X)
    {L : X ⟶ (truncatedObjects 0 X : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects 0 X).ι) {x y : X _⦋0⦌} (f : Edge x y) :
    IsEffectiveEpimorphism f ↔ EffectiveEpi (homMk (f.map L)) := by
  rw [hX.effectiveEpi_homMk_iff_isEffectiveEpimorphism]
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  obtain ⟨ff⟩ : Nonempty (mapHomotopyCategory (truncatedObjects 0 X).ι).FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 X)).ordinary
  have hbij (x T : X _⦋0⦌) (hT : IsTruncatedObject 0 T) : Function.Bijective
      fun φ : HomotopyCategory.mk ((truncatedObjects 0 X).ι.app (op ⦋0⦌) (L.app (op ⦋0⦌) x)) ⟶
        HomotopyCategory.mk T ↦ adj.unit.app (HomotopyCategory.mk x) ≫ φ := by
    let c : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌ :=
      ⟨T, (mem_fullSubcategory_obj_zero _ _).2 hT⟩
    have h₁ := (adj.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk c)).bijective
    have h₂ := (ff.homEquiv (X := HomotopyCategory.mk (L.app (op ⦋0⦌) x))
      (Y := HomotopyCategory.mk c)).bijective
    refine (Function.Bijective.of_comp_iff _ h₂).1 ?_
    have h₃ : ⇑(adj.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk c)) = _ :=
      funext fun φ ↦ adj.homEquiv_unit _ _ φ
    rw [h₃] at h₁
    exact h₁
  exact hX.isEffectiveEpimorphism_iff_of_bijective (adj.unit.app (HomotopyCategory.mk x))
    (adj.unit.app (HomotopyCategory.mk y)) (hbij x) (hbij y)
      (adj.unit.naturality (homMk f)).symm

/-- **HTT Proposition 7.2.1.14**, for `0`-truncations of single objects. Let `t` and `t'` be
objects of `τ≤0 X`, let `τ : x ⟶ t` and `τ' : y ⟶ t'` be `0`-truncations, and let `f₀ : t ⟶ t'` be
the morphism induced by `f : x ⟶ y`. Then `f` is an effective epimorphism of the ∞-topos `X` if and
only if `f₀` is an effective epimorphism of the ordinary category `h(τ≤0 X)`. -/
theorem isEffectiveEpimorphism_iff_effectiveEpi_homMk (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} {f : Edge x y} {t t' : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌}
    {f₀ : Edge t t'} {τ : Edge x ((truncatedObjects 0 X).ι.app (op ⦋0⦌) t)}
    {τ' : Edge y ((truncatedObjects 0 X).ι.app (op ⦋0⦌) t')}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm τ.edge))
    (hτ' : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm τ'.edge))
    (h : homMk τ ≫ homMk (f₀.map (truncatedObjects 0 X).ι) = homMk f ≫ homMk τ') :
    IsEffectiveEpimorphism f ↔ EffectiveEpi (homMk f₀) :=
  (hX.isEffectiveEpimorphism_iff_of_isLocalizationMorphism hτ hτ' h).trans
    (hX.effectiveEpi_homMk_iff_isEffectiveEpimorphism f₀).symm

/-- **HTT Proposition 7.2.1.14**, with the effective epimorphisms of the ordinary category
`h(τ≤0 X)` written out as in HTT: the morphism `L f` has a kernel pair and is a coequalizer of
it. -/
theorem isEffectiveEpimorphism_iff_exists_isKernelPair (hX : IsInfinityTopos.{u, u + 1} X)
    {L : X ⟶ (truncatedObjects 0 X : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects 0 X).ι) {x y : X _⦋0⦌} (f : Edge x y) :
    IsEffectiveEpimorphism f ↔
      ∃ (R : (truncatedObjects 0 X : SSet.{u + 1}).HomotopyCategory)
        (p₁ p₂ : R ⟶ HomotopyCategory.mk (L.app (op ⦋0⦌) x))
        (h : IsKernelPair (homMk (f.map L)) p₁ p₂), Nonempty (IsColimit (Cofork.ofπ _ h.w)) := by
  rw [hX.isEffectiveEpimorphism_iff_effectiveEpi_homMk_map hL]
  have := hX.hasLimitsOfSize_homotopyCategory_truncatedObjects_zero
  have : HasPullbacks (truncatedObjects 0 X : SSet.{u + 1}).HomotopyCategory :=
    (hasFiniteLimits_of_hasLimitsOfSize.{u, u} _).out _
  constructor
  · intro h
    have hk := IsKernelPair.of_hasPullback (homMk (f.map L))
    exact ⟨_, _, _, hk, (effectiveEpi_iff_nonempty_isColimit_cofork hk).1 h⟩
  · rintro ⟨R, p₁, p₂, hk, hc⟩
    exact (effectiveEpi_iff_nonempty_isColimit_cofork hk).2 hc

/-! ### Descent of subobjects along the `0`-truncation -/

/-- **Subobjects descend to the `0`-truncation.** Let `p : x ⟶ t` be a `1`-connective morphism of an
∞-topos, for example the `0`-truncation of `x`. Let `m : v ⟶ x` be a monomorphism and let
`v ⟶ i ⟶ t` be the factorization of `v ⟶ x ⟶ t` into an effective epimorphism `e` and a
monomorphism `j`, so that `i` is the image of `v`. Then `v` is the pullback of `i` along `p`: for
every pullback square on `p` and `j` with sides `m' : w ⟶ x` and `q : w ⟶ i`, there is an
equivalence `v ≃ w` over `x` and over `i`. -/
theorem exists_iso_pullback_image (hX : IsInfinityTopos.{u, u + 1} X) {v x t i w : X _⦋0⦌}
    {p : Edge x t} (hp : IsNConnective (connectivityDegreeOfInt 1) p) {m : Edge v x}
    (hm : IsTruncatedMorphism (-1) m) {e : Edge v i} {j : Edge i t}
    (he : IsEffectiveEpimorphism e) (hj : IsTruncatedMorphism (-1) j)
    (h : homMk m ≫ homMk p = homMk e ≫ homMk j) {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X}
    {m' : Edge w x} {q : Edge w i} (hs : IsPullbackSquare s) (hs' : IsSquareWithSides s m' q p j) :
    ∃ φ : HomotopyCategory.mk v ≅ HomotopyCategory.mk w,
      φ.hom ≫ homMk m' = homMk m ∧ φ.hom ≫ homMk q = homMk e := by
  have hC := hX.connectivityAmbient
  have hp' : IsNConnective (((0 + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p := by
    rwa [← connectivityDegreeOfInt_natCast]
  obtain ⟨φ, h₁, h₂⟩ :=
    hs.exists_hom hs'.left hs'.top hs'.bottom hs'.right (homMk m) (homMk e) h
  obtain ⟨φ, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  -- The projection `v ×_i w ⟶ v` is a base change of `p`, so its section is an effective
  -- epimorphism.
  have hq := hC.isNConnective_of_isPullbackSquare (isPullbackSquare_swap _ |>.2 hs) hs'.swapSelfProduct hp'
  obtain ⟨P, a, b, r, hr, hr'⟩ :=
    exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration e q
  have ha := hC.isNConnective_of_isPullbackSquare hr hr' hq
  have hb := hC.isNConnective_of_isPullbackSquare (n := 0) (isPullbackSquare_swap _ |>.2 hr)
    hr'.swapSelfProduct ((isNConnective_zero_iff e).2 he)
  obtain ⟨σ, hσ₁, hσ₂⟩ := hr.exists_hom hr'.left hr'.top hr'.bottom hr'.right (𝟙 _) (homMk φ)
    ((Category.id_comp _).trans h₂.symm)
  obtain ⟨σ, rfl⟩ := exists_edge_of_homotopyCategory_hom σ
  have hv : IsEffectiveEpimorphism (Edge.id v) :=
    (hC.isEffectiveEpimorphism_iff_injective _).2 fun T _ α β hαβ ↦ by simpa using hαβ
  have hσ : IsEffectiveEpimorphism σ :=
    (isNConnective_zero_iff σ).1 (hC.isNConnective_of_comp_of_succ (n := 0) (h := Edge.id v)
      (hσ₁.trans (HomotopyCategory.homMk_id v).symm) ha
        ((isNConnective_zero_iff _).2 hv))
  have hφ : IsEffectiveEpimorphism φ :=
    hC.isEffectiveEpimorphism_comp hσ₂ hσ ((isNConnective_zero_iff b).1 hb)
  have hφ' : IsTruncatedMorphism (-1) φ :=
    (isTruncatedMorphism_iff_of_homMk_comp_eq h₁ (hs.isTruncatedMorphism_left hs' hj)).2 hm
  have hφ₀ : IsNConnective (connectivityDegreeOfInt (-1 + 1)) φ := by
    rw [neg_add_cancel]
    exact (isNConnective_zero_iff φ).2 hφ
  exact ⟨@asIso _ _ _ _ _ (hC.isIso_homMk_of_isNConnective_of_isTruncatedMorphism hφ₀ hφ'),
    h₁, h₂⟩

/-- Let `τ : x ⟶ t` be a `0`-truncation of an object of an ∞-topos. Every subobject `m : v ⟶ x` is
the pullback along `τ` of a subobject `j : i ⟶ t`, namely of the image of `v` in `t`. -/
theorem exists_isPullbackSquare_of_isLocalizationMorphism (hX : IsInfinityTopos.{u, u + 1} X)
    {v x t : X _⦋0⦌} {τ : Edge x t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm τ.edge))
    {m : Edge v x} (hm : IsTruncatedMorphism (-1) m) :
    ∃ (i w : X _⦋0⦌) (j : Edge i t) (m' : Edge w x) (q : Edge w i)
      (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X) (φ : HomotopyCategory.mk v ≅ HomotopyCategory.mk w),
      IsTruncatedMorphism (-1) j ∧ IsPullbackSquare s ∧ IsSquareWithSides s m' q τ j ∧
        φ.hom ≫ homMk m' = homMk m := by
  have hp := hX.isNConnective_of_isLocalizationMorphism (by norm_num) hτ
  rw [zero_add] at hp
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom (homMk m ≫ homMk τ)
  obtain ⟨i, e, j, h, he, hj⟩ :=
    hX.exists_connective_truncated_factorization (n := -1) (by norm_num) f
  rw [neg_add_cancel] at he
  obtain ⟨w, m', q, s, hs, hs'⟩ := exists_isPullbackSquare_isSquareWithSides
    hX.connectivityAmbient.isCartesianFibration τ j
  obtain ⟨φ, h₁, -⟩ := hX.exists_iso_pullback_image hp hm ((isNConnective_zero_iff e).1 he) hj
    (hf.symm.trans h.symm) hs hs'
  exact ⟨i, w, j, m', q, s, φ, hj, hs, hs', h₁⟩

end IsInfinityTopos

end HigherToposTheory
