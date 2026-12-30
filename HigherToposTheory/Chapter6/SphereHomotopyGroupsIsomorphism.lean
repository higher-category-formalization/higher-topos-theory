module

public import HigherToposTheory.Chapter6.LeibnizCotensorConnectivity
public import HigherToposTheory.Chapter6.HomotopyGroupMaps
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter7.ArrowsOverEdge

/-!
# Homotopy groups across a truncation: invertibility of the induced map

This module proves **HTT Lemma 6.5.1.9** in its full printed form: let `X` be an ∞-topos and let
`p : x ⟶ y` be an `n`-truncation of an object `x` of `X`. Then for every `k ≤ n`, the map
`π_k(x) ⟶ p^* π_k(y)` induced by `p` (`cotensorComponentsMap` from `HomotopyGroupMaps.lean`) is
an **isomorphism** in the homotopy category of the slice `X_{/x}` (and preserves base points).

More generally, the same holds for every `(k + 1)`-connective morphism `p : x ⟶ y`.

## Proof

1. By Leibniz-cotensor connectivity (`ConnectivityAmbient.isNConnective_leibnizCotensor_gapMap`,
   with `m = 1`), since `p : x ⟶ y` is `(k + 1)`-connective, the gap map
   `γ : x ^ Sᵏ ⟶ p^* (y ^ Sᵏ)` has `1`-connective underlying morphism in `X`.
2. Since `σ' : y ^ Sᵏ ⟶ t'` is a `0`-truncation in `X_{/y}`, its underlying morphism in `X` is
   `1`-connective (`IsInfinityTopos.isNConnective_map_of_isLocalizationMorphism_zero`), and pulling
   back along `p` preserves `1`-connectivity (`P.isPullbackSquare_morphismSquare`,
   `ConnectivityAmbient.isNConnective_of_isPullbackSquare`) and `0`-truncatedness
   (`isTruncatedObject_slicePullback_functor`).
3. Hence the composite `γ ≫ p^* σ' : x ^ Sᵏ ⟶ p^* t'` has `1`-connective image in `X` and
   `0`-truncated target in `X_{/x}`, so it is a `0`-truncation in `X_{/x}`
   (`ConnectivityAmbient.isLocalizationMorphism_overcategory`).
4. By naturality of `P.overEdge` and the defining equation `cotensorComponentsMap_comp`, the map
   `χ : t ⟶ p^* t'` representing `cotensorComponentsMap` satisfies `σ ≫ χ = γ ≫ p^* σ'`. Since
   both `σ` and `γ ≫ p^* σ'` are `0`-truncations of `x ^ Sᵏ`, `χ` is an isomorphism in `Ho(X_{/x})`.

## Main results

- `IsInfinityTopos.isIso_pullbackMap_of_isNConnective`: for a `(k + 1)`-connective morphism `p`
  and a `SlicePullback P` along `p`, the induced map `π_k(x) ⟶ P.functor (π_k(y))` representing
  `cotensorComponentsMap` is an isomorphism.
- `IsInfinityTopos.isIso_pullbackSquareMap_of_isNConnective`: the same for any pullback square of
  `π_k(y)` along `p`.
- `IsInfinityTopos.isIso_pullbackMap_of_isLocalizationMorphism_truncated` and
  `IsInfinityTopos.isIso_pullbackSquareMap_of_isLocalizationMorphism_truncated`: **HTT Lemma
  6.5.1.9** for an `n`-truncation `p : x ⟶ y` and `k ≤ n`.
- `IsInfinityTopos.exists_isIso_homotopyGroupMap_of_isLocalizationMorphism_truncated`: strengthens
  `exists_sphereHomotopyGroupMap` for an `n`-truncation `p` and `k ≤ n` with `IsIso` of the
  induced map `π_k(x) ⟶ p^* π_k(y)`.

See [HTT, Lemma 6.5.1.9, p. 661](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace IsInfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)

include hX

private theorem isNConnective_succ_of_isLocalizationMorphism_truncated {n : ℤ} {k : ℕ}
    (hk : (k : ℤ) ≤ n) {x y : X _⦋0⦌} {p : Edge x y}
    (hp : IsLocalizationMorphism (truncatedObjectProperty n X) (SSet.yonedaEquiv.symm p.edge)) :
    IsNConnective (((1 + k : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p := by
  have h := hX.isNConnective_of_isLocalizationMorphism (by omega) hp
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
    connectivityDegreeOfInt_natCast] at h
  exact h.mono (by exact_mod_cast (show 1 + k ≤ m + 1 by omega))

/-- **Invertibility of the induced map on `π_k` for `(k + 1)`-connective morphisms (`SlicePullback`
form).** Let `p : x ⟶ y` be a `(k + 1)`-connective morphism of an ∞-topos `X`, let `c₀` and `c₁`
be limit cones for `x ^ Sᵏ` and `y ^ Sᵏ`, and let `σ : x ^ Sᵏ ⟶ t` and `σ' : y ^ Sᵏ ⟶ t'` be
`0`-truncations in `X_{/x}` and `X_{/y}`. For any `SlicePullback P` along `p`, the morphism
`χ : t ⟶ P.functor t'` in `Ho(X_{/x})` representing `cotensorComponentsMap p ...` is an
isomorphism. -/
theorem isIso_pullbackMap_of_isNConnective (k : ℕ) {x y : X _⦋0⦌} {p : Edge x y}
    (hp : IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p)
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[k + 1] : SSet.{u + 1}) ⟶ X}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁)
    (j : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {σ : Edge (cotensorEvaluation c₀ hc₀ j) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    {σ' : Edge (cotensorEvaluation c₁ hc₁ j) t'}
    (hσ' : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ'.edge))
    (ht' : IsTruncatedObject 0 t')
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm p.edge))
    {χ : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (P.functor.app (op ⦋0⦌) t')}
    (hχ : homotopyCategoryMap (ArrowsOver.ofSource p) χ ≫ homMk (P.overEdge t') =
      cotensorComponentsMap p hX.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁ j hσ σ' ht') :
    IsIso χ := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hPt' : IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) t') :=
    isTruncatedObject_slicePullback_functor P ht'
  -- Step 1: Extract the Leibniz-cotensor gap map `γ : x ^ Sᵏ ⟶ P.functor (y ^ Sᵏ)`.
  have hB (w : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
      (v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
      Function.Bijective fun φ : HomotopyCategory.mk w ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) v) ↦
          homotopyCategoryMap (ArrowsOver.ofSource p) φ ≫ homMk (P.overEdge v) :=
    (ArrowsOver.bijective_comp (P.overEdge v) (P.isCartesianEdge_overEdge v)
      (ArrowsOver.ofSource_app_toInterval _ _ _)).comp (ArrowsOver.bijective_map_ofSource w _)
  obtain ⟨γ_hom, hγ_hom⟩ := (hB (cotensorEvaluation c₀ hc₀ j) (cotensorEvaluation c₁ hc₁ j)).2
    (arrowConeSquareClass p hc₀ hc₁ hlim₁ j)
  obtain ⟨γ, hγ_eq⟩ : ∃ γ : Edge (cotensorEvaluation c₀ hc₀ j)
      (P.functor.app (op ⦋0⦌) (cotensorEvaluation c₁ hc₁ j)), homMk γ = γ_hom :=
    exists_edge_of_homotopyCategory_hom γ_hom
  rw [← hγ_eq] at hγ_hom
  -- Step 2: By Leibniz-cotensor connectivity (`m = 1`), `γ` has `1`-connective image in `X`.
  have hp' : IsNConnective (((1 + k : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p := by
    rwa [show 1 + k = k + 1 by omega]
  have hγ_conn : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (γ.map (simplicialOvercategoryProjection _)) :=
    (hX.connectivityAmbient.isNConnective_leibnizCotensor_gapMap k 1 hp' hc₀ hc₁ hlim₀ hlim₁ j
      P hγ_hom).1
  -- Step 3: `P.functor σ'` has `1`-connective image in `X`.
  have hσ'_conn : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (σ'.map (simplicialOvercategoryProjection _)) := by
    have h := hX.isNConnective_map_of_isLocalizationMorphism_zero σ' hσ'
    rwa [show (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) by rfl, connectivityDegreeOfInt_natCast] at h
  have hPσ'_sq : IsSquareWithSides (P.morphismSquare (SSet.yonedaEquiv.symm σ'.edge))
      (P.edge (cotensorEvaluation c₁ hc₁ j)) ((σ'.map P.functor).map (simplicialOvercategoryProjection _))
      (σ'.map (simplicialOvercategoryProjection _)) (P.edge t') :=
    ⟨P.yonedaEquiv_symm_edge_source σ', P.yonedaEquiv_symm_map_functor σ',
      P.yonedaEquiv_symm_map_projection σ', P.yonedaEquiv_symm_edge_target σ'⟩
  have hPσ'_conn : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      ((σ'.map P.functor).map (simplicialOvercategoryProjection _)) :=
    hX.connectivityAmbient.isNConnective_of_isPullbackSquare
      ((isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare _))
      hPσ'_sq.swapSelfProduct hσ'_conn
  -- Step 4: The composite `ρ = γ ≫ P.functor σ'` is a `0`-truncation in `X_{/x}`.
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Edge (cotensorEvaluation c₀ hc₀ j) (P.functor.app (op ⦋0⦌) t'),
      homMk ρ = homMk γ ≫ homMk (σ'.map P.functor) :=
    exists_edge_of_homotopyCategory_hom (homMk γ ≫ homMk (σ'.map P.functor))
  have hρ_proj : homMk (γ.map (simplicialOvercategoryProjection _)) ≫
      homMk ((σ'.map P.functor).map (simplicialOvercategoryProjection _)) =
      homMk (ρ.map (simplicialOvercategoryProjection _)) := by
    have h := congrArg (mapHomotopyCategory (simplicialOvercategoryProjection _)).map hρ
    rw [Functor.map_comp] at h
    exact h.symm
  have hρ_conn : IsNConnective (connectivityDegreeOfInt (0 + 1))
      (ρ.map (simplicialOvercategoryProjection _)) := by
    rw [show (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) by rfl, connectivityDegreeOfInt_natCast]
    exact hX.connectivityAmbient.isNConnective_comp hρ_proj hγ_conn hPσ'_conn
  have hρ_loc : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm ρ.edge) :=
    hX.connectivityAmbient.isLocalizationMorphism_overcategory (n := 0) ρ hρ_conn hPt'
  -- Step 5: Verify `homMk σ ≫ χ = homMk ρ` in `Ho(X_{/x})`.
  have hσχ : homMk σ ≫ χ = homMk ρ := by
    apply (hB (cotensorEvaluation c₀ hc₀ j) t').1
    dsimp only
    rw [homotopyCategoryMap_comp, Category.assoc, hχ, cotensorComponentsMap_comp, ← hγ_hom,
      Category.assoc, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk,
      P.homMk_overEdge_naturality σ', ← Category.assoc, ← homotopyCategoryMap_homMk,
      ← homotopyCategoryMap_homMk, ← homotopyCategoryMap_comp, ← hρ]
  -- Step 6: Since both `σ` and `ρ = σ ≫ χ` are `0`-truncations, `χ` is an isomorphism.
  obtain ⟨ht, hbij_σ⟩ := (isLocalizationMorphism_zero_iff_bijective σ).1 hσ
  obtain ⟨-, hbij_ρ⟩ := (isLocalizationMorphism_zero_iff_bijective ρ).1 hρ_loc
  obtain ⟨ψ, hψ⟩ := (hbij_ρ t ht).2 (homMk σ)
  dsimp only at hψ
  refine ⟨⟨ψ, (hbij_σ t ht).1 ?_, (hbij_ρ (P.functor.app (op ⦋0⦌) t') hPt').1 ?_⟩⟩
  · dsimp only
    rw [← Category.assoc, hσχ, hψ, Category.comp_id]
  · dsimp only
    rw [← Category.assoc, hψ, hσχ, Category.comp_id]

/-- **Invertibility of the induced map on `π_k` for `(k + 1)`-connective morphisms (arbitrary
pullback square form).** Let `p : x ⟶ y` be a `(k + 1)`-connective morphism of an ∞-topos `X`,
let `σ : x ^ Sᵏ ⟶ t` and `σ' : y ^ Sᵏ ⟶ overcategoryVertex r` be `0`-truncations in `X_{/x}` and
`X_{/y}`, and let `s : Δ¹ ⊗ Δ¹ ⟶ X` be any pullback square of `r : w ⟶ y` along `p` with left
side `f' : z ⟶ x`. Then the unique morphism `χ : t ⟶ overcategoryVertex f'` in `Ho(X_{/x})`
compatible with `cotensorComponentsMap` via `hs.overEdge` is an isomorphism. -/
theorem isIso_pullbackSquareMap_of_isNConnective (k : ℕ) {x y z w : X _⦋0⦌} {p : Edge x y}
    (hp : IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p)
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[k + 1] : SSet.{u + 1}) ⟶ X}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁)
    (j : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {r : Edge w y}
    {σ : Edge (cotensorEvaluation c₀ hc₀ j) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    {σ' : Edge (cotensorEvaluation c₁ hc₁ j) (overcategoryVertex r)}
    (hσ' : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ'.edge))
    (ht' : IsTruncatedObject 0 (overcategoryVertex r))
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hs_pb : IsPullbackSquare s)
    {f' : Edge z x} {g' : Edge z w} (hs : IsSquareWithSides s f' g' p r)
    {χ : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (overcategoryVertex f')}
    (hχ : homotopyCategoryMap (ArrowsOver.ofSource p) χ ≫ homMk hs.overEdge =
      cotensorComponentsMap p hX.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁ j hσ σ' ht') :
    IsIso χ := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration p
  have hBP (u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
      Function.Bijective fun φ : HomotopyCategory.mk u ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (overcategoryVertex r)) ↦
          homotopyCategoryMap (ArrowsOver.ofSource p) φ ≫ homMk (P.overEdge (overcategoryVertex r)) :=
    (ArrowsOver.bijective_comp (P.overEdge (overcategoryVertex r))
      (P.isCartesianEdge_overEdge (overcategoryVertex r))
      (ArrowsOver.ofSource_app_toInterval _ _ _)).comp (ArrowsOver.bijective_map_ofSource u _)
  have hBs (u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
      Function.Bijective fun φ : HomotopyCategory.mk u ⟶
        HomotopyCategory.mk (overcategoryVertex f') ↦
          homotopyCategoryMap (ArrowsOver.ofSource p) φ ≫ homMk hs.overEdge :=
    (ArrowsOver.bijective_comp hs.overEdge (hs.isCartesianEdge_overEdge hs_pb)
      (ArrowsOver.ofSource_app_toInterval _ _ _)).comp (ArrowsOver.bijective_map_ofSource u _)
  obtain ⟨u, hu⟩ := (hBs (P.functor.app (op ⦋0⦌) (overcategoryVertex r))).2
    (homMk (P.overEdge (overcategoryVertex r)))
  obtain ⟨v, hv⟩ := (hBP (overcategoryVertex f')).2 (homMk hs.overEdge)
  dsimp only at hu hv
  have huv : u ≫ v = 𝟙 _ := (hBP _).1 (by
    dsimp only
    rw [homotopyCategoryMap_comp, Category.assoc, hv, hu, ← HomotopyCategory.homMk_id,
      homotopyCategoryMap_homMk, Edge.map_id, HomotopyCategory.homMk_id, Category.id_comp])
  have hvu : v ≫ u = 𝟙 _ := (hBs _).1 (by
    dsimp only
    rw [homotopyCategoryMap_comp, Category.assoc, hu, hv, ← HomotopyCategory.homMk_id,
      homotopyCategoryMap_homMk, Edge.map_id, HomotopyCategory.homMk_id, Category.id_comp])
  have hu_iso : IsIso u := ⟨⟨v, huv, hvu⟩⟩
  obtain ⟨χP, hχP⟩ := (hBP t).2
    (cotensorComponentsMap p hX.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁ j hσ σ' ht')
  dsimp only at hχP
  have hχP_iso : IsIso χP :=
    hX.isIso_pullbackMap_of_isNConnective k hp hc₀ hc₁ hlim₀ hlim₁ j hσ hσ' ht' P hχP
  have hχ_eq : χ = χP ≫ u := (hBs t).1 (by
    dsimp only
    rw [homotopyCategoryMap_comp, Category.assoc, hu, hχP, hχ])
  rw [hχ_eq]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hχP_iso hu_iso

/-- **HTT Lemma 6.5.1.9 (`SlicePullback` form).** Let `p : x ⟶ y` be an `n`-truncation of an
object `x` of an ∞-topos `X`, and let `k ≤ n`. Then the map `π_k(x) ⟶ p^* π_k(y)` induced by `p`
(`cotensorComponentsMap`) is an isomorphism in `Ho(X_{/x})`.

See [HTT, Lemma 6.5.1.9, p. 661](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679). -/
theorem isIso_pullbackMap_of_isLocalizationMorphism_truncated {n : ℤ} {k : ℕ} (hk : (k : ℤ) ≤ n)
    {x y : X _⦋0⦌} {p : Edge x y}
    (hp : IsLocalizationMorphism (truncatedObjectProperty n X) (SSet.yonedaEquiv.symm p.edge))
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[k + 1] : SSet.{u + 1}) ⟶ X}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁)
    (j : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {σ : Edge (cotensorEvaluation c₀ hc₀ j) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    {σ' : Edge (cotensorEvaluation c₁ hc₁ j) t'}
    (hσ' : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ'.edge))
    (ht' : IsTruncatedObject 0 t')
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm p.edge))
    {χ : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (P.functor.app (op ⦋0⦌) t')}
    (hχ : homotopyCategoryMap (ArrowsOver.ofSource p) χ ≫ homMk (P.overEdge t') =
      cotensorComponentsMap p hX.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁ j hσ σ' ht') :
    IsIso χ := by
  have hp' : IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p := by
    have h := hX.isNConnective_succ_of_isLocalizationMorphism_truncated hk hp
    rwa [show 1 + k = k + 1 by omega] at h
  exact hX.isIso_pullbackMap_of_isNConnective k hp' hc₀ hc₁ hlim₀ hlim₁ j hσ hσ' ht' P hχ

/-- **HTT Lemma 6.5.1.9 (pullback square form).** Let `p : x ⟶ y` be an `n`-truncation of an
object `x` of an ∞-topos `X`, and let `k ≤ n`. For any pullback square `s` of `π_k(y)` along `p`
with left side `f'`, the induced map `π_k(x) ⟶ p^* π_k(y)` (`cotensorComponentsMap`) is an
isomorphism in `Ho(X_{/x})`.

See [HTT, Lemma 6.5.1.9, p. 661](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679). -/
theorem isIso_pullbackSquareMap_of_isLocalizationMorphism_truncated {n : ℤ} {k : ℕ}
    (hk : (k : ℤ) ≤ n) {x y z w : X _⦋0⦌} {p : Edge x y}
    (hp : IsLocalizationMorphism (truncatedObjectProperty n X) (SSet.yonedaEquiv.symm p.edge))
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[k + 1] : SSet.{u + 1}) ⟶ X}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁)
    (j : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {r : Edge w y}
    {σ : Edge (cotensorEvaluation c₀ hc₀ j) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    {σ' : Edge (cotensorEvaluation c₁ hc₁ j) (overcategoryVertex r)}
    (hσ' : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ'.edge))
    (ht' : IsTruncatedObject 0 (overcategoryVertex r))
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hs_pb : IsPullbackSquare s)
    {f' : Edge z x} {g' : Edge z w} (hs : IsSquareWithSides s f' g' p r)
    {χ : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (overcategoryVertex f')}
    (hχ : homotopyCategoryMap (ArrowsOver.ofSource p) χ ≫ homMk hs.overEdge =
      cotensorComponentsMap p hX.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁ j hσ σ' ht') :
    IsIso χ := by
  have hp' : IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p := by
    have h := hX.isNConnective_succ_of_isLocalizationMorphism_truncated hk hp
    rwa [show 1 + k = k + 1 by omega] at h
  exact hX.isIso_pullbackSquareMap_of_isNConnective k hp' hc₀ hc₁ hlim₀ hlim₁ j hσ hσ' ht' hs_pb hs hχ

/-- **HTT Lemma 6.5.1.9 (`IsSphereHomotopyGroup` form for `(k + 1)`-connective morphisms).** Let
`p : x ⟶ y` be a `(k + 1)`-connective morphism of an ∞-topos `X`, let `(t, b)` and
`(overcategoryVertex r, b')` be the homotopy groups `π_k(x)` and `π_k(y)`, and let `s` be any
pullback square of `r` along `p` with left side `f'`. Then the induced map
`χ : t ⟶ overcategoryVertex f'` representing `cotensorComponentsMap` preserves base points and is
an isomorphism in `Ho(X_{/x})`. -/
theorem exists_isIso_homotopyGroupMap_of_isNConnective (k : ℕ)
    {j : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌} {x y z w : X _⦋0⦌} {p : Edge x y}
    (hp : IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsSphereHomotopyGroup k j b)
    {r : Edge w y} {b' : Edge (overcategoryVertex (Edge.id y)) (overcategoryVertex r)}
    (hb' : IsSphereHomotopyGroup k j b')
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hs_pb : IsPullbackSquare s)
    {f' : Edge z x} {g' : Edge z w} (hs : IsSquareWithSides s f' g' p r) :
    ∃ (c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[k + 1] : SSet.{u + 1}) ⟶ X)
      (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
      (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
      (hlim₁ : IsLimitDiagram c₁)
      (σ : Edge (cotensorEvaluation c₀ hc₀ j) t)
      (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
      (σ' : Edge (cotensorEvaluation c₁ hc₁ j) (overcategoryVertex r))
      (_ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ'.edge))
      (χ : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (overcategoryVertex f')),
      IsLimitDiagram c₀ ∧
        homotopyCategoryMap (ArrowsOver.ofSource p) χ ≫ homMk hs.overEdge =
          cotensorComponentsMap p hX.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁ j hσ σ'
            hb'.isTruncatedObject ∧
        homotopyCategoryMap (ArrowsOver.ofSource p) (homMk b) ≫
          cotensorComponentsMap p hX.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁ j hσ σ'
            hb'.isTruncatedObject =
          homMk (identityArrowSquare p) ≫ homotopyCategoryMap (ArrowsOver.ofTarget p) (homMk b') ∧
        IsIso χ := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨c₀, c₁, hc₀, hc₁, hlim₁, σ, hσ, σ', hσ', hlim₀, hbase⟩ :=
    hX.exists_sphereHomotopyGroupMap p hb hb'
  have hBs : Function.Bijective fun φ : HomotopyCategory.mk t ⟶
      HomotopyCategory.mk (overcategoryVertex f') ↦
        homotopyCategoryMap (ArrowsOver.ofSource p) φ ≫ homMk hs.overEdge :=
    (ArrowsOver.bijective_comp hs.overEdge (hs.isCartesianEdge_overEdge hs_pb)
      (ArrowsOver.ofSource_app_toInterval _ _ _)).comp (ArrowsOver.bijective_map_ofSource t _)
  obtain ⟨χ, hχ⟩ := hBs.2
    (cotensorComponentsMap p hX.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁ j hσ σ'
      hb'.isTruncatedObject)
  exact ⟨c₀, c₁, hc₀, hc₁, hlim₁, σ, hσ, σ', hσ', χ, hlim₀, hχ, hbase,
    hX.isIso_pullbackSquareMap_of_isNConnective k hp hc₀ hc₁ hlim₀ hlim₁ j hσ hσ'
      hb'.isTruncatedObject hs_pb hs hχ⟩

/-- **HTT Lemma 6.5.1.9.** Let `X` be an ∞-topos, let `p : x ⟶ y` be an `n`-truncation of `x`,
and let `k ≤ n`. Then `p` induces an isomorphism `π_k(x) ≃ p^* π_k(y)` in `Ho(X_{/x})` compatible
with base points.

See [HTT, Lemma 6.5.1.9, p. 661](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679). -/
theorem exists_isIso_homotopyGroupMap_of_isLocalizationMorphism_truncated {n : ℤ} {k : ℕ}
    (hk : (k : ℤ) ≤ n) {j : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌} {x y z w : X _⦋0⦌} {p : Edge x y}
    (hp : IsLocalizationMorphism (truncatedObjectProperty n X) (SSet.yonedaEquiv.symm p.edge))
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsSphereHomotopyGroup k j b)
    {r : Edge w y} {b' : Edge (overcategoryVertex (Edge.id y)) (overcategoryVertex r)}
    (hb' : IsSphereHomotopyGroup k j b')
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hs_pb : IsPullbackSquare s)
    {f' : Edge z x} {g' : Edge z w} (hs : IsSquareWithSides s f' g' p r) :
    ∃ (c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[k + 1] : SSet.{u + 1}) ⟶ X)
      (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
      (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
      (hlim₁ : IsLimitDiagram c₁)
      (σ : Edge (cotensorEvaluation c₀ hc₀ j) t)
      (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
      (σ' : Edge (cotensorEvaluation c₁ hc₁ j) (overcategoryVertex r))
      (_ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ'.edge))
      (χ : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (overcategoryVertex f')),
      IsLimitDiagram c₀ ∧
        homotopyCategoryMap (ArrowsOver.ofSource p) χ ≫ homMk hs.overEdge =
          cotensorComponentsMap p hX.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁ j hσ σ'
            hb'.isTruncatedObject ∧
        homotopyCategoryMap (ArrowsOver.ofSource p) (homMk b) ≫
          cotensorComponentsMap p hX.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁ j hσ σ'
            hb'.isTruncatedObject =
          homMk (identityArrowSquare p) ≫ homotopyCategoryMap (ArrowsOver.ofTarget p) (homMk b') ∧
        IsIso χ := by
  have hp' : IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p := by
    have h := hX.isNConnective_succ_of_isLocalizationMorphism_truncated hk hp
    rwa [show 1 + k = k + 1 by omega] at h
  exact hX.exists_isIso_homotopyGroupMap_of_isNConnective k hp' hb hb' hs_pb hs

end IsInfinityTopos

end

end HigherToposTheory
