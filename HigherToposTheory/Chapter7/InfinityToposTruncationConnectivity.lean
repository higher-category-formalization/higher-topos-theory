module

public import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorization
public import HigherToposTheory.Chapter7.InfinityToposConnectiveTruncatedFactorization

import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter7.HomotopyDimension
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter7.InfinityToposConnectiveTruncatedFactorization
import all HigherToposTheory.Chapter7.SpacesConnectiveTruncatedFactorization

/-!
# Connectivity and truncations in an ∞-topos

Let `X` be an ∞-topos. We draw the consequences of the factorization of a morphism of `X` into an
`(n + 1)`-connective morphism followed by an `n`-truncated one.

* `IsInfinityTopos.exists_isLocalizationMorphism_truncated`: every object `x` has an `n`-truncation
  `x ⟶ t`, and this morphism is `(n + 1)`-connective. So the `n`-truncated objects form a reflective
  subcategory (`IsInfinityTopos.isReflectiveSubcategory_truncated`). This is the existence part of
  [HTT Proposition 5.5.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=515) for ∞-topoi.
* `IsInfinityTopos.isNConnective_iff_isFinal_of_isLocalizationMorphism`: an object `x` is
  `n`-connective if and only if its `(n - 1)`-truncation is a final object ([HTT Proposition
  6.5.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679)).
* `IsInfinityTopos.isNConnective_iff_forall_isIso_nativePrecomposition`: a morphism `f : x ⟶ y` is
  `(n + 1)`-connective if and only if `Map_{/y}(id_y, w) ⟶ Map_{/y}(f, w)` is an equivalence for
  every `n`-truncated object `w` of `X_{/y}` ([HTT Corollary
  6.5.1.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=680)).
* `IsInfinityTopos.exists_isNConnective_map_areHomotopic`: a connective morphism of a left exact
  localization comes from a connective morphism of the same finite degree. [HTT Remark
  6.5.1.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=680) does not exclude the degree
  `∞`, where the statement fails.
* `IsInfinityTopos.isNConnective_of_isPushout`: the pushout of an `n`-connective morphism is
  `n`-connective, for `-1 ≤ n ≤ ∞` ([HTT Corollary
  6.5.1.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=682)).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace IsInfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-! ### Truncations -/

/-- **HTT Proposition 5.5.6.18 for ∞-topoi**, on objects. For `n ≥ -2`, every object `x` of an
∞-topos has an `n`-truncation `τ : x ⟶ t`. Moreover `τ` is `(n + 1)`-connective. -/
theorem exists_isLocalizationMorphism_truncated (hX : IsInfinityTopos.{u, u + 1} X) {n : ℤ}
    (hn : -2 ≤ n) (x : X _⦋0⦌) : ∃ (t : X _⦋0⦌) (τ : Edge x t),
      IsLocalizationMorphism (truncatedObjectProperty n X) (SSet.yonedaEquiv.symm τ.edge) ∧
        IsNConnective (connectivityDegreeOfInt (n + 1)) τ := by
  obtain ⟨o, ho⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨f, hf₁, hf₀⟩ := ho.exists_hom x
  obtain ⟨t, τ, p, -, hτ, hp⟩ :=
    hX.exists_connective_truncated_factorization hn (Edge.mk f hf₁ hf₀)
  have ht : IsTruncatedObject n t := (isTruncatedObject_source_iff_isTruncatedMorphism
    (((isTruncatedObject_neg_two_iff_isFinal o).2 ho).mono hn) p).2 hp
  exact ⟨t, τ, (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ).2
    ⟨ht, fun _ hz ↦ hX.connectivityAmbient.isIso_nativePrecomposition τ hτ hz⟩, hτ⟩

/-- **HTT Proposition 5.5.6.18 for ∞-topoi.** For `n ≥ -2`, the `n`-truncated objects of an ∞-topos
form a reflective subcategory. -/
theorem isReflectiveSubcategory_truncated (hX : IsInfinityTopos.{u, u + 1} X) {n : ℤ}
    (hn : -2 ≤ n) : IsReflectiveSubcategory (truncatedObjectProperty n X) := by
  refine (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism _).2 fun x ↦ ?_
  obtain ⟨t, τ, hτ, -⟩ := hX.exists_isLocalizationMorphism_truncated hn x
  refine ⟨_, ?_, hτ⟩
  have h := τ.δ_one_yonedaEquiv_symm
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'

/-- Two localizations of the same object are equivalent under this object. -/
private theorem exists_iso_of_isLocalizationMorphism {P : ObjectProperty X.HomotopyCategory}
    {x t t' : X _⦋0⦌} {τ : Edge x t} {τ' : Edge x t'}
    (h : IsLocalizationMorphism P (SSet.yonedaEquiv.symm τ.edge))
    (h' : IsLocalizationMorphism P (SSet.yonedaEquiv.symm τ'.edge)) :
    ∃ i : HomotopyCategory.mk t ≅ HomotopyCategory.mk t', homMk τ ≫ i.hom = homMk τ' := by
  have ht := ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition P τ).1 h).1
  have ht' := ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition P τ').1 h').1
  obtain ⟨a, ha⟩ := (h.bijective_homMk_comp ht').2 (homMk τ')
  obtain ⟨b, hb⟩ := (h'.bijective_homMk_comp ht).2 (homMk τ)
  dsimp only at ha hb
  refine ⟨⟨a, b, (h.bijective_homMk_comp ht).1 ?_, (h'.bijective_homMk_comp ht').1 ?_⟩, ha⟩
  · dsimp only
    rw [← Category.assoc, ha, hb, Category.comp_id]
  · dsimp only
    rw [← Category.assoc, hb, ha, Category.comp_id]

/-- For `n ≥ -2`, the map from an object of an ∞-topos to its `n`-truncation is
`(n + 1)`-connective. -/
theorem isNConnective_of_isLocalizationMorphism (hX : IsInfinityTopos.{u, u + 1} X) {n : ℤ}
    (hn : -2 ≤ n) {x t : X _⦋0⦌} {τ : Edge x t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty n X) (SSet.yonedaEquiv.symm τ.edge)) :
    IsNConnective (connectivityDegreeOfInt (n + 1)) τ := by
  obtain ⟨t', τ', hτ', h⟩ := hX.exists_isLocalizationMorphism_truncated hn x
  obtain ⟨i, hi⟩ := exists_iso_of_isLocalizationMorphism hτ hτ'
  exact (isNConnective_iff_of_commSq (Iso.refl _) i (hi.trans (Category.id_comp _).symm) _).2 h

/-- **HTT Proposition 6.5.1.12.** Let `x` be an object of an ∞-topos, let `n ≥ -1`, and let
`τ : x ⟶ t` be an `(n - 1)`-truncation of `x`. Then `x` is `n`-connective, that is, the morphism
`f` from `x` to a final object `o` is `n`-connective, if and only if `t` is a final object. -/
theorem isNConnective_iff_isFinal_of_isLocalizationMorphism (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℤ} (hn : -1 ≤ n) {x t o : X _⦋0⦌} (ho : IsFinal X o) (f : Edge x o) {τ : Edge x t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty (n - 1) X)
      (SSet.yonedaEquiv.symm τ.edge)) :
    IsNConnective (connectivityDegreeOfInt n) f ↔ IsFinal X t := by
  have hn' : -2 ≤ n - 1 := by omega
  have hoP (o : X _⦋0⦌) (ho : IsFinal X o) : IsTruncatedObject (n - 1) o :=
    ((isTruncatedObject_neg_two_iff_isFinal o).2 ho).mono hn'
  constructor
  · intro hf
    have hf' : IsLocalizationMorphism (truncatedObjectProperty (n - 1) X)
        (SSet.yonedaEquiv.symm f.edge) :=
      (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ f).2 ⟨hoP o ho, fun _ hz ↦
        hX.connectivityAmbient.isIso_nativePrecomposition f (by rwa [sub_add_cancel]) hz⟩
    obtain ⟨i, -⟩ := exists_iso_of_isLocalizationMorphism hf' hτ
    exact (isTruncatedObject_neg_two_iff_isFinal t).1
      ((isTruncatedObject_iff_of_iso i (-2)).1 ((isTruncatedObject_neg_two_iff_isFinal o).2 ho))
  · intro ht
    have h := hX.isNConnective_of_isLocalizationMorphism hn' hτ
    rw [sub_add_cancel] at h
    exact (isNConnective_iff_of_isFinal ho ht (Iso.refl _) f τ _).2 h

/-! ### Detection of connective morphisms -/

/-- **HTT Corollary 6.5.1.14.** Let `n ≥ -2`. A morphism `f : x ⟶ y` of an ∞-topos is
`(n + 1)`-connective if and only if `Map_{/y}(id_y, w) ⟶ Map_{/y}(f, w)` is an equivalence for
every `n`-truncated object `w` of the slice `X_{/y}`. The map is precomposition with a morphism `e`
from `f` to the final object `id_y` of the slice. -/
theorem isNConnective_iff_forall_isIso_nativePrecomposition (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℤ} (hn : -2 ≤ n) {x y : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    {f : Edge x y} (e : Edge (overcategoryVertex f) (overcategoryVertex (Edge.id y))) :
    IsNConnective (connectivityDegreeOfInt (n + 1)) f ↔ ∀ w, IsTruncatedObject n w →
      IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm e.edge)) := by
  obtain ⟨z, g, p, hgp, hg, hp⟩ := hX.exists_connective_truncated_factorization hn f
  exact hX.connectivityAmbient.isNConnective_iff_of_factorization hn hgp hg hp e

/-- **HTT Remark 6.5.1.15**, corrected to finite degrees. Let `L : X ⟶ Y` be a left exact
localization of ∞-topoi and let `f` be an `n`-connective morphism of `Y`, for an integer `n`. Then
`f` is equivalent in `Fun(Δ¹, Y)` to `L f₀` for an `n`-connective morphism `f₀` of `X`. The printed
remark does not restrict `n`, and it fails for `n = ∞`: in `X = Fun(K, 𝒮)` every `∞`-connective
morphism is an equivalence, but not in an ∞-topos `Y` which is not hypercomplete. See
`IsInfinityTopos.not_forall_exists_isNConnective_top_map_areHomotopic` in
`HigherToposTheory/Chapter7/PresheavesHypercomplete.lean`. -/
theorem exists_isNConnective_map_areHomotopic (hX : IsInfinityTopos.{u, u + 1} X)
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) {L : X ⟶ Y}
    {R : Y ⟶ X} (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) {n : ℤ} {x y : Y _⦋0⦌} {f : Edge x y}
    (hf : IsNConnective (connectivityDegreeOfInt n) f) :
    ∃ (x₀ y₀ : X _⦋0⦌) (f₀ : Edge x₀ y₀), IsNConnective (connectivityDegreeOfInt n) f₀ ∧
      AreHomotopic (SSet.yonedaEquiv.symm (f₀.map L).edge : (Δ[1] : SSet.{u + 1}) ⟶ Y)
        (SSet.yonedaEquiv.symm f.edge) := by
  have hY' := hY.connectivityAmbient
  obtain ⟨i, hi⟩ := exists_iso_of_isFullyFaithful hAdj hR
  obtain hn | hn := lt_or_ge n 0
  · exact ⟨_, _, f.map R, by rw [connectivityDegreeOfInt_of_neg hn]; exact isNConnective_bot _,
      areHomotopic_of_commSq _ _ (hi f)⟩
  have hlim ⦃K : SSet.{u + 1}⦄ (_ : K.Finite) (q : K ⟶ X) : ∃ c, IsInfinityLimit q c := by
    obtain ⟨c, hc, hc'⟩ := hX.connectivityAmbient.exists_isLimitDiagram K q
    exact ⟨(simplicialOvercategoryVertexEquiv q).symm ⟨c, hc⟩,
      (isInfinityLimit_iff_isLimitDiagram q _).2 (by rwa [Equiv.apply_symm_apply])⟩
  -- Factor `R f`. The image of the truncated factor is truncated and connective.
  obtain ⟨z, g, p, hgp, hg, hp⟩ :=
    hX.exists_connective_truncated_factorization (n := n - 1) (by omega) (f.map R)
  have hgpL : homMk (g.map L) ≫ homMk (p.map L) = homMk ((f.map R).map L) :=
    ((mapHomotopyCategory L).map_comp _ _).symm.trans (congrArg (mapHomotopyCategory L).map hgp)
  have hgL : IsNConnective (connectivityDegreeOfInt n) (g.map L) := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    rw [sub_add_cancel, connectivityDegreeOfInt_natCast] at hg
    rw [connectivityDegreeOfInt_natCast]
    exact hX.connectivityAmbient.isNConnective_map_of_isLeftExact hY' hL
      (fun _ _ _ h ↦ hAdj.isEffectiveEpimorphism_map hL h) m hg
  have hpL : IsIso (homMk (p.map L)) :=
    hY'.isIso_homMk_of_isNConnective_of_isTruncatedMorphism (n := n - 1)
      (by
        rw [sub_add_cancel]
        exact (hY'.isNConnective_iff_comp hgpL hgL).2
          ((isNConnective_iff_of_commSq (i x) (i y) (hi f) _).2 hf))
      (hL.isTruncatedMorphism_map hlim _ p hp)
  refine ⟨_, z, g, by rwa [sub_add_cancel] at hg, areHomotopic_of_commSq (i x)
    (@asIso _ _ _ _ _ hpL ≪≫ i y) ?_⟩
  rw [Iso.trans_hom, asIso_hom, ← Category.assoc, hgpL, hi f]

/-! ### Pushouts -/

/-- **HTT Corollary 6.5.1.17.** In an ∞-topos, a pushout `g` of an `n`-connective morphism `f` is
`n`-connective. The degree `n` is `-1`, a natural number or `∞`. -/
theorem isNConnective_of_isPushout (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot (WithTop ℕ)}
    {x x' y y' : X _⦋0⦌} {f : Edge x x'} {g : Edge y y'}
    {F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hF : IsColimitDiagram (arrowCoherentPushoutSquare F))
    (hF₀ : edgeOfArrowVertex (edgeSource F) = SSet.yonedaEquiv.symm f.edge)
    (hF₁ : edgeOfArrowVertex (edgeTarget F) = SSet.yonedaEquiv.symm g.edge)
    (hf : IsNConnective n f) : IsNConnective n g := by
  have key (m : ℕ) (hf : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) f) :
      IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) g := by
    have hm : connectivityDegreeOfInt ((m : ℤ) - 1 + 1) =
        ((m : WithTop ℕ) : WithBot (WithTop ℕ)) := by
      rw [sub_add_cancel, connectivityDegreeOfInt_natCast]
    rw [← hm] at hf ⊢
    obtain ⟨z, h, p, hhp, hh, hp⟩ :=
      hX.exists_connective_truncated_factorization (n := (m : ℤ) - 1) (by omega) g
    exact hX.connectivityAmbient.isNConnective_of_isPushout_of_factorization (by omega) hF hF₀ hF₁
      hf hhp hh hp
  induction n with
  | bot => exact isNConnective_bot g
  | coe n =>
    induction n with
    | top => exact isNConnective_top_iff.2 fun m ↦ key m (isNConnective_top_iff.1 hf m)
    | coe m => exact key m hf

end IsInfinityTopos

end HigherToposTheory
