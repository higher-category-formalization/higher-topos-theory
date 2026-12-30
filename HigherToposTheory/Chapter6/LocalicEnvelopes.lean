module

public import HigherToposTheory.Chapter6.LocalicTopoi
public import HigherToposTheory.Chapter6.NToposRemarks

import all HigherToposTheory.Chapter6.LocalicTopoi
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.LocalicPresheafCharacterization
import HigherToposTheory.Chapter6.ZeroTopoiGeometricMorphisms
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# Localic envelopes of `m`-topoi (HTT Proposition 6.4.5.7)

[HTT Proposition 6.4.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=674) (April 9, 2017,
printed p. 656): let `0 ≤ m ≤ n ≤ ∞` and let `Y` be an `m`-topos. There exist an `n`-topos `X` and
a categorical equivalence `f : τ≤m-1 X ⟶ Y` such that, for every `n`-topos `Z`, composition with
`f` induces an equivalence `θ : Fun_*(Z, X) ⟶ Fun_*(τ≤m-1 Z, Y)`.

The case `m = n` is `IsNTopos.hasLocalicEnvelope_self` (`LocalicTopoi`). This file proves the
statement for all finite `m ≤ n` and for finite `m` with `n = ∞`, following the printed proof.

* By Theorem 6.4.1.5, `Y ≃ Shv≤m-1(C)` for a small `m`-category `C` with finite limits and a
  Grothendieck topology (`IsNTopos.exists_siteSheafEquivalence_with_finiteLimits`). We take
  `X = Shv≤n-1(C) = τ≤n-1 Shv(C)` and `f` the composite of the canonical isomorphism
  `τ≤m-1 τ≤n-1 Shv(C) ≅ τ≤m-1 Shv(C)` with an inverse of the equivalence `Y ≃ Shv≤m-1(C)`.
* By Theorem 6.4.1.5, an `n`-topos `Z` is equivalent to `τ≤n-1 Z₀` for an ∞-topos `Z₀`
  (`IsNTopos.exists_infinityTopos_truncatedObjects_equivalence`). The comparison map `θ` is
  invariant under this replacement (`categoricalEquivalences_localicComparison_iff`), because
  composition with a categorical equivalence is a categorical equivalence on `Fun_*`
  (`categoricalEquivalences_geometricPrecomp` and `categoricalEquivalences_geometricPostcomp`,
  from `ZeroTopoiGeometricMorphisms`).
* For `Z = τ≤n-1 Z₀`, Lemma 6.4.5.6 at levels `n` and `m` shows that the two restriction maps
  `θ' : Fun_*(Z₀, Shv(C)) ⟶ Fun_*(Z, X)` and `θ'' : Fun_*(Z₀, Shv(C)) ⟶ Fun_*(τ≤m-1 Z₀, Shv≤m-1(C))`
  are equivalences. The printed triangle `θ ∘ θ' = θ''` commutes up to the canonical isomorphisms
  `τ≤m-1 τ≤n-1 ≅ τ≤m-1`, strictly as maps of simplicial sets
  (`truncationRestriction_comp_truncationRestriction`), so `θ` is an equivalence.

Universes: the presentation results of Theorem 6.4.1.5 used here are stated for `n`-topoi in
`SSet.{u + 1}` with `u`-small sites (`IsNTopos.{u, u + 1}`), so the result is
`HasLocalicEnvelope.{u, u + 1}`.

## Main results

- `geometricPrecomp_comp_geometricPostcomp` and `geometricPrecomp_comp_truncationRestriction`:
  composition with equivalences commutes with itself and with restriction to truncated objects.
- `geometricPrecomp_localicComparison` and `categoricalEquivalences_localicComparison_iff`:
  invariance of `θ` under replacing `Z` by an equivalent `n`-topos.
- `truncationRestriction_comp_truncationRestriction`: restricting to `k`-truncated and then to
  `l`-truncated objects is restricting to `l`-truncated objects.
- `IsNTopos.hasLocalicEnvelope`: **HTT Proposition 6.4.5.7** for finite `m ≤ n`.
- `infinityLocalicComparison`, `HasInfinityLocalicEnvelope` and
  `IsNTopos.hasInfinityLocalicEnvelope`: the case of finite `m` and `n = ∞`, where `X = Shv(C)`.
  For `m = n = ∞` the printed proof takes `X = Y` and `θ` is the identity; that case is not stated.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

section General

variable {A Z X Y P : SSet.{w}}

/-- Precomposition and postcomposition commute. -/
theorem geometricPrecomp_comp_geometricPostcomp [A.Quasicategory] [Z.Quasicategory]
    [X.Quasicategory] [Y.Quasicategory] (e : A ⟶ Z) (he : categoricalEquivalences e)
    (f : X ⟶ Y) (hf : categoricalEquivalences f) :
    geometricPrecomp (X := X) e he ≫ geometricPostcomp f hf =
      geometricPostcomp f hf ≫ geometricPrecomp e he := by
  apply (cancel_mono (geometricMorphisms A Y).ι).1
  simp only [Category.assoc, geometricPostcomp_ι, geometricPrecomp_ι, geometricPostcomp_ι_assoc,
    geometricPrecomp_ι_assoc]
  rw [(pre e).naturality f]

/-- **Restriction to truncated objects commutes with precomposition.** For a categorical
equivalence `e : A ⟶ Z`, restricting `Fun_*(Z, P) ⟶ Fun_*(A, P)` to `k`-truncated objects gives
precomposition with `τ≤k e`. -/
theorem geometricPrecomp_comp_truncationRestriction {k : ℤ} [A.Quasicategory] [Z.Quasicategory]
    [(truncatedObjects k A : SSet.{w}).Quasicategory]
    [(truncatedObjects k Z : SSet.{w}).Quasicategory]
    (hA : AdmitsFiniteColimits A.op) (hZ : AdmitsFiniteColimits Z.op)
    (hP : AdmitsFiniteColimits P.op) (e : A ⟶ Z) (he : categoricalEquivalences e)
    (heT : ∀ x : A _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (e.app (op ⦋0⦌) x))
    (heT' : categoricalEquivalences (truncatedObjectsMap e k heT)) :
    geometricPrecomp (X := P) e he ≫ truncationRestriction hA hP k =
      truncationRestriction hZ hP k ≫ geometricPrecomp (truncatedObjectsMap e k heT) heT' := by
  apply (cancel_mono ((geometricMorphisms _ _).ι ≫
    (ihom (truncatedObjects k A : SSet.{w})).map (truncatedObjects k P).ι)).1
  calc (geometricPrecomp (X := P) e he ≫ truncationRestriction hA hP k) ≫
        (geometricMorphisms _ _).ι ≫ (ihom _).map (truncatedObjects k P).ι
      = (geometricMorphisms Z P).ι ≫ (pre e).app P ≫ (pre (truncatedObjects k A).ι).app P := by
        rw [Category.assoc, truncationRestriction_ι_map, geometricPrecomp_ι_assoc]
    _ = (geometricMorphisms Z P).ι ≫ (pre ((truncatedObjects k A).ι ≫ e)).app P := by
        rw [pre_map, NatTrans.comp_app]
    _ = (geometricMorphisms Z P).ι ≫
          (pre (truncatedObjectsMap e k heT ≫ (truncatedObjects k Z).ι)).app P := by
        rw [truncatedObjectsMap_ι]
    _ = (truncationRestriction hZ hP k ≫ (geometricMorphisms _ _).ι ≫
          (ihom _).map (truncatedObjects k P).ι) ≫ (pre (truncatedObjectsMap e k heT)).app P := by
        rw [truncationRestriction_ι_map, pre_map, NatTrans.comp_app, Category.assoc]
    _ = (truncationRestriction hZ hP k ≫ geometricPrecomp (truncatedObjectsMap e k heT) heT') ≫
          (geometricMorphisms _ _).ι ≫ (ihom _).map (truncatedObjects k P).ι := by
        simp only [Category.assoc, geometricPrecomp_ι_assoc]
        rw [← (pre (truncatedObjectsMap e k heT)).naturality]

/-- **Iterated restriction to truncated objects.** For `l ≤ k`, restricting
`Fun_*(W, P) ⟶ Fun_*(τ≤k W, τ≤k P) ⟶ Fun_*(τ≤l τ≤k W, τ≤l τ≤k P)` agrees, after the canonical
isomorphisms `τ≤l τ≤k ≅ τ≤l` (`truncatedObjectsTruncatedIso`), with restricting
`Fun_*(W, P) ⟶ Fun_*(τ≤l W, τ≤l P)`. The square commutes strictly. -/
theorem truncationRestriction_comp_truncationRestriction {W : SSet.{w}} [W.Quasicategory]
    [P.Quasicategory] (hW : AdmitsFiniteColimits W.op) (hP : AdmitsFiniteColimits P.op)
    {k l : ℤ} (h : l ≤ k) :
    truncationRestriction hW hP k ≫
        truncationRestriction (admitsFiniteColimits_op_truncatedObjects hW k)
          (admitsFiniteColimits_op_truncatedObjects hP k) l ≫
        geometricPostcomp (truncatedObjectsTruncatedIso hP h).hom
          (categoricalEquivalences.of_isIso _) =
      truncationRestriction hW hP l ≫
        geometricPrecomp (truncatedObjectsTruncatedIso hW h).hom
          (categoricalEquivalences.of_isIso _) := by
  apply (cancel_mono ((geometricMorphisms _ _).ι ≫
    (ihom (truncatedObjects l (truncatedObjects k W : SSet.{w}) : SSet.{w})).map
      (truncatedObjects l P).ι)).1
  calc (truncationRestriction hW hP k ≫
        truncationRestriction (admitsFiniteColimits_op_truncatedObjects hW k)
          (admitsFiniteColimits_op_truncatedObjects hP k) l ≫
        geometricPostcomp (truncatedObjectsTruncatedIso hP h).hom
          (categoricalEquivalences.of_isIso _)) ≫
        (geometricMorphisms _ _).ι ≫ (ihom _).map (truncatedObjects l P).ι
      = truncationRestriction hW hP k ≫
          (truncationRestriction (admitsFiniteColimits_op_truncatedObjects hW k)
            (admitsFiniteColimits_op_truncatedObjects hP k) l ≫ (geometricMorphisms _ _).ι ≫
              (ihom _).map (truncatedObjects l (truncatedObjects k P : SSet.{w})).ι) ≫
            (ihom _).map (truncatedObjects k P).ι := by
        simp only [Category.assoc, geometricPostcomp_ι_assoc]
        rw [← Functor.map_comp, truncatedObjectsTruncatedIso_hom_ι, Functor.map_comp]
    _ = (truncationRestriction hW hP k ≫ (geometricMorphisms _ _).ι ≫
          (ihom _).map (truncatedObjects k P).ι) ≫
            (pre (truncatedObjects l (truncatedObjects k W : SSet.{w})).ι).app P := by
        rw [truncationRestriction_ι_map]
        simp only [Category.assoc, NatTrans.naturality]
    _ = (geometricMorphisms W P).ι ≫ (pre ((truncatedObjects l
          (truncatedObjects k W : SSet.{w})).ι ≫ (truncatedObjects k W).ι)).app P := by
        rw [truncationRestriction_ι_map, pre_map, NatTrans.comp_app, Category.assoc]
    _ = (geometricMorphisms W P).ι ≫ (pre ((truncatedObjectsTruncatedIso hW h).hom ≫
          (truncatedObjects l W).ι)).app P := by
        rw [truncatedObjectsTruncatedIso_hom_ι]
    _ = (truncationRestriction hW hP l ≫ geometricPrecomp (truncatedObjectsTruncatedIso hW h).hom
          (categoricalEquivalences.of_isIso _)) ≫
          (geometricMorphisms _ _).ι ≫ (ihom _).map (truncatedObjects l P).ι := by
        simp only [Category.assoc, geometricPrecomp_ι_assoc]
        rw [← (pre (truncatedObjectsTruncatedIso hW h).hom).naturality,
          reassoc_of% (truncationRestriction_ι_map hW hP l), pre_map, NatTrans.comp_app]

end General

/-! ### Invariance of `θ` under equivalences of the source -/

/-- **The square comparing `θ` for equivalent `n`-topoi.** For a categorical equivalence
`e : Z ⟶ Z'` of `n`-topoi, precomposition with `e` and with `τ≤m-1 e` intertwine the comparison
maps `θ` of HTT Proposition 6.4.5.7 for `Z'` and for `Z`. -/
theorem geometricPrecomp_localicComparison {n : ℕ} (m : ℕ) {Z Z' X Y : SSet.{max (u + 1) v}}
    (hZ : IsNTopos.{u, v} n Z) (hZ' : IsNTopos.{u, v} n Z') (hX : IsNTopos.{u, v} n X)
    [Y.Quasicategory] (f : (truncatedObjects ((m : ℤ) - 1) X : SSet) ⟶ Y)
    (hf : categoricalEquivalences f) (e : Z ⟶ Z') (he : categoricalEquivalences e) :
    letI : Z.Quasicategory := hZ.quasicategory
    letI : Z'.Quasicategory := hZ'.quasicategory
    geometricPrecomp e he ≫ localicComparison m hZ hX f hf =
      localicComparison m hZ' hX f hf ≫
        geometricPrecomp (truncatedObjectsMap e ((m : ℤ) - 1)
          fun x hx ↦ (isTruncatedObject_iff_of_categoricalEquivalence he x).2 hx)
          (categoricalEquivalences_truncatedObjectsMap he _) := by
  let : Z.Quasicategory := hZ.quasicategory
  let : Z'.Quasicategory := hZ'.quasicategory
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects ((m : ℤ) - 1) Z : SSet).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects ((m : ℤ) - 1) Z' : SSet).Quasicategory :=
    fullSubcategory_quasicategory _
  simp only [localicComparison]
  rw [← Category.assoc, geometricPrecomp_comp_truncationRestriction hZ.admitsFiniteColimits_op
    hZ'.admitsFiniteColimits_op hX.admitsFiniteColimits_op e he _
    (categoricalEquivalences_truncatedObjectsMap he _), Category.assoc,
    geometricPrecomp_comp_geometricPostcomp, Category.assoc]

/-- **Invariance of `θ` under equivalences of the source.** If `Z` and `Z'` are categorically
equivalent `n`-topoi, the comparison map `θ` of HTT Proposition 6.4.5.7 is an equivalence for `Z`
if and only if it is one for `Z'`. -/
theorem categoricalEquivalences_localicComparison_iff {n : ℕ} (m : ℕ)
    {Z Z' X Y : SSet.{max (u + 1) v}}
    (hZ : IsNTopos.{u, v} n Z) (hZ' : IsNTopos.{u, v} n Z') (hX : IsNTopos.{u, v} n X)
    [Y.Quasicategory] (f : (truncatedObjects ((m : ℤ) - 1) X : SSet) ⟶ Y)
    (hf : categoricalEquivalences f) {e : Z ⟶ Z'} (he : categoricalEquivalences e) :
    categoricalEquivalences (localicComparison m hZ hX f hf) ↔
      categoricalEquivalences (localicComparison m hZ' hX f hf) := by
  let : Z.Quasicategory := hZ.quasicategory
  let : Z'.Quasicategory := hZ'.quasicategory
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) Z : SSet).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects ((m : ℤ) - 1) Z' : SSet).Quasicategory :=
    fullSubcategory_quasicategory _
  have hsq := geometricPrecomp_localicComparison m hZ hZ' hX f hf e he
  have ha := categoricalEquivalences_geometricPrecomp (X := X) e he
  have hb := categoricalEquivalences_geometricPrecomp (X := Y) _
    (categoricalEquivalences_truncatedObjectsMap he ((m : ℤ) - 1))
  constructor
  · intro hθ
    have h := categoricalEquivalences.comp_mem _ _ ha hθ
    rw [hsq] at h
    exact categoricalEquivalences.of_postcomp _ _ hb h
  · intro hθ
    have h := categoricalEquivalences.comp_mem _ _ hθ hb
    rw [← hsq] at h
    exact categoricalEquivalences.of_precomp _ _ ha h

/-! ### HTT Proposition 6.4.5.7 -/

set_option linter.checkUnivs false in
/-- **HTT Proposition 6.4.5.7** for finite `0 ≤ m ≤ n`. Let `Y` be an `m`-topos. There exist an
`n`-topos `X` and a categorical equivalence `f : τ≤m-1 X ⟶ Y` such that, for every `n`-topos `Z`,
`θ : Fun_*(Z, X) ⟶ Fun_*(τ≤m-1 Z, Y)` (restriction to `(m-1)`-truncated objects followed by
composition with `f`) is an equivalence of ∞-categories. Here `X = Shv≤n-1(C)` for a presentation
`Y ≃ Shv≤m-1(C)` of `Y` by a small `m`-category `C` with finite limits and a Grothendieck
topology. -/
theorem IsNTopos.hasLocalicEnvelope {m n : ℕ} (hmn : m ≤ n) {Y : SSet.{u + 1}}
    (hY : IsNTopos.{u, u + 1} m Y) :
    letI : Y.Quasicategory := hY.quasicategory
    HasLocalicEnvelope.{u, u + 1} m n Y := by
  let : Y.Quasicategory := hY.quasicategory
  obtain ⟨C, _, hCm, hCfin, J, eY, heY⟩ := hY.exists_siteSheafEquivalence_with_finiteLimits
  have hCn : IsNCategory (n : ℤ) C := hCm.of_le (by exact_mod_cast hmn)
  let S : SSet.{u + 1} := SiteSheaves.sheavesOnSite J
  have hS : IsInfinityTopos.{u, u + 1} S := isInfinityTopos_sheavesOnSite J
  let : S.Quasicategory := hS.quasicategory
  have hSfin := hS.admitsFiniteColimits_op
  have hlk : (m : ℤ) - 1 ≤ (n : ℤ) - 1 := by omega
  let : (truncatedObjects ((n : ℤ) - 1) S : SSet).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects ((m : ℤ) - 1) S : SSet).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects ((m : ℤ) - 1) (truncatedObjects ((n : ℤ) - 1) S : SSet) :
    SSet).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨g, hg₁, hg₂⟩ := (categoricalEquivalences_iff_exists_inverse eY).1 heY
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨eY, hg₂, hg₁⟩
  let iX := truncatedObjectsTruncatedIso hSfin hlk
  have hiX : categoricalEquivalences iX.hom := categoricalEquivalences.of_isIso _
  have hf : categoricalEquivalences (iX.hom ≫ g) := categoricalEquivalences.comp_mem _ _ hiX hg
  have hX : IsNTopos.{u, u + 1} n (truncatedObjects ((n : ℤ) - 1) S : SSet) :=
    hS.isNTopos_truncatedObjects n
  refine ⟨_, hX, iX.hom ≫ g, hf, fun Z hZ ↦ ?_⟩
  obtain ⟨Z₀, _, hZ₀, eZ, heZ⟩ := hZ.exists_infinityTopos_truncatedObjects_equivalence
  have hZ' : IsNTopos.{u, u + 1} n (truncatedObjects ((n : ℤ) - 1) Z₀ : SSet) :=
    hZ₀.isNTopos_truncatedObjects n
  refine (categoricalEquivalences_localicComparison_iff m hZ hZ' hX _ hf heZ).2 ?_
  have hZ₀fin := hZ₀.admitsFiniteColimits_op
  let : (truncatedObjects ((n : ℤ) - 1) Z₀ : SSet).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects ((m : ℤ) - 1) Z₀ : SSet).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects ((m : ℤ) - 1) (truncatedObjects ((n : ℤ) - 1) Z₀ : SSet) :
    SSet).Quasicategory := fullSubcategory_quasicategory _
  -- Lemma 6.4.5.6 at levels `n` and `m`.
  have hθn : categoricalEquivalences (truncationRestriction hZ₀fin hSfin ((n : ℤ) - 1)) :=
    (isLocalic_sheavesOnSite hCn hCfin J).2 Z₀ hZ₀
  have hθm : categoricalEquivalences (truncationRestriction hZ₀fin hSfin ((m : ℤ) - 1)) :=
    (isLocalic_sheavesOnSite hCm hCfin J).2 Z₀ hZ₀
  have hcomp := truncationRestriction_comp_truncationRestriction hZ₀fin hSfin hlk
  have hθ : truncationRestriction hZ₀fin hSfin ((n : ℤ) - 1) ≫
      localicComparison m hZ' hX (iX.hom ≫ g) hf =
        truncationRestriction hZ₀fin hSfin ((m : ℤ) - 1) ≫
          geometricPrecomp (truncatedObjectsTruncatedIso hZ₀fin hlk).hom
            (categoricalEquivalences.of_isIso _) ≫ geometricPostcomp g hg := by
    simp only [localicComparison]
    rw [← geometricPostcomp_comp iX.hom hiX g hg hf, ← Category.assoc, ← Category.assoc,
      ← Category.assoc (truncationRestriction hZ₀fin hSfin _), Category.assoc _ _
        (geometricPostcomp iX.hom hiX), hcomp, Category.assoc]
  refine categoricalEquivalences.of_precomp _ _ hθn ?_
  rw [hθ]
  exact categoricalEquivalences.comp_mem _ _ hθm (categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_geometricPrecomp _ _) (categoricalEquivalences_geometricPostcomp g hg))


/-! ### The case `n = ∞` -/

/-- **The comparison map `θ` of HTT Proposition 6.4.5.7 for `n = ∞`**: for ∞-topoi `Z` and `X`
and `f : τ≤m-1 X ⟶ Y`, restriction to `(m-1)`-truncated objects followed by composition with `f`,
`Fun_*(Z, X) ⟶ Fun_*(τ≤m-1 Z, Y)`. -/
def infinityLocalicComparison (m : ℕ) {Z X Y : SSet.{max (u + 1) v}}
    (hZ : IsInfinityTopos.{u, v} Z) (hX : IsInfinityTopos.{u, v} X) [Y.Quasicategory]
    (f : (truncatedObjects ((m : ℤ) - 1) X : SSet) ⟶ Y) (hf : categoricalEquivalences f) :
    (geometricMorphisms Z X : SSet) ⟶
      (geometricMorphisms (truncatedObjects ((m : ℤ) - 1) Z : SSet) Y : SSet) :=
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
  truncationRestriction hZ.admitsFiniteColimits_op hX.admitsFiniteColimits_op _ ≫
    geometricPostcomp f hf

set_option linter.checkUnivs false in
/-- **The statement of HTT Proposition 6.4.5.7 for finite `m` and `n = ∞`**: there are an
∞-topos `X` and an equivalence `f : τ≤m-1 X ⟶ Y` such that, for every ∞-topos `Z`,
`θ : Fun_*(Z, X) ⟶ Fun_*(τ≤m-1 Z, Y)` is an equivalence of ∞-categories. -/
@[expose] def HasInfinityLocalicEnvelope (m : ℕ) (Y : SSet.{max (u + 1) v}) [Y.Quasicategory] :
    Prop :=
  ∃ (X : SSet.{max (u + 1) v}) (hX : IsInfinityTopos.{u, v} X)
    (f : (truncatedObjects ((m : ℤ) - 1) X : SSet) ⟶ Y) (hf : categoricalEquivalences f),
    ∀ (Z : SSet.{max (u + 1) v}) (hZ : IsInfinityTopos.{u, v} Z),
      categoricalEquivalences (infinityLocalicComparison m hZ hX f hf)

set_option linter.checkUnivs false in
/-- **HTT Proposition 6.4.5.7** for finite `m` and `n = ∞`. Every `m`-topos `Y` is `τ≤m-1 X` for
an ∞-topos `X` such that `θ : Fun_*(Z, X) ⟶ Fun_*(τ≤m-1 Z, Y)` is an equivalence for every
∞-topos `Z`. Here `X = Shv(C)` for a presentation `Y ≃ Shv≤m-1(C)`, and `θ` is an equivalence by
Lemma 6.4.5.6. -/
theorem IsNTopos.hasInfinityLocalicEnvelope {m : ℕ} {Y : SSet.{u + 1}}
    (hY : IsNTopos.{u, u + 1} m Y) :
    letI : Y.Quasicategory := hY.quasicategory
    HasInfinityLocalicEnvelope.{u, u + 1} m Y := by
  let : Y.Quasicategory := hY.quasicategory
  obtain ⟨C, _, hCm, hCfin, J, eY, heY⟩ := hY.exists_siteSheafEquivalence_with_finiteLimits
  let S : SSet.{u + 1} := SiteSheaves.sheavesOnSite J
  have hS : IsInfinityTopos.{u, u + 1} S := isInfinityTopos_sheavesOnSite J
  let : S.Quasicategory := hS.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) S : SSet).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨g, hg₁, hg₂⟩ := (categoricalEquivalences_iff_exists_inverse eY).1 heY
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨eY, hg₂, hg₁⟩
  refine ⟨S, hS, g, hg, fun Z hZ ↦ ?_⟩
  exact categoricalEquivalences.comp_mem _ _ ((isLocalic_sheavesOnSite hCm hCfin J).2 Z hZ)
    (categoricalEquivalences_geometricPostcomp g hg)

end

end HigherToposTheory
