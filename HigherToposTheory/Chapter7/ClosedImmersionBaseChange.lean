module

public import HigherToposTheory.Chapter7.CellLikeToposFibres

import HigherToposTheory.Chapter5.AccKappaSubcategory
import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.MonomorphismPullbackSquares
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter7.CellLikeToposFibres
import all HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
# HTT Corollary 7.3.2.13: closed immersions are stable under base change

[HTT Corollary 7.3.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=781). Let
```
X' ---> X
|       |
p'      p
v       v
Y' ---> Y
```
be a pullback square in the ∞-category `RTop` of ∞-topoi. If `p_*` is a closed immersion, then so
is `p'_*`.

A pullback square of `RTop` with given sides is `IsToposFiberProduct`. Every edge of `RTop` is the
edge of a geometric morphism, so this is no restriction. A closed immersion is `IsClosedImmersion`
(HTT Definition 7.3.2.6).

## Proof

Write `p_* = j_* e_*`, where `j_* : Y/U ⟶ Y` is the inclusion of a closed subtopos and `e_*` is an
equivalence. Let `q_* : Y' ⟶ Y` be the lower side and `V = q^* U`. By HTT Proposition 7.3.2.12 the
square with sides `i_* : Y'/V ⟶ Y'`, `j_*` and `q_*` is a pullback square of `RTop`. The inclusions
`i_*` and `j_*` are monomorphisms of `RTop`, and so is `p'_*`, as a base change of `p_*`. The two
pullback properties give morphisms `k : X' ⟶ Y'/V` and `l : Y'/V ⟶ X'` of `RTop` with `i k ≃ p'`
and `p' l ≃ i`. Since `i` and `p'` are monomorphisms, `k` and `l` are inverse to each other. So `k`
is an equivalence and `p'_* ≃ i_* k_*` as functors. The functor `p'_*` therefore factors through
`Y'/V`, and the factorization is homotopic to the equivalence `k_*`.

## Main results

- `isToposFiberProduct_swap`: transposing a pullback square of `RTop`.
- `isClosedImmersion_of_isToposFiberProduct`: the corollary.
- `isClosedImmersion_top_of_isToposFiberProduct`: the corollary for the transposed square.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.ProperGeometricMorphisms HigherToposTheory.ClosedSubtoposPullback
open HigherToposTheory.ClosedComplementSubtopos HigherToposTheory.ClosedSubtoposLocalization
open HigherToposTheory.ClosedSubtoposFiberProduct HigherToposTheory.CellLikeProperMorphisms
open HigherToposTheory.CellLikeToposFibres
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

universe u

namespace HigherToposTheory.ClosedImmersionBaseChange

noncomputable section

variable {X' X Y' Y : SSet.{u + 1}}

/-- Transposing a pullback square of `RTop`: if `q'` and `p'` exhibit `X'` as the fiber product of
`p` and `q`, then `p'` and `q'` exhibit `X'` as the fiber product of `q` and `p`. -/
theorem isToposFiberProduct_swap {q' : GeometricMorphism.{u, u + 1} X' X}
    {p' : GeometricMorphism.{u, u + 1} X' Y'} {p : GeometricMorphism.{u, u + 1} X Y}
    {q : GeometricMorphism.{u, u + 1} Y' Y} (h : IsToposFiberProduct q' p' p q) :
    IsToposFiberProduct p' q' q p := by
  obtain ⟨σ, hσ, hT, hB, hL, hR⟩ := h
  exact ⟨(β_ Δ[1] Δ[1]).hom ≫ σ, (isPullbackSquare_swap σ).2 hσ, (swap_top σ).trans hL,
    (swap_bottom σ).trans hR, (swap_left σ).trans hT, (swap_right σ).trans hB⟩

/-- A triangle of geometric morphisms which commutes in the homotopy category of `RTop` commutes
up to homotopy of functors. -/
private theorem areHomotopic_of_homMk_side_comp {A B C : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} A B) (g : GeometricMorphism.{u, u + 1} B C)
    (h : GeometricMorphism.{u, u + 1} A C)
    (H : homMk (side f) ≫ homMk (side g) = homMk (side h)) :
    AreHomotopic h.pushforward (f.pushforward ≫ g.pushforward) := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq H
  let τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := SSet.yonedaEquiv.symm t.simplex ≫ rTop.ι
  have h₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = geometricMorphismEdge f ≫ rTop.ι := by
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, side_edge]
  have h₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = geometricMorphismEdge g ≫ rTop.ι := by
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, side_edge]
  have h₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = geometricMorphismEdge h ≫ rTop.ι := by
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, side_edge]
  rw [geometricMorphismEdge_ι] at h₂ h₀ h₁
  exact areHomotopic_of_twoSimplex (C₀ := toSmallQuasicategory f.sourceTopos)
    (C₁ := toSmallQuasicategory f.targetTopos) (C₂ := toSmallQuasicategory g.targetTopos)
    (f := f.pushforward) (g := g.pushforward) (h := h.pushforward) τ h₂ h₀ h₁

private theorem categoricalEquivalences_of_eqToHom_conj {A B A' B' : SSet.{u + 1}} (hA : A = A')
    (hB : B' = B) {f : A' ⟶ B'} (hf : SSet.categoricalEquivalences (eqToHom hA ≫ f ≫ eqToHom hB)) :
    SSet.categoricalEquivalences f := by
  subst hA hB
  simpa using hf

/-- A geometric morphism which is an equivalence of `RTop` is a categorical equivalence. -/
private theorem categoricalEquivalences_of_isIso_homMk_side {A B : SSet.{u + 1}}
    (e : GeometricMorphism.{u, u + 1} A B) (he : IsIso (homMk (side e))) :
    SSet.categoricalEquivalences e.pushforward := by
  rw [← isIso_homMk_mk'_iff, isIso_homMk_rTop_iff] at he
  change SSet.categoricalEquivalences
    (edgeFunctor (SSet.yonedaEquiv (geometricMorphismEdge e)).1) at he
  rw [yonedaEquiv_ι] at he
  obtain ⟨h₁, h₀, h⟩ := edgeFunctor_geometricMorphismEdge e
  rw [h] at he
  exact categoricalEquivalences_of_eqToHom_conj _ _ he

/-- **HTT Corollary 7.3.2.13.** Let
```
X' ---> X
|       |
p'      p
v       v
Y' ---> Y
```
be a pullback square in the ∞-category `RTop` of ∞-topoi and geometric morphisms. If `p_*` is a
closed immersion, then `p'_*` is a closed immersion. -/
theorem isClosedImmersion_of_isToposFiberProduct {q' : GeometricMorphism.{u, u + 1} X' X}
    {p' : GeometricMorphism.{u, u + 1} X' Y'} {p : GeometricMorphism.{u, u + 1} X Y}
    {q : GeometricMorphism.{u, u + 1} Y' Y} (h : IsToposFiberProduct q' p' p q)
    (hp : IsClosedImmersion p.pushforward) : IsClosedImmersion p'.pushforward := by
  obtain ⟨σ, hσ, hT, hB, hL, hR⟩ := h
  have hX := p.sourceTopos
  have hY := p.targetTopos
  have hY' := q.sourceTopos
  have hX' := q'.sourceTopos
  have : X.Quasicategory := hX.quasicategory
  have : Y.Quasicategory := hY.quasicategory
  have : Y'.Quasicategory := hY'.quasicategory
  have : X'.Quasicategory := hX'.quasicategory
  obtain ⟨-, U, hU, e, he, hep⟩ := hp
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences] at he
  have hσs := (isSquareWithSides_iff q' p' p q).2 ⟨hT, hB, hL, hR⟩
  -- the square of HTT Proposition 7.3.2.12 for `q` and `U`
  let V := q.inverseImage.app (op ⦋0⦌) U
  obtain ⟨iL, hiL, hiL'⟩ := isGeometricMorphism_closedSubtopos_ι hY' V
  obtain ⟨jL, hjL, hjL'⟩ := isGeometricMorphism_closedSubtopos_ι hY U
  obtain ⟨rL, hrL, hrL'⟩ := isGeometricMorphism_closedSubtoposDirectImage
    (exists_isInfinityLimit_of_isInfinityTopos hY) q.adjunction q.leftExact U
  let i : GeometricMorphism.{u, u + 1} (closedSubtopos Y' V : SSet.{u + 1}) Y' :=
    ⟨isInfinityTopos_closedSubtopos hY' V, hY', _, iL, hiL, hiL'⟩
  let j : GeometricMorphism.{u, u + 1} (closedSubtopos Y U : SSet.{u + 1}) Y :=
    ⟨isInfinityTopos_closedSubtopos hY U, hY, _, jL, hjL, hjL'⟩
  let r : GeometricMorphism.{u, u + 1} (closedSubtopos Y' V : SSet.{u + 1})
      (closedSubtopos Y U : SSet.{u + 1}) :=
    ⟨i.sourceTopos, j.sourceTopos, _, rL, hrL, hrL'⟩
  have w : r.pushforward ≫ j.pushforward = i.pushforward ≫ q.pushforward :=
    closedSubtoposDirectImage_ι q.adjunction U
  obtain ⟨τ, h₁, h₂, h₃, h₄⟩ := exists_toposSquare_of_areHomotopic r i j q
    (w ▸ AreHomotopic.refl _)
  have hτ := isPullbackSquare_of_closedSubtopos_sides q U rfl rfl h₁ h₂ h₃ h₄
  have hτs := (isSquareWithSides_iff r i j q).2 ⟨h₁, h₂, h₃, h₄⟩
  have hi := isMonomorphism_side_closedSubtopos V i rfl
  have hj := isMonomorphism_side_closedSubtopos U j rfl
  -- the equivalence `e : X ⟶ Y/U` as a geometric morphism
  let e' := GeometricMorphism.ofCategoricalEquivalences (isInfinityTopos_closedSubtopos hY U) he
  have he' : e'.pushforward = e := GeometricMorphism.ofCategoricalEquivalences_pushforward _ _
  have := isIso_homMk_side e' (he' ▸ he)
  have := isIso_homMk_side_identity hX'
  have := isIso_homMk_side_identity hY'
  have := isIso_homMk_side_identity hY
  have := isIso_homMk_side_identity i.sourceTopos
  -- `e j ≃ p` in `RTop`
  have hejp : homMk (side e') ≫ homMk (side j) =
      homMk (side p) ≫ homMk (side (identityGeometricMorphism hY)) :=
    homMk_side_comp_eq e' p j _ (by
      rw [identityGeometricMorphism_pushforward, Category.comp_id, he']
      exact hep ▸ AreHomotopic.refl _)
  -- `p` and its base change `p'` are monomorphisms of `RTop`
  have hp : IsMonomorphism (side p) := by
    obtain ⟨m, hm⟩ : ∃ m : Edge (toposVertex hX) (toposVertex hY),
        homMk m = homMk (side e') ≫ homMk (side j) :=
      exists_edge_of_homotopyCategory_hom (x := HomotopyCategory.mk (toposVertex hX))
        (y := HomotopyCategory.mk (toposVertex hY)) _
    have hmono {A B : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (f : Edge A B) (hf : IsIso (homMk f)) :
        IsMonomorphism f :=
      ((isTruncatedMorphism_neg_two_iff_isIso f).2 hf).mono (by norm_num)
    have hm' : IsMonomorphism m :=
      (isTruncatedMorphism_iff_of_homMk_comp_eq hm.symm hj).1 (hmono _ inferInstance)
    exact (isTruncatedMorphism_iff_of_homMk_comp_eq (hejp.symm.trans hm.symm)
      (hmono _ inferInstance)).2 hm'
  have hp' : IsMonomorphism (side p') := by
    obtain ⟨σ', hσ', hT', hB', hL', hR'⟩ := isToposFiberProduct_swap ⟨σ, hσ, hT, hB, hL, hR⟩
    exact hσ'.isTruncatedMorphism_left ((isSquareWithSides_iff p' q' q p).2 ⟨hT', hB', hL', hR'⟩) hp
  -- naturality of the identities
  have nq := homMk_side_naturality q
  have ni := homMk_side_naturality i
  have hqinv : homMk (side q) ≫ inv (homMk (side (identityGeometricMorphism hY))) =
      inv (homMk (side (identityGeometricMorphism hY'))) ≫ homMk (side q) := by
    rw [IsIso.comp_inv_eq, Category.assoc, nq, IsIso.inv_hom_id_assoc]
  have hiinv : homMk (side i) ≫ inv (homMk (side (identityGeometricMorphism hY'))) =
      inv (homMk (side (identityGeometricMorphism i.sourceTopos))) ≫ homMk (side i) := by
    rw [IsIso.comp_inv_eq, Category.assoc, ni, IsIso.inv_hom_id_assoc]
  -- `k : X' ⟶ Y'/V` with `i k ≃ p'`
  obtain ⟨za, hza⟩ : ∃ za : Edge (toposVertex hX') (toposVertex j.sourceTopos),
      homMk za = inv (homMk (side (identityGeometricMorphism hX'))) ≫ homMk (side q') ≫
        homMk (side e') :=
    exists_edge_of_homotopyCategory_hom (x := HomotopyCategory.mk (toposVertex hX'))
      (y := HomotopyCategory.mk (toposVertex j.sourceTopos)) _
  obtain ⟨k, hk⟩ := (hτs.isPullbackSquare_iff_of_isMonomorphism hi hj).1 hτ za (side p') (by
    have np' := homMk_side_naturality p'
    rw [hza, Category.assoc, Category.assoc, hejp, ← Category.assoc (homMk (side q')),
      hσs.homMk_comp_eq, Category.assoc, nq, ← Category.assoc (homMk (side p')), np',
      Category.assoc, IsIso.inv_hom_id_assoc])
  -- `l : Y'/V ⟶ X'` with `p' l ≃ i`
  obtain ⟨za', hza'⟩ : ∃ za' : Edge (toposVertex i.sourceTopos) (toposVertex hX),
      homMk za' = homMk (side (identityGeometricMorphism i.sourceTopos)) ≫ homMk (side r) ≫
        inv (homMk (side e')) :=
    exists_edge_of_homotopyCategory_hom (x := HomotopyCategory.mk (toposVertex i.sourceTopos))
      (y := HomotopyCategory.mk (toposVertex hX)) _
  obtain ⟨l, hl⟩ := (hσs.isPullbackSquare_iff_of_isMonomorphism hp' hp).1 hσ za' (side i) (by
    have hp₂ : homMk (side p) = homMk (side e') ≫ homMk (side j) ≫
        inv (homMk (side (identityGeometricMorphism hY))) := by
      rw [← Category.assoc, hejp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have hτc := hτs.homMk_comp_eq
    rw [hza', hp₂, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc,
      ← Category.assoc (homMk (side r)), hτc, Category.assoc, hqinv,
      ← Category.assoc (homMk (side i)), hiinv, Category.assoc, IsIso.hom_inv_id_assoc])
  -- `k` is an equivalence of `RTop`
  have hkl : homMk k ≫ homMk l = 𝟙 _ :=
    IsTruncatedMorphism.homMk_cancel hp' (by rw [Category.assoc, hl, hk, Category.id_comp])
  have hlk : homMk l ≫ homMk k = 𝟙 _ :=
    IsTruncatedMorphism.homMk_cancel hi (by rw [Category.assoc, hk, hl, Category.id_comp])
  have hkIso : IsIso (homMk k) := ⟨⟨homMk l, hkl, hlk⟩⟩
  obtain ⟨κ, rfl⟩ := exists_eq_side k
  have hκ := categoricalEquivalences_of_isIso_homMk_side κ hkIso
  -- `p'_* ≃ i_* κ_*`
  have hH : AreHomotopic p'.pushforward (κ.pushforward ≫ (closedSubtopos Y' V).ι) :=
    areHomotopic_of_homMk_side_comp κ i p' hk
  have := isClosedUnderIsomorphisms_isTrivialOn (C := Y') V
  have hrange : Subcomplex.range p'.pushforward ≤ closedSubtopos Y' V := by
    refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ ?_
    obtain ⟨θ⟩ := nonempty_iso_app_of_areHomotopic hH z
    refine (isTrivialOn Y' V).prop_of_iso θ.symm ?_
    exact (mem_fullSubcategory_obj_zero _ _).1 (κ.pushforward.app (op ⦋0⦌) z).2
  have hlift : AreHomotopic (Subcomplex.lift p'.pushforward hrange) κ.pushforward := by
    have : (closedSubtopos Y' V : SSet.{u + 1}).Quasicategory := i.sourceTopos.quasicategory
    have h₂ : AreHomotopic (Subcomplex.lift p'.pushforward hrange ≫ (closedSubtopos Y' V).ι)
        (κ.pushforward ≫ (closedSubtopos Y' V).ι) := by
      rw [Subcomplex.lift_ι]
      exact hH
    exact SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ h₂
  refine ⟨⟨_, p'.adjunction, p'.leftExact⟩, V,
    q.leftExact.isTruncatedObject_map
      (fun K _ d ↦ exists_isInfinityLimit_of_isInfinityTopos hY K d) (-1) hU,
    Subcomplex.lift p'.pushforward hrange, ?_, Subcomplex.lift_ι _ _⟩
  have : (closedSubtopos Y' V : SSet.{u + 1}).Quasicategory := i.sourceTopos.quasicategory
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  exact categoricalEquivalences_of_areHomotopic hlift.symm hκ

/-- **HTT Corollary 7.3.2.13, transposed.** In a pullback square of `RTop` as above, if the lower
side `q_*` is a closed immersion, then so is the upper side `q'_*`. -/
theorem isClosedImmersion_top_of_isToposFiberProduct {q' : GeometricMorphism.{u, u + 1} X' X}
    {p' : GeometricMorphism.{u, u + 1} X' Y'} {p : GeometricMorphism.{u, u + 1} X Y}
    {q : GeometricMorphism.{u, u + 1} Y' Y} (h : IsToposFiberProduct q' p' p q)
    (hq : IsClosedImmersion q.pushforward) : IsClosedImmersion q'.pushforward :=
  isClosedImmersion_of_isToposFiberProduct (isToposFiberProduct_swap h) hq

end

end HigherToposTheory.ClosedImmersionBaseChange
