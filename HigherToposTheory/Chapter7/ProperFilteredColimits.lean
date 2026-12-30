module

public import HigherToposTheory.Chapter6.FinalInfinityTopos
public import HigherToposTheory.Chapter7.CellLikePullback.RTopSquareCriterion
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChangeComplete
public import HigherToposTheory.Chapter7.PresheafToposProducts

import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import HigherToposTheory.Chapter6.RTopSubcategory
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits
import HigherToposTheory.Chapter7.ProductFiniteLimits
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.RightFibrationEdgeInverses
import all HigherToposTheory.Chapter6.LTopSubcategory
import all HigherToposTheory.Chapter6.ProductDiagramLegs
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChangeComplete
import all HigherToposTheory.Chapter7.ProductFiniteLimits
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
# Proper Geometric Morphisms Preserve Small Filtered Colimits (HTT Remark 7.3.1.5)

This module completes the forward direction of
[HTT Remark 7.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=770)
(Lurie, *Higher Topos Theory*, April 9, 2017 IAS edition, printed p. 752, PDF p. 770) on top of
`HigherToposTheory.Chapter7.FilteredDiagonalBaseChange`,
`HigherToposTheory.Chapter7.FilteredDiagonalBaseChangeComplete`,
`HigherToposTheory.Chapter7.PresheafToposProducts` (HTT Lemma 7.3.3.8),
`HigherToposTheory.Chapter6.FinalInfinityTopos` (HTT Proposition 6.3.4.1), and
`HigherToposTheory.Chapter7.CellLikePullback.RTopSquareCriterion`.

## Attribution

The finite-join `Finset P` cofinal reduction discharging properness ⇒ filtered-colimit preservation
from HTT Lemma 7.3.3.8 and HTT Proposition 6.3.4.1 follows the mathematical handoff by `@Yonoha` on
Hub `#3903`:
- [Hub #3903 comment 8021040865](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3903#issuecomment-8021040865)
  (applying HTT Lemma 7.3.3.8 to `C = N(Finset P)ᵒᵖ`, identifying evaluation at `∅` with
  `limitGeometricMorphism`, and deducing the right-square pullback in `RTop` via finality of
  `spaces` and pullback cancellation);
- [Hub #3903 comment 8028920734](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3903#issuecomment-8028920734)
  (literature pointer to Martini–Wolf, *Proper morphisms of ∞-topoi*, arXiv:2311.08051v3, for the
  relative filtered-`Y`-stack converse and the Sierpiński open-inclusion counterexample showing
  ordinary filtered-colimit preservation does not imply properness, formalized on `main` in
  `FilteredDiagonalBaseChangeComplete.lean` via Hub `#4151` / PR `#1976`).

## Main results

1. **Leg-homotopy invariance of binary product squares over a final object
   (`isPullbackSquare_iff_of_homotopic_productLegs`)**:
   In any quasicategory `C`, two commuting squares `σ₁, σ₂ : Δ[1] ⊗ Δ[1] ⟶ C` with final `(1, 1)`
   corners, equal `(0, 0)`, `(1, 0)`, `(0, 1)` vertices, and homotopic top and left edges are
   pullback squares simultaneously.
2. **Literal `RTop` pullback square for HTT Lemma 7.3.3.8
   (`isPullbackSquare_presheafToposProduct_spaces`)**:
   For every small quasicategory `C` admitting finite limits with final object `c₀`, every ∞-topos
   `X`, and every geometric morphism `π : X ⟶ 𝒮`, the strict `rTopSquare` for
   `P(C; X) ⟶ P(C), X ⟶ 𝒮` is a pullback square in `RTop` (`rTop.{u}`).
3. **Right-square pullback and Cartesian base-change rectangle in `RTop` for finite-colimit shapes
   (`isPullbackSquare_rightSquare_of_admitsFiniteColimits`,
   `exists_cartesianFilteredBaseChangeRectangle_of_admitsFiniteColimits`,
   `admitsFiniteColimits_nerve_finset`,
   `isPullbackSquare_rightSquare_finset`,
   `exists_cartesianFilteredBaseChangeRectangle_finset`)**:
   For every small quasicategory `A` admitting finite colimits (in particular `nerve (Finset P)`
   for any `P : Type u`), with `J = ulift A`, and every geometric morphism `p : X ⟶ Y`, every
   `rTop.{u}` square with sides `(δ_*^X, δ_*^Y, p_*^J, p_*)` is a pullback square in `RTop`, and
   for filtered `A` the base-change rectangle of HTT Remark 7.3.1.5 is unconditionally Cartesian
   in `RTop`.
4. **Unconditional forward theorem of HTT Remark 7.3.1.5
   (`isKappaContinuousOfSize_of_isProperGeometricMorphism`,
   `preservesColimitsOfShape_of_isProperGeometricMorphism`,
   `exists_leftAdjointableFilteredBaseChangeRectangle_of_isProper`)**:
   Every proper geometric morphism `p : X ⟶ Y` (HTT Definition 7.3.1.4) commutes with all
   `u`-small filtered colimits (`IsKappaContinuousOfSize p.pushforward Cardinal.aleph0.{u}`),
   preserves colimits of every `u`-small filtered shape `J`, and makes the left square of the
   base-change rectangle in `RTop` left adjointable for every `u`-small filtered `J`.

## Scope note

The relative filtered-`Y`-stack converse mentioned at the end of Remark 7.3.1.5 is explicitly left
unformulated and unproved in HTT itself; the native Sierpiński open inclusion
`FilteredDiagonalBaseChangeComplete.sierpinskiOpenInclusion` witnesses unconditionally that
ordinary filtered-colimit preservation does not imply properness. The Cartesianness of the right
square in `RTop` is proved here for all small shapes `J = ulift A` where `A` admits finite colimits
(including `ulift (nerve (Finset P))`), which suffices via cofinal replacement to prove
unconditionally that proper geometric morphisms preserve all small filtered colimits.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial HasSimplicialHomotopyInverse quasicategory_ulift_iff leftCylinderEndpoint
    rightFibrations_reflect_edgeInvStruct hasSimplicialHomotopyInverse_pullback_snd_of_fibration
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.FilteredDiagonalBaseChange
open HigherToposTheory.FilteredDiagonalBaseChangeComplete
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.PresheafToposProducts
open HigherToposTheory.CellLikePullback
open HigherToposTheory.ClosedComplementSubtopos (IsGeometricMorphism geometricMorphisms)
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u v

namespace HigherToposTheory.ProperFilteredColimits

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Leg-homotopy invariance of binary product squares over a final object -/

section ProductLegHomotopy

private theorem isIso_homMk_of_edge_eq' {C : SSet.{v}} {x₁ y₁ x₂ y₂ : C _⦋0⦌}
    (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂) (he : e₁.edge = e₂.edge)
    (h : IsIso (homMk e₁)) : IsIso (homMk e₂) := by
  have hx : x₁ = x₂ := e₁.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e₂.src_eq)
  have hy : y₁ = y₂ := e₁.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans e₂.tgt_eq)
  subst hx hy
  have hE : e₁ = e₂ := Edge.ext he
  exact hE ▸ h

/-- In any quasicategory `C`, two cones `q₁, q₂` on the same discrete diagram `p` with the same
apex and homotopic legs in `hC` are limit diagrams simultaneously. -/
private theorem isLimitDiagram_discrete_iff_of_homotopic_legs {A : Type v} {C : SSet.{v}}
    [C.Quasicategory] {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{v}) (nerve (Discrete A)) ⟶ C}
    (hbase : simplicialJoinInr (Δ[0] : SSet.{v}) (nerve (Discrete A)) ≫ q₁ =
      simplicialJoinInr (Δ[0] : SSet.{v}) (nerve (Discrete A)) ≫ q₂)
    (hapex : limitConeApex q₁ = limitConeApex q₂)
    (hlegs : ∀ a : A,
      homMk (limitConeLeg q₁ (discreteVertex a)) ≫
        eqToHom (congrArg (fun p : nerve (Discrete A) ⟶ C ↦
          HomotopyCategory.mk (p.app (op ⦋0⦌) (discreteVertex a))) hbase) =
        eqToHom (congrArg HomotopyCategory.mk hapex) ≫
          homMk (limitConeLeg q₂ (discreteVertex a))) :
    IsLimitDiagram q₁ ↔ IsLimitDiagram q₂ := by
  let p := simplicialJoinInr (Δ[0] : SSet.{v}) (nerve (Discrete A)) ≫ q₁
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let x₁ : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨q₁, rfl⟩
  let x₂ : (simplicialOvercategory p) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv p).symm ⟨q₂, hbase.symm⟩
  have hx₁ : (simplicialOvercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm x₁)).val = q₁ := by
    rw [← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
  have hx₂ : (simplicialOvercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm x₂)).val = q₂ := by
    rw [← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
  have hproj₁ : (simplicialOvercategoryProjection p).app (op ⦋0⦌) x₁ = limitConeApex q₁ := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv, hx₁,
      Equiv.symm_apply_apply]
  have hproj₂ : (simplicialOvercategoryProjection p).app (op ⦋0⦌) x₂ = limitConeApex q₂ := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv, hx₂,
      Equiv.symm_apply_apply]
  have hleg₁ (a : A) : (sliceLeg x₁ a).edge = (limitConeLeg q₁ (discreteVertex a)).edge := by
    change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv _ _).val) = SSet.yonedaEquiv _
    rw [simplicialOvercategoryVertexEquiv_apply_val, sliceValue, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, hx₁]
  have hleg₂ (a : A) : (sliceLeg x₂ a).edge = (limitConeLeg q₂ (discreteVertex a)).edge := by
    change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv _ _).val) = SSet.yonedaEquiv _
    rw [simplicialOvercategoryVertexEquiv_apply_val, sliceValue, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, hx₂]
  let r : Edge ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x₁)
      ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x₂) :=
    (Edge.id (limitConeApex q₁)).ofEq hproj₁.symm (hapex.trans hproj₂.symm)
  have hcompat : ∀ a : A, homMk r ≫ homMk (sliceLeg x₂ a) = homMk (sliceLeg x₁ a) := by
    intro a
    have hkey : ∀ {a₁ a₂ u₁ u₂ v₁ v₂ : C _⦋0⦌} (ha : a₁ = a₂)
        (hu₁ : u₁ = a₁) (hu₂ : u₂ = a₂) (hv : v₁ = v₂)
        (e₁ : Edge u₁ v₁) (e₂ : Edge u₂ v₁)
        (l₁ : Edge a₁ v₁) (l₂ : Edge a₂ v₂)
        (he₁ : e₁.edge = l₁.edge) (he₂ : e₂.edge = l₂.edge)
        (hhl : homMk l₁ ≫ eqToHom (congrArg HomotopyCategory.mk hv) =
          eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk l₂),
        homMk ((Edge.id a₁).ofEq hu₁.symm (ha.trans hu₂.symm)) ≫ homMk e₂ = homMk e₁ := by
      rintro a₁ _ u₁ u₂ v₁ _ rfl rfl rfl rfl e₁ e₂ l₁ l₂ he₁ he₂ hhl
      have he1 : e₁ = l₁ := Edge.ext he₁
      have he2 : e₂ = l₂ := Edge.ext he₂
      subst he1 he2
      change homMk (Edge.id u₂) ≫ homMk e₂ = homMk e₁
      simpa only [HomotopyCategory.homMk_id, eqToHom_refl, Category.id_comp,
        Category.comp_id] using hhl.symm
    exact hkey hapex hproj₁ hproj₂
      (congrArg (fun f : nerve (Discrete A) ⟶ C ↦ f.app (op ⦋0⦌) (discreteVertex a)) hbase)
      (sliceLeg x₁ a) (sliceLeg x₂ a) (limitConeLeg q₁ (discreteVertex a))
      (limitConeLeg q₂ (discreteVertex a)) (hleg₁ a) (hleg₂ a) (hlegs a)
  obtain ⟨e, he⟩ := exists_edge_slice r hcompat
  have hrIso : IsIso (homMk r) :=
    isIso_homMk_of_edge_eq' (Edge.id (limitConeApex q₁)) r rfl
      (by rw [HomotopyCategory.homMk_id]; infer_instance)
  have heIso : IsIso (homMk e) := by
    have hπ := (isRightFibration_iff_rightFibrations (simplicialOvercategoryProjection p)).1
      (isRightFibration_simplicialOvercategoryProjection p)
    have hmapIso : IsIso (homMk (e.map (simplicialOvercategoryProjection p))) := he ▸ hrIso
    exact (isIso_homMk_iff_nonempty_invStruct e).2
      (rightFibrations_reflect_edgeInvStruct hπ e
        ((isIso_homMk_iff_nonempty_invStruct _).1 hmapIso))
  have hFinalIff : IsFinal (simplicialOvercategory p) x₁ ↔ IsFinal (simplicialOvercategory p) x₂ := by
    rw [← isTruncatedObject_neg_two_iff_isFinal, ← isTruncatedObject_neg_two_iff_isFinal]
    exact isTruncatedObject_iff_of_iso (asIso (homMk e)) (-2)
  have h1 : IsLimitDiagram q₁ ↔ IsFinal (simplicialOvercategory p) x₁ := by
    have h := isInfinityLimit_iff_isLimitDiagram p x₁
    have hval : (simplicialOvercategoryVertexEquiv p x₁).val = q₁ :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [hval] at h
    exact h.symm
  have h2 : IsLimitDiagram q₂ ↔ IsFinal (simplicialOvercategory p) x₂ := by
    have h := isInfinityLimit_iff_isLimitDiagram p x₂
    have hval : (simplicialOvercategoryVertexEquiv p x₂).val = q₂ :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [hval] at h
    exact h.symm
  exact h1.trans (hFinalIff.trans h2.symm)

private theorem stdSimplex_one_hom_ext {f g : (Δ[1] : SSet.{v}) ⟶ (Δ[1] : SSet.{v})}
    (h0 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    (h1 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) : f = g := by
  have heval (u : (Δ[1] : SSet.{v}) ⟶ Δ[1]) (k : Fin 2) :
      stdSimplex.obj₀Equiv (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k)) =
        (stdSimplex.objEquiv (SSet.yonedaEquiv u)).toOrderHom k := by
    have hδ : SSet.const (stdSimplex.obj₀Equiv.symm k) =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      apply stdSimplex.obj₀Equiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    have hcomp := congrArg (fun m ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv m))
      (show SSet.const (stdSimplex.obj₀Equiv.symm k) ≫ u =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) ≫ u by rw [hδ])
    rw [SSet.const_comp, SSet.yonedaEquiv_const] at hcomp
    refine hcomp.trans ?_
    rw [← SSet.yonedaEquiv_naturality]
    rfl
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  rw [← heval f k, ← heval g k]
  fin_cases k
  · exact congrArg stdSimplex.obj₀Equiv h0
  · exact congrArg stdSimplex.obj₀Equiv h1

private lemma productSpanOfSquare_apexShape :
    simplicialJoinInl (Δ[0] : SSet.{v}) (nerve (Discrete (ULift.{v} Bool))) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ twoDiscreteIsoNerveBool.{v}.inv) ≫
      productSpanOfSquare (𝟙 ((Δ[1] : SSet.{v}) ⊗ Δ[1])) =
    SSet.const (squareShapeVertex 0 0) := by
  dsimp only [productSpanOfSquare]
  rw [Category.comp_id, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
    ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  exact horn22LeftConeIsoSquare_inl

private lemma productSpanOfSquare_footShape (b : Bool) :
    (SSet.const (discreteVertex (ULift.up b)) :
        (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool))) ≫
      simplicialJoinInr (Δ[0] : SSet.{v}) (nerve (Discrete (ULift.{v} Bool))) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ twoDiscreteIsoNerveBool.{v}.inv) ≫
      productSpanOfSquare (𝟙 ((Δ[1] : SSet.{v}) ⊗ Δ[1])) =
    SSet.const (if b then squareShapeVertex 0 1 else squareShapeVertex 1 0) := by
  have hBaseMap :
      (SSet.const (discreteVertex (ULift.up b)) :
        (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool))) ≫
        twoDiscreteIsoNerveBool.{v}.inv =
        if b then (coprod.inr : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}) else coprod.inl := by
    have h1 : (SSet.const (discreteVertex (ULift.up b)) :
          (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool))) =
        (if b then (coprod.inr : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}) else coprod.inl) ≫
          twoDiscreteIsoNerveBool.{v}.hom := by
      cases b
      · simp only [Bool.false_eq_true, ite_false, twoDiscreteIsoNerveBool, coprod.inl_desc]; rfl
      · simp only [ite_true, twoDiscreteIsoNerveBool, coprod.inr_desc]; rfl
    rw [h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  dsimp only [productSpanOfSquare]
  rw [Category.comp_id, ← Category.assoc (simplicialJoinInr _ _) (simplicialJoinBifunctor.map _),
    simplicialJoinInr_naturality, ← Category.assoc, ← Category.assoc,
    ← Category.assoc (SSet.const _), hBaseMap,
    Category.assoc, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _) (simplicialJoinBifunctor.map _),
    simplicialJoinInr_naturality, Category.assoc]
  have hs : simplicialJoinInr (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3)) ≫
      horn22LeftConeIsoSquare.hom =
      productSquareCospan ≫ (β_ (Δ[1] : SSet.{v}) Δ[1]).hom := by
    rw [horn22LeftConeIsoSquare_hom_eq, ← Category.assoc]; rfl
  rw [hs, ← Category.assoc, ← Category.assoc, twoDiscreteToHorn22]
  cases b
  · simp only [Bool.false_eq_true, ite_false, coprod.inl_desc, Category.assoc]
    rw [← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
    apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext; intro k; fin_cases k; rfl
  · simp only [ite_true, coprod.inr_desc, Category.assoc]
    rw [← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second]
    apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext; intro k; fin_cases k; rfl

private lemma productSpanOfSquare_legShape (b : Bool) :
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{v}) ×ₘ SSet.const (discreteVertex (ULift.up b))) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ twoDiscreteIsoNerveBool.{v}.inv) ≫
      productSpanOfSquare (𝟙 ((Δ[1] : SSet.{v}) ⊗ Δ[1])) =
    if b then leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) else SSet.ι₀ := by
  have hShape (f g : (Δ[1] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ Δ[1])
      (h0 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      (h1 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) : f = g := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex_one_hom_ext (congrArg Prod.fst h0) (congrArg Prod.fst h1)
    · exact stdSimplex_one_hom_ext (congrArg Prod.snd h0) (congrArg Prod.snd h1)
  apply hShape
  · have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}) :=
      CechTruncation.δ_one_comp_simplicialJoinStdIso_inv
    have hv0 : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        stdSimplex.δ (1 : Fin 2) := stdSimplex.δ_one_eq_const.symm
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
    change (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ _) ≫ _ =
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ _) ≫ _
    rw [hv0, ← Category.assoc, ← Category.assoc, ← Category.assoc, hδ1,
      simplicialJoinInl_naturality, Category.id_comp, Category.assoc,
      productSpanOfSquare_apexShape]
    cases b
    · apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro k; fin_cases k; rfl
    · apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro k; fin_cases k; rfl
  · have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}) :=
      CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv
    have hv1 : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        stdSimplex.δ (0 : Fin 2) := stdSimplex.δ_zero_eq_const.symm
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
    change (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ _) ≫ _ =
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ _) ≫ _
    rw [hv1, ← Category.assoc, ← Category.assoc, ← Category.assoc, hδ0,
      simplicialJoinInr_naturality, Category.assoc, Category.assoc,
      productSpanOfSquare_footShape b]
    cases b
    · apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro k; fin_cases k; rfl
    · apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro k; fin_cases k; rfl

private theorem limitConeLeg_productSpanOfSquare_edges {C : SSet.{v}}
    (σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C) :
    let q := simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{v}) ×ₘ twoDiscreteIsoNerveBool.{v}.inv) ≫ productSpanOfSquare σ
    limitConeApex q = σ.app (op ⦋0⦌) (squareShapeVertex 0 0) ∧
    (limitConeLeg q (discreteVertex (ULift.up false))).edge = SSet.yonedaEquiv (SSet.ι₀ ≫ σ) ∧
    (limitConeLeg q (discreteVertex (ULift.up true))).edge =
      SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ σ) := by
  intro q
  have hps : productSpanOfSquare σ =
      productSpanOfSquare (𝟙 ((Δ[1] : SSet.{v}) ⊗ Δ[1])) ≫ σ := by
    unfold productSpanOfSquare
    rw [Category.comp_id, Category.assoc]
  have hApex : limitConeApex q = σ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
    calc limitConeApex q
        = SSet.yonedaEquiv ((simplicialJoinInl (Δ[0] : SSet.{v})
            (nerve (Discrete (ULift.{v} Bool))) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ twoDiscreteIsoNerveBool.{v}.inv) ≫
            productSpanOfSquare (𝟙 ((Δ[1] : SSet.{v}) ⊗ Δ[1]))) ≫ σ) := by
          dsimp only [limitConeApex, q]
          rw [hps]
          simp only [Category.assoc]
      _ = σ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
          rw [productSpanOfSquare_apexShape, SSet.const_comp, SSet.yonedaEquiv_const]
  refine ⟨hApex, ?_, ?_⟩
  · rw [limitConeLeg_edge]
    have hEq : (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{v}) ×ₘ SSet.const (discreteVertex (ULift.up false))) ≫ q =
        ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{v}) ×ₘ SSet.const (discreteVertex (ULift.up false))) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ twoDiscreteIsoNerveBool.{v}.inv) ≫
          productSpanOfSquare (𝟙 ((Δ[1] : SSet.{v}) ⊗ Δ[1]))) ≫ σ := by
      dsimp only [q]; rw [hps]; simp only [Category.assoc]
    rw [hEq, productSpanOfSquare_legShape false]
    simp only [Bool.false_eq_true, ite_false]
  · rw [limitConeLeg_edge]
    have hEq : (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{v}) ×ₘ SSet.const (discreteVertex (ULift.up true))) ≫ q =
        ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{v}) ×ₘ SSet.const (discreteVertex (ULift.up true))) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ twoDiscreteIsoNerveBool.{v}.inv) ≫
          productSpanOfSquare (𝟙 ((Δ[1] : SSet.{v}) ⊗ Δ[1]))) ≫ σ := by
      dsimp only [q]; rw [hps]; simp only [Category.assoc]
    rw [hEq, productSpanOfSquare_legShape true]
    simp only [ite_true]

private lemma homMk_edge_transport {C : SSet.{v}} [C.Quasicategory]
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : C _⦋0⦌}
    (hab : a₁ = a₂) (hbb : b₁ = b₂)
    {e₁ : Edge a₁ b₁} {e₂ : Edge a₂ b₂} {f₁ : Edge c₁ d₁} {f₂ : Edge c₂ d₂}
    (he₁ : e₁.edge = f₁.edge) (he₂ : e₂.edge = f₂.edge)
    (h : homMk f₁ ≫ eqToHom (congrArg HomotopyCategory.mk
      ((e₁.tgt_eq.symm.trans ((congrArg (C.δ 0) he₁).trans f₁.tgt_eq)).symm.trans
        (hbb.trans (e₂.tgt_eq.symm.trans ((congrArg (C.δ 0) he₂).trans f₂.tgt_eq))))) =
      eqToHom (congrArg HomotopyCategory.mk
        ((e₁.src_eq.symm.trans ((congrArg (C.δ 1) he₁).trans f₁.src_eq)).symm.trans
          (hab.trans (e₂.src_eq.symm.trans ((congrArg (C.δ 1) he₂).trans f₂.src_eq))))) ≫
        homMk f₂) :
    homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hbb) =
      eqToHom (congrArg HomotopyCategory.mk hab) ≫ homMk e₂ := by
  have ha₁ : a₁ = c₁ := e₁.src_eq.symm.trans ((congrArg (C.δ 1) he₁).trans f₁.src_eq)
  have ha₂ : a₂ = c₂ := e₂.src_eq.symm.trans ((congrArg (C.δ 1) he₂).trans f₂.src_eq)
  have hb₁ : b₁ = d₁ := e₁.tgt_eq.symm.trans ((congrArg (C.δ 0) he₁).trans f₁.tgt_eq)
  have hb₂ : b₂ = d₂ := e₂.tgt_eq.symm.trans ((congrArg (C.δ 0) he₂).trans f₂.tgt_eq)
  subst ha₁ ha₂ hb₁ hb₂ hab hbb
  have h1 : e₁ = f₁ := Edge.ext he₁
  have h2 : e₂ = f₂ := Edge.ext he₂
  subst h1 h2
  exact h

private lemma productSpanOfSquare_base_eq {C : SSet.{v}}
    (σ₁ σ₂ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C)
    (h10 : σ₁.app (op ⦋0⦌) (squareShapeVertex 1 0) = σ₂.app (op ⦋0⦌) (squareShapeVertex 1 0))
    (h01 : σ₁.app (op ⦋0⦌) (squareShapeVertex 0 1) = σ₂.app (op ⦋0⦌) (squareShapeVertex 0 1)) :
    simplicialJoinInr (Δ[0] : SSet.{v}) (nerve (Discrete (ULift.{v} Bool))) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ twoDiscreteIsoNerveBool.{v}.inv) ≫
        productSpanOfSquare σ₁ =
      simplicialJoinInr (Δ[0] : SSet.{v}) (nerve (Discrete (ULift.{v} Bool))) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ twoDiscreteIsoNerveBool.{v}.inv) ≫
        productSpanOfSquare σ₂ := by
  have hpt (b : Bool) (σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C) :
      (SSet.const (discreteVertex (ULift.up b)) :
        (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool))) ≫
        simplicialJoinInr (Δ[0] : SSet.{v}) (nerve (Discrete (ULift.{v} Bool))) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ twoDiscreteIsoNerveBool.{v}.inv) ≫
        productSpanOfSquare σ =
      SSet.const (σ.app (op ⦋0⦌)
        (if b then squareShapeVertex 0 1 else squareShapeVertex 1 0)) := by
    have hps : productSpanOfSquare σ =
        productSpanOfSquare (𝟙 ((Δ[1] : SSet.{v}) ⊗ Δ[1])) ≫ σ := by
      unfold productSpanOfSquare; rw [Category.comp_id, Category.assoc]
    calc _ = ((SSet.const (discreteVertex (ULift.up b)) :
            (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool))) ≫
          simplicialJoinInr (Δ[0] : SSet.{v}) (nerve (Discrete (ULift.{v} Bool))) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ twoDiscreteIsoNerveBool.{v}.inv) ≫
          productSpanOfSquare (𝟙 ((Δ[1] : SSet.{v}) ⊗ Δ[1]))) ≫ σ := by
          rw [hps]; simp only [Category.assoc]
      _ = _ := by rw [productSpanOfSquare_footShape b, SSet.const_comp]
  apply (cancel_epi twoDiscreteIsoNerveBool.{v}.hom).1
  apply coprod.hom_ext
  · have hinl : (coprod.inl : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}) ≫
        twoDiscreteIsoNerveBool.{v}.hom =
        SSet.const (discreteVertex (ULift.up false)) := by
      simp only [twoDiscreteIsoNerveBool, coprod.inl_desc]; rfl
    rw [← Category.assoc coprod.inl, ← Category.assoc coprod.inl, hinl,
      hpt false σ₁, hpt false σ₂]
    simp only [Bool.false_eq_true, ite_false, h10]
  · have hinr : (coprod.inr : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}) ≫
        twoDiscreteIsoNerveBool.{v}.hom =
        SSet.const (discreteVertex (ULift.up true)) := by
      simp only [twoDiscreteIsoNerveBool, coprod.inr_desc]; rfl
    rw [← Category.assoc coprod.inr, ← Category.assoc coprod.inr, hinr,
      hpt true σ₁, hpt true σ₂]
    simp only [ite_true, h01]

/-- **Leg-homotopy invariance of pullback squares over a final object.**
In any quasicategory `C`, two commuting squares `σ₁, σ₂ : Δ[1] ⊗ Δ[1] ⟶ C` whose `(1, 1)`-corners
are final in `C`, whose `(0, 0)`, `(1, 0)`, and `(0, 1)` corners coincide, and whose top and left
edges represent the same morphisms in `hC` are pullback squares simultaneously. -/
theorem isPullbackSquare_iff_of_homotopic_productLegs {C : SSet.{v}} [C.Quasicategory]
    (σ₁ σ₂ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C)
    (hFin₁ : IsFinal C (σ₁.app (op ⦋0⦌) (squareShapeVertex 1 1)))
    (hFin₂ : IsFinal C (σ₂.app (op ⦋0⦌) (squareShapeVertex 1 1)))
    (h00 : σ₁.app (op ⦋0⦌) (squareShapeVertex 0 0) = σ₂.app (op ⦋0⦌) (squareShapeVertex 0 0))
    (h10 : σ₁.app (op ⦋0⦌) (squareShapeVertex 1 0) = σ₂.app (op ⦋0⦌) (squareShapeVertex 1 0))
    (h01 : σ₁.app (op ⦋0⦌) (squareShapeVertex 0 1) = σ₂.app (op ⦋0⦌) (squareShapeVertex 0 1))
    (hTop : homMk (Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ σ₁))) ≫
        eqToHom (congrArg HomotopyCategory.mk (by
          change C.δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ σ₁)) =
            C.δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ σ₂))
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
            ← Category.assoc, ← Category.assoc]
          have hpt : stdSimplex.δ (0 : Fin 2) ≫ (SSet.ι₀ : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1]) =
              SSet.const (squareShapeVertex 1 0) := by
            apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
            apply DFunLike.ext; intro k; fin_cases k; rfl
          rw [hpt, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const,
            SSet.yonedaEquiv_const, h10])) =
      eqToHom (congrArg HomotopyCategory.mk (by
          change C.δ 1 (SSet.yonedaEquiv (SSet.ι₀ ≫ σ₁)) =
            C.δ 1 (SSet.yonedaEquiv (SSet.ι₀ ≫ σ₂))
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
            ← Category.assoc, ← Category.assoc]
          have hpt : stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₀ : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1]) =
              SSet.const (squareShapeVertex 0 0) := by
            apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
            apply DFunLike.ext; intro k; fin_cases k; rfl
          rw [hpt, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const,
            SSet.yonedaEquiv_const, h00])) ≫
        homMk (Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ σ₂))))
    (hLeft : homMk (Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ σ₁))) ≫
        eqToHom (congrArg HomotopyCategory.mk (by
          change C.δ 0 (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ σ₁)) =
            C.δ 0 (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ σ₂))
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
            ← Category.assoc, ← Category.assoc]
          have hpt : stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) =
              SSet.const (squareShapeVertex 0 1) := by
            apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
            apply DFunLike.ext; intro k; fin_cases k; rfl
          rw [hpt, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const,
            SSet.yonedaEquiv_const, h01])) =
      eqToHom (congrArg HomotopyCategory.mk (by
          change C.δ 1 (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ σ₁)) =
            C.δ 1 (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ σ₂))
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
            ← Category.assoc, ← Category.assoc]
          have hpt : stdSimplex.δ (1 : Fin 2) ≫ leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) =
              SSet.const (squareShapeVertex 0 0) := by
            apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
            apply DFunLike.ext; intro k; fin_cases k; rfl
          rw [hpt, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const,
            SSet.yonedaEquiv_const, h00])) ≫
        homMk (Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ σ₂)))) :
    IsPullbackSquare σ₁ ↔ IsPullbackSquare σ₂ := by
  rw [isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal σ₁ hFin₁,
    isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal σ₂ hFin₂]
  rw [isLimitDiagram_precomp_iso_iff twoDiscreteIsoNerveBool.{v}.symm (productSpanOfSquare σ₁),
    isLimitDiagram_precomp_iso_iff twoDiscreteIsoNerveBool.{v}.symm (productSpanOfSquare σ₂)]
  let q₁ := simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{v}) ×ₘ twoDiscreteIsoNerveBool.{v}.inv) ≫ productSpanOfSquare σ₁
  let q₂ := simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{v}) ×ₘ twoDiscreteIsoNerveBool.{v}.inv) ≫ productSpanOfSquare σ₂
  obtain ⟨hApex₁, hTop₁, hLeft₁⟩ := limitConeLeg_productSpanOfSquare_edges σ₁
  obtain ⟨hApex₂, hTop₂, hLeft₂⟩ := limitConeLeg_productSpanOfSquare_edges σ₂
  have hbase : simplicialJoinInr (Δ[0] : SSet.{v}) (nerve (Discrete (ULift.{v} Bool))) ≫ q₁ =
      simplicialJoinInr (Δ[0] : SSet.{v}) (nerve (Discrete (ULift.{v} Bool))) ≫ q₂ :=
    productSpanOfSquare_base_eq σ₁ σ₂ h10 h01
  refine isLimitDiagram_discrete_iff_of_homotopic_legs hbase (hApex₁.trans (h00.trans hApex₂.symm)) ?_
  rintro ⟨false | true⟩
  · exact homMk_edge_transport (hApex₁.trans (h00.trans hApex₂.symm))
      (congrArg (fun f ↦ f.app (op ⦋0⦌) (discreteVertex (ULift.up false))) hbase)
      (f₁ := Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ σ₁)))
      (f₂ := Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ σ₂))) hTop₁ hTop₂ hTop
  · exact homMk_edge_transport (hApex₁.trans (h00.trans hApex₂.symm))
      (congrArg (fun f ↦ f.app (op ⦋0⦌) (discreteVertex (ULift.up true))) hbase)
      (f₁ := Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ σ₁)))
      (f₂ := Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ σ₂)))
      hLeft₁ hLeft₂ hLeft

end ProductLegHomotopy

/-! ### Section 2: Literal `RTop` pullback square for `P(C; X)` (HTT Lemma 7.3.3.8) -/

section PresheafToposRTopPullback

private theorem kanComplex_prod_of_kan (A D : SSet.{v}) [A.KanComplex] [D.KanComplex] :
    (A ⊗ D).KanComplex := by
  have hPBA : IsPullback (fst A D) (snd A D) (terminal.from A) (terminal.from D) :=
    { w := terminal.hom_ext _ _
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ lift s.fst s.snd) (fun _ ↦ lift_fst _ _) (fun _ ↦ lift_snd _ _)
        (fun _ _ hm₁ hm₂ ↦ by apply CartesianMonoidalCategory.hom_ext <;> simpa)⟩ }
  have hfib : Fibration (snd A D) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    exact SSet.modelCategoryQuillen.J.rlp.of_isPullback hPBA
      ((SSet.modelCategoryQuillen.fibration_iff _).1
        (inferInstance : Fibration (terminal.from A)))
  exact isFibrant_of_fibration (snd A D)

private theorem kanComplex_pullback_of_fibration {A B D : SSet.{v}} [D.KanComplex]
    (p : A ⟶ B) (g : D ⟶ B) [Fibration p] : (pullback p g).KanComplex := by
  have hfib : Fibration (pullback.snd p g) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    exact SSet.modelCategoryQuillen.J.rlp.of_isPullback (IsPullback.of_hasPullback p g)
      ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance)
  exact isFibrant_of_fibration (pullback.snd p g)

private lemma geometricMorphismCorePostcomp_ι_assoc (Z : SSet.{u + 1}) {X Y : SSet.{u + 1}}
    [Z.Quasicategory] [X.Quasicategory] [Y.Quasicategory]
    {f : X ⟶ Y} (hf : IsGeometricMorphism f) {W : SSet.{u + 1}} (g : (ihom Z).obj Y ⟶ W) :
    geometricMorphismCorePostcomp Z hf ≫
      ((equivalenceCore (geometricMorphisms Z Y : SSet.{u + 1})).ι ≫
        (geometricMorphisms Z Y).ι) ≫ g =
    ((equivalenceCore (geometricMorphisms Z X : SSet.{u + 1})).ι ≫
      (geometricMorphisms Z X).ι) ≫ (ihom Z).map f ≫ g := by
  rw [← Category.assoc, geometricMorphismCorePostcomp_ι Z hf, Category.assoc]

/-- Pullback of a Kan fibration `p : A ⟶ B` over a contractible Kan complex `B` along any
map `g : D ⟶ B` from a Kan complex `D` is homotopy equivalent to `A ⊗ D`. -/
private theorem hasSimplicialHomotopyInverse_pullback_to_prod_of_contractible
    {A B D : SSet.{v}} [A.KanComplex] [B.KanComplex] [D.KanComplex]
    (p : A ⟶ B) (g : D ⟶ B) [Fibration p]
    (hB : trivialKanFibrations (terminal.from B)) :
    HasSimplicialHomotopyInverse (lift (pullback.fst p g) (pullback.snd p g) : pullback p g ⟶ A ⊗ D) := by
  have hPB_snd : IsPullback (fst B D) (snd B D) (terminal.from B) (terminal.from D) :=
    { w := terminal.hom_ext _ _
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ lift s.fst s.snd) (fun _ ↦ lift_fst _ _) (fun _ ↦ lift_snd _ _)
        (fun _ _ hm₁ hm₂ ↦ by apply CartesianMonoidalCategory.hom_ext <;> simpa)⟩ }
  have hsnd_triv : (MorphismProperty.monomorphisms SSet.{v}).rlp (snd B D) :=
    (MorphismProperty.monomorphisms SSet.{v}).rlp.of_isPullback hPB_snd
      ((trivialKanFibrations_eq_rlp_monomorphisms.symm ▸ hB))
  have : (B ⊗ D).KanComplex := kanComplex_prod_of_kan B D
  have : (A ⊗ D).KanComplex := kanComplex_prod_of_kan A D
  have hsnd_hinv : HasSimplicialHomotopyInverse (snd B D) :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms (snd B D) hsnd_triv
  have hf_hinv : HasSimplicialHomotopyInverse (lift g (𝟙 D) : D ⟶ B ⊗ D) := by
    rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan] at hsnd_hinv ⊢
    exact categoricalEquivalences.of_postcomp (lift g (𝟙 D)) (snd B D) hsnd_hinv
      (by rw [lift_snd]; exact categoricalEquivalences.id_mem D)
  have hPB_q : IsPullback (fst A D) (p ⊗ₘ 𝟙 D) p (fst B D) :=
    { w := by simp
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ lift s.fst (s.snd ≫ snd B D))
        (fun s ↦ lift_fst _ _)
        (fun s ↦ by
          apply CartesianMonoidalCategory.hom_ext
          · simp [s.condition]
          · simp)
        (fun s m hm₁ hm₂ ↦ by
          apply CartesianMonoidalCategory.hom_ext
          · simpa using hm₁
          · have h := congrArg (· ≫ snd B D) hm₂
            simpa using h)⟩ }
  have hfib_q : Fibration (p ⊗ₘ 𝟙 D : A ⊗ D ⟶ B ⊗ D) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    exact SSet.modelCategoryQuillen.J.rlp.of_isPullback hPB_q
      ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance)
  let e : pullback p g ≅ pullback (lift g (𝟙 D)) (p ⊗ₘ 𝟙 D) :=
    { hom := pullback.lift (pullback.snd p g) (lift (pullback.fst p g) (pullback.snd p g)) (by
        apply CartesianMonoidalCategory.hom_ext
        · simp [pullback.condition]
        · simp)
      inv := pullback.lift (pullback.snd (lift g (𝟙 D)) (p ⊗ₘ 𝟙 D) ≫ fst A D)
        (pullback.fst (lift g (𝟙 D)) (p ⊗ₘ 𝟙 D)) (by
        have h := congrArg (· ≫ fst B D) (pullback.condition (f := lift g (𝟙 D)) (g := p ⊗ₘ 𝟙 D))
        simpa using h.symm)
      hom_inv_id := by
        apply pullback.hom_ext <;> simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext
          · simp
          · have h := congrArg (· ≫ snd B D)
              (pullback.condition (f := lift g (𝟙 D)) (g := p ⊗ₘ 𝟙 D))
            simpa using h }
  have hpb_snd := hasSimplicialHomotopyInverse_pullback_snd_of_fibration
    (lift g (𝟙 D)) (p ⊗ₘ 𝟙 D) hf_hinv
  have : (pullback (lift g (𝟙 D)) (p ⊗ₘ 𝟙 D)).KanComplex := by
    have : Fibration (pullback.fst (lift g (𝟙 D)) (p ⊗ₘ 𝟙 D)) := by
      rw [SSet.modelCategoryQuillen.fibration_iff]
      exact SSet.modelCategoryQuillen.J.rlp.of_isPullback
        (IsPullback.of_hasPullback (lift g (𝟙 D)) (p ⊗ₘ 𝟙 D)).flip
        ((SSet.modelCategoryQuillen.fibration_iff (p ⊗ₘ 𝟙 D)).1 hfib_q)
    exact isFibrant_of_fibration (pullback.fst (lift g (𝟙 D)) (p ⊗ₘ 𝟙 D))
  have : (pullback p g).KanComplex := kanComplex_pullback_of_fibration p g
  have hfac : (lift (pullback.fst p g) (pullback.snd p g) : pullback p g ⟶ A ⊗ D) =
      e.hom ≫ pullback.snd (lift g (𝟙 D)) (p ⊗ₘ 𝟙 D) := by
    dsimp only [e]; rw [pullback.lift_snd]
  have : IsIso e.hom := Iso.isIso_hom e
  rw [hfac, ← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan]
  rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan] at hpb_snd
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso e.hom) hpb_snd

/-- Equivalence core preserves binary products up to strict isomorphism. -/
private def equivalenceCoreProdIso (A B : SSet.{v}) [A.Quasicategory] [B.Quasicategory] :
    (equivalenceCore (A ⊗ B) : SSet.{v}) ≅
      (equivalenceCore A : SSet.{v}) ⊗ (equivalenceCore B : SSet.{v}) where
  hom := lift (equivalenceCoreMap (fst A B)) (equivalenceCoreMap (snd A B))
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦
        ⟨(p.1.val, p.2.val), fun θ ↦ by
          obtain ⟨i1⟩ := p.1.property θ
          obtain ⟨i2⟩ := p.2.property θ
          exact ⟨{
            inv := Edge.mk (i1.inv.edge, i2.inv.edge)
              (Prod.ext i1.inv.src_eq i2.inv.src_eq)
              (Prod.ext i1.inv.tgt_eq i2.inv.tgt_eq)
            homInvId :=
              { simplex := (i1.homInvId.simplex, i2.homInvId.simplex)
                d₂ := Prod.ext i1.homInvId.d₂ i2.homInvId.d₂
                d₀ := Prod.ext i1.homInvId.d₀ i2.homInvId.d₀
                d₁ := Prod.ext i1.homInvId.d₁ i2.homInvId.d₁ }
            invHomId :=
              { simplex := (i1.invHomId.simplex, i2.invHomId.simplex)
                d₂ := Prod.ext i1.invHomId.d₂ i2.invHomId.d₂
                d₀ := Prod.ext i1.invHomId.d₀ i2.invHomId.d₀
                d₁ := Prod.ext i1.invHomId.d₁ i2.invHomId.d₁ } }⟩⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by ext n x; rfl
  inv_hom_id := by apply CartesianMonoidalCategory.hom_ext <;> (ext n x; rfl)

private theorem trivialKanFibrations_terminal_from_geometricMorphismCore_spaces
    {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) :
    trivialKanFibrations (terminal.from (geometricMorphismCore Z spaces.{u})) := by
  have : (geometricMorphisms Z spaces.{u} : SSet.{u + 1}).KanComplex :=
    hZ.kanComplex_closedComplementGeometricMorphisms_spaces
  have htriv : trivialKanFibrations
      (terminal.from (geometricMorphisms Z spaces.{u} : SSet.{u + 1})) :=
    hZ.trivialKanFibrations_terminal_from_closedComplementGeometricMorphisms_spaces
  have hIso : IsIso (equivalenceCore (geometricMorphisms Z spaces.{u} : SSet.{u + 1})).ι := by
    let s : (geometricMorphisms Z spaces.{u} : SSet.{u + 1}) ⟶
        geometricMorphismCore Z spaces.{u} :=
      (SSet.equivalenceCoreLiftEquiv _ _).symm (𝟙 _)
    have hs : s ≫ (equivalenceCore _).ι = 𝟙 _ :=
      (SSet.equivalenceCoreLiftEquiv _ _).apply_symm_apply (𝟙 _)
    exact ⟨s, (cancel_mono (equivalenceCore _).ι).1 (by
      rw [Category.assoc, hs, Category.id_comp, Category.comp_id]), hs⟩
  have hfac : terminal.from (geometricMorphismCore Z spaces.{u}) =
      (equivalenceCore (geometricMorphisms Z spaces.{u} : SSet.{u + 1})).ι ≫
        terminal.from (geometricMorphisms Z spaces.{u} : SSet.{u + 1}) :=
    terminal.hom_ext _ _
  rw [hfac, trivialKanFibrations_eq_rlp_monomorphisms]
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  exact (MorphismProperty.monomorphisms SSet.{u + 1}).rlp.comp_mem _ _
    (MorphismProperty.rlp_of_isIso _ _) htriv

/-- Vertex evaluation is strictly natural with respect to postcomposition on `(ihom K).obj -`. -/
theorem evalAtVertex_naturality {K A B : SSet.{v}} (k : K _⦋0⦌) (f : A ⟶ B) :
    (ihom K).map f ≫ evalAtVertex k B = evalAtVertex k A ≫ f := by
  rw [comp_evalAtVertex, ← Category.id_comp (evalAtVertex k A), comp_evalAtVertex,
    ← Category.id_comp ((ihom K).map f), uncurry_natural_right, uncurry_id_eq_ev,
    Category.assoc]

/-- **HTT Lemma 7.3.3.8 in `rTop.{u}`.**
For any small quasicategory `C : SSet.{u}` admitting finite limits (`AdmitsFiniteColimits C.op`)
with final object `c₀ : C _⦋0⦌`, any ∞-topos `X : SSet.{u + 1}`, and any geometric morphism
`π : GeometricMorphism.{u, u + 1} X spaces.{u}`, the strict square in `rTop.{u}`
```
P(C; X)  --P_*-->  P(C)
   |                 |
 e_{c₀}           e_{c₀}
   v                 v
   X    ---π--->     S
```
is a pullback square in `rTop.{u}`. -/
theorem isPullbackSquare_presheafToposProduct_spaces
    {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀)
    {X : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    let hX := π.sourceTopos
    let hPCX := isInfinityTopos_presheavesWith hX C
    let hPC := isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} C
    let hP : IsGeometricMorphism (presheavesPostcomp C π.pushforward) :=
      isGeometricMorphism_of_geometricMorphism (presheavesPostcompGeometricMorphism C π)
    let hevX : IsGeometricMorphism (evalAtFinal C c₀ X) :=
      isGeometricMorphism_of_geometricMorphism (evalAtFinalGeometricMorphism C hc₀ hX)
    let hevS : IsGeometricMorphism (evalAtFinal C c₀ spaces.{u}) :=
      isGeometricMorphism_of_geometricMorphism
        (evalAtFinalGeometricMorphism C hc₀ isInfinityTopos_spaces.{u})
    let hπ : IsGeometricMorphism π.pushforward := isGeometricMorphism_of_geometricMorphism π
    IsPullbackSquare (rTopSquare (A := RTopStrict.of hPCX) (B := RTopStrict.of hPC)
      (C := RTopStrict.of hX) (D := RTopStrict.of isInfinityTopos_spaces.{u})
      hP hevX hevS hπ (evalAtVertex_naturality (opLiftVertex c₀) π.pushforward)) := by
  intro hX hPCX hPC hP hevX hevS hπ
  have : X.Quasicategory := hX.quasicategory_ambient
  have : (presheavesWith.{u + 1, u} X C).Quasicategory := hPCX.quasicategory_ambient
  have : (presheaves C).Quasicategory := hPC.quasicategory_ambient
  refine isPullbackSquare_rTopSquare hP hevX hevS hπ
    (evalAtVertex_naturality (opLiftVertex c₀) π.pushforward) (fun {Z} hZ ↦ ?_) (fun {Z} hZ ↦ ?_)
  · have : Z.Quasicategory := hZ.quasicategory_ambient
    exact fibration_geometricMorphismCorePostcomp_evalAtVertex (opLiftVertex c₀) hevS
  · have : Z.Quasicategory := hZ.quasicategory_ambient
    have hfib : Fibration (geometricMorphismCorePostcomp Z hevS) :=
      fibration_geometricMorphismCorePostcomp_evalAtVertex (opLiftVertex c₀) hevS
    let c : geometricMorphismCore Z (presheavesWith.{u + 1, u} X C) ⟶
        pullback (geometricMorphismCorePostcomp Z hevS) (geometricMorphismCorePostcomp Z hπ) :=
      pullback.lift (geometricMorphismCorePostcomp Z hP) (geometricMorphismCorePostcomp Z hevX) (by
        apply (cancel_mono ((equivalenceCore (geometricMorphisms Z spaces.{u} : SSet.{u + 1})).ι ≫
          (geometricMorphisms Z spaces.{u}).ι)).1
        calc (geometricMorphismCorePostcomp Z hP ≫ geometricMorphismCorePostcomp Z hevS) ≫
              (equivalenceCore (geometricMorphisms Z spaces.{u} : SSet.{u + 1})).ι ≫
                (geometricMorphisms Z spaces.{u}).ι
            = ((equivalenceCore (geometricMorphisms Z (presheavesWith.{u + 1, u} X C) :
                SSet.{u + 1})).ι ≫ (geometricMorphisms Z (presheavesWith.{u + 1, u} X C)).ι) ≫
                (ihom Z).map (presheavesPostcomp C π.pushforward ≫ evalAtFinal C c₀ spaces.{u}) := by
              rw [Category.assoc, geometricMorphismCorePostcomp_ι Z hevS]
              change geometricMorphismCorePostcomp Z hP ≫
                ((equivalenceCore (geometricMorphisms Z (presheaves C) : SSet.{u + 1})).ι ≫
                  (geometricMorphisms Z (presheaves C)).ι) ≫
                  (ihom Z).map (evalAtFinal C c₀ spaces.{u}) = _
              rw [geometricMorphismCorePostcomp_ι_assoc Z hP, ← Functor.map_comp]
          _ = ((equivalenceCore (geometricMorphisms Z (presheavesWith.{u + 1, u} X C) :
                SSet.{u + 1})).ι ≫ (geometricMorphisms Z (presheavesWith.{u + 1, u} X C)).ι) ≫
                (ihom Z).map (evalAtFinal C c₀ X ≫ π.pushforward) := by
              rw [evalAtVertex_naturality]
          _ = (geometricMorphismCorePostcomp Z hevX ≫ geometricMorphismCorePostcomp Z hπ) ≫
              (equivalenceCore (geometricMorphisms Z spaces.{u} : SSet.{u + 1})).ι ≫
                (geometricMorphisms Z spaces.{u}).ι := by
              symm
              rw [Category.assoc, geometricMorphismCorePostcomp_ι Z hπ,
                geometricMorphismCorePostcomp_ι_assoc Z hevX, ← Functor.map_comp])
    refine ⟨c, ?_, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    have : (geometricMorphisms Z (presheavesWith.{u + 1, u} X C) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have : (geometricMorphisms Z (presheaves C) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have : (geometricMorphisms Z X : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have : (geometricMorphisms Z spaces.{u} : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have : (equivalenceCore (geometricMorphisms Z (presheavesWith.{u + 1, u} X C) :
        SSet.{u + 1}) : SSet.{u + 1}).KanComplex := equivalenceCore_kanComplex _
    have : (geometricMorphismCore Z (presheavesWith.{u + 1, u} X C)).KanComplex :=
      equivalenceCore_kanComplex _
    have : (geometricMorphismCore Z (presheaves C)).KanComplex := equivalenceCore_kanComplex _
    have : (geometricMorphismCore Z X).KanComplex := equivalenceCore_kanComplex _
    have : (geometricMorphismCore Z spaces.{u}).KanComplex := equivalenceCore_kanComplex _
    have : ((geometricMorphisms Z X : SSet.{u + 1}) ⊗
        (geometricMorphisms Z (presheaves C) : SSet.{u + 1})).Quasicategory :=
      SSet.quasicategory_of_innerFibration (snd _ _)
    have : (equivalenceCore ((geometricMorphisms Z X : SSet.{u + 1}) ⊗
        (geometricMorphisms Z (presheaves C) : SSet.{u + 1})) : SSet.{u + 1}).KanComplex :=
      equivalenceCore_kanComplex _
    have : (geometricMorphismCore Z (presheaves C) ⊗ geometricMorphismCore Z X).KanComplex :=
      kanComplex_prod_of_kan _ _
    have : (pullback (geometricMorphismCorePostcomp Z hevS)
        (geometricMorphismCorePostcomp Z hπ)).KanComplex :=
      kanComplex_pullback_of_fibration _ _
    let q : pullback (geometricMorphismCorePostcomp Z hevS) (geometricMorphismCorePostcomp Z hπ) ⟶
        geometricMorphismCore Z (presheaves C) ⊗ geometricMorphismCore Z X :=
      lift (pullback.fst _ _) (pullback.snd _ _)
    have hq_hinv : HasSimplicialHomotopyInverse q :=
      hasSimplicialHomotopyInverse_pullback_to_prod_of_contractible
        (A := geometricMorphismCore Z (presheaves C))
        (B := geometricMorphismCore Z spaces.{u})
        (D := geometricMorphismCore Z X)
        (geometricMorphismCorePostcomp Z hevS) (geometricMorphismCorePostcomp Z hπ)
        (trivialKanFibrations_terminal_from_geometricMorphismCore_spaces hZ)
    have h7338 : HasSimplicialHomotopyInverse
        (equivalenceCoreMap (presheafToposProductComparison C hc₀ hX
          ⟨π.inverseImage, π.adjunction, π.leftExact⟩ Z)) :=
      hasSimplicialHomotopyInverse_equivalenceCoreMap_presheafToposProductComparison
        hC hc₀ hX hZ ⟨π.inverseImage, π.adjunction, π.leftExact⟩
    have hcomp_eq : c ≫ q =
        equivalenceCoreMap (presheafToposProductComparison C hc₀ hX
          ⟨π.inverseImage, π.adjunction, π.leftExact⟩ Z) ≫
        (equivalenceCoreProdIso _ _).hom ≫
        (β_ (geometricMorphismCore Z X) (geometricMorphismCore Z (presheaves C))).hom := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [q, c, equivalenceCoreProdIso]
        simp only [Category.assoc, lift_fst, pullback.lift_fst, braiding_hom_fst]
        apply (cancel_mono ((equivalenceCore (geometricMorphisms Z (presheaves C) : SSet.{u + 1})).ι ≫
          (geometricMorphisms Z (presheaves C)).ι)).1
        rw [geometricMorphismCorePostcomp_ι Z hP]
        symm
        calc (equivalenceCoreMap (presheafToposProductComparison C hc₀ hX
              ⟨π.inverseImage, π.adjunction, π.leftExact⟩ Z) ≫
            equivalenceCoreMap (snd (geometricMorphisms Z X : SSet.{u + 1})
              (geometricMorphisms Z (presheaves C) : SSet.{u + 1}))) ≫
            (equivalenceCore (geometricMorphisms Z (presheaves C) : SSet.{u + 1})).ι ≫
              (geometricMorphisms Z (presheaves C)).ι
            = (equivalenceCoreMap (presheafToposProductComparison C hc₀ hX
                ⟨π.inverseImage, π.adjunction, π.leftExact⟩ Z) ≫
              (equivalenceCore _).ι) ≫
              snd _ _ ≫ (geometricMorphisms Z (presheaves C)).ι := by
              rw [Category.assoc, equivalenceCoreMap_ι_assoc, Category.assoc]
          _ = ((equivalenceCore (geometricMorphisms Z (presheavesWith.{u + 1, u} X C) :
                SSet.{u + 1})).ι ≫ (geometricMorphisms Z (presheavesWith.{u + 1, u} X C)).ι) ≫
                (ihom Z).map (presheavesPostcomp C π.pushforward) := by
              rw [equivalenceCoreMap_ι, Category.assoc, Category.assoc,
                ← Category.assoc (presheafToposProductComparison _ _ _ _ _),
                presheafToposProductComparison, lift_snd,
                PresheafProductTopoi.geometricPushforwardPostcomposition_ι]
      · dsimp only [q, c, equivalenceCoreProdIso]
        simp only [Category.assoc, lift_snd, pullback.lift_snd, braiding_hom_snd]
        apply (cancel_mono ((equivalenceCore (geometricMorphisms Z X : SSet.{u + 1})).ι ≫
          (geometricMorphisms Z X).ι)).1
        rw [geometricMorphismCorePostcomp_ι Z hevX]
        symm
        calc (equivalenceCoreMap (presheafToposProductComparison C hc₀ hX
              ⟨π.inverseImage, π.adjunction, π.leftExact⟩ Z) ≫
            equivalenceCoreMap (fst (geometricMorphisms Z X : SSet.{u + 1})
              (geometricMorphisms Z (presheaves C) : SSet.{u + 1}))) ≫
            (equivalenceCore (geometricMorphisms Z X : SSet.{u + 1})).ι ≫
              (geometricMorphisms Z X).ι
            = (equivalenceCoreMap (presheafToposProductComparison C hc₀ hX
                ⟨π.inverseImage, π.adjunction, π.leftExact⟩ Z) ≫
              (equivalenceCore _).ι) ≫
              fst _ _ ≫ (geometricMorphisms Z X).ι := by
              rw [Category.assoc, equivalenceCoreMap_ι_assoc, Category.assoc]
          _ = ((equivalenceCore (geometricMorphisms Z (presheavesWith.{u + 1, u} X C) :
                SSet.{u + 1})).ι ≫ (geometricMorphisms Z (presheavesWith.{u + 1, u} X C)).ι) ≫
                (ihom Z).map (evalAtFinal C c₀ X) := by
              rw [equivalenceCoreMap_ι, Category.assoc, Category.assoc,
                ← Category.assoc (presheafToposProductComparison _ _ _ _ _),
                presheafToposProductComparison, lift_fst,
                PresheafProductTopoi.geometricPushforwardPostcomposition_ι]
    have : IsIso (equivalenceCoreProdIso (geometricMorphisms Z X : SSet.{u + 1})
        (geometricMorphisms Z (presheaves C) : SSet.{u + 1})).hom := Iso.isIso_hom _
    have hc_cat : SSet.categoricalEquivalences c := by
      have hq_cat : SSet.categoricalEquivalences q :=
        (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan q).2 hq_hinv
      have h7338_cat : SSet.categoricalEquivalences
          (equivalenceCoreMap (presheafToposProductComparison C hc₀ hX
            ⟨π.inverseImage, π.adjunction, π.leftExact⟩ Z)) :=
        (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 h7338
      refine categoricalEquivalences.of_postcomp c q hq_cat ?_
      rw [hcomp_eq]
      exact categoricalEquivalences.comp_mem _ _ h7338_cat
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
          (categoricalEquivalences.of_isIso _))
    exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan c).1 hc_cat

end PresheafToposRTopPullback

/-! ### Section 3: Right-square pullback in `rTop.{u}` for finite-colimit shapes -/

section FiniteColimitRightPullback

private theorem admitsFiniteColimits_of_iso {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    (e : X ≅ Y) (hX : AdmitsFiniteColimits X) : AdmitsFiniteColimits Y := by
  intro K _ p
  obtain ⟨q, hq, hlim⟩ := hX K (p ≫ e.inv)
  refine ⟨q ≫ e.hom, ?_, ?_⟩
  · rw [← Category.assoc, hq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) q).2 hlim

private theorem exists_isInitial_of_admitsFiniteColimits {A : SSet.{u}} [A.Quasicategory]
    (hA : AdmitsFiniteColimits A) : ∃ a₀ : A _⦋0⦌, IsInitial A a₀ := by
  have : A.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : A.op.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let eOp : A.op.op ≅ A := SSet.opEquivalence.counitIso.app A
  have hFinOp : AdmitsFiniteColimits A.op.op := admitsFiniteColimits_of_iso eOp.symm hA
  obtain ⟨c₀, hc₀⟩ := exists_isFinal_of_admitsFiniteColimits_op hFinOp
  refine ⟨eOp.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c₀), ?_⟩
  have h1 : IsInitial A.op.op (SSet.opObjEquiv.symm c₀) :=
    (isFinal_iff_isInitial_op c₀).1 hc₀
  exact (isInitial_iff_of_iso eOp (SSet.opObjEquiv.symm c₀)).1 h1

/-- Conjugating `isPullbackSquare_presheafToposProduct_spaces` along the strict isomorphism
`U(Aᵒᵖᵒᵖ) ≅ U(A)` yields the strict pullback square in `rTop.{u}` for `Fun(ulift A, X)`. -/
private theorem isPullbackSquare_functorToposProduct_spaces
    {A : SSet.{u}} [A.Quasicategory] (hA : AdmitsFiniteColimits A)
    {a₀ : A _⦋0⦌} (ha₀ : IsInitial A a₀)
    {X : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    let J := (SSet.uliftFunctor.{u + 1, u}).obj A
    let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
    let : J.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
    let hX := π.sourceTopos
    let hJX := isInfinityTopos_functorSimplicialSet hX J
    let hJS := isInfinityTopos_functorSimplicialSet isInfinityTopos_spaces.{u} J
    let k₀ : J _⦋0⦌ := ULift.up a₀
    let hk₀ : IsInitial J k₀ := (isInitial_ulift_iff (X := A) (x := a₀)).2 ha₀
    let hP : IsGeometricMorphism ((ihom J).map π.pushforward) :=
      isGeometricMorphism_of_geometricMorphism (functorGeometricMorphism π J)
    let hevX : IsGeometricMorphism (evalAtVertex k₀ X) :=
      isGeometricMorphism_of_geometricMorphism (evalAtInitialGeometricMorphism hX hk₀)
    let hevS : IsGeometricMorphism (evalAtVertex k₀ spaces.{u}) :=
      isGeometricMorphism_of_geometricMorphism
        (evalAtInitialGeometricMorphism isInfinityTopos_spaces.{u} hk₀)
    let hπ : IsGeometricMorphism π.pushforward := isGeometricMorphism_of_geometricMorphism π
    IsPullbackSquare (rTopSquare (A := RTopStrict.of hJX) (B := RTopStrict.of hJS)
      (C := RTopStrict.of hX) (D := RTopStrict.of isInfinityTopos_spaces.{u})
      hP hevX hevS hπ (evalAtVertex_naturality k₀ π.pushforward)) := by
  intro J _ _ hX hJX hJS k₀ hk₀ hP hevX hevS hπ
  let C := A.op
  have : C.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let eOp : C.op ≅ A := SSet.opEquivalence.counitIso.app A
  have hC : AdmitsFiniteColimits C.op := admitsFiniteColimits_of_iso eOp.symm hA
  let c₀ : C _⦋0⦌ := SSet.opObjEquiv.symm a₀
  have hc₀ : IsFinal C c₀ := by
    have h1 : IsInitial C.op (SSet.opObjEquiv.symm c₀) :=
      (isInitial_iff_of_iso eOp (SSet.opObjEquiv.symm c₀)).2
        (show IsInitial A (eOp.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c₀)) from ha₀)
    exact (isFinal_iff_isInitial_op c₀).2 h1
  let eJ : (SSet.uliftFunctor.{u + 1, u}).obj C.op ≅ J :=
    (SSet.uliftFunctor.{u + 1, u}).mapIso eOp
  let hPCX := isInfinityTopos_presheavesWith hX C
  let hPC := isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} C
  have : X.Quasicategory := hX.quasicategory_ambient
  have : (presheavesWith.{u + 1, u} X C).Quasicategory := hPCX.quasicategory_ambient
  have : (presheaves C).Quasicategory := hPC.quasicategory_ambient
  have : ((ihom J).obj X).Quasicategory := hJX.quasicategory_ambient
  have : ((ihom J).obj spaces.{u}).Quasicategory := hJS.quasicategory_ambient
  let eX : ((ihom J).obj X) ≅ presheavesWith.{u + 1, u} X C :=
    { hom := (pre eJ.hom).app X
      inv := (pre eJ.inv).app X
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← pre_map, eJ.inv_hom_id, pre_id]; rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← pre_map, eJ.hom_inv_id, pre_id]; rfl }
  let eS : ((ihom J).obj spaces.{u}) ≅ presheaves C :=
    { hom := (pre eJ.hom).app spaces.{u}
      inv := (pre eJ.inv).app spaces.{u}
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← pre_map, eJ.inv_hom_id, pre_id]; rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← pre_map, eJ.hom_inv_id, pre_id]; rfl }
  have : IsIso eX.hom := Iso.isIso_hom eX
  have : IsIso eX.inv := Iso.isIso_inv eX
  have : IsIso eS.hom := Iso.isIso_hom eS
  have : IsIso eS.inv := Iso.isIso_inv eS
  have heX_geom : IsGeometricMorphism eX.hom :=
    ⟨eX.inv, isQuasicategoryLeftAdjoint_of_iso eX.symm, isLeftExact_of_isIso eX.inv⟩
  have heS_geom : IsGeometricMorphism eS.hom :=
    ⟨eS.inv, isQuasicategoryLeftAdjoint_of_iso eS.symm, isLeftExact_of_isIso eS.inv⟩
  have heX_inv_geom : IsGeometricMorphism eX.inv :=
    ⟨eX.hom, isQuasicategoryLeftAdjoint_of_iso eX, isLeftExact_of_isIso eX.hom⟩
  have heS_inv_geom : IsGeometricMorphism eS.inv :=
    ⟨eS.hom, isQuasicategoryLeftAdjoint_of_iso eS, isLeftExact_of_isIso eS.hom⟩
  have hwTop : eX.hom ≫ presheavesPostcomp C π.pushforward =
      (ihom J).map π.pushforward ≫ eS.hom := ((pre eJ.hom).naturality π.pushforward).symm
  have hwEvX : eX.hom ≫ evalAtFinal C c₀ X = evalAtVertex k₀ X := by
    dsimp only [eX, evalAtFinal]
    rw [pre_app_comp_evalAtVertex]
    rfl
  refine isPullbackSquare_rTopSquare hP hevX hevS hπ
    (evalAtVertex_naturality k₀ π.pushforward) (fun {Z} hZ ↦ ?_) (fun {Z} hZ ↦ ?_)
  · have : Z.Quasicategory := hZ.quasicategory_ambient
    exact fibration_geometricMorphismCorePostcomp_evalAtVertex k₀ hevS
  · have : Z.Quasicategory := hZ.quasicategory_ambient
    have hfib : Fibration (geometricMorphismCorePostcomp Z hevS) :=
      fibration_geometricMorphismCorePostcomp_evalAtVertex k₀ hevS
    let c : geometricMorphismCore Z ((ihom J).obj X) ⟶
        pullback (geometricMorphismCorePostcomp Z hevS) (geometricMorphismCorePostcomp Z hπ) :=
      pullback.lift (geometricMorphismCorePostcomp Z hP) (geometricMorphismCorePostcomp Z hevX) (by
        apply (cancel_mono ((equivalenceCore (geometricMorphisms Z spaces.{u} : SSet.{u + 1})).ι ≫
          (geometricMorphisms Z spaces.{u}).ι)).1
        calc (geometricMorphismCorePostcomp Z hP ≫ geometricMorphismCorePostcomp Z hevS) ≫
              (equivalenceCore (geometricMorphisms Z spaces.{u} : SSet.{u + 1})).ι ≫
                (geometricMorphisms Z spaces.{u}).ι
            = ((equivalenceCore (geometricMorphisms Z ((ihom J).obj X) : SSet.{u + 1})).ι ≫
                (geometricMorphisms Z ((ihom J).obj X)).ι) ≫
                (ihom Z).map ((ihom J).map π.pushforward ≫ evalAtVertex k₀ spaces.{u}) := by
              rw [Category.assoc, geometricMorphismCorePostcomp_ι Z hevS,
                geometricMorphismCorePostcomp_ι_assoc Z hP, ← Functor.map_comp]
          _ = ((equivalenceCore (geometricMorphisms Z ((ihom J).obj X) : SSet.{u + 1})).ι ≫
                (geometricMorphisms Z ((ihom J).obj X)).ι) ≫
                (ihom Z).map (evalAtVertex k₀ X ≫ π.pushforward) := by
              rw [evalAtVertex_naturality]
          _ = (geometricMorphismCorePostcomp Z hevX ≫ geometricMorphismCorePostcomp Z hπ) ≫
              (equivalenceCore (geometricMorphisms Z spaces.{u} : SSet.{u + 1})).ι ≫
                (geometricMorphisms Z spaces.{u}).ι := by
              symm
              rw [Category.assoc, geometricMorphismCorePostcomp_ι Z hπ,
                geometricMorphismCorePostcomp_ι_assoc Z hevX, ← Functor.map_comp])
    refine ⟨c, ?_, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    have : (geometricMorphisms Z ((ihom J).obj X) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have : (geometricMorphisms Z ((ihom J).obj spaces.{u}) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have : (geometricMorphisms Z (presheavesWith.{u + 1, u} X C) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have : (geometricMorphisms Z (presheaves C) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have : (geometricMorphisms Z X : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have : (geometricMorphisms Z spaces.{u} : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have : (equivalenceCore (geometricMorphisms Z (presheavesWith.{u + 1, u} X C) :
        SSet.{u + 1}) : SSet.{u + 1}).KanComplex := equivalenceCore_kanComplex _
    have : (geometricMorphismCore Z ((ihom J).obj X)).KanComplex := equivalenceCore_kanComplex _
    have : (geometricMorphismCore Z ((ihom J).obj spaces.{u})).KanComplex :=
      equivalenceCore_kanComplex _
    have : (geometricMorphismCore Z (presheavesWith.{u + 1, u} X C)).KanComplex :=
      equivalenceCore_kanComplex _
    have : (geometricMorphismCore Z (presheaves C)).KanComplex := equivalenceCore_kanComplex _
    have : (geometricMorphismCore Z X).KanComplex := equivalenceCore_kanComplex _
    have : (geometricMorphismCore Z spaces.{u}).KanComplex := equivalenceCore_kanComplex _
    have : ((geometricMorphisms Z X : SSet.{u + 1}) ⊗
        (geometricMorphisms Z (presheaves C) : SSet.{u + 1})).Quasicategory :=
      SSet.quasicategory_of_innerFibration (snd _ _)
    have : (equivalenceCore ((geometricMorphisms Z X : SSet.{u + 1}) ⊗
        (geometricMorphisms Z (presheaves C) : SSet.{u + 1})) : SSet.{u + 1}).KanComplex :=
      equivalenceCore_kanComplex _
    have : (geometricMorphismCore Z ((ihom J).obj spaces.{u}) ⊗
        geometricMorphismCore Z X).KanComplex := kanComplex_prod_of_kan _ _
    have : (geometricMorphismCore Z (presheaves C) ⊗
        geometricMorphismCore Z X).KanComplex := kanComplex_prod_of_kan _ _
    have : (pullback (geometricMorphismCorePostcomp Z hevS)
        (geometricMorphismCorePostcomp Z hπ)).KanComplex := kanComplex_pullback_of_fibration _ _
    let q : pullback (geometricMorphismCorePostcomp Z hevS) (geometricMorphismCorePostcomp Z hπ) ⟶
        geometricMorphismCore Z ((ihom J).obj spaces.{u}) ⊗ geometricMorphismCore Z X :=
      lift (pullback.fst _ _) (pullback.snd _ _)
    have hq_hinv : HasSimplicialHomotopyInverse q :=
      hasSimplicialHomotopyInverse_pullback_to_prod_of_contractible
        (A := geometricMorphismCore Z ((ihom J).obj spaces.{u}))
        (B := geometricMorphismCore Z spaces.{u})
        (D := geometricMorphismCore Z X)
        (geometricMorphismCorePostcomp Z hevS) (geometricMorphismCorePostcomp Z hπ)
        (trivialKanFibrations_terminal_from_geometricMorphismCore_spaces hZ)
    have h7338 : HasSimplicialHomotopyInverse
        (equivalenceCoreMap (presheafToposProductComparison C hc₀ hX
          ⟨π.inverseImage, π.adjunction, π.leftExact⟩ Z)) :=
      hasSimplicialHomotopyInverse_equivalenceCoreMap_presheafToposProductComparison
        hC hc₀ hX hZ ⟨π.inverseImage, π.adjunction, π.leftExact⟩
    let coreEX : geometricMorphismCore Z ((ihom J).obj X) ≅
        geometricMorphismCore Z (presheavesWith.{u + 1, u} X C) :=
      { hom := geometricMorphismCorePostcomp Z heX_geom
        inv := geometricMorphismCorePostcomp Z heX_inv_geom
        hom_inv_id := by
          apply (cancel_mono ((equivalenceCore _).ι ≫ (geometricMorphisms _ _).ι)).1
          rw [Category.assoc, geometricMorphismCorePostcomp_ι Z heX_inv_geom, ← Category.assoc,
            geometricMorphismCorePostcomp_ι Z heX_geom, Category.assoc, ← Functor.map_comp,
            eX.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
        inv_hom_id := by
          apply (cancel_mono ((equivalenceCore _).ι ≫ (geometricMorphisms _ _).ι)).1
          rw [Category.assoc, geometricMorphismCorePostcomp_ι Z heX_geom, ← Category.assoc,
            geometricMorphismCorePostcomp_ι Z heX_inv_geom, Category.assoc, ← Functor.map_comp,
            eX.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] }
    let coreES : geometricMorphismCore Z ((ihom J).obj spaces.{u}) ≅
        geometricMorphismCore Z (presheaves C) :=
      { hom := geometricMorphismCorePostcomp Z heS_geom
        inv := geometricMorphismCorePostcomp Z heS_inv_geom
        hom_inv_id := by
          apply (cancel_mono ((equivalenceCore _).ι ≫ (geometricMorphisms _ _).ι)).1
          rw [Category.assoc, geometricMorphismCorePostcomp_ι Z heS_inv_geom, ← Category.assoc,
            geometricMorphismCorePostcomp_ι Z heS_geom, Category.assoc, ← Functor.map_comp,
            eS.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
        inv_hom_id := by
          apply (cancel_mono ((equivalenceCore _).ι ≫ (geometricMorphisms _ _).ι)).1
          rw [Category.assoc, geometricMorphismCorePostcomp_ι Z heS_geom, ← Category.assoc,
            geometricMorphismCorePostcomp_ι Z heS_inv_geom, Category.assoc, ← Functor.map_comp,
            eS.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] }
    have hcomp_eq : (c ≫ q) ≫ (coreES.hom ⊗ₘ 𝟙 (geometricMorphismCore Z X)) =
        coreEX.hom ≫
        equivalenceCoreMap (presheafToposProductComparison C hc₀ hX
          ⟨π.inverseImage, π.adjunction, π.leftExact⟩ Z) ≫
        (equivalenceCoreProdIso _ _).hom ≫
        (β_ (geometricMorphismCore Z X) (geometricMorphismCore Z (presheaves C))).hom := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [q, c, coreEX, coreES, equivalenceCoreProdIso]
        simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, pullback.lift_fst_assoc,
          braiding_hom_fst]
        apply (cancel_mono ((equivalenceCore (geometricMorphisms Z (presheaves C) : SSet.{u + 1})).ι ≫
          (geometricMorphisms Z (presheaves C)).ι)).1
        calc (geometricMorphismCorePostcomp Z hP ≫ geometricMorphismCorePostcomp Z heS_geom) ≫
              (equivalenceCore (geometricMorphisms Z (presheaves C) : SSet.{u + 1})).ι ≫
                (geometricMorphisms Z (presheaves C)).ι
            = ((equivalenceCore (geometricMorphisms Z ((ihom J).obj X) : SSet.{u + 1})).ι ≫
                (geometricMorphisms Z ((ihom J).obj X)).ι) ≫
                (ihom Z).map (eX.hom ≫ presheavesPostcomp C π.pushforward) := by
              rw [Category.assoc, geometricMorphismCorePostcomp_ι Z heS_geom,
                geometricMorphismCorePostcomp_ι_assoc Z hP, ← Functor.map_comp, hwTop]
          _ = (geometricMorphismCorePostcomp Z heX_geom ≫
                equivalenceCoreMap (presheafToposProductComparison C hc₀ hX
                  ⟨π.inverseImage, π.adjunction, π.leftExact⟩ Z) ≫
                equivalenceCoreMap (snd (geometricMorphisms Z X : SSet.{u + 1})
                  (geometricMorphisms Z (presheaves C) : SSet.{u + 1}))) ≫
              (equivalenceCore (geometricMorphisms Z (presheaves C) : SSet.{u + 1})).ι ≫
                (geometricMorphisms Z (presheaves C)).ι := by
              symm
              rw [Category.assoc, Category.assoc, equivalenceCoreMap_ι_assoc,
                ← Category.assoc (equivalenceCoreMap _), equivalenceCoreMap_ι,
                Category.assoc, Category.assoc,
                ← Category.assoc (presheafToposProductComparison _ _ _ _ _),
                presheafToposProductComparison, lift_snd,
                PresheafProductTopoi.geometricPushforwardPostcomposition_ι,
                ← Category.assoc (equivalenceCore _).ι,
                geometricMorphismCorePostcomp_ι_assoc Z heX_geom, ← Functor.map_comp,
                Category.assoc]
      · dsimp only [q, c, coreEX, coreES, equivalenceCoreProdIso]
        simp only [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, pullback.lift_snd,
          braiding_hom_snd]
        apply (cancel_mono ((equivalenceCore (geometricMorphisms Z X : SSet.{u + 1})).ι ≫
          (geometricMorphisms Z X).ι)).1
        calc geometricMorphismCorePostcomp Z hevX ≫
              (equivalenceCore (geometricMorphisms Z X : SSet.{u + 1})).ι ≫
                (geometricMorphisms Z X).ι
            = ((equivalenceCore (geometricMorphisms Z ((ihom J).obj X) : SSet.{u + 1})).ι ≫
                (geometricMorphisms Z ((ihom J).obj X)).ι) ≫
                (ihom Z).map (eX.hom ≫ evalAtFinal C c₀ X) := by
              rw [geometricMorphismCorePostcomp_ι Z hevX, hwEvX]
          _ = (geometricMorphismCorePostcomp Z heX_geom ≫
                equivalenceCoreMap (presheafToposProductComparison C hc₀ hX
                  ⟨π.inverseImage, π.adjunction, π.leftExact⟩ Z) ≫
                equivalenceCoreMap (fst (geometricMorphisms Z X : SSet.{u + 1})
                  (geometricMorphisms Z (presheaves C) : SSet.{u + 1}))) ≫
              (equivalenceCore (geometricMorphisms Z X : SSet.{u + 1})).ι ≫
                (geometricMorphisms Z X).ι := by
              symm
              rw [Category.assoc, Category.assoc, equivalenceCoreMap_ι_assoc,
                ← Category.assoc (equivalenceCoreMap _), equivalenceCoreMap_ι,
                Category.assoc, Category.assoc,
                ← Category.assoc (presheafToposProductComparison _ _ _ _ _),
                presheafToposProductComparison, lift_fst,
                PresheafProductTopoi.geometricPushforwardPostcomposition_ι,
                ← Category.assoc (equivalenceCore _).ι,
                geometricMorphismCorePostcomp_ι_assoc Z heX_geom, ← Functor.map_comp,
                Category.assoc]
    have : IsIso coreEX.hom := Iso.isIso_hom coreEX
    have : IsIso coreES.hom := Iso.isIso_hom coreES
    have : IsIso (coreES.hom ⊗ₘ 𝟙 (geometricMorphismCore Z X)) := inferInstance
    have : IsIso (equivalenceCoreProdIso (geometricMorphisms Z X : SSet.{u + 1})
        (geometricMorphisms Z (presheaves C) : SSet.{u + 1})).hom := Iso.isIso_hom _
    have hc_cat : SSet.categoricalEquivalences c := by
      have hq_cat : SSet.categoricalEquivalences q :=
        (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan q).2 hq_hinv
      have h7338_cat : SSet.categoricalEquivalences
          (equivalenceCoreMap (presheafToposProductComparison C hc₀ hX
            ⟨π.inverseImage, π.adjunction, π.leftExact⟩ Z)) :=
        (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 h7338
      refine categoricalEquivalences.of_postcomp c q hq_cat ?_
      refine categoricalEquivalences.of_postcomp (c ≫ q) (coreES.hom ⊗ₘ 𝟙 _)
        (categoricalEquivalences.of_isIso _) ?_
      rw [hcomp_eq]
      exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.comp_mem _ _ h7338_cat
          (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
            (categoricalEquivalences.of_isIso _)))
    exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan c).1 hc_cat

private theorem rTop_edge_src {X Y : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} X Y) :
    (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (geometricMorphismEdge φ)) =
      toposVertex φ.sourceTopos := by
  apply Subtype.ext; apply catInfinity.vertexEquiv.{u + 1}.injective
  have h1 : ((rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (geometricMorphismEdge φ))).val =
      (largeCatInfinity.{u}).δ 1
        (SSet.yonedaEquiv (geometricMorphismEdge φ ≫ rTop.{u}.ι)) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  rw [h1]
  exact (edgeFunctor_geometricMorphismEdge φ).1.trans
    (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _).symm

private theorem rTop_edge_tgt {X Y : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} X Y) :
    (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (geometricMorphismEdge φ)) =
      toposVertex φ.targetTopos := by
  apply Subtype.ext; apply catInfinity.vertexEquiv.{u + 1}.injective
  have h1 : ((rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (geometricMorphismEdge φ))).val =
      (largeCatInfinity.{u}).δ 0
        (SSet.yonedaEquiv (geometricMorphismEdge φ ≫ rTop.{u}.ι)) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  rw [h1]
  exact (edgeFunctor_geometricMorphismEdge φ).2.1.trans
    (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _).symm

private def rTopEdgeOfGM {X Y : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} X Y) :
    Edge (toposVertex φ.sourceTopos) (toposVertex φ.targetTopos) :=
  Edge.mk (SSet.yonedaEquiv (geometricMorphismEdge φ)) (rTop_edge_src φ) (rTop_edge_tgt φ)

/-- Composition of geometric morphisms matches composition in `h(rTop.{u})`. -/
private theorem homMk_rTopEdgeOfGM_comp {X Y Z : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) (q : GeometricMorphism.{u, u + 1} Y Z)
    (r : GeometricMorphism.{u, u + 1} X Z)
    (h : AreHomotopic r.pushforward (p.pushforward ≫ q.pushforward)) :
    homMk (rTopEdgeOfGM p) ≫ homMk (rTopEdgeOfGM q) = homMk (rTopEdgeOfGM r) := by
  let CX := toSmallQuasicategory p.sourceTopos
  let CY := toSmallQuasicategory p.targetTopos
  let CZ := toSmallQuasicategory q.targetTopos
  obtain ⟨τ₀, h2, h0, h1⟩ := exists_twoSimplex_of_areHomotopic (C₀ := CX) (C₁ := CY) (C₂ := CZ)
    (f := p.pushforward) (g := q.pushforward) (h := r.pushforward) h
  have hrange : Subcomplex.range τ₀ ≤ rTop.{u} := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact mem_rTop_twoSimplex_of_edges (A := CX) (B := CY) (D := CZ) τ₀ p q r h2 h0 h1
  let τ : (Δ[2] : SSet.{u + 2}) ⟶ rTop.{u} := Subcomplex.lift τ₀ hrange
  have hτ_ι : τ ≫ rTop.{u}.ι = τ₀ := Subcomplex.lift_ι τ₀ hrange
  have hface (i : Fin 3) {A B : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} A B)
      (hi : stdSimplex.δ i ≫ τ₀ =
        ((catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory φ.sourceTopos)
          (toSmallQuasicategory φ.targetTopos)).symm φ.pushforward).val) :
      (rTop.{u} : SSet.{u + 2}).δ i (SSet.yonedaEquiv τ) = (rTopEdgeOfGM φ).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply congrArg SSet.yonedaEquiv
    apply (cancel_mono rTop.{u}.ι).1
    rw [Category.assoc, hτ_ι, hi, geometricMorphismEdge_ι]
  exact HomotopyCategory.homMk_comp_homMk
    { simplex := SSet.yonedaEquiv τ
      d₂ := hface 2 p h2
      d₀ := hface 0 q h0
      d₁ := hface 1 r h1 }

/-- Two geometric morphisms with homotopic pushforwards represent equal morphisms in `h(rTop.{u})`. -/
private theorem homMk_rTopEdgeOfGM_eq_of_areHomotopic {X Y : SSet.{u + 1}}
    (p q : GeometricMorphism.{u, u + 1} X Y)
    (h : AreHomotopic p.pushforward q.pushforward) :
    homMk (rTopEdgeOfGM p) = homMk (rTopEdgeOfGM q) := by
  let : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  let : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  let idX : GeometricMorphism.{u, u + 1} X X :=
    ⟨p.sourceTopos, p.sourceTopos, 𝟙 X, 𝟙 X,
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (by rw [Category.id_comp]; exact AreHomotopic.refl _)
        (by rw [Category.id_comp]; exact AreHomotopic.refl _),
      isLeftExact_of_isIso (𝟙 X)⟩
  have hidEdge : (rTopEdgeOfGM idX).edge = (Edge.id (toposVertex p.sourceTopos)).edge := by
    apply Subtype.ext
    change (SSet.yonedaEquiv (geometricMorphismEdge idX)).val =
      (Edge.id (toposVertex p.sourceTopos)).edge.val
    have h1 : (SSet.yonedaEquiv (geometricMorphismEdge idX)).val =
        SSet.yonedaEquiv (geometricMorphismEdge idX ≫ rTop.{u}.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    rw [h1, geometricMorphismEdge_ι]
    have hIdEq : ((catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory p.sourceTopos)
        (toSmallQuasicategory p.sourceTopos)).symm (𝟙 X)).val =
        SSet.const (toposVertex p.sourceTopos).val :=
      catInfinity_edgeEquiv_symm_id (toSmallQuasicategory p.sourceTopos)
    rw [hIdEq]
    exact (edge_id_eq_yonedaEquiv_const (toposVertex p.sourceTopos).val).symm
  have hIdHom : homMk (rTopEdgeOfGM idX) = 𝟙 (HomotopyCategory.mk (toposVertex p.sourceTopos)) := by
    rw [Edge.ext hidEdge, HomotopyCategory.homMk_id]
  have hcomp := homMk_rTopEdgeOfGM_comp idX q p (by
    change AreHomotopic p.pushforward (𝟙 X ≫ q.pushforward)
    rw [Category.id_comp]; exact h)
  rw [hIdHom, Category.id_comp] at hcomp
  exact hcomp.symm

private lemma δ_zero_comp_ι₀ :
    stdSimplex.δ (0 : Fin 2) ≫ (SSet.ι₀ : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1]) =
      SSet.const (squareShapeVertex 1 0) := by
  apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext; intro k; fin_cases k; rfl

private lemma δ_one_comp_ι₀ :
    stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₀ : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1]) =
      SSet.const (squareShapeVertex 0 0) := by
  apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext; intro k; fin_cases k; rfl

private lemma δ_zero_comp_ι₁ :
    stdSimplex.δ (0 : Fin 2) ≫ (SSet.ι₁ : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1]) =
      SSet.const (squareShapeVertex 1 1) := by
  apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext; intro k; fin_cases k; rfl

private lemma δ_one_comp_ι₁ :
    stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₁ : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1]) =
      SSet.const (squareShapeVertex 0 1) := by
  apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext; intro k; fin_cases k; rfl

private lemma δ_zero_comp_leftCylinderEndpoint_zero :
    stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) =
      SSet.const (squareShapeVertex 0 1) := by
  apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext; intro k; fin_cases k; rfl

private lemma δ_one_comp_leftCylinderEndpoint_zero :
    stdSimplex.δ (1 : Fin 2) ≫ leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) =
      SSet.const (squareShapeVertex 0 0) := by
  apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext; intro k; fin_cases k; rfl

private lemma squareTopEdge_src_eq {C : SSet.{v}} (σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C) :
    C.δ 1 (SSet.yonedaEquiv (SSet.ι₀ ≫ σ)) = σ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_comp_ι₀, SSet.const_comp,
    SSet.yonedaEquiv_const]

private lemma squareTopEdge_tgt_eq {C : SSet.{v}} (σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C) :
    C.δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ σ)) = σ.app (op ⦋0⦌) (squareShapeVertex 1 0) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_comp_ι₀, SSet.const_comp,
    SSet.yonedaEquiv_const]

private lemma squareLeftEdge_src_eq {C : SSet.{v}} (σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C) :
    C.δ 1 (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ σ)) =
      σ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_comp_leftCylinderEndpoint_zero,
    SSet.const_comp, SSet.yonedaEquiv_const]

private lemma squareLeftEdge_tgt_eq {C : SSet.{v}} (σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C) :
    C.δ 0 (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ σ)) =
      σ.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_comp_leftCylinderEndpoint_zero,
    SSet.const_comp, SSet.yonedaEquiv_const]

/-- Abstract transfer of `IsPullbackSquare` between two squares in `rTop.{u}` over `spaces.{u}`
whose top and left edges agree in `h(rTop.{u})` with the same geometric morphisms `gTop`, `gLeft`. -/
private theorem isPullbackSquare_rTop_of_homotopic_gm_legs
    {A B C : SSet.{u + 1}}
    (gTop : GeometricMorphism.{u, u + 1} A B)
    (gLeft : GeometricMorphism.{u, u + 1} A C)
    (σ₀ σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hPB₀ : IsPullbackSquare σ₀)
    (h11₀ : σ₀.app (op ⦋0⦌) (squareShapeVertex 1 1) = spacesRTopVertex.{u})
    (h11 : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = spacesRTopVertex.{u})
    (hT₀ : squareTopEdge σ₀ = geometricMorphismEdge gTop)
    (hL₀ : squareLeftEdge σ₀ = geometricMorphismEdge gLeft)
    (h00 : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = toposVertex gTop.sourceTopos)
    (h10 : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = toposVertex gTop.targetTopos)
    (h01 : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = toposVertex gLeft.targetTopos)
    (hTop : homMk (Edge.mk' (SSet.yonedaEquiv (squareTopEdge σ))) ≫
        eqToHom (congrArg HomotopyCategory.mk ((squareTopEdge_tgt_eq σ).trans h10)) =
      eqToHom (congrArg HomotopyCategory.mk ((squareTopEdge_src_eq σ).trans h00)) ≫
        homMk (rTopEdgeOfGM gTop))
    (hLeft : homMk (Edge.mk' (SSet.yonedaEquiv (squareLeftEdge σ))) ≫
        eqToHom (congrArg HomotopyCategory.mk ((squareLeftEdge_tgt_eq σ).trans h01)) =
      eqToHom (congrArg HomotopyCategory.mk ((squareLeftEdge_src_eq σ).trans h00)) ≫
        homMk (rTopEdgeOfGM gLeft)) :
    IsPullbackSquare σ := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  have h00₀ : σ₀.app (op ⦋0⦌) (squareShapeVertex 0 0) = toposVertex gTop.sourceTopos := by
    rw [← squareTopEdge_src_eq σ₀]; change (rTop.{u} : SSet.{u + 2}).δ 1
      (SSet.yonedaEquiv (squareTopEdge σ₀)) = _
    rw [hT₀]; exact rTop_edge_src gTop
  have h10₀ : σ₀.app (op ⦋0⦌) (squareShapeVertex 1 0) = toposVertex gTop.targetTopos := by
    rw [← squareTopEdge_tgt_eq σ₀]; change (rTop.{u} : SSet.{u + 2}).δ 0
      (SSet.yonedaEquiv (squareTopEdge σ₀)) = _
    rw [hT₀]; exact rTop_edge_tgt gTop
  have h01₀ : σ₀.app (op ⦋0⦌) (squareShapeVertex 0 1) = toposVertex gLeft.targetTopos := by
    rw [← squareLeftEdge_tgt_eq σ₀]; change (rTop.{u} : SSet.{u + 2}).δ 0
      (SSet.yonedaEquiv (squareLeftEdge σ₀)) = _
    rw [hL₀]; exact rTop_edge_tgt gLeft
  have hChain : ∀ {a₁ b₁ a₂ b₂ a₀ b₀ : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
      (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂) (e₀ : Edge a₀ b₀)
      (ha₁ : a₁ = a₀) (hb₁ : b₁ = b₀) (ha₂ : a₂ = a₀) (hb₂ : b₂ = b₀),
      e₁.edge = e₀.edge →
      homMk e₂ ≫ eqToHom (congrArg HomotopyCategory.mk hb₂) =
        eqToHom (congrArg HomotopyCategory.mk ha₂) ≫ homMk e₀ →
      homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk (hb₁.trans hb₂.symm)) =
        eqToHom (congrArg HomotopyCategory.mk (ha₁.trans ha₂.symm)) ≫ homMk e₂ := by
    rintro a₁ b₁ a₂ b₂ _ _ e₁ e₂ e₀ rfl rfl rfl rfl he h2
    rw [Edge.ext he]
    simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h2.symm
  refine (isPullbackSquare_iff_of_homotopic_productLegs σ₀ σ
    (h11₀.symm ▸ isFinal_spaces_rTop.{u}) (h11.symm ▸ isFinal_spaces_rTop.{u})
    (h00₀.trans h00.symm) (h10₀.trans h10.symm) (h01₀.trans h01.symm) ?_ ?_).1 hPB₀
  · exact hChain
      (Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ σ₀)))
      (Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ σ)))
      (rTopEdgeOfGM gTop)
      (by change (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (squareTopEdge σ₀)) = _
          rw [hT₀]; exact rTop_edge_src gTop)
      (by change (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (squareTopEdge σ₀)) = _
          rw [hT₀]; exact rTop_edge_tgt gTop)
      ((squareTopEdge_src_eq σ).trans h00) ((squareTopEdge_tgt_eq σ).trans h10)
      (congrArg SSet.yonedaEquiv hT₀) hTop
  · exact hChain
      (Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ σ₀)))
      (Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ σ)))
      (rTopEdgeOfGM gLeft)
      (by change (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (squareLeftEdge σ₀)) = _
          rw [hL₀]; exact rTop_edge_src gLeft)
      (by change (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (squareLeftEdge σ₀)) = _
          rw [hL₀]; exact rTop_edge_tgt gLeft)
      ((squareLeftEdge_src_eq σ).trans h00) ((squareLeftEdge_tgt_eq σ).trans h01)
      (congrArg SSet.yonedaEquiv hL₀) hLeft

/-- For any square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` whose `(1, 1)`-corner is `spaces.{u}`, whose
top edge is homotopic to `functorGeometricMorphism π J`, and whose left edge is homotopic to
`limitGeometricMorphism hX J` (for `J = ulift A` with `AdmitsFiniteColimits A`), `σ` is a
pullback square in `rTop.{u}`. -/
private theorem isPullbackSquare_of_homotopic_functorToposProduct_spaces
    {A : SSet.{u}} [A.Quasicategory] (hA : AdmitsFiniteColimits A)
    {a₀ : A _⦋0⦌} (ha₀ : IsInitial A a₀)
    {X : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} X spaces.{u})
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (h11 : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = spacesRTopVertex.{u})
    (h00 : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) =
      let J := (SSet.uliftFunctor.{u + 1, u}).obj A
      let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
      let : J.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
      toposVertex (isInfinityTopos_functorSimplicialSet π.sourceTopos J))
    (h10 : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) =
      let J := (SSet.uliftFunctor.{u + 1, u}).obj A
      let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
      let : J.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
      toposVertex (isInfinityTopos_functorSimplicialSet isInfinityTopos_spaces.{u} J))
    (h01 : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = toposVertex π.sourceTopos)
    (hTop : let J := (SSet.uliftFunctor.{u + 1, u}).obj A
      let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
      let : J.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
      homMk (Edge.mk' (SSet.yonedaEquiv (squareTopEdge σ))) ≫
        eqToHom (congrArg HomotopyCategory.mk ((squareTopEdge_tgt_eq σ).trans h10)) =
      eqToHom (congrArg HomotopyCategory.mk ((squareTopEdge_src_eq σ).trans h00)) ≫
        homMk (rTopEdgeOfGM (functorGeometricMorphism π J)))
    (hLeft : let J := (SSet.uliftFunctor.{u + 1, u}).obj A
      let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
      let : J.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
      homMk (Edge.mk' (SSet.yonedaEquiv (squareLeftEdge σ))) ≫
        eqToHom (congrArg HomotopyCategory.mk ((squareLeftEdge_tgt_eq σ).trans h01)) =
      eqToHom (congrArg HomotopyCategory.mk ((squareLeftEdge_src_eq σ).trans h00)) ≫
        homMk (rTopEdgeOfGM (limitGeometricMorphism π.sourceTopos J))) :
    IsPullbackSquare σ := by
  let J := (SSet.uliftFunctor.{u + 1, u}).obj A
  let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
  let : J.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let hX := π.sourceTopos
  let hJX := isInfinityTopos_functorSimplicialSet hX J
  let hJS := isInfinityTopos_functorSimplicialSet isInfinityTopos_spaces.{u} J
  let k₀ : J _⦋0⦌ := ULift.up a₀
  let hk₀ : IsInitial J k₀ := (isInitial_ulift_iff (X := A) (x := a₀)).2 ha₀
  let gTop := functorGeometricMorphism π J
  let gLeft := evalAtInitialGeometricMorphism hX hk₀
  let gRight := evalAtInitialGeometricMorphism isInfinityTopos_spaces.{u} hk₀
  have hPB₀ := isPullbackSquare_functorToposProduct_spaces hA ha₀ π
  dsimp only at hPB₀
  obtain ⟨hT₀, hB₀, hL₀, _⟩ := rTopSquare_edges gTop gLeft gRight π
    (evalAtVertex_naturality k₀ π.pushforward)
  generalize hσ₀ : rTopSquare (A := RTopStrict.of hJX) (B := RTopStrict.of hJS)
    (C := RTopStrict.of hX) (D := RTopStrict.of isInfinityTopos_spaces.{u})
    (isGeometricMorphism_of_geometricMorphism gTop)
    (isGeometricMorphism_of_geometricMorphism gLeft)
    (isGeometricMorphism_of_geometricMorphism gRight)
    (isGeometricMorphism_of_geometricMorphism π)
    (evalAtVertex_naturality k₀ π.pushforward) = σ₀ at hPB₀ hT₀ hB₀ hL₀
  have h11₀ : σ₀.app (op ⦋0⦌) (squareShapeVertex 1 1) = spacesRTopVertex.{u} := by
    have := congrArg (fun m ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m)) hB₀
    rw [squareBottomEdge, ← Category.assoc, δ_zero_comp_ι₁, SSet.const_comp,
      SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, rTop_edge_tgt] at this
    exact this
  have hLimHom : AreHomotopic (limitGeometricMorphism hX J).pushforward gLeft.pushforward := by
    have : X.Quasicategory := hX.quasicategory_ambient
    have : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
    exact (limitGeometricMorphism hX J).adjunction.areHomotopic_rightAdjoint gLeft.adjunction
  have hLimEq : homMk (rTopEdgeOfGM (limitGeometricMorphism hX J)) = homMk (rTopEdgeOfGM gLeft) :=
    homMk_rTopEdgeOfGM_eq_of_areHomotopic (limitGeometricMorphism hX J) gLeft hLimHom
  dsimp only at hLeft
  exact isPullbackSquare_rTop_of_homotopic_gm_legs gTop gLeft σ₀ σ hPB₀ h11₀ h11 hT₀ hL₀
    h00 h10 h01 hTop (by rwa [hLimEq] at hLeft)

private lemma δ_two_comp_ι₀_eq_leftSquare_top :
    stdSimplex.δ (2 : Fin 3) ≫ (SSet.ι₀ : (Δ[2] : SSet.{v}) ⟶ Δ[2] ⊗ Δ[1]) =
      SSet.ι₀ ≫ leftSquareInclusion := by
  apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

private lemma δ_zero_comp_ι₀_eq_rightSquare_top :
    stdSimplex.δ (0 : Fin 3) ≫ (SSet.ι₀ : (Δ[2] : SSet.{v}) ⟶ Δ[2] ⊗ Δ[1]) =
      SSet.ι₀ ≫ rightSquareInclusion := by
  apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

private lemma δ_one_comp_ι₀_eq_outerSquare_top :
    stdSimplex.δ (1 : Fin 3) ≫ (SSet.ι₀ : (Δ[2] : SSet.{v}) ⟶ Δ[2] ⊗ Δ[1]) =
      SSet.ι₀ ≫ outerSquareInclusion := by
  apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

private lemma leftCylinderEndpoint_zero_comp_outer_eq_left :
    leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ outerSquareInclusion =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ leftSquareInclusion := by
  apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

private lemma rTopSquare_swap_edges (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    squareTopEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ s) = squareLeftEdge s ∧
    squareBottomEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ s) = squareRightEdge s ∧
    squareLeftEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ s) = squareTopEdge s ∧
    squareRightEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ s) = squareBottomEdge s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [squareTopEdge, ← Category.assoc]; rfl
  · rw [squareBottomEdge, ← Category.assoc]; rfl
  · rw [squareLeftEdge, ← Category.assoc]; rfl
  · rw [squareRightEdge, ← Category.assoc]; rfl

private lemma rTopSquare_edge_vertices (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    {P Q : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} P Q) :
    (squareTopEdge s = geometricMorphismEdge φ →
      s.app (op ⦋0⦌) (squareShapeVertex 0 0) = toposVertex φ.sourceTopos ∧
      s.app (op ⦋0⦌) (squareShapeVertex 1 0) = toposVertex φ.targetTopos) ∧
    (squareBottomEdge s = geometricMorphismEdge φ →
      s.app (op ⦋0⦌) (squareShapeVertex 0 1) = toposVertex φ.sourceTopos ∧
      s.app (op ⦋0⦌) (squareShapeVertex 1 1) = toposVertex φ.targetTopos) := by
  constructor <;> intro h <;> constructor
  · rw [← squareTopEdge_src_eq s]; change (rTop.{u} : SSet.{u + 2}).δ 1
      (SSet.yonedaEquiv (squareTopEdge s)) = _
    rw [h]; exact rTop_edge_src φ
  · rw [← squareTopEdge_tgt_eq s]; change (rTop.{u} : SSet.{u + 2}).δ 0
      (SSet.yonedaEquiv (squareTopEdge s)) = _
    rw [h]; exact rTop_edge_tgt φ
  · have := congrArg (fun m ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m)) h
    rw [squareBottomEdge, ← Category.assoc, δ_one_comp_ι₁, SSet.const_comp,
      SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, rTop_edge_src] at this
    exact this
  · have := congrArg (fun m ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m)) h
    rw [squareBottomEdge, ← Category.assoc, δ_zero_comp_ι₁, SSet.const_comp,
      SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, rTop_edge_tgt] at this
    exact this

private lemma homMk_rTop_eq_of_edge_eq {a b a' b' : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e₁ : Edge a b) (e₂ : Edge a' b') (he : e₁.edge = e₂.edge) :
    have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
    homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk
      (e₁.tgt_eq.symm.trans ((congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) he).trans e₂.tgt_eq))) =
    eqToHom (congrArg HomotopyCategory.mk
      (e₁.src_eq.symm.trans ((congrArg ((rTop.{u} : SSet.{u + 2}).δ 1) he).trans e₂.src_eq))) ≫
      homMk e₂ := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  have ha : a = a' := e₁.src_eq.symm.trans ((congrArg _ he).trans e₂.src_eq)
  have hb : b = b' := e₁.tgt_eq.symm.trans ((congrArg _ he).trans e₂.tgt_eq)
  subst ha hb
  simp only [Edge.ext he, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- **Right-square pullback in `rTop.{u}` for finite-colimit shapes.**
Let `A : SSet.{u}` be a small quasicategory admitting finite colimits (`AdmitsFiniteColimits A`),
`J = (SSet.uliftFunctor.{u + 1, u}).obj A`, and `p : GeometricMorphism.{u, u + 1} X Y` any
geometric morphism of ∞-topoi. Then **every** square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` whose sides
are `(limitGeometricMorphism p.sourceTopos J, limitGeometricMorphism p.targetTopos J,
functorGeometricMorphism p J, p)` is a pullback square in `rTop.{u}`. -/
theorem isPullbackSquare_rightSquare_of_admitsFiniteColimits
    {A : SSet.{u}} [A.Quasicategory] (hA : AdmitsFiniteColimits A)
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hT : let J := (SSet.uliftFunctor.{u + 1, u}).obj A
      let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
      let : J.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
      squareTopEdge σ = geometricMorphismEdge (limitGeometricMorphism p.sourceTopos J))
    (hB : let J := (SSet.uliftFunctor.{u + 1, u}).obj A
      let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
      let : J.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
      squareBottomEdge σ = geometricMorphismEdge (limitGeometricMorphism p.targetTopos J))
    (hL : let J := (SSet.uliftFunctor.{u + 1, u}).obj A
      let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
      let : J.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
      squareLeftEdge σ = geometricMorphismEdge (functorGeometricMorphism p J))
    (hR : squareRightEdge σ = geometricMorphismEdge p) :
    IsPullbackSquare σ := by
  let J := (SSet.uliftFunctor.{u + 1, u}).obj A
  let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
  let : J.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  obtain ⟨a₀, ha₀⟩ := exists_isInitial_of_admitsFiniteColimits hA
  obtain ⟨πY⟩ := exists_geometricMorphism_spaces p.targetTopos
  let πX : GeometricMorphism.{u, u + 1} X spaces.{u} := p.comp πY
  obtain ⟨σY, hYT, hYB, hYL, hYR⟩ := exists_toposSquare_of_areHomotopic
    (limitGeometricMorphism p.targetTopos J)
    (functorGeometricMorphism πY J)
    πY
    (limitGeometricMorphism isInfinityTopos_spaces.{u} J)
    (areHomotopic_rightSquare πY J)
  let σT : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} := (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ
  let σYT : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} := (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σY
  have hShared : leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ σT =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ σYT := by
    change squareRightEdge σT = squareLeftEdge σYT
    rw [(rTopSquare_swap_edges σ).2.2.2, (rTopSquare_swap_edges σY).2.2.1, hB, hYT]
  obtain ⟨V, hVL, hVR⟩ := exists_rectangle_of_squares σT σYT hShared
  -- 1. Right square `σYT` is a pullback square in `rTop.{u}`.
  have hY_top : squareTopEdge σYT = geometricMorphismEdge (functorGeometricMorphism πY J) :=
    (rTopSquare_swap_edges σY).1.trans hYL
  have hY_bot : squareBottomEdge σYT = geometricMorphismEdge πY :=
    (rTopSquare_swap_edges σY).2.1.trans hYR
  have hY_left : squareLeftEdge σYT =
      geometricMorphismEdge (limitGeometricMorphism p.targetTopos J) :=
    (rTopSquare_swap_edges σY).2.2.1.trans hYT
  obtain ⟨hY00, hY10⟩ := (rTopSquare_edge_vertices σYT (functorGeometricMorphism πY J)).1 hY_top
  obtain ⟨hY01, hY11⟩ := (rTopSquare_edge_vertices σYT πY).2 hY_bot
  have hRightPB : IsPullbackSquare (rightSquareInclusion ≫ V) := by
    rw [hVR]
    exact isPullbackSquare_of_homotopic_functorToposProduct_spaces hA ha₀ πY σYT
      hY11 hY00 hY10 hY01
      (homMk_rTop_eq_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (squareTopEdge σYT)))
        (rTopEdgeOfGM (functorGeometricMorphism πY J)) (congrArg SSet.yonedaEquiv hY_top))
      (homMk_rTop_eq_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (squareLeftEdge σYT)))
        (rTopEdgeOfGM (limitGeometricMorphism p.targetTopos J)) (congrArg SSet.yonedaEquiv hY_left))
  -- 2. Outer square `outerSquareInclusion ≫ V` is a pullback square in `rTop.{u}`.
  let σO := outerSquareInclusion ≫ V
  have hX_top : squareTopEdge σT = geometricMorphismEdge (functorGeometricMorphism p J) :=
    (rTopSquare_swap_edges σ).1.trans hL
  have hX_bot : squareBottomEdge σT = geometricMorphismEdge p :=
    (rTopSquare_swap_edges σ).2.1.trans hR
  have hX_left : squareLeftEdge σT =
      geometricMorphismEdge (limitGeometricMorphism p.sourceTopos J) :=
    (rTopSquare_swap_edges σ).2.2.1.trans hT
  obtain ⟨hX00, _⟩ := (rTopSquare_edge_vertices σT (functorGeometricMorphism p J)).1 hX_top
  obtain ⟨hX01, _⟩ := (rTopSquare_edge_vertices σT p).2 hX_bot
  have hO_left : squareLeftEdge σO =
      geometricMorphismEdge (limitGeometricMorphism p.sourceTopos J) := by
    have hEq : squareLeftEdge σO = squareLeftEdge (leftSquareInclusion ≫ V) := by
      dsimp only [σO, squareLeftEdge]
      rw [← Category.assoc, ← Category.assoc, leftCylinderEndpoint_zero_comp_outer_eq_left]
    rw [hEq, hVL, hX_left]
  have hO00 : σO.app (op ⦋0⦌) (squareShapeVertex 0 0) =
      toposVertex (isInfinityTopos_functorSimplicialSet p.sourceTopos J) := by
    have hEq : σO.app (op ⦋0⦌) (squareShapeVertex 0 0) =
        (leftSquareInclusion ≫ V).app (op ⦋0⦌) (squareShapeVertex 0 0) := rfl
    rw [hEq, hVL, hX00]
  have hO01 : σO.app (op ⦋0⦌) (squareShapeVertex 0 1) = toposVertex p.sourceTopos := by
    have hEq : σO.app (op ⦋0⦌) (squareShapeVertex 0 1) =
        (leftSquareInclusion ≫ V).app (op ⦋0⦌) (squareShapeVertex 0 1) := rfl
    rw [hEq, hVL, hX01]
  have hO10 : σO.app (op ⦋0⦌) (squareShapeVertex 1 0) =
      toposVertex (isInfinityTopos_functorSimplicialSet isInfinityTopos_spaces.{u} J) := by
    have hEq : σO.app (op ⦋0⦌) (squareShapeVertex 1 0) =
        (rightSquareInclusion ≫ V).app (op ⦋0⦌) (squareShapeVertex 1 0) := rfl
    rw [hEq, hVR, hY10]
  have hO11 : σO.app (op ⦋0⦌) (squareShapeVertex 1 1) = spacesRTopVertex.{u} := by
    have hEq : σO.app (op ⦋0⦌) (squareShapeVertex 1 1) =
        (rightSquareInclusion ≫ V).app (op ⦋0⦌) (squareShapeVertex 1 1) := rfl
    rw [hEq, hVR, hY11]
  have hO_top_hom :
      homMk (Edge.mk' (SSet.yonedaEquiv (squareTopEdge σO))) ≫
        eqToHom (congrArg HomotopyCategory.mk ((squareTopEdge_tgt_eq σO).trans hO10)) =
      eqToHom (congrArg HomotopyCategory.mk ((squareTopEdge_src_eq σO).trans hO00)) ≫
        homMk (rTopEdgeOfGM (functorGeometricMorphism πX J)) := by
    let τTop : (Δ[2] : SSet.{u + 2}) ⟶ rTop.{u} := SSet.ι₀ ≫ V
    have hd2 : (rTop.{u} : SSet.{u + 2}).δ 2 (SSet.yonedaEquiv τTop) =
        (rTopEdgeOfGM (functorGeometricMorphism p J)).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have h1 : stdSimplex.δ (2 : Fin 3) ≫ τTop = squareTopEdge (leftSquareInclusion ≫ V) := by
        dsimp only [τTop, squareTopEdge]
        rw [← Category.assoc, ← Category.assoc, δ_two_comp_ι₀_eq_leftSquare_top]
      rw [h1, hVL, hX_top]; rfl
    have hd0 : (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv τTop) =
        (rTopEdgeOfGM (functorGeometricMorphism πY J)).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have h1 : stdSimplex.δ (0 : Fin 3) ≫ τTop = squareTopEdge (rightSquareInclusion ≫ V) := by
        dsimp only [τTop, squareTopEdge]
        rw [← Category.assoc, ← Category.assoc, δ_zero_comp_ι₀_eq_rightSquare_top]
      rw [h1, hVR, hY_top]; rfl
    have hd1 : (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv τTop) =
        SSet.yonedaEquiv (squareTopEdge σO) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have h1 : stdSimplex.δ (1 : Fin 3) ≫ τTop = squareTopEdge σO := by
        dsimp only [τTop, σO, squareTopEdge]
        rw [← Category.assoc, ← Category.assoc, δ_one_comp_ι₀_eq_outerSquare_top]
      rw [h1]
    let eO : Edge (toposVertex (isInfinityTopos_functorSimplicialSet p.sourceTopos J))
        (toposVertex (isInfinityTopos_functorSimplicialSet isInfinityTopos_spaces.{u} J)) :=
      Edge.mk (SSet.yonedaEquiv (squareTopEdge σO))
        ((squareTopEdge_src_eq σO).trans hO00)
        ((squareTopEdge_tgt_eq σO).trans hO10)
    have hCompO : homMk (rTopEdgeOfGM (functorGeometricMorphism p J)) ≫
        homMk (rTopEdgeOfGM (functorGeometricMorphism πY J)) = homMk eO :=
      HomotopyCategory.homMk_comp_homMk
        { simplex := SSet.yonedaEquiv τTop, d₂ := hd2, d₀ := hd0, d₁ := hd1 }
    have hCompGM : homMk (rTopEdgeOfGM (functorGeometricMorphism p J)) ≫
        homMk (rTopEdgeOfGM (functorGeometricMorphism πY J)) =
        homMk (rTopEdgeOfGM (functorGeometricMorphism πX J)) :=
      homMk_rTopEdgeOfGM_comp (functorGeometricMorphism p J) (functorGeometricMorphism πY J)
        (functorGeometricMorphism πX J) (by
          change AreHomotopic ((ihom J).map (p.pushforward ≫ πY.pushforward))
            ((ihom J).map p.pushforward ≫ (ihom J).map πY.pushforward)
          rw [Functor.map_comp]
          exact AreHomotopic.refl _)
    have heO_eq : homMk eO = homMk (rTopEdgeOfGM (functorGeometricMorphism πX J)) :=
      hCompO.symm.trans hCompGM
    rw [← heO_eq]
    exact homMk_rTop_eq_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (squareTopEdge σO))) eO rfl
  have hOuterPB : IsPullbackSquare (outerSquareInclusion ≫ V) :=
    isPullbackSquare_of_homotopic_functorToposProduct_spaces hA ha₀ πX σO
      hO11 hO00 hO10 hO01 hO_top_hom
      (homMk_rTop_eq_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (squareLeftEdge σO)))
        (rTopEdgeOfGM (limitGeometricMorphism p.sourceTopos J)) (congrArg SSet.yonedaEquiv hO_left))
  have hLeftPB : IsPullbackSquare (leftSquareInclusion ≫ V) :=
    (isPullbackSquare_left_iff_outer_of_right V hRightPB).2 hOuterPB
  rw [hVL] at hLeftPB
  exact (isPullbackSquare_swap σ).1 hLeftPB

/-- **HTT Remark 7.3.1.5, Cartesian base-change rectangle for finite-colimit filtered shapes.**
For every `u`-small filtered quasicategory `A : SSet.{u}` admitting finite colimits and every
geometric morphism `p : GeometricMorphism.{u, u + 1} X Y`, with `J = ulift A`, there exists a
**Cartesian rectangle** `R : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` with the printed boundary edges whose left
square is left adjointable in `rTop.{u}` if and only if `p.pushforward` preserves `J`-indexed
colimits. -/
theorem exists_cartesianFilteredBaseChangeRectangle_of_admitsFiniteColimits
    {A : SSet.{u}} [A.Quasicategory] (hA : AdmitsFiniteColimits A) (hAFilt : IsFiltered A)
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    let J := (SSet.uliftFunctor.{u + 1, u}).obj A
    let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
    let : J.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
    let hJ : IsFiltered J := by
      have hU : IsKappaFiltered J Cardinal.aleph0.{u} :=
        (isKappaFiltered_iff_shared _ _).2
          ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff.{u, u + 1} A
            Cardinal.aleph0.{u}).2
            ((isKappaFiltered_iff_shared _ _).1 hAFilt))
      rw [IsFiltered, ← Cardinal.lift_aleph0.{u + 1, u}]
      exact (isKappaFiltered_lift_iff.{u + 1, u, u + 1} _ Cardinal.aleph0.{u}).2 hU
    ∃ R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      squareTopEdge (leftSquareInclusion ≫ R) =
        geometricMorphismEdge (diagonalGeometricMorphism p.sourceTopos J hJ) ∧
      squareBottomEdge (leftSquareInclusion ≫ R) =
        geometricMorphismEdge (diagonalGeometricMorphism p.targetTopos J hJ) ∧
      squareLeftEdge (leftSquareInclusion ≫ R) = geometricMorphismEdge p ∧
      squareRightEdge (leftSquareInclusion ≫ R) =
        geometricMorphismEdge (functorGeometricMorphism p J) ∧
      squareTopEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (limitGeometricMorphism p.sourceTopos J) ∧
      squareBottomEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (limitGeometricMorphism p.targetTopos J) ∧
      rectangleRightEdge R = geometricMorphismEdge p ∧
      IsCartesianRectangle R ∧
      (IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R) ↔
        let : X.Quasicategory := p.sourceTopos.quasicategory
        let : Y.Quasicategory := p.targetTopos.quasicategory
        PreservesColimitsOfShape J p.pushforward) := by
  intro J _ _ hJ
  obtain ⟨R, hLT, hLB, hLL, hLR, hRT, hRB, hRR, -, hCartIff, hAdjIff⟩ :=
    exists_filteredBaseChangeRectangle p J hJ
  have hShared : squareLeftEdge (rightSquareInclusion ≫ R) =
      squareRightEdge (leftSquareInclusion ≫ R) := by
    dsimp only [squareLeftEdge, squareRightEdge, leftSquareInclusion, rightSquareInclusion,
      leftCylinderEndpoint]
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ R) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, SSet.const_comp]; congr 1
    · simp only [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd]
  have hRightPB : IsPullbackSquare (rightSquareInclusion ≫ R) :=
    isPullbackSquare_rightSquare_of_admitsFiniteColimits hA p (rightSquareInclusion ≫ R)
      hRT hRB (hShared.trans hLR) hRR
  exact ⟨R, hLT, hLB, hLL, hLR, hRT, hRB, hRR, hCartIff.2 hRightPB, hAdjIff⟩

end FiniteColimitRightPullback

/-! ### Section 4: `Finset P` instantiation and unconditional HTT Remark 7.3.1.5 -/

section MainTheorem

/-- For any type `P : Type u`, the inclusion poset `Finset P` admits all finite colimits (initial
object `∅`, binary coproducts `∪`, and coequalizers via thinness). -/
theorem admitsFiniteColimits_nerve_finset (P : Type u) :
    AdmitsFiniteColimits (nerve (Finset P)) := by
  classical
  have : HasFiniteColimits (Finset P) := by
    have : HasInitial (Finset P) :=
      (IsInitial.ofUniqueHom (fun Y ↦ homOfLE (Finset.empty_subset Y))
        (fun _ _ ↦ Subsingleton.elim _ _)).hasInitial
    have : HasBinaryCoproducts (Finset P) := ⟨fun F ↦ by
      let a := F.obj ⟨WalkingPair.left⟩
      let b := F.obj ⟨WalkingPair.right⟩
      have hCoc : IsColimit (BinaryCofan.mk (homOfLE (Finset.subset_union_left (s₁ := a) (s₂ := b)))
          (homOfLE (Finset.subset_union_right (s₁ := a) (s₂ := b)))) :=
        BinaryCofan.IsColimit.mk _
          (fun f g ↦ homOfLE (Finset.union_subset (leOfHom f) (leOfHom g)))
          (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)
          (fun _ _ _ _ _ ↦ Subsingleton.elim _ _)
      have : HasColimit (pair a b) := HasColimit.mk ⟨_, hCoc⟩
      exact hasColimit_of_iso (diagramIsoPair F)⟩
    have : HasFiniteCoproducts (Finset P) := hasFiniteCoproducts_of_has_binary_and_initial
    have hCoEq : ∀ {X Y : Finset P} (f g : X ⟶ Y), HasCoequalizer f g := fun {X Y} f g ↦ by
      have hfg : f = g := Subsingleton.elim f g
      subst hfg
      exact HasColimit.mk
        { cocone := Cofork.ofπ (𝟙 Y) rfl
          isColimit := Cofork.IsColimit.mk _ (fun s ↦ s.π) (fun s ↦ Category.id_comp _)
            (fun s m hm ↦ by simpa using hm) }
    have : HasCoequalizers (Finset P) := ⟨fun F ↦ by
      have : HasCoequalizer (F.map WalkingParallelPairHom.left)
          (F.map WalkingParallelPairHom.right) := hCoEq _ _
      exact hasColimit_of_iso (diagramIsoParallelPair F)⟩
    exact hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts
  exact FunctorFilteredColimits.admitsFiniteColimits_nerve (A := Finset P)

/-- **Right-square pullback in `rTop.{u}` for `J = ulift (nerve (Finset P))`.** -/
theorem isPullbackSquare_rightSquare_finset (P : Type u)
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hT : let J := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P))
      let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
      let : J.Quasicategory := (quasicategory_ulift_iff (nerve (Finset P))).2 inferInstance
      squareTopEdge σ = geometricMorphismEdge (limitGeometricMorphism p.sourceTopos J))
    (hB : let J := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P))
      let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
      let : J.Quasicategory := (quasicategory_ulift_iff (nerve (Finset P))).2 inferInstance
      squareBottomEdge σ = geometricMorphismEdge (limitGeometricMorphism p.targetTopos J))
    (hL : let J := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P))
      let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
      let : J.Quasicategory := (quasicategory_ulift_iff (nerve (Finset P))).2 inferInstance
      squareLeftEdge σ = geometricMorphismEdge (functorGeometricMorphism p J))
    (hR : squareRightEdge σ = geometricMorphismEdge p) :
    IsPullbackSquare σ :=
  isPullbackSquare_rightSquare_of_admitsFiniteColimits (admitsFiniteColimits_nerve_finset P) p σ
    hT hB hL hR

/-- **HTT Remark 7.3.1.5, Cartesian base-change rectangle in `rTop.{u}` for `Finset P`.** -/
theorem exists_cartesianFilteredBaseChangeRectangle_finset (P : Type u)
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    let J := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P))
    let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
    let : J.Quasicategory := (quasicategory_ulift_iff (nerve (Finset P))).2 inferInstance
    ∃ R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      squareTopEdge (leftSquareInclusion ≫ R) =
        geometricMorphismEdge
          (diagonalGeometricMorphism p.sourceTopos J (isFiltered_ulift_nerve_finset P)) ∧
      squareBottomEdge (leftSquareInclusion ≫ R) =
        geometricMorphismEdge
          (diagonalGeometricMorphism p.targetTopos J (isFiltered_ulift_nerve_finset P)) ∧
      squareLeftEdge (leftSquareInclusion ≫ R) = geometricMorphismEdge p ∧
      squareRightEdge (leftSquareInclusion ≫ R) =
        geometricMorphismEdge (functorGeometricMorphism p J) ∧
      squareTopEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (limitGeometricMorphism p.sourceTopos J) ∧
      squareBottomEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (limitGeometricMorphism p.targetTopos J) ∧
      rectangleRightEdge R = geometricMorphismEdge p ∧
      IsCartesianRectangle R ∧
      (IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R) ↔
        let : X.Quasicategory := p.sourceTopos.quasicategory
        let : Y.Quasicategory := p.targetTopos.quasicategory
        PreservesColimitsOfShape J p.pushforward) := by
  classical
  have hFilt : CategoryTheory.IsFiltered (Finset P) :=
    { nonempty := ⟨∅⟩
      cocone_objs := fun a b ↦ ⟨a ∪ b, homOfLE Finset.subset_union_left,
        homOfLE Finset.subset_union_right, trivial⟩
      cocone_maps := fun _ b _ _ ↦ ⟨b, 𝟙 b, Subsingleton.elim _ _⟩ }
  exact exists_cartesianFilteredBaseChangeRectangle_of_admitsFiniteColimits
    (admitsFiniteColimits_nerve_finset P) (isFiltered_nerve_iff_ordinary.2 hFilt) p

/-- **HTT Remark 7.3.1.5 (Main Theorem): proper geometric morphisms preserve small filtered
colimits.**
Every proper geometric morphism `p : GeometricMorphism.{u, u + 1} X Y` (in the sense of HTT
Definition 7.3.1.4) is `ω`-continuous (`IsKappaContinuousOfSize p.pushforward Cardinal.aleph0.{u}`),
i.e., `p.pushforward` commutes with all `u`-small filtered colimits. -/
theorem isKappaContinuousOfSize_of_isProperGeometricMorphism
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsProperGeometricMorphism p) :
    IsKappaContinuousOfSize p.pushforward Cardinal.aleph0.{u} :=
  isKappaContinuous_of_isProper_of_finsetRightPullback p hp fun P _ _ _ R hT hB hL hR ↦
    isPullbackSquare_rightSquare_finset P p (rightSquareInclusion ≫ R) hT hB hL hR

/-- **HTT Remark 7.3.1.5 (pointwise shape form): proper geometric morphisms preserve colimits of
every `u`-small filtered shape `J`.** -/
theorem preservesColimitsOfShape_of_isProperGeometricMorphism
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsProperGeometricMorphism p)
    (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J] (hJ : IsFiltered J) :
    let : X.Quasicategory := p.sourceTopos.quasicategory
    let : Y.Quasicategory := p.targetTopos.quasicategory
    PreservesColimitsOfShape J p.pushforward := by
  intro _ _ c hc
  have hCont := isKappaContinuousOfSize_of_isProperGeometricMorphism p hp
  have hJFilt : IsKappaFiltered J Cardinal.aleph0.{u} := by
    refine (isKappaFiltered_lift_iff.{u + 1, u, u + 1} J Cardinal.aleph0.{u}).1 ?_
    rw [Cardinal.lift_aleph0]
    exact hJ
  exact hCont.preserves_colimit hJFilt c hc

/-- **HTT Remark 7.3.1.5 (unconditional left adjointability of the left square for every filtered
`J`).** For every proper geometric morphism `p : GeometricMorphism.{u, u + 1} X Y` and every
`u`-small filtered quasicategory `J : SSet.{u + 1}`, the `rTop.{u}` base-change rectangle `R`
exists with pullback outer square and unconditionally left-adjointable left square. -/
theorem exists_leftAdjointableFilteredBaseChangeRectangle_of_isProper
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsProperGeometricMorphism p)
    (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J] [J.Quasicategory] (hJ : IsFiltered J) :
    ∃ R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      squareTopEdge (leftSquareInclusion ≫ R) =
        geometricMorphismEdge (diagonalGeometricMorphism p.sourceTopos J hJ) ∧
      squareBottomEdge (leftSquareInclusion ≫ R) =
        geometricMorphismEdge (diagonalGeometricMorphism p.targetTopos J hJ) ∧
      squareLeftEdge (leftSquareInclusion ≫ R) = geometricMorphismEdge p ∧
      squareRightEdge (leftSquareInclusion ≫ R) =
        geometricMorphismEdge (functorGeometricMorphism p J) ∧
      squareTopEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (limitGeometricMorphism p.sourceTopos J) ∧
      squareBottomEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (limitGeometricMorphism p.targetTopos J) ∧
      rectangleRightEdge R = geometricMorphismEdge p ∧
      IsPullbackSquare (outerSquareInclusion ≫ R) ∧
      IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R) := by
  obtain ⟨R, hLT, hLB, hLL, hLR, hRT, hRB, hRR, hOuterPB, -, hAdjIff⟩ :=
    exists_filteredBaseChangeRectangle p J hJ
  exact ⟨R, hLT, hLB, hLL, hLR, hRT, hRB, hRR, hOuterPB,
    hAdjIff.2 (preservesColimitsOfShape_of_isProperGeometricMorphism p hp J hJ)⟩

end MainTheorem

end

end HigherToposTheory.ProperFilteredColimits
