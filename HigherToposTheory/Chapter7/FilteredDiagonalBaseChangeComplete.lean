module

public import HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.IndCanonicalRepresentative
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.AccessibleDiagramCategories
import HigherToposTheory.Chapter6.MappingSpaceBoundaryCriterion
import HigherToposTheory.Chapter7.CellLikeProperMorphisms
import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
import HigherToposTheory.Chapter7.HypercompleteCompactObjects
import HigherToposTheory.Chapter7.MonotoneCollage
import HigherToposTheory.Chapter7.ProSpaceShapeCounitFailure
import all HigherToposTheory.Chapter7.ClosedComplementSubtopos
import all HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all HigherToposTheory.Chapter7.LeftAdjointableSquares
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
# HTT Remark 7.3.1.5: `rTop` base-change rectangle, `Finset` cofinal reduction, and counterexample

This module continues the formalization of
[HTT Remark 7.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=770)
(April 9, 2017, printed p. 752), building on
`HigherToposTheory.Chapter7.FilteredDiagonalBaseChange`,
`HigherToposTheory.Chapter7.ProperGeometricMorphisms` (HTT Definition 7.3.1.4), and
`HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct` (HTT Proposition 7.3.2.12).

## Attribution

The finite-subset cofinal reduction (`Finset P`), the evaluation-at-`∅` identification, the strict
composite-triangle left-mate check, and the Sierpiński/arrow-topos counterexample to weakening the
relative filtered-`Y`-stack converse to ordinary filtered-colimit preservation adapt the
mathematical handoffs by `@Yonoha` on Hub `#3903`:
- [Hub #3903 comment 8021040865](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3903#issuecomment-8021040865)
  (finite-join `Finset(P)` cofinal replacement, evaluation at `∅`, outer pullback via contractibility,
  and strict composite-triangle left-mate identification).
- [Hub #3903 comment 8028920734](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3903#issuecomment-8028920734)
  (Martini–Wolf, *Proper morphisms of ∞-topoi*, arXiv:2311.08051v3, Warning 3.1.3: the open
  inclusion `j_* : 𝒮 ⟶ Fun(Δ¹, 𝒮)` preserves all small colimits yet is not proper, witnessed by
  the closed-subtopos pullback at `U = (∅ → *)`).

## Main results

1. **The actual `rTop` base-change rectangle (`exists_filteredBaseChangeRectangle`)**:
   - `areHomotopic_diagonal_comp_rightAdjoint_id`, `areHomotopic_diagonal_comp_limit_id`, and
     `isCategoricalEquivalence_diagonal_comp_limit`: for any ∞-topos `X` and `u`-small weakly
     contractible (in particular filtered) quasicategory `J`, the composite `δ_X ≫ δ_*^X` is
     homotopic to `𝟙 X` and hence a categorical equivalence.
   - `exists_strictLeftSquare`: constructs the left square `σL : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` using
     strict identity-homotopy 2-simplices so that its extracted `toposSquareIso` matches
     `leftSquareIso J p.pushforward` strictly, proving
     `IsLeftAdjointableToposSquare σL ↔ PreservesColimitsOfShape J p.pushforward`.
   - `exists_filteredBaseChangeRectangle`: pastes `σL` and the right square `σR` inside
     `Fun(Δ¹, rTop.{u})` to produce a commuting rectangle `R : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` whose outer
     square is unconditionally a pullback square in `rTop.{u}`, so
     `IsCartesianRectangle R ↔ IsPullbackSquare (rightSquareInclusion ≫ R)`, and whose left square
     is left adjointable if and only if `p.pushforward` preserves `J`-indexed colimits.
   - `preservesColimitsOfShape_of_isProper_of_isPullbackSquare_rightSquare`: direct link from
     `IsProperGeometricMorphism p` and right-square pullback in `rTop.{u}` to `J`-colimit
     preservation.
   - `exists_cartesianFilteredBaseChangeRectangle_point`: unconditional Cartesian rectangle in
     `rTop.{u}` for `J = Δ[0]`.

2. **Small finite-subset cofinal replacement (`Finset P`)**:
   - `exists_cofinal_finset_of_directed` and `exists_cofinal_nerve_finset`: every `u`-small
     filtered quasicategory `J` admits a cofinal functor from `ulift (nerve (Finset P))` for a
     `u`-small nonempty directed poset `P`, where `Finset P` has initial element `∅` and all finite
     joins.
   - `isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtEmpty` and
     `areHomotopic_limitGeometricMorphism_evalAtEmpty`: on `ulift (nerve (Finset P))`, evaluation
     at `∅` is right adjoint to `diagonalFunctor`, hence homotopic to `limitGeometricMorphism`.
   - `isKappaContinuous_of_isProper_of_finsetRightPullback`: reduces the forward properness ⇒
     `ω`-continuity implication of HTT Remark 7.3.1.5 to right-square pullbacks in `rTop.{u}` for
     `ulift (nerve (Finset P))` shapes (awaiting Hub `#3693` = HTT Lemma 7.3.3.8 and HTT
     Proposition 6.3.4.1).

3. **Unconditional native counterexample to the naive converse**:
   - `sierpinskiOpenInclusion`: the geometric morphism
     `δ : spaces.{u} ⟶ Fun(Δ¹, spaces.{u})`.
   - `preservesSmallColimits_sierpinskiOpenInclusion` and
     `isKappaContinuousOfSize_sierpinskiOpenInclusion`: `sierpinskiOpenInclusion.pushforward`
     preserves all `u`-small colimits (hence all small filtered colimits).
   - `not_isProperGeometricMorphism_sierpinskiOpenInclusion` and
     `exists_preservesSmallColimits_not_isProperGeometricMorphism`: `sierpinskiOpenInclusion` is
     **not** proper in the sense of HTT Definition 7.3.1.4 (`¬ IsProperGeometricMorphism`), proving
     unconditionally that ordinary filtered-colimit preservation does not imply properness.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.FilteredDiagonalBaseChange
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ClosedSubtoposFiberProduct
open HigherToposTheory.ClosedSubtoposPullback
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.ClosedSubtoposLocalization
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open scoped Simplicial

universe u v

namespace HigherToposTheory.FilteredDiagonalBaseChangeComplete

noncomputable section

/-! ### Section 1: Contractible diagonal-limit composite and `rTop` base-change rectangle -/

/-- For a constant cocone `q = SSet.const w : J ⋆ Δ[0] ⟶ X`, the natural transformation
`colimitConeNaturalTransformation q` is constant at `(diagonalFunctor J X)(w)`. -/
private theorem colimitConeNaturalTransformation_const {J X : SSet.{u}} (w : X _⦋0⦌) :
    colimitConeNaturalTransformation (SSet.const w : simplicialJoin J (Δ[0] : SSet.{u}) ⟶ X) =
      SSet.const ((diagonalFunctor J X).app (op ⦋0⦌) w) := by
  apply uncurry_injective
  rw [colimitConeNaturalTransformation, uncurry_curry, SSet.comp_const]
  have h1 : (SSet.const ((diagonalFunctor J X).app (op ⦋0⦌) w) :
      (Δ[1] : SSet.{u}) ⟶ (ihom J).obj X) =
      SSet.const w ≫ diagonalFunctor J X := (SSet.const_comp w (diagonalFunctor J X)).symm
  rw [h1, diagonalFunctor, uncurry_natural_left, uncurry_curry]
  change SSet.const w = (J ◁ SSet.const w) ≫ snd J X
  rw [whiskerLeft_snd, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
/-- For a weakly contractible simplicial set `J`, the diagonal functor `δ : X ⟶ Fun(J, X)` is
fully faithful on homotopy categories. -/
private theorem bijective_mapHomotopyCategory_diagonalFunctor {J X : SSet.{u}} [X.Quasicategory]
    (hJ : IsWeaklyContractible J) (w x : X _⦋0⦌) :
    let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
    Function.Bijective (fun φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk x ↦
      (mapHomotopyCategory (diagonalFunctor J X)).map φ) := by
  intro _
  let q : simplicialJoin J (Δ[0] : SSet.{u}) ⟶ X := SSet.const w
  have hq : IsColimitDiagram q := isColimitDiagram_const_of_isWeaklyContractible hJ w
  have hBij := bijective_colimitConeNatTransEdge_comp q hq x
  have hApex : colimitConeApex q = w := SSet.yonedaEquiv_const w
  have hBase : SSet.functionSpaceVertexEquiv J X (colimitConeDiagram q) =
      (diagonalFunctor J X).app (op ⦋0⦌) w := by
    have hdiag : colimitConeDiagram q = SSet.const w := SSet.comp_const _ _
    rw [hdiag, ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      ← diagonalFunctor_vertex J X w]
    exact (functorSimplicialSetVertexEquiv J X).symm_apply_apply _
  have hEdgeEq : (colimitConeNatTransEdge q).edge =
      (Edge.id ((diagonalFunctor J X).app (op ⦋0⦌) w)).edge := by
    change SSet.yonedaEquiv (colimitConeNaturalTransformation q) = _
    rw [colimitConeNaturalTransformation_const, yonedaEquiv_const_eq_edgeId]
  have hIsoEdge : IsIso (homMk (colimitConeNatTransEdge q)) := by
    have hc : ∀ {a₁ a₂ b₁ b₂ : ((ihom J).obj X) _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (e₁ : ((ihom J).obj X).Edge a₁ b₁) (e₂ : ((ihom J).obj X).Edge a₂ b₂),
        e₁.edge = e₂.edge → IsIso (homMk e₂) → IsIso (homMk e₁) := by
      rintro a _ b _ rfl rfl e₁ e₂ he h2
      have : e₁ = e₂ := Edge.ext he
      exact this ▸ h2
    refine hc hBase (congrArg ((diagonalFunctor J X).app (op ⦋0⦌)) hApex)
      (colimitConeNatTransEdge q) (Edge.id _) hEdgeEq ?_
    rw [HomotopyCategory.homMk_id]; infer_instance
  let preIso : HomotopyCategory.mk (SSet.functionSpaceVertexEquiv J X (colimitConeDiagram q)) ≅
      (mapHomotopyCategory (diagonalFunctor J X)).obj (HomotopyCategory.mk (colimitConeApex q)) :=
    asIso (homMk (colimitConeNatTransEdge q)) ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk (diagonalFunctor J X) (colimitConeApex q)).symm
  have hPreBij : Function.Bijective (fun ψ :
      (mapHomotopyCategory (diagonalFunctor J X)).obj (HomotopyCategory.mk (colimitConeApex q)) ⟶
        (mapHomotopyCategory (diagonalFunctor J X)).obj (HomotopyCategory.mk x) ↦
      preIso.hom ≫ ψ) :=
    ⟨fun _ _ h ↦ (cancel_epi preIso.hom).1 h, fun f ↦ ⟨preIso.inv ≫ f, Iso.hom_inv_id_assoc _ _⟩⟩
  have hBij' : Function.Bijective (fun φ :
      HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk x ↦
      (mapHomotopyCategory (diagonalFunctor J X)).map φ) := by
    refine (Function.Bijective.of_comp_iff' hPreBij _).1 ?_
    simpa only [Function.comp_def, preIso, Iso.trans_hom, asIso_hom, eqToIso.hom,
      Category.assoc] using hBij
  let eW : HomotopyCategory.mk w ≅ HomotopyCategory.mk (colimitConeApex q) :=
    eqToIso (congrArg HomotopyCategory.mk hApex.symm)
  have hEq : (fun φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk x ↦
      (mapHomotopyCategory (diagonalFunctor J X)).map φ) =
      (fun ψ ↦ (mapHomotopyCategory (diagonalFunctor J X)).map eW.hom ≫ ψ) ∘
      (fun φ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk x ↦
        (mapHomotopyCategory (diagonalFunctor J X)).map φ) ∘
      (fun φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk x ↦ eW.inv ≫ φ) := by
    funext φ
    simp only [Function.comp_apply, ← Functor.map_comp, Iso.hom_inv_id_assoc]
  rw [hEq]
  have hL : Function.Bijective
      (fun ψ : (mapHomotopyCategory (diagonalFunctor J X)).obj
          (HomotopyCategory.mk (colimitConeApex q)) ⟶
        (mapHomotopyCategory (diagonalFunctor J X)).obj (HomotopyCategory.mk x) ↦
      (mapHomotopyCategory (diagonalFunctor J X)).map eW.hom ≫ ψ) :=
    ⟨fun _ _ h ↦ (cancel_epi ((mapHomotopyCategory (diagonalFunctor J X)).map eW.hom)).1 h,
      fun f ↦ ⟨(mapHomotopyCategory (diagonalFunctor J X)).map eW.inv ≫ f, by
        dsimp only
        rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.id_comp]⟩⟩
  have hR : Function.Bijective (fun φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk x ↦
      eW.inv ≫ φ) :=
    ⟨fun _ _ h ↦ (cancel_epi eW.inv).1 h, fun f ↦ ⟨eW.hom ≫ f, Iso.inv_hom_id_assoc _ _⟩⟩
  exact hL.comp (hBij'.comp hR)

/-- For any quasicategory `X` and weakly contractible `J`, any right adjoint `R` to
`diagonalFunctor J X` satisfies `AreHomotopic (diagonalFunctor J X ≫ R) (𝟙 X)`. -/
theorem areHomotopic_diagonal_comp_rightAdjoint_id {J X : SSet.{u}} [X.Quasicategory]
    (hJ : IsWeaklyContractible J) {R : (ihom J).obj X ⟶ X}
    (hR : IsQuasicategoryLeftAdjoint (diagonalFunctor J X) R) :
    AreHomotopic (diagonalFunctor J X ≫ R) (𝟙 X) := by
  let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hR
  refine (areHomotopic_of_pointwise_isIso η.h η.h₀ η.h₁ fun x ↦ ?_).symm
  let adj := ordinaryAdjunction η hη
  have hYoneda (w : X.HomotopyCategory) :
      Function.Bijective (fun f : w ⟶ HomotopyCategory.mk x ↦ f ≫ homMk (η.component x)) := by
    induction w using HomotopyCategory.rec with
    | mk w =>
      have hEq : (fun f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk x ↦
          f ≫ homMk (η.component x)) =
          (adj.homEquiv (HomotopyCategory.mk w)
            ((mapHomotopyCategory (diagonalFunctor J X)).obj (HomotopyCategory.mk x))) ∘
          (fun f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk x ↦
            (mapHomotopyCategory (diagonalFunctor J X)).map f) := by
        funext f
        change f ≫ adj.unit.app (HomotopyCategory.mk x) =
          (adj.homEquiv (HomotopyCategory.mk w)
            ((mapHomotopyCategory (diagonalFunctor J X)).obj (HomotopyCategory.mk x)))
            ((mapHomotopyCategory (diagonalFunctor J X)).map f)
        rw [Adjunction.homEquiv_unit]
        exact adj.unit.naturality f
      rw [hEq]
      exact (adj.homEquiv _ _).bijective.comp
        (bijective_mapHomotopyCategory_diagonalFunctor hJ w x)
  have hNatIso : IsIso (yoneda.map (homMk (η.component x))) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun w ↦ ?_
    rw [isIso_iff_bijective]
    exact hYoneda w.unop
  have hIso : IsIso (homMk (η.component x)) := isIso_of_reflects_iso (homMk (η.component x)) yoneda
  exact isIso_homMk_of_edge_eq (η.component x) _
    ((Equiv.symm_apply_eq SSet.yonedaEquiv).1 (η.component_yoneda x)) hIso

/-- For any ∞-topos `X` and `u`-small weakly contractible quasicategory `J`, the diagonal-limit
composite `δ_X ≫ δ_*^X` is homotopic to `𝟙 X`. -/
theorem areHomotopic_diagonal_comp_limit_id {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J] [J.Quasicategory]
    (hJ : IsWeaklyContractible J) :
    let : X.Quasicategory := hX.quasicategory
    AreHomotopic (diagonalFunctor J X ≫ (limitGeometricMorphism hX J).pushforward) (𝟙 X) := by
  let : X.Quasicategory := hX.quasicategory
  exact areHomotopic_diagonal_comp_rightAdjoint_id hJ (limitGeometricMorphism hX J).adjunction

/-- Categorical equivalences are preserved by `AreHomotopic`. -/
private theorem categoricalEquivalences_of_areHomotopic {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f g : C ⟶ D} (h : AreHomotopic f g)
    (hg : SSet.categoricalEquivalences g) : SSet.categoricalEquivalences f := by
  obtain ⟨k, hgk, hkg⟩ := (SSet.categoricalEquivalences_iff_exists_inverse g).1 hg
  refine (SSet.categoricalEquivalences_iff_exists_inverse f).2 ⟨k, ?_, ?_⟩
  · have h1 : AreHomotopic (f ≫ k) (g ≫ k) := h.comp_right k
    have h2 : AreHomotopic (g ≫ k) (𝟙 C) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgk
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (h1.trans h2)
  · have h1 : AreHomotopic (k ≫ f) (k ≫ g) := h.comp_left k
    have h2 : AreHomotopic (k ≫ g) (𝟙 D) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hkg
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (h1.trans h2)

/-- For any ∞-topos `X` and `u`-small filtered quasicategory `J`, the diagonal-limit composite
`δ_X ≫ δ_*^X` is a categorical equivalence. -/
theorem isCategoricalEquivalence_diagonal_comp_limit {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J]
    [J.Quasicategory] (hJ : IsFiltered J) :
    SSet.categoricalEquivalences
      ((diagonalGeometricMorphism hX J hJ).pushforward ≫
        (limitGeometricMorphism hX J).pushforward) := by
  let : X.Quasicategory := hX.quasicategory
  have hHom : AreHomotopic
      ((diagonalGeometricMorphism hX J hJ).pushforward ≫
        (limitGeometricMorphism hX J).pushforward) (𝟙 X) :=
    areHomotopic_diagonal_comp_limit_id hX J hJ.isWeaklyContractible
  exact (SSet.categoricalEquivalences_iff_exists_inverse _).2
    ⟨𝟙 X, by rw [Category.comp_id]; exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHom,
      by rw [Category.id_comp]; exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHom⟩

/-! ### Strict composite-triangle left square in `rTop.{u}` -/

/-- A 2-simplex `τ : Δ[2] ⟶ largeCatInfinity.{u}` built from the identity edge when `h = f ≫ g`
strictly. -/
private def strictTwoSimplex {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1} (H : h = f ≫ g) :
    (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
  let ef := (catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f
  let eg := (catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g
  let eh := (catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ ef.val = stdSimplex.δ (1 : Fin 2) ≫ eh.val := by
    apply SSet.yonedaEquiv.injective; apply catInfinity.vertexEquiv.{u + 1}.injective
    exact ef.property.1.trans eh.property.1.symm
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ ef.val = stdSimplex.δ (1 : Fin 2) ≫ eg.val := by
    apply SSet.yonedaEquiv.injective; apply catInfinity.vertexEquiv.{u + 1}.injective
    exact ef.property.2.trans eg.property.1.symm
  have h2 : stdSimplex.δ (0 : Fin 2) ≫ eg.val = stdSimplex.δ (0 : Fin 2) ≫ eh.val := by
    apply SSet.yonedaEquiv.injective; apply catInfinity.vertexEquiv.{u + 1}.injective
    exact eg.property.2.trans eh.property.2.symm
  let b : (∂Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := mkBoundary2 ef.val eg.val eh.val h0 h1 h2
  have hb := boundary_ι_mkBoundary2 ef.val eg.val eh.val h0 h1 h2
  let e : Edge ((catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm h)
      ((catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm (f ≫ g)) :=
    (Edge.id _).ofEq (congrArg (catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm H.symm) rfl
  ((catInfinity.twoSimplexEquiv.{u + 1} b hb.1 hb.2.1 hb.2.2).symm e).1

private theorem strictTwoSimplex_boundary {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1} (H : h = f ≫ g)
    {h0 h1 h2} :
    (boundary 2).ι ≫ strictTwoSimplex (C₀ := C₀) (C₁ := C₁) (C₂ := C₂) H =
      mkBoundary2 ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val
        ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val
        ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val h0 h1 h2 := by
  dsimp only [strictTwoSimplex]
  exact ((catInfinity.twoSimplexEquiv.{u + 1} _ _ _ _).symm _).2

private theorem strictTwoSimplex_faces {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1} (H : h = f ≫ g) :
    stdSimplex.δ (2 : Fin 3) ≫ strictTwoSimplex H =
        ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val ∧
      stdSimplex.δ (0 : Fin 3) ≫ strictTwoSimplex H =
        ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val ∧
      stdSimplex.δ (1 : Fin 3) ≫ strictTwoSimplex H =
        ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val := by
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val =
      stdSimplex.δ (1 : Fin 2) ≫ ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val := by
    apply SSet.yonedaEquiv.injective; apply catInfinity.vertexEquiv.{u + 1}.injective
    exact ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).property.1.trans
      ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).property.1.symm
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val =
      stdSimplex.δ (1 : Fin 2) ≫ ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val := by
    apply SSet.yonedaEquiv.injective; apply catInfinity.vertexEquiv.{u + 1}.injective
    exact ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).property.2.trans
      ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).property.1.symm
  have h2 : stdSimplex.δ (0 : Fin 2) ≫ ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val =
      stdSimplex.δ (0 : Fin 2) ≫ ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val := by
    apply SSet.yonedaEquiv.injective; apply catInfinity.vertexEquiv.{u + 1}.injective
    exact ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).property.2.trans
      ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).property.2.symm
  have hb := strictTwoSimplex_boundary H (h0 := h0) (h1 := h1) (h2 := h2)
  refine ⟨?_, ?_, ?_⟩
  · rw [← boundary.ι_ι, Category.assoc, hb]
    exact (boundary_ι_mkBoundary2 _ _ _ h0 h1 h2).1
  · rw [← boundary.ι_ι, Category.assoc, hb]
    exact (boundary_ι_mkBoundary2 _ _ _ h0 h1 h2).2.1
  · rw [← boundary.ι_ι, Category.assoc, hb]
    exact (boundary_ι_mkBoundary2 _ _ _ h0 h1 h2).2.2

set_option backward.isDefEq.respectTransparency false in
/-- If a homotopy `H` between `ulift.map h` and `ulift.map h` has degenerate vertex edges at `x`,
then `(natIsoOfULiftHomotopy H hH).hom.app (HomotopyCategory.mk x) = 𝟙 _`. -/
private theorem natIsoOfULiftHomotopy_app_eq_id {C D : SmallQuasicategory.{u + 1}} {h : C.1 ⟶ D.1}
    (H : SSet.Homotopy ((SSet.uliftFunctor.{u + 2, u + 1}).map h)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map h))
    (hH : ∀ x : (catInfinity.lift C) _⦋0⦌,
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x)))
    (x : C.1 _⦋0⦌)
    (hDeg : (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy (ULift.up x)).edge =
      (Edge.id (ULift.up (h.app (op ⦋0⦌) x) : (catInfinity.lift D) _⦋0⦌)).edge) :
    (natIsoOfULiftHomotopy H hH).hom.app (HomotopyCategory.mk x) = 𝟙 _ := by
  have h1 : (natIsoOfULiftHomotopy H hH).hom.app (HomotopyCategory.mk x) =
      (homotopyCategoryULiftDown.{u + 2} D.1).map
        (HomotopyCategory.homMk
          (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy (ULift.up x))) := rfl
  rw [h1, homotopyCategoryULiftDown_map]
  change _ = 𝟙 (HomotopyCategory.mk (h.app (op ⦋0⦌) x))
  rw [← HomotopyCategory.homMk_id]
  congr 1
  apply Edge.ext
  change ((Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy (ULift.up x)).edge).down = _
  rw [hDeg]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- When `h = f ≫ g` strictly, `natIsoOfTwoSimplex (strictTwoSimplex H)` equals the canonical
`eqToIso` on every object of `C₀.1.HomotopyCategory`. -/
private theorem natIsoOfTwoSimplex_strictTwoSimplex {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1} (H : h = f ≫ g) :
    natIsoOfTwoSimplex (strictTwoSimplex H) (strictTwoSimplex_faces H).1
      (strictTwoSimplex_faces H).2.1 (strictTwoSimplex_faces H).2.2 =
      eqToIso (by rw [H, mapHomotopyCategory_comp]) := by
  subst H
  ext x
  induction x using HomotopyCategory.rec with
  | mk x =>
    dsimp only [natIsoOfTwoSimplex]
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val =
        stdSimplex.δ (1 : Fin 2) ≫ ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm (f ≫ g)).val := by
      apply SSet.yonedaEquiv.injective; apply catInfinity.vertexEquiv.{u + 1}.injective
      exact ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).property.1.trans
        ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm (f ≫ g)).property.1.symm
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val =
        stdSimplex.δ (1 : Fin 2) ≫ ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val := by
      apply SSet.yonedaEquiv.injective; apply catInfinity.vertexEquiv.{u + 1}.injective
      exact ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).property.2.trans
        ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).property.1.symm
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val =
        stdSimplex.δ (0 : Fin 2) ≫ ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm (f ≫ g)).val := by
      apply SSet.yonedaEquiv.injective; apply catInfinity.vertexEquiv.{u + 1}.injective
      exact ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).property.2.trans
        ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm (f ≫ g)).property.2.symm
    have hSimp := strictTwoSimplex_boundary (C₀ := C₀) (C₁ := C₁) (C₂ := C₂) (f := f) (g := g)
      rfl (h0 := h0) (h1 := h1) (h2 := h2)
    have hEdgeId : ∀ (e : Edge
        (SSet.unitHomEquiv (catInfinity.funSpace C₀ C₂)
          (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map (f ≫ g))))
        (SSet.unitHomEquiv (catInfinity.funSpace C₀ C₂)
          (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map (f ≫ g)))))
        (he : IsIso (homMk e)),
        e.edge = (Edge.id (SSet.unitHomEquiv (catInfinity.funSpace C₀ C₂)
          (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map (f ≫ g))))).edge →
        (natIsoOfFunSpaceEdge e he).hom.app (HomotopyCategory.mk x) = 𝟙 _ := by
      intro e he hDeg
      dsimp only [natIsoOfFunSpaceEdge]
      refine natIsoOfULiftHomotopy_app_eq_id _ _ x ?_
      have hConst : SSet.yonedaEquiv.symm e.edge =
          SSet.const (SSet.unitHomEquiv (catInfinity.funSpace C₀ C₂)
            (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map (f ≫ g)))) := by
        rw [hDeg, ← yonedaEquiv_const_eq_edgeId, Equiv.symm_apply_apply]
      have hEv : SSet.yonedaEquiv.symm e.edge ≫
          evalAtVertex (ULift.up x) (catInfinity.lift C₂) =
          SSet.const (ULift.up ((f ≫ g).app (op ⦋0⦌) x)) := by
        rw [hConst, SSet.const_comp]
        congr 1
        have hcomp := comp_evalAtVertex (ULift.up x)
          (SSet.yonedaEquiv.symm (SSet.unitHomEquiv (catInfinity.funSpace C₀ C₂)
            (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map (f ≫ g)))))
        have h2' : SSet.yonedaEquiv
            (SSet.yonedaEquiv.symm (SSet.unitHomEquiv (catInfinity.funSpace C₀ C₂)
              (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map (f ≫ g)))) ≫
              evalAtVertex (ULift.up x) (catInfinity.lift C₂)) =
            (evalAtVertex (ULift.up x) (catInfinity.lift C₂)).app (op ⦋0⦌)
              (SSet.unitHomEquiv (catInfinity.funSpace C₀ C₂)
                (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map (f ≫ g)))) := by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [← h2', hcomp]
        have hcur : SSet.yonedaEquiv.symm (SSet.unitHomEquiv (catInfinity.funSpace C₀ C₂)
            (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map (f ≫ g)))) =
            (stdSimplex.isTerminalObj₀.uniqueUpToIso
              CartesianMonoidalCategory.isTerminalTensorUnit).hom ≫
              curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map (f ≫ g)) := by
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
        rw [hcur, uncurry_natural_left]
        have hli : lift (SSet.const (ULift.up x : (catInfinity.lift C₀) _⦋0⦌))
              (𝟙 (Δ[0] : SSet.{u + 2})) ≫
            (catInfinity.lift C₀ ◁ (stdSimplex.isTerminalObj₀.uniqueUpToIso
              CartesianMonoidalCategory.isTerminalTensorUnit).hom) =
            SSet.const (ULift.up x : (catInfinity.lift C₀) _⦋0⦌) ≫
              (ρ_ (catInfinity.lift C₀)).inv := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, whiskerLeft_fst, lift_fst, rightUnitor_inv_fst,
              Category.comp_id]
          · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
        rw [← Category.assoc, hli, Category.assoc]
        change SSet.yonedaEquiv
          (SSet.const (ULift.up x : (catInfinity.lift C₀) _⦋0⦌) ≫
            uncurry' (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map (f ≫ g)))) = _
        rw [MonoidalClosed.uncurry'_curry', SSet.const_comp, SSet.yonedaEquiv_const]
        rfl
      apply SSet.yonedaEquiv.symm.injective
      rw [simplicialHomotopy_component_yoneda, ← comp_evalAtVertex, hEv,
        ← yonedaEquiv_const_eq_edgeId, Equiv.symm_apply_apply]
    dsimp only [Iso.trans_hom, NatTrans.comp_app]
    rw [hEdgeId _ _ ?_, Category.id_comp]
    change (catInfinity.homInclusion C₀ C₂).app (op ⦋1⦌) _ = _
    refine Eq.trans
      (b := ((catInfinity.homInclusion C₀ C₂).app (op ⦋1⦌))
        (Edge.id ((catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm (f ≫ g))).edge)
      (congrArg ((catInfinity.homInclusion C₀ C₂).app (op ⦋1⦌)) ?_) ?_
    · have hApply := (catInfinity.twoSimplexEquiv.{u + 1}
        (mkBoundary2 ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val
          ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val
          ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm (f ≫ g)).val h0 h1 h2)
        (boundary_ι_mkBoundary2 _ _ _ h0 h1 h2).1
        (boundary_ι_mkBoundary2 _ _ _ h0 h1 h2).2.1
        (boundary_ι_mkBoundary2 _ _ _ h0 h1 h2).2.2).apply_symm_apply
          ((Edge.id _).ofEq rfl rfl)
      have hGen : ∀ (b₁ b₂ : (∂Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) (hb : b₁ = b₂)
          (hbf₁ : boundary.ι 2 ≫ b₁ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val)
          (hbg₁ : boundary.ι 0 ≫ b₁ = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val)
          (hbh₁ : boundary.ι 1 ≫ b₁ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm (f ≫ g)).val)
          (hbf₂ : boundary.ι 2 ≫ b₂ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val)
          (hbg₂ : boundary.ι 0 ≫ b₂ = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val)
          (hbh₂ : boundary.ι 1 ≫ b₂ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm (f ≫ g)).val)
          (t₁ : { τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} // (boundary 2).ι ≫ τ = b₁ })
          (t₂ : { τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} // (boundary 2).ι ≫ τ = b₂ }),
          t₁.1 = t₂.1 →
          (catInfinity.twoSimplexEquiv.{u + 1} b₁ hbf₁ hbg₁ hbh₁ t₁).edge =
          (catInfinity.twoSimplexEquiv.{u + 1} b₂ hbf₂ hbg₂ hbh₂ t₂).edge := by
        rintro b _ rfl _ _ _ _ _ _ ⟨τ, hτ⟩ ⟨τ', hτ'⟩ rfl; rfl
      exact (hGen _ _ hSimp _ _ _ _ _ _ _ _ rfl).trans (congrArg Edge.edge hApply)
    · change (catInfinity.homInclusion C₀ C₂).app (op ⦋1⦌)
        ((C₀ ⟶[SSet.{u + 2}] C₂).map (SimplexCategory.σ 0).op _) = _
      rw [← ConcreteCategory.comp_apply, (catInfinity.homInclusion C₀ C₂).naturality,
        ConcreteCategory.comp_apply, catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- Helper: constructing a strict square in `rTop.{u}` from a strict equality
`q'.pushforward ≫ p.pushforward = p'.pushforward ≫ q.pushforward` so that its extracted
`toposSquareIso` matches the canonical `eqToIso`. -/
private theorem isLeftAdjointableSquare_of_strictSquare_eq {X' X Y' Y : SSet.{u + 1}}
    (q' : GeometricMorphism.{u, u + 1} X' X)
    (p' : GeometricMorphism.{u, u + 1} X' Y')
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y' Y)
    (hStrict : q'.pushforward ≫ p.pushforward = p'.pushforward ≫ q.pushforward) :
    let : X'.Quasicategory := q'.sourceTopos.quasicategory
    let : X.Quasicategory := q'.targetTopos.quasicategory
    let : Y'.Quasicategory := p'.targetTopos.quasicategory
    let : Y.Quasicategory := p.targetTopos.quasicategory
    let strictIso :
        mapHomotopyCategory q'.pushforward ⋙ mapHomotopyCategory p.pushforward ≅
          mapHomotopyCategory p'.pushforward ⋙ mapHomotopyCategory q.pushforward :=
      eqToIso (by rw [← mapHomotopyCategory_comp, ← mapHomotopyCategory_comp, hStrict])
    ∃ σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      squareTopEdge σ = geometricMorphismEdge q' ∧
      squareBottomEdge σ = geometricMorphismEdge q ∧
      squareLeftEdge σ = geometricMorphismEdge p' ∧
      squareRightEdge σ = geometricMorphismEdge p ∧
      (IsLeftAdjointableToposSquare σ ↔ IsLeftAdjointableSquare strictIso) := by
  intro _ _ _ _ strictIso
  let CX' := toSmallQuasicategory q'.sourceTopos
  let CX := toSmallQuasicategory q'.targetTopos
  let CY' := toSmallQuasicategory p'.targetTopos
  let CY := toSmallQuasicategory p.targetTopos
  let qp := q'.comp p
  let τU := strictTwoSimplex (C₀ := CX') (C₁ := CX) (C₂ := CY)
    (f := q'.pushforward) (g := p.pushforward) (h := qp.pushforward) rfl
  let τL := strictTwoSimplex (C₀ := CX') (C₁ := CY') (C₂ := CY)
    (f := p'.pushforward) (g := q.pushforward) (h := qp.pushforward) hStrict
  have hU := strictTwoSimplex_faces (C₀ := CX') (C₁ := CX) (C₂ := CY)
    (f := q'.pushforward) (g := p.pushforward) (h := qp.pushforward) rfl
  have hL := strictTwoSimplex_faces (C₀ := CX') (C₁ := CY') (C₂ := CY)
    (f := p'.pushforward) (g := q.pushforward) (h := qp.pushforward) hStrict
  let σ₀ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ largeCatInfinity.{u} :=
    square_isPushout.{u}.desc τU τL (hU.2.2.trans hL.2.2.symm)
  have hσU : squareUpperTriangle.{u} ≫ σ₀ = τU := square_isPushout.{u}.inl_desc _ _ _
  have hσL : squareLowerTriangle.{u} ≫ σ₀ = τL := square_isPushout.{u}.inr_desc _ _ _
  have hU_range : Subcomplex.range τU ≤ rTop.{u} := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact mem_rTop_twoSimplex_of_edges (A := CX') (B := CX) (D := CY) τU q' p qp hU.1 hU.2.1 hU.2.2
  have hL_range : Subcomplex.range τL ≤ rTop.{u} := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact mem_rTop_twoSimplex_of_edges (A := CX') (B := CY') (D := CY) τL p' q qp hL.1 hL.2.1 hL.2.2
  have hrange : Subcomplex.range σ₀ ≤ rTop.{u} := by
    rintro n _ ⟨x, rfl⟩
    have hx : x ∈ (Subcomplex.range squareUpperTriangle.{u} ⊔
        Subcomplex.range squareLowerTriangle.{u}).obj n := by rw [square_range_sup]; trivial
    rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hσU]
      exact hU_range n ⟨z, rfl⟩
    · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hσL]
      exact hL_range n ⟨z, rfl⟩
  let σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} := Subcomplex.lift σ₀ hrange
  have hσ_ι : σ ≫ rTop.ι = σ₀ := Subcomplex.lift_ι σ₀ hrange
  have hTop : squareTopEdge σ = geometricMorphismEdge q' := by
    apply (cancel_mono rTop.ι).1
    rw [squareTopEdge, Category.assoc, hσ_ι, ← δ_two_squareUpperTriangle,
      Category.assoc, hσU, hU.1, geometricMorphismEdge_ι]
  have hBot : squareBottomEdge σ = geometricMorphismEdge q := by
    apply (cancel_mono rTop.ι).1
    rw [squareBottomEdge, Category.assoc, hσ_ι, ← δ_zero_squareLowerTriangle,
      Category.assoc, hσL, hL.2.1, geometricMorphismEdge_ι]
  have hLeft : squareLeftEdge σ = geometricMorphismEdge p' := by
    apply (cancel_mono rTop.ι).1
    rw [squareLeftEdge, Category.assoc, hσ_ι, ← δ_two_squareLowerTriangle,
      Category.assoc, hσL, hL.1, geometricMorphismEdge_ι]
  have hRight : squareRightEdge σ = geometricMorphismEdge p := by
    apply (cancel_mono rTop.ι).1
    rw [squareRightEdge, Category.assoc, hσ_ι, ← δ_zero_squareUpperTriangle,
      Category.assoc, hσU, hU.2.1, geometricMorphismEdge_ι]
  refine ⟨σ, hTop, hBot, hLeft, hRight, ?_⟩
  have hC00 : catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ 0 0) = CX' := by
    rw [← squareTopEdge_src σ, hTop]
    exact (edgeFunctor_geometricMorphismEdge q').1
  have hC10 : catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ 1 0) = CX := by
    rw [← squareTopEdge_tgt σ, hTop]
    exact (edgeFunctor_geometricMorphismEdge q').2.1
  have hC01 : catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ 0 1) = CY' := by
    rw [← squareBottomEdge_src σ, hBot]
    exact (edgeFunctor_geometricMorphismEdge q).1
  have hC11 : catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ 1 1) = CY := by
    rw [← squareBottomEdge_tgt σ, hBot]
    exact (edgeFunctor_geometricMorphismEdge q).2.1
  have hNatEq : ∀ {A B C D : SmallQuasicategory.{u + 1}}
      (hA : A = CX') (hB : B = CX) (hC : C = CY') (hD : D = CY)
      {ft : A.1 ⟶ B.1} {fr : B.1 ⟶ D.1} {fl : A.1 ⟶ C.1} {fb : C.1 ⟶ D.1} {fd : A.1 ⟶ D.1}
      (ht : ft = eqToHom (congrArg Subtype.val hA) ≫ q'.pushforward ≫ eqToHom (congrArg Subtype.val hB).symm)
      (hr : fr = eqToHom (congrArg Subtype.val hB) ≫ p.pushforward ≫ eqToHom (congrArg Subtype.val hD).symm)
      (hl : fl = eqToHom (congrArg Subtype.val hA) ≫ p'.pushforward ≫ eqToHom (congrArg Subtype.val hC).symm)
      (hb : fb = eqToHom (congrArg Subtype.val hC) ≫ q.pushforward ≫ eqToHom (congrArg Subtype.val hD).symm)
      (hd : fd = eqToHom (congrArg Subtype.val hA) ≫ qp.pushforward ≫ eqToHom (congrArg Subtype.val hD).symm)
      {hU1 hU2 hU3 hL1 hL2 hL3},
      IsLeftAdjointableSquare
        ((natIsoOfTwoSimplex (C₀ := A) (C₁ := B) (C₂ := D) (f := ft) (g := fr) (h := fd)
            (squareUpperTriangle ≫ σ ≫ rTop.ι) hU1 hU2 hU3).symm ≪≫
          natIsoOfTwoSimplex (C₀ := A) (C₁ := C) (C₂ := D) (f := fl) (g := fb) (h := fd)
            (squareLowerTriangle ≫ σ ≫ rTop.ι) hL1 hL2 hL3) ↔
        IsLeftAdjointableSquare strictIso := by
    rintro _ _ _ _ rfl rfl rfl rfl ft fr fl fb fd ht hr hl hb hd hU1 hU2 hU3 hL1 hL2 hL3
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ht hr hl hb hd
    subst ht hr hl hb hd
    have hEqU : squareUpperTriangle ≫ σ ≫ rTop.ι = τU := by rw [hσ_ι, hσU]
    have hEqL : squareLowerTriangle ≫ σ ≫ rTop.ι = τL := by rw [hσ_ι, hσL]
    have hIsoU : natIsoOfTwoSimplex (C₀ := CX') (C₁ := CX) (C₂ := CY)
        (f := q'.pushforward) (g := p.pushforward) (h := qp.pushforward)
        (squareUpperTriangle ≫ σ ≫ rTop.ι) hU1 hU2 hU3 =
        (eqToIso (by rw [show qp.pushforward = q'.pushforward ≫ p.pushforward from rfl,
          mapHomotopyCategory_comp]) :
          mapHomotopyCategory qp.pushforward ≅
            mapHomotopyCategory q'.pushforward ⋙ mapHomotopyCategory p.pushforward) := by
      have hGen : ∀ (τ₁ τ₂ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) (hτ : τ₁ = τ₂)
          {a₁ b₁ c₁ a₂ b₂ c₂},
          natIsoOfTwoSimplex (C₀ := CX') (C₁ := CX) (C₂ := CY)
            (f := q'.pushforward) (g := p.pushforward) (h := qp.pushforward) τ₁ a₁ b₁ c₁ =
          natIsoOfTwoSimplex (C₀ := CX') (C₁ := CX) (C₂ := CY)
            (f := q'.pushforward) (g := p.pushforward) (h := qp.pushforward) τ₂ a₂ b₂ c₂ := by
        rintro τ _ rfl _ _ _ _ _ _; rfl
      exact (hGen _ τU hEqU).trans (natIsoOfTwoSimplex_strictTwoSimplex rfl)
    have hIsoL : natIsoOfTwoSimplex (C₀ := CX') (C₁ := CY') (C₂ := CY)
        (f := p'.pushforward) (g := q.pushforward) (h := qp.pushforward)
        (squareLowerTriangle ≫ σ ≫ rTop.ι) hL1 hL2 hL3 =
        (eqToIso (by rw [show qp.pushforward = p'.pushforward ≫ q.pushforward from hStrict,
          mapHomotopyCategory_comp]) :
          mapHomotopyCategory qp.pushforward ≅
            mapHomotopyCategory p'.pushforward ⋙ mapHomotopyCategory q.pushforward) := by
      have hGen : ∀ (τ₁ τ₂ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) (hτ : τ₁ = τ₂)
          {a₁ b₁ c₁ a₂ b₂ c₂},
          natIsoOfTwoSimplex (C₀ := CX') (C₁ := CY') (C₂ := CY)
            (f := p'.pushforward) (g := q.pushforward) (h := qp.pushforward) τ₁ a₁ b₁ c₁ =
          natIsoOfTwoSimplex (C₀ := CX') (C₁ := CY') (C₂ := CY)
            (f := p'.pushforward) (g := q.pushforward) (h := qp.pushforward) τ₂ a₂ b₂ c₂ := by
        rintro τ _ rfl _ _ _ _ _ _; rfl
      exact (hGen _ τL hEqL).trans (natIsoOfTwoSimplex_strictTwoSimplex hStrict)
    rw [hIsoU, hIsoL]
    have hTrans :
        ((eqToIso (by rw [show qp.pushforward = q'.pushforward ≫ p.pushforward from rfl,
            mapHomotopyCategory_comp]) :
          mapHomotopyCategory qp.pushforward ≅
            mapHomotopyCategory q'.pushforward ⋙ mapHomotopyCategory p.pushforward).symm ≪≫
        (eqToIso (by rw [show qp.pushforward = p'.pushforward ≫ q.pushforward from hStrict,
            mapHomotopyCategory_comp]) :
          mapHomotopyCategory qp.pushforward ≅
            mapHomotopyCategory p'.pushforward ⋙ mapHomotopyCategory q.pushforward)) =
        strictIso := by
      ext x; simp [strictIso]
    rw [hTrans]
  have hDiagEdge : squareDiagEdge σ = geometricMorphismEdge qp := by
    apply (cancel_mono rTop.ι).1
    rw [squareDiagEdge, Category.assoc, hσ_ι, ← δ_one_squareUpperTriangle,
      Category.assoc, hσU, hU.2.2, geometricMorphismEdge_ι]
  obtain ⟨_, _, ht⟩ := eq_of_edge_eq q' hTop (squareTopEdge_src σ) (squareTopEdge_tgt σ)
  obtain ⟨_, _, hr⟩ := eq_of_edge_eq p hRight (squareRightEdge_src σ) (squareRightEdge_tgt σ)
  obtain ⟨_, _, hl⟩ := eq_of_edge_eq p' hLeft (squareLeftEdge_src σ) (squareLeftEdge_tgt σ)
  obtain ⟨_, _, hb⟩ := eq_of_edge_eq q hBot (squareBottomEdge_src σ) (squareBottomEdge_tgt σ)
  obtain ⟨_, _, hd⟩ := eq_of_edge_eq qp hDiagEdge (squareDiagEdge_src σ) (squareDiagEdge_tgt σ)
  exact hNatEq hC00 hC10 hC01 hC11 ht hr hl hb hd

/-- **HTT Remark 7.3.1.5, strict left square in `rTop.{u}`.** For any geometric morphism
`p : GeometricMorphism X Y` and `u`-small filtered quasicategory `J`, there is a square
`σL : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` with sides `(δ_X, δ_Y, p_*, p_*^J)` whose left adjointability in
`rTop.{u}` is equivalent to `PreservesColimitsOfShape J p.pushforward`. -/
theorem exists_strictLeftSquare {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J] [J.Quasicategory] (hJ : IsFiltered J) :
    ∃ σL : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      squareTopEdge σL = geometricMorphismEdge (diagonalGeometricMorphism p.sourceTopos J hJ) ∧
      squareBottomEdge σL = geometricMorphismEdge (diagonalGeometricMorphism p.targetTopos J hJ) ∧
      squareLeftEdge σL = geometricMorphismEdge p ∧
      squareRightEdge σL = geometricMorphismEdge (functorGeometricMorphism p J) ∧
      (IsLeftAdjointableToposSquare σL ↔
        let : X.Quasicategory := p.sourceTopos.quasicategory
        let : Y.Quasicategory := p.targetTopos.quasicategory
        PreservesColimitsOfShape J p.pushforward) := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  obtain ⟨σL, hT, hB, hL, hR, hAdj⟩ := isLeftAdjointableSquare_of_strictSquare_eq
    (diagonalGeometricMorphism p.sourceTopos J hJ) p (functorGeometricMorphism p J)
    (diagonalGeometricMorphism p.targetTopos J hJ) (diagonalFunctor_naturality J p.pushforward)
  refine ⟨σL, hT, hB, hL, hR, hAdj.trans ?_⟩
  exact isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape_geometricMorphism p J

/-- Pasting two composable squares `σL, σR : Δ[1] ⊗ Δ[1] ⟶ C` in a quasicategory `C` along a
shared vertical edge into a rectangle `R : Δ[2] ⊗ Δ[1] ⟶ C`. -/
private theorem exists_rectangle_of_squares {C : SSet.{u}} [C.Quasicategory]
    (σL σR : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hShared : LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σL =
      LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ σR) :
    ∃ R : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      leftSquareInclusion ≫ R = σL ∧ rightSquareInclusion ≫ R = σR := by
  let A := (ihom (Δ[1] : SSet.{u})).obj C
  let : A.Quasicategory := functorSimplicialSet_quasicategory _ C
  let eL : (Δ[1] : SSet.{u}) ⟶ A := curry ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σL)
  let eR : (Δ[1] : SSet.{u}) ⟶ A := curry ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σR)
  have hMatch : stdSimplex.δ (0 : Fin 2) ≫ eL = stdSimplex.δ (1 : Fin 2) ≫ eR := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      ← Category.assoc, ← Category.assoc]
    have h0 : ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
        fst (Δ[1] : SSet.{u}) Δ[0] ≫
          LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, braiding_hom_fst,
          LeanFormalizations.Quasicategories.leftCylinderEndpoint, lift_fst,
          whiskerLeft_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
    have h1 : ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
        fst (Δ[1] : SSet.{u}) Δ[0] ≫
          LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, braiding_hom_fst,
          LeanFormalizations.Quasicategories.leftCylinderEndpoint, lift_fst,
          whiskerLeft_snd, stdSimplex.δ_one_eq_const, SSet.comp_const]
      · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
    rw [h0, h1, Category.assoc, Category.assoc, hShared]
  let faces : ∀ j : Fin 3, j ≠ (1 : Fin 3) → ((Δ[1] : SSet.{u}) ⟶ A) :=
    fun j _ ↦ if j = 0 then eR else eL
  have hCompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    exact hMatch.symm
  let hMap : (Λ[2, 1] : SSet.{u}) ⟶ A := hCompat.desc
  obtain ⟨T, hT⟩ := SSet.Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide) hMap
  have hT2 : stdSimplex.δ (2 : Fin 3) ≫ T = eL := by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, ← hT]
    exact hCompat.ι_desc 2 (by decide)
  have hT0 : stdSimplex.δ (0 : Fin 3) ≫ T = eR := by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, ← hT]
    exact hCompat.ι_desc 0 (by decide)
  have hBraid (f : (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u})) :
      (f ▷ (Δ[1] : SSet.{u})) ≫ (β_ (Δ[2] : SSet.{u}) Δ[1]).hom =
        (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ ((Δ[1] : SSet.{u}) ◁ f) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hSym : (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom = 𝟙 _ :=
    SymmetricCategory.symmetry _ _
  refine ⟨(β_ (Δ[2] : SSet.{u}) Δ[1]).hom ≫ uncurry T, ?_, ?_⟩
  · change (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫
        (β_ (Δ[2] : SSet.{u}) Δ[1]).hom ≫ uncurry T = σL
    rw [← Category.assoc, hBraid, Category.assoc, ← uncurry_natural_left, hT2,
      uncurry_curry, ← Category.assoc, hSym, Category.id_comp]
  · change (stdSimplex.δ (0 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫
        (β_ (Δ[2] : SSet.{u}) Δ[1]).hom ≫ uncurry T = σR
    rw [← Category.assoc, hBraid, Category.assoc, ← uncurry_natural_left, hT0,
      uncurry_curry, ← Category.assoc, hSym, Category.id_comp]

/-- The right square of HTT Remark 7.3.1.5 commutes up to homotopy:
`δ_*^X ≫ p_*` is homotopic to `p_*^J ≫ δ_*^Y`. -/
theorem areHomotopic_rightSquare {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J] [J.Quasicategory] :
    let : X.Quasicategory := p.sourceTopos.quasicategory
    let : Y.Quasicategory := p.targetTopos.quasicategory
    AreHomotopic
      ((limitGeometricMorphism p.sourceTopos J).pushforward ≫ p.pushforward)
      ((functorGeometricMorphism p J).pushforward ≫
        (limitGeometricMorphism p.targetTopos J).pushforward) := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  let : ((ihom J).obj Y).Quasicategory := functorSimplicialSet_quasicategory J Y
  have h1 : IsQuasicategoryLeftAdjoint
      (p.inverseImage ≫ diagonalFunctor J X)
      ((limitGeometricMorphism p.sourceTopos J).pushforward ≫ p.pushforward) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ p.adjunction
      (limitGeometricMorphism p.sourceTopos J).adjunction
  have h2 : IsQuasicategoryLeftAdjoint
      (diagonalFunctor J Y ≫ (ihom J).map p.inverseImage)
      ((functorGeometricMorphism p J).pushforward ≫
        (limitGeometricMorphism p.targetTopos J).pushforward) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _
      (limitGeometricMorphism p.targetTopos J).adjunction
      (functorGeometricMorphism p J).adjunction
  rw [diagonalFunctor_naturality J p.inverseImage] at h2
  exact h1.areHomotopic_rightAdjoint h2

/-- Helper: in `largeCatInfinity.{u}`, any 2-simplex whose `d₂` and `d₀` edges represent `f` and
`g` with `f ≫ g` a categorical equivalence has `d₁` edge a categorical equivalence. -/
private theorem isCategoricalEquivalence_of_twoSimplex_catInfinity
    {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}} {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1}
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hf : stdSimplex.δ (2 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val)
    (hfg : SSet.categoricalEquivalences (f ≫ g)) :
    SSet.categoricalEquivalences
      (edgeFunctor (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ))) := by
  let : C₀.1.Quasicategory := C₀.2
  let : C₁.1.Quasicategory := C₁.2
  let : C₂.1.Quasicategory := C₂.2
  let e1 : (largeCatInfinity.{u}) _⦋1⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ)
  have hs1 : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e1) = C₀ := by
    have hδ11 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :
          (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) :=
      congrArg stdSimplex.map (SimplexCategory.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl).symm
    have hcomp : stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.δ (1 : Fin 3) ≫ τ) =
        stdSimplex.δ (1 : Fin 2) ≫ ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val := by
      rw [← hf, ← Category.assoc, ← Category.assoc, hδ11]
    have hv : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e1) =
        catInfinity.vertexEquiv.{u + 1} (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
          ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val)) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg (fun m ↦ catInfinity.vertexEquiv.{u + 1} (SSet.yonedaEquiv m)) hcomp
    exact hv.trans ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).property.1
  have ht1 : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e1) = C₂ := by
    have hδ01 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :
          (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) :=
      congrArg stdSimplex.map (SimplexCategory.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl)
    have hcomp : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.δ (1 : Fin 3) ≫ τ) =
        stdSimplex.δ (0 : Fin 2) ≫ ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val := by
      rw [← hg, ← Category.assoc, ← Category.assoc, hδ01]
    have hv : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e1) =
        catInfinity.vertexEquiv.{u + 1} (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
          ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val)) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg (fun m ↦ catInfinity.vertexEquiv.{u + 1} (SSet.yonedaEquiv m)) hcomp
    exact hv.trans ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).property.2
  let hFun : C₀.1 ⟶ C₂.1 :=
    eqToHom (congrArg Subtype.val hs1).symm ≫ edgeFunctor e1 ≫
      eqToHom (congrArg Subtype.val ht1)
  have h1' : stdSimplex.δ (1 : Fin 3) ≫ τ =
      ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm hFun).val :=
    coherentEdge_eq_symm (stdSimplex.δ (1 : Fin 3) ≫ τ) hs1 ht1
  have hHom : AreHomotopic hFun (f ≫ g) := areHomotopic_of_twoSimplex τ hf hg h1'
  have hEquivH : SSet.categoricalEquivalences hFun :=
    categoricalEquivalences_of_areHomotopic hHom hfg
  have hEdgeBack : edgeFunctor e1 =
      eqToHom (congrArg Subtype.val hs1) ≫ hFun ≫ eqToHom (congrArg Subtype.val ht1).symm := by
    simp only [hFun, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  rw [hEdgeBack]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _ hEquivH (SSet.categoricalEquivalences.of_isIso _))

/-- **HTT Remark 7.3.1.5, the base-change rectangle in `rTop.{u}`.** For any geometric morphism
`p : GeometricMorphism X Y` of ∞-topoi and any `u`-small filtered quasicategory `J`, there is a
commuting rectangle `R : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}`
```
X --δ_X--> Fun(J, X) --δ_*^X--> X
|              |                 |
p_*          p_*^J              p_*
v              v                 v
Y --δ_Y--> Fun(J, Y) --δ_*^Y--> Y
```
such that:
1. the outer square `outerSquareInclusion ≫ R` is unconditionally a pullback square in `rTop.{u}`
   (because `J` is filtered, hence weakly contractible, making both horizontal composites
   equivalences),
2. `R` is a Cartesian rectangle in `rTop.{u}` if and only if its right square
   `rightSquareInclusion ≫ R` is a pullback square in `rTop.{u}`, and
3. the left square `leftSquareInclusion ≫ R` is left adjointable in `rTop.{u}` if and only if
   `p.pushforward` preserves all `J`-indexed colimit diagrams. -/
theorem exists_filteredBaseChangeRectangle {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y)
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
      (IsCartesianRectangle R ↔ IsPullbackSquare (rightSquareInclusion ≫ R)) ∧
      (IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R) ↔
        let : X.Quasicategory := p.sourceTopos.quasicategory
        let : Y.Quasicategory := p.targetTopos.quasicategory
        PreservesColimitsOfShape J p.pushforward) := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  obtain ⟨σL, hLT, hLB, hLL, hLR, hLAdj⟩ := exists_strictLeftSquare p J hJ
  obtain ⟨σR, hRT, hRB, hRL, hRR⟩ := exists_toposSquare_of_areHomotopic
    (limitGeometricMorphism p.sourceTopos J)
    (functorGeometricMorphism p J) p
    (limitGeometricMorphism p.targetTopos J) (areHomotopic_rightSquare p J)
  obtain ⟨R, hLeftEq, hRightEq⟩ := exists_rectangle_of_squares σL σR (hLR.trans hRL.symm)
  have hTopTau : stdSimplex.δ (2 : Fin 3) ≫ (SSet.ι₀ ≫ R) =
      geometricMorphismEdge (diagonalGeometricMorphism p.sourceTopos J hJ) := by
    have h : stdSimplex.δ (2 : Fin 3) ≫ SSet.ι₀ = SSet.ι₀ ≫ leftSquareInclusion := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, leftSquareInclusion, SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, hLeftEq]; exact hLT
  have hTopTau0 : stdSimplex.δ (0 : Fin 3) ≫ (SSet.ι₀ ≫ R) =
      geometricMorphismEdge (limitGeometricMorphism p.sourceTopos J) := by
    have h : stdSimplex.δ (0 : Fin 3) ≫ SSet.ι₀ = SSet.ι₀ ≫ rightSquareInclusion := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, rightSquareInclusion, SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, hRightEq]; exact hRT
  have hBotTau : stdSimplex.δ (2 : Fin 3) ≫ (SSet.ι₁ ≫ R) =
      geometricMorphismEdge (diagonalGeometricMorphism p.targetTopos J hJ) := by
    have h : stdSimplex.δ (2 : Fin 3) ≫ SSet.ι₁ = SSet.ι₁ ≫ leftSquareInclusion := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, leftSquareInclusion, SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, hLeftEq]; exact hLB
  have hBotTau0 : stdSimplex.δ (0 : Fin 3) ≫ (SSet.ι₁ ≫ R) =
      geometricMorphismEdge (limitGeometricMorphism p.targetTopos J) := by
    have h : stdSimplex.δ (0 : Fin 3) ≫ SSet.ι₁ = SSet.ι₁ ≫ rightSquareInclusion := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, rightSquareInclusion, SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, hRightEq]; exact hRB
  have hOuterTopEdge : squareTopEdge (outerSquareInclusion ≫ R) =
      stdSimplex.δ (1 : Fin 3) ≫ (SSet.ι₀ ≫ R) := by
    have h : SSet.ι₀ ≫ outerSquareInclusion = stdSimplex.δ (1 : Fin 3) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, outerSquareInclusion, SSet.comp_const]
    rw [squareTopEdge, ← Category.assoc, h, Category.assoc]
  have hOuterBotEdge : squareBottomEdge (outerSquareInclusion ≫ R) =
      stdSimplex.δ (1 : Fin 3) ≫ (SSet.ι₁ ≫ R) := by
    have h : SSet.ι₁ ≫ outerSquareInclusion = stdSimplex.δ (1 : Fin 3) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, outerSquareInclusion, SSet.comp_const]
    rw [squareBottomEdge, ← Category.assoc, h, Category.assoc]
  have hEdgeEq : ∀ {e₁ e₂ : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (he : e₁ = e₂),
      edgeFunctor (SSet.yonedaEquiv e₁) =
        eqToHom (by rw [he]) ≫ edgeFunctor (SSet.yonedaEquiv e₂) ≫ eqToHom (by rw [he]) := by
    intro e₁ e₂ he; subst he; simp
  have hOuterTopEq : SSet.categoricalEquivalences
      (ProperGeometricMorphisms.squareTop (outerSquareInclusion ≫ R)) := by
    dsimp only [ProperGeometricMorphisms.squareTop]
    have hEq := isCategoricalEquivalence_of_twoSimplex_catInfinity
      (C₀ := toSmallQuasicategory p.sourceTopos)
      (C₁ := toSmallQuasicategory (isInfinityTopos_functorSimplicialSet p.sourceTopos J))
      (C₂ := toSmallQuasicategory p.sourceTopos)
      (f := (diagonalGeometricMorphism p.sourceTopos J hJ).pushforward)
      (g := (limitGeometricMorphism p.sourceTopos J).pushforward)
      ((SSet.ι₀ ≫ R) ≫ rTop.ι)
      (by rw [← Category.assoc, hTopTau, geometricMorphismEdge_ι])
      (by rw [← Category.assoc, hTopTau0, geometricMorphismEdge_ι])
      (isCategoricalEquivalence_diagonal_comp_limit p.sourceTopos J hJ)
    rw [hEdgeEq (show squareTopEdge (outerSquareInclusion ≫ R) ≫ rTop.ι =
      stdSimplex.δ (1 : Fin 3) ≫ ((SSet.ι₀ ≫ R) ≫ rTop.ι) by
      simp only [hOuterTopEdge, Category.assoc])]
    simp only [Category.assoc]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ hEq
          (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
            (SSet.categoricalEquivalences.of_isIso _))))
  have hOuterBotEq : SSet.categoricalEquivalences
      (ProperGeometricMorphisms.squareBottom (outerSquareInclusion ≫ R)) := by
    dsimp only [ProperGeometricMorphisms.squareBottom]
    have hEq := isCategoricalEquivalence_of_twoSimplex_catInfinity
      (C₀ := toSmallQuasicategory p.targetTopos)
      (C₁ := toSmallQuasicategory (isInfinityTopos_functorSimplicialSet p.targetTopos J))
      (C₂ := toSmallQuasicategory p.targetTopos)
      (f := (diagonalGeometricMorphism p.targetTopos J hJ).pushforward)
      (g := (limitGeometricMorphism p.targetTopos J).pushforward)
      ((SSet.ι₁ ≫ R) ≫ rTop.ι)
      (by rw [← Category.assoc, hBotTau, geometricMorphismEdge_ι])
      (by rw [← Category.assoc, hBotTau0, geometricMorphismEdge_ι])
      (isCategoricalEquivalence_diagonal_comp_limit p.targetTopos J hJ)
    rw [hEdgeEq (show squareBottomEdge (outerSquareInclusion ≫ R) ≫ rTop.ι =
      stdSimplex.δ (1 : Fin 3) ≫ ((SSet.ι₁ ≫ R) ≫ rTop.ι) by
      simp only [hOuterBotEdge, Category.assoc])]
    simp only [Category.assoc]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ hEq
          (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
            (SSet.categoricalEquivalences.of_isIso _))))
  have hOuterPB : IsPullbackSquare (outerSquareInclusion ≫ R) :=
    isPullbackSquare_of_isEquivalence_horizontal (outerSquareInclusion ≫ R) hOuterTopEq hOuterBotEq
  exact ⟨R, by rw [hLeftEq]; exact hLT, by rw [hLeftEq]; exact hLB, by rw [hLeftEq]; exact hLL,
    by rw [hLeftEq]; exact hLR, by rw [hRightEq]; exact hRT, by rw [hRightEq]; exact hRB,
    by rw [rectangleRightEdge, hRightEq]; exact hRR,
    hOuterPB,
    (isCartesianRectangle_iff_right_and_outer R).trans (and_iff_left hOuterPB),
    by rw [hLeftEq]; exact hLAdj⟩

/-- **HTT Remark 7.3.1.5, properness implies `J`-colimit preservation given right-square
Cartesianness.** If `p` is a proper geometric morphism (HTT Definition 7.3.1.4) and the right
square of the `rTop.{u}` base-change rectangle is a pullback square, then `p.pushforward`
preserves all `J`-indexed colimit diagrams. -/
theorem preservesColimitsOfShape_of_isProper_of_isPullbackSquare_rightSquare
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsProperGeometricMorphism p)
    (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J] [J.Quasicategory] (hJ : IsFiltered J)
    (hRightPB : ∀ R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      squareTopEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (limitGeometricMorphism p.sourceTopos J) →
      squareBottomEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (limitGeometricMorphism p.targetTopos J) →
      squareLeftEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (functorGeometricMorphism p J) →
      rectangleRightEdge R = geometricMorphismEdge p →
      IsPullbackSquare (rightSquareInclusion ≫ R)) :
    let : X.Quasicategory := p.sourceTopos.quasicategory
    let : Y.Quasicategory := p.targetTopos.quasicategory
    PreservesColimitsOfShape J p.pushforward := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  obtain ⟨R, -, -, -, hLR, hRT, hRB, hRR, -, hCartIff, hAdjIff⟩ :=
    exists_filteredBaseChangeRectangle p J hJ
  have hShared : squareLeftEdge (rightSquareInclusion ≫ R) =
      squareRightEdge (leftSquareInclusion ≫ R) := by
    dsimp only [squareLeftEdge, squareRightEdge, leftSquareInclusion, rightSquareInclusion,
      LeanFormalizations.Quasicategories.leftCylinderEndpoint]
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ R) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, SSet.const_comp]
      congr 1
    · simp only [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd]
  exact hAdjIff.1 (hp R (hCartIff.2 (hRightPB R hRT hRB (hShared.trans hLR) hRR)) hRR)

/-- The point `Δ[0]` is filtered. -/
theorem isFiltered_stdSimplex_zero : IsFiltered (Δ[0] : SSet.{u}) := by
  have hFilt : CategoryTheory.IsFiltered (ULift.{u} (Fin 1)) :=
    { nonempty := ⟨ULift.up 0⟩
      cocone_objs := fun a b ↦ ⟨ULift.up 0, homOfLE (Fin.le_last a.down),
        homOfLE (Fin.le_last b.down), trivial⟩
      cocone_maps := fun _ y _ _ ↦ ⟨y, 𝟙 y, Subsingleton.elim _ _⟩ }
  have hN : IsFiltered (nerve (ULift.{u} (Fin 1))) := isFiltered_nerve_iff_ordinary.2 hFilt
  let e : (Δ[0] : SSet.{u}) ≅ nerve (ULift.{u} (Fin 1)) :=
    { hom := SSet.const (nerveVertex (ULift.up (0 : Fin 1)))
      inv := stdSimplex.isTerminalObj₀.from _
      hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        ext ⟨n⟩ x
        exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _) }
  exact (isKappaFiltered_iff_of_iso e.symm Cardinal.aleph0.{u}).1 hN

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 7.3.1.5, unconditional Cartesian rectangle for `J = Δ[0]`.** When `J = Δ[0]`,
both `limitGeometricMorphism` legs are categorical equivalences, so the base-change rectangle is
unconditionally a Cartesian rectangle in `rTop.{u}`. -/
theorem exists_cartesianFilteredBaseChangeRectangle_point {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) :
    ∃ R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      IsCartesianRectangle R ∧
      rectangleRightEdge R = geometricMorphismEdge p ∧
      (IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R) ↔
        let : X.Quasicategory := p.sourceTopos.quasicategory
        let : Y.Quasicategory := p.targetTopos.quasicategory
        PreservesColimitsOfShape (Δ[0] : SSet.{u + 1}) p.pushforward) := by
  let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun _ ↦ inferInstance
  obtain ⟨R, -, -, -, -, hRT, hRB, hRR, -, hCartIff, hAdjIff⟩ :=
    exists_filteredBaseChangeRectangle p (Δ[0] : SSet.{u + 1}) isFiltered_stdSimplex_zero
  have hLimEq (Z : SSet.{u + 1}) (hZ : IsInfinityTopos.{u, u + 1} Z) :
      SSet.categoricalEquivalences
        (limitGeometricMorphism hZ (Δ[0] : SSet.{u + 1})).pushforward := by
    let : Z.Quasicategory := hZ.quasicategory
    let : ((ihom (Δ[0] : SSet.{u + 1})).obj Z).Quasicategory := functorSimplicialSet_quasicategory _ Z
    have hAdjIso : IsQuasicategoryLeftAdjoint (pointFunctorIso Z).inv (pointFunctorIso Z).hom :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (by rw [(pointFunctorIso Z).inv_hom_id]; exact AreHomotopic.refl _)
        (by rw [(pointFunctorIso Z).hom_inv_id]; exact AreHomotopic.refl _)
    have hHom : AreHomotopic
        (limitGeometricMorphism hZ (Δ[0] : SSet.{u + 1})).pushforward (pointFunctorIso Z).hom :=
      (limitGeometricMorphism hZ (Δ[0] : SSet.{u + 1})).adjunction.areHomotopic_rightAdjoint hAdjIso
    exact categoricalEquivalences_of_areHomotopic hHom (SSet.categoricalEquivalences.of_isIso _)
  have hRightPB : IsPullbackSquare (rightSquareInclusion ≫ R) := by
    refine isPullbackSquare_of_isEquivalence_horizontal (rightSquareInclusion ≫ R) ?_ ?_
    · obtain ⟨_, _, h⟩ := eq_of_edge_eq (limitGeometricMorphism p.sourceTopos (Δ[0] : SSet.{u + 1}))
        hRT (squareTopEdge_src _) (squareTopEdge_tgt _)
      change SSet.categoricalEquivalences
        (eqToHom _ ≫ edgeFunctor _ ≫ eqToHom _)
      rw [h]
      exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ (hLimEq X p.sourceTopos)
          (SSet.categoricalEquivalences.of_isIso _))
    · obtain ⟨_, _, h⟩ := eq_of_edge_eq (limitGeometricMorphism p.targetTopos (Δ[0] : SSet.{u + 1}))
        hRB (squareBottomEdge_src _) (squareBottomEdge_tgt _)
      change SSet.categoricalEquivalences
        (eqToHom _ ≫ edgeFunctor _ ≫ eqToHom _)
      rw [h]
      exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ (hLimEq Y p.targetTopos)
          (SSet.categoricalEquivalences.of_isIso _))
  exact ⟨R, hCartIff.2 hRightPB, hRR, hAdjIff⟩

/-! ### Section 2: Small finite-subset cofinal replacement (`Finset P`) -/

/-- For any directed poset `P`, any finite subset `F : Finset P` admits an upper bound in `P`. -/
private theorem exists_finset_upperBound {P : Type u} [PartialOrder P] [IsDirectedOrder P]
    [Nonempty P] (F : Finset P) : ∃ b : P, ∀ x ∈ F, x ≤ b := by
  classical
  induction F using Finset.induction with
  | empty => exact ⟨Classical.arbitrary P, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a b
    refine ⟨c, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · exact hac
    · exact (hb x hxs).trans hbc

/-- Construct a monotone map `b : Finset P →o P` on a nonempty directed poset `P` such that
`x ≤ b F` for every `x ∈ F`, by strong induction on `F.card`. -/
private theorem exists_orderHom_finset_ge {P : Type u} [PartialOrder P] [IsDirectedOrder P]
    [Nonempty P] :
    ∃ b : Finset P →o P, ∀ (F : Finset P), ∀ x ∈ F, x ≤ b F := by
  classical
  -- Construct `b_n : { F : Finset P // F.card ≤ n } → P` compatibly, or directly by
  -- `WellFoundedLT` recursion on `F : Finset P` (strict inclusion `⊂` is well-founded!).
  let step : ∀ (F : Finset P), (∀ E : Finset P, E ⊂ F → P) → P := fun F rec ↦
    let img : Finset P := F ∪ F.ssubsets.attach.image (fun E ↦ rec E.1 (Finset.mem_ssubsets.1 E.2))
    (exists_finset_upperBound img).choose
  let bFun : Finset P → P := WellFounded.fix Finset.wellFoundedLT step
  have hb_spec (F : Finset P) :
      ∀ y ∈ F ∪ F.ssubsets.attach.image (fun E ↦ bFun E.1), y ≤ bFun F := by
    have hfix : bFun F = step F (fun E _ ↦ bFun E) := WellFounded.fix_eq _ step F
    rw [hfix]
    exact (exists_finset_upperBound _).choose_spec
  have hb_mem (F : Finset P) (x : P) (hx : x ∈ F) : x ≤ bFun F :=
    hb_spec F x (Finset.mem_union_left _ hx)
  have hb_mono : Monotone bFun := by
    intro E F hEF
    by_cases hEq : E = F
    · subst hEq; exact le_rfl
    · have hss : E ⊂ F := lt_of_le_of_ne hEF hEq
      refine hb_spec F (bFun E) (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.2 ⟨⟨E, Finset.mem_ssubsets.2 hss⟩, Finset.mem_attach _ _, rfl⟩
  exact ⟨⟨bFun, hb_mono⟩, hb_mem⟩

/-- **Cofinal replacement by `Finset P` (Step 1 of `@Yonoha` `#3903#issuecomment-8021040865`).**
For every nonempty directed poset `P : Type u`, there exists a monotone map `b : Finset P →o P`
whose nerve `nerveMap b.monotone.functor : nerve (Finset P) ⟶ nerve P` is cofinal. -/
theorem exists_cofinal_finset_of_directed (P : Type u) [PartialOrder P] [IsDirectedOrder P]
    [Nonempty P] :
    ∃ b : Finset P →o P, IsCofinal (nerveMap b.monotone.functor) := by
  classical
  obtain ⟨b, hb⟩ := exists_orderHom_finset_ge (P := P)
  refine ⟨b, (isCofinal_nerveMap_iff b.monotone.functor).2 fun p ↦ ?_⟩
  -- `StructuredArrow p b.monotone.functor` is filtered because `{p}` is an object and binary
  -- unions give upper bounds; hence its nerve is filtered and thus weakly contractible!
  have hFilt : CategoryTheory.IsFiltered (StructuredArrow p b.monotone.functor) :=
    { nonempty := ⟨StructuredArrow.mk (homOfLE (hb {p} p (Finset.mem_singleton_self p)))⟩
      cocone_objs := fun X Y ↦ by
        let Z : StructuredArrow p b.monotone.functor :=
          StructuredArrow.mk (homOfLE ((leOfHom X.hom).trans
            (b.monotone (Finset.subset_union_left (s₂ := Y.right)))))
        exact ⟨Z, StructuredArrow.homMk (homOfLE (Finset.subset_union_left (s₂ := Y.right)))
            (Subsingleton.elim _ _),
          StructuredArrow.homMk (homOfLE (Finset.subset_union_right (s₁ := X.right)))
            (Subsingleton.elim _ _), trivial⟩
      cocone_maps := fun X Y f g ↦
        ⟨Y, 𝟙 Y, by ext; exact Subsingleton.elim _ _⟩ }
  exact (isFiltered_nerve_iff_ordinary.2 hFilt).isWeaklyContractible

/-- Lifting `IsCofinal` along `SSet.uliftFunctor`. -/
private theorem isCofinal_uliftFunctor_map {A B : SSet.{u}} {f : A ⟶ B} (hf : IsCofinal f) :
    IsCofinal ((SSet.uliftFunctor.{u + 1, u}).map f) :=
  (isCofinal_cofinalLift_iff.{u, u + 1} f).2 hf

/-- **Small finite-subset cofinal replacement of any `u`-small filtered quasicategory.** For every
`u`-small filtered quasicategory `J : SSet.{u + 1}`, there exist a `u`-small nonempty directed
poset `P : Type u` and a cofinal functor `f : ulift (nerve (Finset P)) ⟶ J`, where `Finset P`
has an initial object `∅` and all finite joins. -/
theorem exists_cofinal_nerve_finset {J : SSet.{u + 1}} [FunctorToTypes.Small.{u} J]
    (hJ : IsFiltered J) :
    ∃ (P : Type u) (_ : PartialOrder P) (_ : IsDirectedOrder P) (_ : Nonempty P)
      (f : (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P)) ⟶ J),
      IsCofinal f := by
  -- Shrink `J` to `J₀ : SSet.{u}` via `FunctorToTypes.Small.{u} J`.
  let J₀ : SSet.{u} :=
    { obj := fun d ↦ Shrink.{u} (J.obj d)
      map := fun α ↦ TypeCat.ofHom fun x ↦ equivShrink _ (J.map α ((equivShrink _).symm x))
      map_id := fun d ↦ by ext x; simp
      map_comp := fun α β ↦ by ext x; simp }
  let eJ : (SSet.uliftFunctor.{u + 1, u}).obj J₀ ≅ J :=
    NatIso.ofComponents
      (fun d ↦ Equiv.toIso (Equiv.ulift.trans (equivShrink (J.obj d)).symm))
      (fun α ↦ by
        ext x
        change (equivShrink _).symm (equivShrink _ (J.map α ((equivShrink _).symm x.down))) =
          J.map α ((equivShrink _).symm x.down)
        rw [Equiv.symm_apply_apply])
  have hJ₀_filt : IsFiltered J₀ := by
    have h1 : IsFiltered ((SSet.uliftFunctor.{u + 1, u}).obj J₀) :=
      (isKappaFiltered_iff_of_iso eJ.symm Cardinal.aleph0.{u + 1}).1 hJ
    have h1' : IsKappaFiltered ((SSet.uliftFunctor.{u + 1, u}).obj J₀) Cardinal.aleph0.{u} := by
      refine (isKappaFiltered_lift_iff.{u + 1, u, u + 1} _ Cardinal.aleph0.{u}).1 ?_
      rw [Cardinal.lift_aleph0]
      exact h1
    exact (isKappaFiltered_iff_shared _ _).2
      ((isKappaFiltered_ulift_iff.{u, u + 1} J₀ Cardinal.aleph0.{u}).1
        ((isKappaFiltered_iff_shared _ _).1 h1'))
  obtain ⟨P, hPO, j, hPub, hj⟩ := exists_cofinal_filteredPoset hJ₀_filt
  have hNonempty : Nonempty P := by
    obtain ⟨p, -⟩ := hPub ∅ (by
      rw [hasCardinalLT_aleph0_iff]
      exact Set.finite_empty)
    exact ⟨p⟩
  have hDir : IsDirectedOrder P := ⟨fun a b ↦ by
    obtain ⟨c, hc⟩ := hPub {a, b} (by
      rw [hasCardinalLT_aleph0_iff]
      exact Set.toFinite _)
    exact ⟨c, hc a (by simp), hc b (by simp)⟩⟩
  obtain ⟨b, hb⟩ := exists_cofinal_finset_of_directed P
  refine ⟨P, hPO, hDir, hNonempty,
    (SSet.uliftFunctor.{u + 1, u}).map (nerveMap b.monotone.functor ≫ j) ≫ eJ.hom,
    (isCofinal_uliftFunctor_map (hb.comp hj)).comp (isCofinal_of_isIso eJ.hom)⟩

/-- `ulift (nerve (Finset P))` is `u`-small and filtered for every `P : Type u`. -/
theorem isFiltered_ulift_nerve_finset (P : Type u) :
    IsFiltered ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P))) := by
  classical
  have hDir : IsDirectedOrder (Finset P) := ⟨fun a b ↦ ⟨a ∪ b, Finset.subset_union_left,
    Finset.subset_union_right⟩⟩
  have hFilt : CategoryTheory.IsFiltered (Finset P) :=
    { nonempty := ⟨∅⟩
      cocone_objs := fun a b ↦ ⟨a ∪ b, homOfLE Finset.subset_union_left,
        homOfLE Finset.subset_union_right, trivial⟩
      cocone_maps := fun _ b _ _ ↦ ⟨b, 𝟙 b, Subsingleton.elim _ _⟩ }
  have hN : IsFiltered (nerve (Finset P)) := isFiltered_nerve_iff_ordinary.2 hFilt
  have hU : IsKappaFiltered ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P)))
      Cardinal.aleph0.{u} :=
    (isKappaFiltered_iff_shared _ _).2
      ((isKappaFiltered_ulift_iff.{u, u + 1} (nerve (Finset P)) Cardinal.aleph0.{u}).2
        ((isKappaFiltered_iff_shared _ _).1 hN))
  rw [IsFiltered, ← Cardinal.lift_aleph0.{u + 1, u}]
  exact (isKappaFiltered_lift_iff.{u + 1, u, u + 1} _ Cardinal.aleph0.{u}).2 hU

/-- Precomposition followed by vertex evaluation is vertex evaluation at the image vertex. -/
private theorem pre_comp_evalAtVertex {A B C : SSet.{u}} (k : A ⟶ B) (a : A _⦋0⦌) :
    (pre k).app C ≫ evalAtVertex a C = evalAtVertex (k.app (op ⦋0⦌) a) C := by
  rw [comp_evalAtVertex, ← Category.id_comp ((pre k).app C), uncurry_pre_app,
    ← Category.id_comp (evalAtVertex (k.app (op ⦋0⦌) a) C),
    comp_evalAtVertex, uncurry_id_eq_ev, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.const_comp]
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- On `ulift (nerve (Finset P))`, the diagonal functor `δ : C ⟶ Fun(ulift (nerve (Finset P)), C)`
is left adjoint to evaluation at the initial vertex `∅ : Finset P`. -/
theorem isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtEmpty (P : Type u)
    (C : SSet.{u + 1}) [C.Quasicategory] :
    IsQuasicategoryLeftAdjoint
      (diagonalFunctor ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P))) C)
      (evalAtVertex (ULift.up (nerveVertex (∅ : Finset P))) C) := by
  let R := (ULift.{u + 1} (Finset P))ᵒᵈ
  let f : PUnit.{u + 2} →o R := ⟨fun _ ↦ OrderDual.toDual (ULift.up ∅), fun _ _ _ ↦ le_rfl⟩
  let g : R →o PUnit.{u + 2} := ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩
  have hAdj0 := isQuasicategoryLeftAdjoint_pre_nerveMap_op_of_ge
    (D := C) f g (fun x ↦ Finset.empty_subset (OrderDual.ofDual x).down) (fun _ ↦ rfl)
  let ePt : nerve (PUnit.{u + 2})ᵒᵖ ≅ (Δ[0] : SSet.{u + 1}) :=
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := SSet.const (nerveVertex (op PUnit.unit))
      hom_inv_id := by ext ⟨n⟩ x i; rfl
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  let eFin : nerve Rᵒᵖ ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P)) :=
    NatIso.ofComponents
      (fun d ↦ Equiv.toIso
        { toFun := fun x ↦ ULift.up
            { obj := fun i ↦ (OrderDual.ofDual (x.obj i).unop).down
              map := fun {i j} hij ↦
                homOfLE (show (OrderDual.ofDual (x.obj i).unop).down ≤
                    (OrderDual.ofDual (x.obj j).unop).down from
                  @leOfHom R _ _ _ (x.map hij).unop)
              map_id := fun _ ↦ rfl
              map_comp := fun _ _ ↦ rfl }
          invFun := fun y ↦
            { obj := fun i ↦ op (OrderDual.toDual (ULift.up (y.down.obj i)))
              map := fun {i j} hij ↦
                (@homOfLE R _ _ _ (show y.down.obj i ≤ y.down.obj j from
                  leOfHom (y.down.map hij))).op
              map_id := fun _ ↦ rfl
              map_comp := fun _ _ ↦ rfl }
          left_inv := fun x ↦ ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
          right_inv := fun y ↦ ULift.ext
            (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)) })
      (fun _ ↦ by ext x; exact ULift.ext (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)))
  let eDom : C ≅ (ihom (nerve (PUnit.{u + 2})ᵒᵖ)).obj C :=
    { hom := (pointFunctorIso C).inv ≫ (pre ePt.hom).app C
      inv := (pre ePt.inv).app C ≫ (pointFunctorIso C).hom
      hom_inv_id := by
        rw [Category.assoc, ← Category.assoc ((pre ePt.hom).app C), ← NatTrans.comp_app, ← pre_map,
          ePt.inv_hom_id, pre_id, NatTrans.id_app, Category.id_comp, Iso.inv_hom_id]
      inv_hom_id := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← NatTrans.comp_app, ← pre_map, ePt.hom_inv_id,
          pre_id, NatTrans.id_app] }
  let eCod : (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P)))).obj C ≅
      (ihom (nerve Rᵒᵖ)).obj C :=
    { hom := (pre eFin.hom).app C
      inv := (pre eFin.inv).app C
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, eFin.inv_hom_id, pre_id, NatTrans.id_app]
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, eFin.hom_inv_id, pre_id, NatTrans.id_app] }
  refine hAdj0.of_endpointIso eDom eCod ?_ ?_
  · dsimp only [eDom, eCod]
    rw [diagonalFunctor_eq_pre_terminal, Category.assoc, Category.assoc,
      ← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map]
    congr 2
  · dsimp only [eDom, eCod]
    rw [← NatTrans.comp_app, ← pre_map]
    have hEq : evalAtVertex (ULift.up (nerveVertex (∅ : Finset P)) :
          ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P))) _⦋0⦌) C ≫
        (pointFunctorIso C).inv =
        (pre (SSet.const (ULift.up (nerveVertex (∅ : Finset P))) :
          (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P)))).app C := by
      apply (cancel_mono (pointFunctorIso C).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      change evalAtVertex _ C = (pre _).app C ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C
      rw [pre_comp_evalAtVertex]
      rfl
    rw [← Category.assoc, hEq, ← NatTrans.comp_app, ← pre_map]
    congr 1

/-- On `ulift (nerve (Finset P))`, `limitGeometricMorphism` is homotopic to evaluation at `∅`. -/
theorem areHomotopic_limitGeometricMorphism_evalAtEmpty {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (P : Type u) :
    let : X.Quasicategory := hX.quasicategory
    let J := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P))
    let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
    let : J.Quasicategory := (quasicategory_ulift_iff (nerve (Finset P))).2 inferInstance
    AreHomotopic
      (limitGeometricMorphism hX J).pushforward
      (evalAtVertex (ULift.up (nerveVertex (∅ : Finset P)) : J _⦋0⦌) X) := by
  let : X.Quasicategory := hX.quasicategory
  let J := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P))
  let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
  let : J.Quasicategory := (quasicategory_ulift_iff (nerve (Finset P))).2 inferInstance
  let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  exact (limitGeometricMorphism hX J).adjunction.areHomotopic_rightAdjoint
    (isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtEmpty P X)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 7.3.1.5, cofinal reduction to `Finset P` right-square pullbacks.** If for every
`u`-small nonempty directed poset `P : Type u`, the right square of the base-change rectangle for
`J = ulift (nerve (Finset P))` is a pullback square in `rTop.{u}`, then every proper geometric
morphism `p : GeometricMorphism X Y` commutes with all `u`-small filtered colimits
(`IsKappaContinuousOfSize p.pushforward Cardinal.aleph0.{u}`). -/
theorem isKappaContinuous_of_isProper_of_finsetRightPullback {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) (hp : IsProperGeometricMorphism p)
    (hFinsetPB : ∀ (P : Type u) [PartialOrder P] [IsDirectedOrder P] [Nonempty P]
      (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}),
      let J := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P))
      let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
      let : J.Quasicategory := (quasicategory_ulift_iff (nerve (Finset P))).2 inferInstance
      squareTopEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (limitGeometricMorphism p.sourceTopos J) →
      squareBottomEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (limitGeometricMorphism p.targetTopos J) →
      squareLeftEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (functorGeometricMorphism p J) →
      rectangleRightEdge R = geometricMorphismEdge p →
      IsPullbackSquare (rightSquareInclusion ≫ R)) :
    IsKappaContinuousOfSize p.pushforward Cardinal.aleph0.{u} := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  refine
    { sourceQuasicategory := inferInstance
      targetQuasicategory := inferInstance
      isRegular := Cardinal.isRegular_aleph0
      exists_colimit := fun {_} _ _ d ↦ p.sourceTopos.admitsSmallColimits d
      preserves_colimit := fun {K} _ hK c hc ↦ ?_ }
  have hKFilt : IsFiltered K := by
    rw [IsFiltered, ← Cardinal.lift_aleph0.{u + 1, u}]
    exact (isKappaFiltered_lift_iff.{u + 1, u, u + 1} K Cardinal.aleph0.{u}).2 hK
  obtain ⟨P, _, _, _, f, hf⟩ := exists_cofinal_nerve_finset hKFilt
  let J := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset P))
  let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
  let : J.Quasicategory := (quasicategory_ulift_iff (nerve (Finset P))).2 inferInstance
  have hPresJ : PreservesColimitsOfShape J p.pushforward :=
    preservesColimitsOfShape_of_isProper_of_isPullbackSquare_rightSquare p hp J
      (isFiltered_ulift_nerve_finset P) (hFinsetPB P)
  have hcReindex : IsColimitDiagram (simplicialRightConeFunctor.map f ≫ c) :=
    (hf.isColimitDiagram_reindex_iff c).2 hc
  have hImgReindex : IsColimitDiagram (simplicialRightConeFunctor.map f ≫ (c ≫ p.pushforward)) := by
    rw [← Category.assoc]
    exact hPresJ _ hcReindex
  exact (hf.isColimitDiagram_reindex_iff (c ≫ p.pushforward)).1 hImgReindex

/-! ### Section 3: Unconditional native counterexample to the naive converse -/

/-- The 1-simplex `Δ[1]` is filtered (it is the nerve of `Fin 2`, which has a terminal element). -/
theorem isFiltered_stdSimplex_one : IsFiltered (Δ[1] : SSet.{u + 1}) := by
  have hFilt : CategoryTheory.IsFiltered (ULift.{u} (Fin 2)) :=
    { nonempty := ⟨ULift.up 1⟩
      cocone_objs := fun a b ↦ ⟨ULift.up 1, homOfLE (Fin.le_last a.down),
        homOfLE (Fin.le_last b.down), trivial⟩
      cocone_maps := fun _ y _ _ ↦ ⟨y, 𝟙 y, Subsingleton.elim _ _⟩ }
  have hN : IsFiltered (nerve (ULift.{u} (Fin 2))) := isFiltered_nerve_iff_ordinary.2 hFilt
  have hU : IsKappaFiltered ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} (Fin 2))))
      Cardinal.aleph0.{u} :=
    (isKappaFiltered_iff_shared _ _).2
      ((isKappaFiltered_ulift_iff.{u, u + 1} (nerve (ULift.{u} (Fin 2))) Cardinal.aleph0.{u}).2
        ((isKappaFiltered_iff_shared _ _).1 hN))
  have hU' : IsFiltered ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} (Fin 2)))) := by
    rw [IsFiltered, ← Cardinal.lift_aleph0.{u + 1, u}]
    exact (isKappaFiltered_lift_iff.{u + 1, u, u + 1} _ Cardinal.aleph0.{u}).2 hU
  exact (isKappaFiltered_iff_of_iso (stdSimplexIsoULiftNerve 1).symm Cardinal.aleph0.{u + 1}).1 hU'

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at vertex `1` of `Δ[1]` is left adjoint to `diagonalFunctor Δ[1] C`. -/
theorem isQuasicategoryLeftAdjoint_evalAtOne_diagonalFunctor (C : SSet.{u + 1}) [C.Quasicategory] :
    IsQuasicategoryLeftAdjoint
      (evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) C)
      (diagonalFunctor (Δ[1] : SSet.{u + 1}) C) := by
  let R := (ULift.{u + 1} (Fin 2))ᵒᵈ
  let f : PUnit.{u + 2} →o R := ⟨fun _ ↦ OrderDual.toDual (ULift.up (1 : Fin 2)), fun _ _ _ ↦ le_rfl⟩
  let g : R →o PUnit.{u + 2} := ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩
  have hAdj0 := isQuasicategoryLeftAdjoint_pre_nerveMap_op_of_le (D := C) f g
    (fun x ↦ Fin.le_last (OrderDual.ofDual x).down) (fun _ ↦ rfl)
  let ePt : nerve (PUnit.{u + 2})ᵒᵖ ≅ (Δ[0] : SSet.{u + 1}) :=
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := SSet.const (nerveVertex (op PUnit.unit))
      hom_inv_id := by ext ⟨n⟩ x i; rfl
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  let eOne : nerve Rᵒᵖ ≅ (Δ[1] : SSet.{u + 1}) :=
    NatIso.ofComponents
      (fun d ↦ Equiv.toIso
        { toFun := fun x ↦ stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk ⟨fun i ↦ (OrderDual.ofDual (x.obj i).unop).down,
              fun i j hij ↦ @leOfHom R _ _ _ (x.map (homOfLE hij)).unop⟩)
          invFun := fun y ↦
            { obj := fun i ↦ op (OrderDual.toDual (ULift.up ((stdSimplex.objEquiv y).toOrderHom i)))
              map := fun {i j} hij ↦
                (@homOfLE R _ _ _ ((stdSimplex.objEquiv y).toOrderHom.monotone (leOfHom hij))).op
              map_id := fun _ ↦ rfl
              map_comp := fun _ _ ↦ rfl }
          left_inv := fun x ↦ ComposableArrows.ext (fun i ↦ by
              change op (OrderDual.toDual (ULift.up ((stdSimplex.objEquiv (stdSimplex.objEquiv.symm _)).toOrderHom i))) = x.obj i
              rw [Equiv.apply_symm_apply]; rfl)
            (fun _ _ ↦ Subsingleton.elim _ _)
          right_inv := fun y ↦ by
            apply stdSimplex.objEquiv.injective; rw [Equiv.apply_symm_apply]
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl })
      (fun α ↦ by
        ext x
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        rfl)
  let eDom : (ihom (Δ[1] : SSet.{u + 1})).obj C ≅ (ihom (nerve Rᵒᵖ)).obj C :=
    { hom := (pre eOne.hom).app C
      inv := (pre eOne.inv).app C
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, eOne.inv_hom_id, pre_id, NatTrans.id_app]
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, eOne.hom_inv_id, pre_id, NatTrans.id_app] }
  let eCod : C ≅ (ihom (nerve (PUnit.{u + 2})ᵒᵖ)).obj C :=
    { hom := (pointFunctorIso C).inv ≫ (pre ePt.hom).app C
      inv := (pre ePt.inv).app C ≫ (pointFunctorIso C).hom
      hom_inv_id := by
        rw [Category.assoc, ← Category.assoc ((pre ePt.hom).app C), ← NatTrans.comp_app, ← pre_map,
          ePt.inv_hom_id, pre_id, NatTrans.id_app, Category.id_comp, Iso.inv_hom_id]
      inv_hom_id := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← NatTrans.comp_app, ← pre_map, ePt.hom_inv_id,
          pre_id, NatTrans.id_app] }
  refine hAdj0.of_endpointIso eDom eCod ?_ ?_
  · dsimp only [eDom, eCod]
    rw [← NatTrans.comp_app, ← pre_map]
    have hEq : evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) C ≫ (pointFunctorIso C).inv =
        (pre (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
          (Δ[0] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}))).app C := by
      apply (cancel_mono (pointFunctorIso C).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      change evalAtVertex _ C = (pre _).app C ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C
      rw [pre_comp_evalAtVertex]; rfl
    rw [← Category.assoc, hEq, ← NatTrans.comp_app, ← pre_map]
    congr 1
  · dsimp only [eDom, eCod]
    rw [diagonalFunctor_eq_pre_terminal, Category.assoc, Category.assoc,
      ← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map]
    congr 2

/-- **The Sierpiński open inclusion `j_* : 𝒮 ⟶ Fun(Δ¹, 𝒮)`.** This is the diagonal geometric
morphism `δ : spaces.{u} ⟶ Fun(Δ¹, spaces.{u})` for the filtered shape `Δ[1]`, corresponding to
the open inclusion `Shv({1}) ⟶ Shv({0 < 1})` of the upper Alexandrov topology on `{0 < 1}`
(Martini–Wolf, arXiv:2311.08051v3, Warning 3.1.3; `@Yonoha` `#3903#issuecomment-8028920734`). -/
@[expose] def sierpinskiOpenInclusion :
    GeometricMorphism.{u, u + 1} spaces.{u} ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) :=
  let : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := fun _ ↦ inferInstance
  diagonalGeometricMorphism isInfinityTopos_spaces (Δ[1] : SSet.{u + 1}) isFiltered_stdSimplex_one

/-- `sierpinskiOpenInclusion.pushforward` preserves all `u`-small colimits. -/
theorem preservesSmallColimits_sierpinskiOpenInclusion :
    PreservesSmallColimits.{u} sierpinskiOpenInclusion.{u}.pushforward :=
  preservesSmallColimits_diagonalFunctor (Δ[1] : SSet.{u + 1}) spaces.{u}

/-- `sierpinskiOpenInclusion.pushforward` commutes with all `u`-small filtered colimits
(`ω`-continuous). -/
theorem isKappaContinuousOfSize_sierpinskiOpenInclusion :
    IsKappaContinuousOfSize sierpinskiOpenInclusion.{u}.pushforward Cardinal.aleph0.{u} where
  sourceQuasicategory := inferInstance
  targetQuasicategory := functorSimplicialSet_quasicategory _ _
  isRegular := Cardinal.isRegular_aleph0
  exists_colimit {_} _ _ d := isInfinityTopos_spaces.admitsSmallColimits d
  preserves_colimit {_} _ _ _ hc := isColimitDiagram_comp_diagonalFunctor hc

/-- The unique map `∅ ⟶ *` of Kan complexes. -/
private def emptyToPointKan :
    ProSpaceShapeCounitFailure.emptyKan.{u}.obj ⟶ onePointSpace.{u}.obj where
  app _ := TypeCat.ofHom fun x ↦ PEmpty.elim x
  naturality _ _ _ := by ext x; exact PEmpty.elim x

/-- The open subterminal `U = (∅ ⟶ *)` in `Fun(Δ¹, spaces.{u})`. -/
private def sierpinskiOpenSubterminal :
    ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) _⦋0⦌ :=
  SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}
    (SSet.yonedaEquiv.symm (spacesEdge emptyToPointKan.{u}).edge)

/-- **HTT Remark 7.3.1.5, negative control (unconditional in `rTop.{u}`).** The Sierpiński open
inclusion `sierpinskiOpenInclusion : spaces.{u} ⟶ Fun(Δ¹, spaces.{u})` preserves all `u`-small
colimits (and in particular all `u`-small filtered colimits), yet is **not** a proper geometric
morphism in the sense of HTT Definition 7.3.1.4. Thus the relative filtered-`Y`-stack hypothesis
in HTT Remark 7.3.1.5 cannot be weakened to ordinary filtered-colimit preservation. -/
theorem not_isProperGeometricMorphism_sierpinskiOpenInclusion :
    ¬ IsProperGeometricMorphism sierpinskiOpenInclusion.{u} := by
  intro hp
  let X := spaces.{u}
  let Y := (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}
  let : Y.Quasicategory := functorSimplicialSet_quasicategory _ _
  let j := sierpinskiOpenInclusion.{u}
  let gU : (Δ[1] : SSet.{u + 1}) ⟶ X :=
    SSet.yonedaEquiv.symm (spacesEdge emptyToPointKan.{u}).edge
  let U : Y _⦋0⦌ := sierpinskiOpenSubterminal.{u}
  -- Step 1: Compute the two vertices of `gU` (and hence `U`): `gU(0) = ∅`, `gU(1) = *`.
  have hgU0 : gU.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
      ProSpaceShapeCounitFailure.emptySpaceVertex.{u} := by
    have h1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ gU) =
        gU.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rw [← h1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (spacesEdge emptyToPointKan.{u}).src_eq
  have hgU1 : gU.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
      spaces.ofKan onePointSpace.{u} := by
    have h1 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ gU) =
        gU.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rw [← h1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (spacesEdge emptyToPointKan.{u}).tgt_eq
  have hEvalU (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
      (evalAtVertex v X).app (op ⦋0⦌) U = gU.app (op ⦋0⦌) v := by
    have h := congrArg SSet.yonedaEquiv (comp_evalAtVertex v (SSet.yonedaEquiv.symm U))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    rw [h]
    change SSet.yonedaEquiv (lift (SSet.const v) (𝟙 (Δ[0] : SSet.{u + 1})) ≫
      uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ X gU))) = _
    rw [uncurry_functionSpaceVertex, lift_fst_assoc, SSet.const_comp, SSet.yonedaEquiv_const]
  have hU0 : (evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) X).app (op ⦋0⦌) U =
      ProSpaceShapeCounitFailure.emptySpaceVertex.{u} := (hEvalU _).trans hgU0
  have hU1 : (evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) X).app (op ⦋0⦌) U =
      spaces.ofKan onePointSpace.{u} := (hEvalU _).trans hgU1
  -- Step 2: `j.inverseImage U` is final in `spaces.{u}` because `j.inverseImage ≃ evalAtVertex 1`.
  have hInvHom : AreHomotopic j.inverseImage
      (evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) X) :=
    IndCanonicalRepresentative.areHomotopic_leftAdjoint j.adjunction
      (isQuasicategoryLeftAdjoint_evalAtOne_diagonalFunctor X)
  have hFinalJU : IsFinal X (j.inverseImage.app (op ⦋0⦌) U) := by
    obtain ⟨iso⟩ := hInvHom.nonempty_iso_app U
    have hIso : HomotopyCategory.mk (j.inverseImage.app (op ⦋0⦌) U) ≅
        HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) :=
      iso ≪≫ eqToIso (congrArg HomotopyCategory.mk hU1)
    exact (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedObject_iff_of_iso hIso (-2)).2
        ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace.{u}))
  -- Step 3: `U` is `(-1)`-truncated in `Y`, hence `isTrivialOn Y U (mk U)`.
  have hTruncU : IsTruncatedObject (-1) U := by
    refine isTruncatedObject_functionSpaceVertexEquiv gU fun v ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · change IsTruncatedObject (-1) (gU.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
      rw [hgU0, isTruncatedObject_spaces_iff (-1) ProSpaceShapeCounitFailure.emptyKan.{u}.obj]
      have : IsEmpty (ProSpaceShapeCounitFailure.emptyKan.{u}.obj _⦋0⦌) := ⟨fun x ↦ PEmpty.elim x⟩
      exact isHomotopyTruncated_of_isEmpty (by norm_num)
    · change IsTruncatedObject (-1) (gU.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
      rw [hgU1]
      exact ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace.{u}).mono
        (by norm_num)
  have hTrivU : isTrivialOn Y U (HomotopyCategory.mk U) := by
    change IsTrivialOn U U
    rw [isTrivialOn_iff_rightMappingSpace]
    intro W hW
    obtain ⟨e⟩ := (nonempty_homotopyHom_iff_nonempty_edge W U).1 hW
    have hKan : (LeanFormalizations.Quasicategories.rightMappingSpace W U).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex W U
    have hTrunc : IsHomotopyTruncated (-1)
        (LeanFormalizations.Quasicategories.rightMappingSpace W U) :=
      (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso W U).hom) (-1)).1
        (hTruncU W)
    have hNe : Nonempty ((LeanFormalizations.Quasicategories.rightMappingSpace W U) _⦋0⦌) :=
      ⟨rightMappingSpace_vertex_of_edge e⟩
    exact (isWeaklyContractible_iff_of_iso (rightMappingSpaceIso W U)).2
      (isWeaklyContractible_of_isHomotopyTruncated_neg_one_of_nonempty hTrunc hNe)
  -- Step 4: Form the closed-subtopos pullback square in `rTop.{u}` and transpose it so `j` is on
  -- the right vertical edge.
  let V := j.inverseImage.app (op ⦋0⦌) U
  obtain ⟨i'L, hi'L, hi'L'⟩ := isGeometricMorphism_closedSubtopos_ι j.sourceTopos V
  obtain ⟨iL, hiL, hiL'⟩ := isGeometricMorphism_closedSubtopos_ι j.targetTopos U
  obtain ⟨rL, hrL, hrL'⟩ := isGeometricMorphism_closedSubtoposDirectImage
    (exists_isInfinityLimit_of_isInfinityTopos j.targetTopos) j.adjunction j.leftExact U
  let i' : GeometricMorphism.{u, u + 1} (closedSubtopos X V : SSet.{u + 1}) X :=
    ⟨isInfinityTopos_closedSubtopos j.sourceTopos V, j.sourceTopos, _, i'L, hi'L, hi'L'⟩
  let i : GeometricMorphism.{u, u + 1} (closedSubtopos Y U : SSet.{u + 1}) Y :=
    ⟨isInfinityTopos_closedSubtopos j.targetTopos U, j.targetTopos, _, iL, hiL, hiL'⟩
  let r : GeometricMorphism.{u, u + 1} (closedSubtopos X V : SSet.{u + 1})
      (closedSubtopos Y U : SSet.{u + 1}) :=
    ⟨i'.sourceTopos, i.sourceTopos, _, rL, hrL, hrL'⟩
  have hw : r.pushforward ≫ i.pushforward = i'.pushforward ≫ j.pushforward :=
    closedSubtoposDirectImage_ι j.adjunction U
  obtain ⟨σ₀, hT₀, hB₀, hL₀, hR₀⟩ := exists_toposSquare_of_areHomotopic r i' i j
    (hw ▸ AreHomotopic.refl _)
  have hPB₀ : IsPullbackSquare σ₀ :=
    isPullbackSquare_of_closedSubtopos_sides j U rfl rfl hT₀ hB₀ hL₀ hR₀
  let σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} := (β_ Δ[1] Δ[1]).hom ≫ σ₀
  have hPB : IsPullbackSquare σ := (isPullbackSquare_swap σ₀).2 hPB₀
  have hT : squareTopEdge σ = geometricMorphismEdge i' := by
    rw [squareTopEdge, ← Category.assoc]; exact hL₀
  have hB : squareBottomEdge σ = geometricMorphismEdge i := by
    rw [squareBottomEdge, ← Category.assoc]; exact hR₀
  have hL : squareLeftEdge σ = geometricMorphismEdge r := by
    rw [squareLeftEdge, ← Category.assoc]; exact hT₀
  have hR : squareRightEdge σ = geometricMorphismEdge j := by
    rw [squareRightEdge, ← Category.assoc]; exact hB₀
  -- Step 5: Properness of `j` makes `σ` left adjointable!
  have hAdjTopos : IsLeftAdjointableToposSquare σ :=
    CellLikeProperMorphisms.isLeftAdjointableToposSquare_of_isPullbackSquare hp hPB hR
  obtain ⟨θ, hθ⟩ := exists_iso_of_sides i' r j i hT hB hL hR
  let : (closedSubtopos X V : SSet.{u + 1}).Quasicategory := i'.sourceTopos.quasicategory
  let : (closedSubtopos Y U : SSet.{u + 1}).Quasicategory := i.sourceTopos.quasicategory
  obtain ⟨adjI⟩ := i.adjunction.nonempty_adjunction
  obtain ⟨adjI'⟩ := i'.adjunction.nonempty_adjunction
  have hMateIso : IsIso (pushPullTransform adjI adjI' θ.hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform adjI adjI' θ).1 (hθ.1 hAdjTopos)
  -- Step 6: Evaluate the mate at `K = emptySpaceVertex`.
  let K : X _⦋0⦌ := ProSpaceShapeCounitFailure.emptySpaceVertex.{u}
  let mateK : (mapHomotopyCategory j.pushforward ⋙ mapHomotopyCategory i.inverseImage).obj
      (HomotopyCategory.mk K) ≅
      (mapHomotopyCategory i'.inverseImage ⋙ mapHomotopyCategory r.pushforward).obj
      (HomotopyCategory.mk K) :=
    asIso ((pushPullTransform adjI adjI' θ.hom).app (HomotopyCategory.mk K))
  -- The RHS, mapped into `Y` via `i.pushforward`, is final in `Y` because every object of
  -- `closedSubtopos X V` is final in `X` and `j.pushforward` preserves limits!
  let rhsObj : (closedSubtopos X V : SSet.{u + 1}) _⦋0⦌ :=
    i'.inverseImage.app (op ⦋0⦌) K
  have hRhsFinalX : IsFinal X (i'.pushforward.app (op ⦋0⦌) rhsObj) := by
    have hMem : isTrivialOn X V (HomotopyCategory.mk (i'.pushforward.app (op ⦋0⦌) rhsObj)) :=
      (mem_fullSubcategory_obj_zero _ _).1 rhsObj.2
    exact (isTrivialOn_iff_isFinal_of_isFinal hFinalJU).1 hMem
  have hInitJK : IsInitial Y (j.pushforward.app (op ⦋0⦌) K) := by
    have hKColim : IsColimitDiagram
        (SSet.const K : simplicialRightCone (⊥_ SSet.{u + 1}) ⟶ X) := by
      refine (isColimitDiagram_iff_isInitial_of_isInitial
        (initialIsInitial (C := SSet.{u + 1})) _).2 ?_
      change IsInitial X (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ SSet.const K))
      rw [SSet.comp_const, SSet.yonedaEquiv_const]
      exact ProSpaceShapeCounitFailure.isInitial_emptySpaceVertex.{u}
    have hJKColim : IsColimitDiagram
        ((SSet.const K : simplicialRightCone (⊥_ SSet.{u + 1}) ⟶ X) ≫ j.pushforward) :=
      isColimitDiagram_comp_diagonalFunctor hKColim
    have hInit0 := (isColimitDiagram_iff_isInitial_of_isInitial
      (initialIsInitial (C := SSet.{u + 1})) _).1 hJKColim
    change IsInitial Y (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ SSet.const K ≫ j.pushforward)) at hInit0
    rw [SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const] at hInit0
    exact hInit0
  let uObj : (closedSubtopos Y U : SSet.{u + 1}) _⦋0⦌ :=
    ⟨U, (mem_fullSubcategory_obj_zero _ U).2 hTrivU⟩
  have hHomNonempty : Nonempty
      ((mapHomotopyCategory i.pushforward).obj
        ((mapHomotopyCategory i.inverseImage).obj
          ((mapHomotopyCategory j.pushforward).obj (HomotopyCategory.mk K))) ⟶
        HomotopyCategory.mk U) := by
    obtain ⟨initJK⟩ := (SimplicialMap.isHInitial_of_isInitial hInitJK).isInitial_homotopyCategory
    let f₀ : (mapHomotopyCategory j.pushforward).obj (HomotopyCategory.mk K) ⟶
        (mapHomotopyCategory i.pushforward).obj (HomotopyCategory.mk uObj) :=
      eqToHom (SSet.mapHomotopyCategory_obj_mk j.pushforward K) ≫
        initJK.to (HomotopyCategory.mk U) ≫
        eqToHom (SSet.mapHomotopyCategory_obj_mk i.pushforward uObj).symm
    let f₁ : (mapHomotopyCategory i.inverseImage).obj
        ((mapHomotopyCategory j.pushforward).obj (HomotopyCategory.mk K)) ⟶
        HomotopyCategory.mk uObj :=
      (adjI.homEquiv _ _).symm f₀
    exact ⟨(mapHomotopyCategory i.pushforward).map f₁ ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk i.pushforward uObj)⟩
  obtain ⟨φ⟩ := hHomNonempty
  have hEqObj : (mapHomotopyCategory i.pushforward).obj
      ((mapHomotopyCategory i'.inverseImage ⋙ mapHomotopyCategory r.pushforward).obj
        (HomotopyCategory.mk K)) =
      HomotopyCategory.mk (j.pushforward.app (op ⦋0⦌) (i'.pushforward.app (op ⦋0⦌) rhsObj)) := by
    change (mapHomotopyCategory i.pushforward).obj
      ((mapHomotopyCategory r.pushforward).obj
        ((mapHomotopyCategory i'.inverseImage).obj (HomotopyCategory.mk K))) = _
    rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk,
      SSet.mapHomotopyCategory_obj_mk]
    exact congrArg HomotopyCategory.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app hw (op ⦋0⦌)) rhsObj)
  let ψ : HomotopyCategory.mk (j.pushforward.app (op ⦋0⦌) (i'.pushforward.app (op ⦋0⦌) rhsObj)) ⟶
      HomotopyCategory.mk U :=
    eqToHom hEqObj.symm ≫ (mapHomotopyCategory i.pushforward).map mateK.inv ≫ φ
  let ev0 := evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) X
  have hEv0Eq : ev0.app (op ⦋0⦌) (j.pushforward.app (op ⦋0⦌) (i'.pushforward.app (op ⦋0⦌) rhsObj)) =
      i'.pushforward.app (op ⦋0⦌) rhsObj :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (diagonalFunctor_comp_evalAtVertex (Δ[1] : SSet.{u + 1}) X (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
        (op ⦋0⦌)) _
  let ψ0 : HomotopyCategory.mk (i'.pushforward.app (op ⦋0⦌) rhsObj) ⟶
      HomotopyCategory.mk ProSpaceShapeCounitFailure.emptySpaceVertex.{u} :=
    eqToHom (congrArg HomotopyCategory.mk hEv0Eq.symm) ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk ev0 _).symm ≫
      (mapHomotopyCategory ev0).map ψ ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk ev0 U) ≫
      eqToHom (congrArg HomotopyCategory.mk hU0)
  obtain ⟨e1, he1s, he1t⟩ := hRhsFinalX.exists_hom (spaces.ofKan onePointSpace.{u})
  let ψPt : HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶
      HomotopyCategory.mk ProSpaceShapeCounitFailure.emptySpaceVertex.{u} :=
    homMk (Edge.mk e1 he1s he1t) ≫ ψ0
  obtain ⟨eBad, -⟩ := exists_edge_of_homotopyCategory_hom ψPt
  have hPt : (spaces.vertexEquiv (spaces.ofKan onePointSpace.{u})).obj _⦋0⦌ :=
    (show spaces.vertexEquiv (spaces.ofKan onePointSpace.{u}) = onePointSpace.{u} from
      Equiv.apply_symm_apply _ _).symm ▸ PUnit.unit
  have hEmp : (spaces.vertexEquiv (spaces.ofKan ProSpaceShapeCounitFailure.emptyKan.{u})).obj _⦋0⦌ :=
    (spacesHom eBad).hom.app (op ⦋0⦌) hPt
  have hEmpty : ProSpaceShapeCounitFailure.emptyKan.{u}.obj _⦋0⦌ :=
    (show spaces.vertexEquiv (spaces.ofKan ProSpaceShapeCounitFailure.emptyKan.{u}) =
        ProSpaceShapeCounitFailure.emptyKan.{u} from Equiv.apply_symm_apply _ _) ▸ hEmp
  exact PEmpty.elim hEmpty

/-- **HTT Remark 7.3.1.5, counterexample summary.** There exists a geometric morphism of ∞-topoi
whose pushforward preserves all `u`-small colimits (and in particular commutes with all `u`-small
filtered colimits) yet is not proper in the sense of HTT Definition 7.3.1.4. -/
theorem exists_preservesSmallColimits_not_isProperGeometricMorphism :
    ∃ (X Y : SSet.{u + 1}) (p : GeometricMorphism.{u, u + 1} X Y),
      PreservesSmallColimits.{u} p.pushforward ∧
      IsKappaContinuousOfSize p.pushforward Cardinal.aleph0.{u} ∧
      ¬ IsProperGeometricMorphism p :=
  ⟨spaces.{u}, (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}, sierpinskiOpenInclusion.{u},
    preservesSmallColimits_sierpinskiOpenInclusion.{u},
    isKappaContinuousOfSize_sierpinskiOpenInclusion.{u},
    not_isProperGeometricMorphism_sierpinskiOpenInclusion.{u}⟩

end

end HigherToposTheory.FilteredDiagonalBaseChangeComplete
