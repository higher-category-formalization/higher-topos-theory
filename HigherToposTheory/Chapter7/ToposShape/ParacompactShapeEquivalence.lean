module

public import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
public import HigherToposTheory.Chapter7.ParacompactOpenBasis
public import HigherToposTheory.Chapter7.ProperDirectImage
public import HigherToposTheory.Chapter7.ShapeMappingTests
public import HigherToposTheory.Chapter7.ToposShape.SheafShape
public import Mathlib.Topology.Compactness.Paracompact

import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.ExponentialAdjunctions
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.KappaCofinalUndercategoryMap
import HigherToposTheory.Chapter5.StrictArrowDiagrams
import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction
import HigherToposTheory.Chapter7.BasisSheafEquivalence
import HigherToposTheory.Chapter7.ParacompactConstantSheafFunctor
import HigherToposTheory.Chapter7.SpacesConnectivity
import HigherToposTheory.Chapter7.SpacesPointClasses
import HigherToposTheory.Chapter7.StrictPresheafMappingComparison
import all HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Shape equivalences between paracompact spaces (HTT Proposition 7.1.6.8)

This module proves [HTT Proposition 7.1.6.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732)
(April 9, 2017 printed edition, printed pp. 714–715, PDF pp. 732–733):

> Let `p : X → Y` be a continuous map of paracompact Hausdorff topological spaces. Then the
> geometric morphism `p_* : Shv(X) → Shv(Y)` is a shape equivalence if and only if, for every Kan
> complex `K`, the induced precomposition map of Kan complexes
> `Map_Top(Y, |K|) → Map_Top(X, |K|)` (`ShapeMappingTests.pre p`) is a homotopy equivalence.

## Proof outline

Following the direct basis-sheaf route developed in Hub #3792 and the mapping-space comparison of
PR #1603 (`ShapeMappingTests`):

1. Continuous preimages preserve open `Fσ` subsets, giving a monotone map on the open `Fσ` bases
   and a strict natural transformation `α : R_Y(K) ⟶ p_* R_X(K)` on the open `Fσ` basis of `Y`
   formed degreewise by `ShapeMappingTests.singularPrecomp`.
2. Currying `strictKanArrowDiagram (strictArrowDiagram α)` along `nerveOpLiftIso` produces an edge
   in `paracompactBasisSheaves Y` between the restrictions of `relativeSingularSheaf` on `Y` and
   `p_* (relativeSingularSheaf)` on `X`. Since `paracompactSheafBasisRestriction` is a trivial Kan
   fibration (`trivialKanFibrations_paracompactSheafBasisRestriction`), this edge lifts
   (`exists_edge_lift_of_trivialKanFibrations`) to an edge `b : R_Y(K) ⟶ p_* R_X(K)` in
   `Shv(ULift Y)` with both endpoints prescribed, whose global sections `Γ_Y(b)` realize the exact
   top-open precomposition `singularPrecomp (topPreimageMap p)`.
3. Composing an ordinary homotopy-category adjunction `adjY : L_Y ⊣ Γ_Y` with the adjunction
   `adjP : p^* ⊣ p_*` whose unit is the chosen ∞-categorical unit `η`, and transporting along
   `IntervalCorrespondence.mapHomotopyCategoryCompIso` and `sheafDirectImage_sheafGlobalSections`,
   yields an adjunction `adjX : p^* L_Y ⊣ Γ_X`. Since `singularPrecomp (topPreimageMap p)`
   intertwines `constantSections Y K ⊤` with `constantSections X K ⊤` strictly, injectivity of
   `adjY.homEquiv` together with `leftAdjointConstantSectionsIso_spec` yields the commutative
   unit square `a_Y ≫ b = η_{L_Y K} ≫ p_*(a_X)` in `ho(Shv(ULift Y))`.
4. Applying `Γ_Y` shows that `Γ_Y(η_{L_Y K})` is an isomorphism in `ho(𝒮)` if and only if
   `singularPrecomp (topPreimageMap p)` has a simplicial homotopy inverse, which by
   `ShapeMappingTests.topSectionIso_pre` holds if and only if `ShapeMappingTests.pre p` does.
   Combining this across all Kan complexes `K` via `ToposShape.exists_shapeClass_eq_homMk`,
   `ToposShape.isIso_shapeMap_iff`, and `PointwiseIsomorphisms.isIso_homMk_iff` completes the
   characterization.

## Main results

- `isShapeEquivalence_iff_forall_hasSimplicialHomotopyInverse`: HTT Proposition 7.1.6.8 for any
  geometric morphism `gp : Shv(ULift X) ⟶ Shv(ULift Y)` with pushforward
  `sheafDirectImage (uliftContinuousMap p) spaces` and any geometric morphism `q : Shv(ULift Y) ⟶ 𝒮`.
- `isShapeEquivalence_sheafGeometricMorphism_iff`: specialization to
  `sheafGeometricMorphism (uliftContinuousMap p)` and `globalSectionsMorphism (ULift Y)`.
- `isShapeEquivalence_geometricMorphismOfContinuousMap_iff`: specialization to
  `geometricMorphismOfContinuousMap (uliftContinuousMap p)`.
- `isShapeEquivalence_sheafGeometricMorphism_iff_weakEquivalences`: equivalent formulation using
  `simplicialGeometricWeakEquivalences`.
- `isShapeEquivalence_sheafGeometricMorphism_of_homotopyEquiv`: homotopy equivalences between
  paracompact Hausdorff spaces induce shape equivalences.
- `bijective_mapπ₀_pre_of_isShapeEquivalence`: a shape equivalence induces a bijection on
  `π₀ (Map_Top(Y, |K|)) → π₀ (Map_Top(X, |K|))` for every Kan complex `K`.
- `isIso_unit_sheafEvaluation_iff`: the pointwise criterion over an open `Fσ` subset `V ⊆ Y`:
  the unit at the constant sheaf on `K` is an equivalence on sections over `V` if and only if
  `Map_Top(V, |K|) → Map_Top(p⁻¹ V, |K|)` admits a simplicial homotopy inverse.
-/

public section

open CategoryTheory Convexity MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.IntervalCorrespondence (mapHomotopyCategoryCompIso)
open HigherToposTheory.ShapeMappingTests
  (productOver singularPrecomp singularPrecomp_comp relativeSingularRestrict_productOver
    topPreimageMap topSectionIso topSectionIso_pre family_kanComplex
    simplicialGeometricWeakEquivalences_pre_iff_hasSimplicialHomotopyInverse
    hasSimplicialHomotopyInverse_pre_of_homotopyEquiv
    bijective_mapπ₀_of_hasSimplicialHomotopyInverse)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse isIso_toKanHomotopyCategory_map_iff_of_kan toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Step 1: Basis-level precomposition natural transformation and edge -/

section BasisEdge

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Continuous preimage preserves the open `Fσ` basis `paracompactOpenBasis`. -/
private theorem preimage_mem_paracompactOpenBasis (p : C(X, Y)) {U : Set Y}
    (hU : U ∈ paracompactOpenBasis Y) : p ⁻¹' U ∈ paracompactOpenBasis X := by
  obtain ⟨hOpen, K, hClosed, rfl⟩ := hU
  refine ⟨hOpen.preimage p.continuous, fun n ↦ p ⁻¹' K n,
    fun n ↦ (hClosed n).preimage p.continuous, Set.preimage_iUnion⟩

/-- Monotone preimage map on open `Fσ` subsets `paracompactOpens Y →o paracompactOpens X`. -/
private def preimageParacompactOpens (p : C(X, Y)) :
    paracompactOpens (TopCat.of Y) →o paracompactOpens (TopCat.of X) where
  toFun V := ⟨preimageOpens p V.1, preimage_mem_paracompactOpenBasis p V.2⟩
  monotone' _ _ h := (preimageOpens p).monotone h

/-- Monotone preimage map on lifted open `Fσ` subsets. -/
private def preimageLiftedParacompactOpens (p : C(X, Y)) :
    liftedParacompactOpens (TopCat.of Y) →o liftedParacompactOpens (TopCat.of X) where
  toFun V := ⟨preimageOpens (uliftContinuousMap.{u, u + 1} p) V.1,
    preimage_mem_paracompactOpenBasis p V.2⟩
  monotone' _ _ h := (preimageOpens (uliftContinuousMap.{u, u + 1} p)).monotone h

/-- Restriction of a continuous map `p : C(X, Y)` to `p⁻¹(V) → V` for an open `V ⊆ Y`. -/
private def openPreimageMap (p : C(X, Y)) (V : Opens (TopCat.of Y)) :
    C(preimageOpens p V, V) :=
  ⟨fun x ↦ ⟨p x.1, x.2⟩, by fun_prop⟩

/-- Strict natural transformation `R_Y(K) ⟶ p_* R_X(K)` on the open `Fσ` basis of `Y`. -/
private def basisSingularPrecompNatTrans (p : C(X, Y)) (K : SSet.{u}) :
    relativeSingularBasisPresheaf (paracompactOpens (TopCat.of Y))
        (trivialRealizationOver (TopCat.of Y) K) ⟶
      (preimageParacompactOpens p).monotone.functor.op ⋙
        relativeSingularBasisPresheaf (paracompactOpens (TopCat.of X))
          (trivialRealizationOver (TopCat.of X) K) where
  app V := singularPrecomp (T := |K|) (openPreimageMap p V.unop.1)
  naturality _ _ _ := by
    ext n s
    apply Subtype.ext
    ext z
    rfl

private theorem strictKanDiagramNerve_congr {C : Type u} [SmallCategory C]
    {F₁ F₂ : C ⥤ SSet.{u}} (hEq : F₁ = F₂)
    (hF₁ : ∀ c, (F₁.obj c).KanComplex) (hF₂ : ∀ c, (F₂.obj c).KanComplex) :
    strictKanDiagramNerve F₁ hF₁ = strictKanDiagramNerve F₂ hF₂ := by
  subst hEq
  rfl

private theorem top_mem_liftedParacompactOpens (Z : Type u) [TopologicalSpace Z] :
    (⊤ : Opens (ULift.{u + 1} Z)) ∈ liftedParacompactOpens (TopCat.of Z) := by
  change ((Homeomorph.ulift.opensCongr ⊤ : Opens Z) : Set Z) ∈ paracompactOpenBasis Z
  rw [map_top]
  exact univ_mem_paracompactOpenBasis

private theorem evalAtVertex_pre_local {I J C : SSet.{u + 1}} (i : J ⟶ I) (t : J _⦋0⦌) :
    (pre i).app C ≫ evalAtVertex t C = evalAtVertex (i.app (op ⦋0⦌) t) C := by
  let F := (ihom I).obj C
  have h : uncurry ((pre i).app C) = (i ▷ F) ≫ (ihom.ev I).app C := by
    rw [← Category.id_comp ((pre i).app C), uncurry_pre_app, uncurry_id_eq_ev]
  rw [comp_evalAtVertex, h, ← Category.id_comp (evalAtVertex (i.app (op ⦋0⦌) t) C),
    comp_evalAtVertex]
  simp only [uncurry_id_eq_ev, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
      SSet.const_comp]
  · simp

private theorem uncurry_const_functionSpaceVertexEquiv {S C : SSet.{u + 1}} (g : S ⟶ C) :
    uncurry (SSet.const (X := (Δ[0] : SSet.{u + 1})) (functionSpaceVertexEquiv S C g)) =
      fst S Δ[0] ≫ g := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    SSet.stdSimplex.isTerminalObj₀
  have hconst : SSet.const (X := (Δ[0] : SSet.{u + 1})) (functionSpaceVertexEquiv S C g) =
      e.inv ≫ curry' g := by
    rw [← SSet.yonedaEquiv_symm_zero]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e.inv ≫ curry' g ≫ 𝟙 _)) = _
    rw [Equiv.symm_apply_apply, Category.comp_id]
  rw [hconst, uncurry_natural_left, curry', uncurry_curry, ← Category.assoc]
  congr 1

/-- Build an edge in `Fun(N(Pᵒᵖ), spaces)` from a strict natural transformation `α : F ⟶ H`
via `nerveOpLiftIso φ` and `strictKanArrowDiagram`, together with its evaluation at any vertex. -/
private theorem exists_strictBasisArrowEdge {P : Type (u + 1)} [PartialOrder P]
    {B : Type u} [PartialOrder B] (φ : P ≃o B) {F H : Bᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hH : ∀ c, (H.obj c).KanComplex) (α : F ⟶ H) :
    ∃ e : Edge
        (functionSpaceVertexEquiv (nerve Pᵒᵖ) spaces.{u} (strictPresheafDiagram φ F hF))
        (functionSpaceVertexEquiv (nerve Pᵒᵖ) spaces.{u} (strictPresheafDiagram φ H hH)),
      ∀ v : P,
        (e.map (evalAtVertex (posetOpVertex v) spaces.{u})).edge =
          (spacesEdgeOfHom (X := (strictKanDiagram F hF).obj (op (φ v)))
            (Y := (strictKanDiagram H hH).obj (op (φ v)))
            (ObjectProperty.homMk (α.app (op (φ v))))).edge := by
  let S := nerve Pᵒᵖ
  let D : S ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    ((nerveOpLiftIso φ).hom ▷ Δ[1]) ≫
      strictKanArrowDiagram (strictArrowDiagram α) (kanComplex_strictArrowDiagram hF hH α)
  let d : (Δ[1] : SSet.{u + 1}) ⟶ (ihom S).obj spaces.{u} := curry D
  have hSrc : stdSimplex.δ (1 : Fin 2) ≫ d =
      SSet.const (functionSpaceVertexEquiv S spaces.{u} (strictPresheafDiagram φ F hF)) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hL : (S ◁ stdSimplex.δ (1 : Fin 2)) ≫ ((nerveOpLiftIso φ).hom ▷ Δ[1]) =
        fst S Δ[0] ≫ (nerveOpLiftIso φ).hom ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          Category.assoc, Category.assoc, SSet.ι₀_fst, Category.comp_id]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, Category.assoc,
          SSet.ι₀_snd, stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]
    have hR : uncurry (SSet.const (X := Δ[0]) (functionSpaceVertexEquiv S spaces.{u}
        (strictPresheafDiagram φ F hF))) =
        fst S Δ[0] ≫ strictPresheafDiagram φ F hF :=
      uncurry_const_functionSpaceVertexEquiv (strictPresheafDiagram φ F hF)
    rw [hR]
    dsimp only [D, strictPresheafDiagram]
    rw [← Category.assoc, hL, Category.assoc, Category.assoc, ι₀_strictKanArrowDiagram]
    exact congrArg (fst S Δ[0] ≫ (nerveOpLiftIso φ).hom ≫ ·)
      (strictKanDiagramNerve_congr (prodIntervalIncl_zero_strictArrowDiagram α) _ hF)
  have hTgt : stdSimplex.δ (0 : Fin 2) ≫ d =
      SSet.const (functionSpaceVertexEquiv S spaces.{u} (strictPresheafDiagram φ H hH)) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hL : (S ◁ stdSimplex.δ (0 : Fin 2)) ≫ ((nerveOpLiftIso φ).hom ▷ Δ[1]) =
        fst S Δ[0] ≫ (nerveOpLiftIso φ).hom ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          Category.assoc, Category.assoc, SSet.ι₁_fst, Category.comp_id]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, Category.assoc,
          SSet.ι₁_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]
    have hR : uncurry (SSet.const (X := Δ[0]) (functionSpaceVertexEquiv S spaces.{u}
        (strictPresheafDiagram φ H hH))) =
        fst S Δ[0] ≫ strictPresheafDiagram φ H hH :=
      uncurry_const_functionSpaceVertexEquiv (strictPresheafDiagram φ H hH)
    rw [hR]
    dsimp only [D, strictPresheafDiagram]
    rw [← Category.assoc, hL, Category.assoc, Category.assoc, ι₁_strictKanArrowDiagram]
    exact congrArg (fst S Δ[0] ≫ (nerveOpLiftIso φ).hom ≫ ·)
      (strictKanDiagramNerve_congr (prodIntervalIncl_one_strictArrowDiagram α) _ hH)
  let e : Edge
      (functionSpaceVertexEquiv S spaces.{u} (strictPresheafDiagram φ F hF))
      (functionSpaceVertexEquiv S spaces.{u} (strictPresheafDiagram φ H hH)) :=
    { edge := SSet.yonedaEquiv d
      src_eq := by
        change ((ihom S).obj spaces.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv d) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, hSrc, SSet.yonedaEquiv_const]
      tgt_eq := by
        change ((ihom S).obj spaces.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv d) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, hTgt, SSet.yonedaEquiv_const] }
  refine ⟨e, fun v ↦ ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  have hEv : SSet.yonedaEquiv.symm ((e.map (evalAtVertex (posetOpVertex v) spaces.{u})).edge) =
      lift (SSet.const (posetOpVertex v)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ D := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    have hd : SSet.yonedaEquiv.symm e.edge = d := Equiv.symm_apply_apply _ d
    rw [hd, comp_evalAtVertex, uncurry_curry]
  rw [hEv]
  have hVert : (nerveOpLiftIso φ).hom.app (op ⦋0⦌) (posetOpVertex v) =
      liftedNerveVertex (op (φ v)) := by
    apply ULift.ext
    exact ComposableArrows.ext₀ rfl
  have hLift : lift (SSet.const (posetOpVertex v)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      ((nerveOpLiftIso φ).hom ▷ Δ[1]) =
      lift (SSet.const (liftedNerveVertex (op (φ v)))) (𝟙 (Δ[1] : SSet.{u + 1})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
        SSet.const_comp, hVert]
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
  dsimp only [D]
  rw [← Category.assoc, hLift, lift_vertex_strictKanArrowDiagram]
  apply congrArg SSet.yonedaEquiv.symm
  change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _ =
    (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _
  congr 1
  refine ComposableArrows.ext₁ rfl rfl ?_
  apply ObjectProperty.hom_ext
  change eqToHom _ ≫ F.map (𝟙 (op (φ v))) ≫ α.app (op (φ v)) ≫ eqToHom _ =
    𝟙 _ ≫ α.app (op (φ v)) ≫ 𝟙 _
  simp [F.map_id]

end BasisEdge

/-! ### Step 2: Lifting the basis edge to `Shv(ULift Y)` with prescribed endpoints -/

section SheafLift

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]

/-- Lift the strict basis precomposition edge to an edge `b : R_Y(K) ⟶ p_* R_X(K)` in
`Shv(ULift Y)` whose global sections realize `singularPrecomp (topPreimageMap p)`. -/
private theorem exists_sheafPrecompEdge (p : C(X, Y)) (K : KanCat.{u}) :
    let p' := uliftContinuousMap.{u, u + 1} p
    let RY := relativeSingularSheaf (X := TopCat.of Y) (trivialRealizationOver (TopCat.of Y) K.obj)
    let RX := relativeSingularSheaf (X := TopCat.of X) (trivialRealizationOver (TopCat.of X) K.obj)
    let pStarRX := (sheafDirectImage p' spaces.{u}).app (op ⦋0⦌) RX
    ∃ b : Edge RY pStarRX,
      (b.map (sheafGlobalSections (ULift.{u + 1} Y) spaces.{u})).edge =
        (spacesEdgeOfHom
          (X := ⟨relativeSingularSet (productOver |K.obj| Y) ⊤,
            relativeSingularSet_kanComplex _ ⊤⟩)
          (Y := ⟨relativeSingularSet (productOver |K.obj| X) ⊤,
            relativeSingularSet_kanComplex _ ⊤⟩)
          (ObjectProperty.homMk (singularPrecomp (T := |K.obj|) (topPreimageMap p)))).edge ∧
      ∀ (W : Opens (ULift.{u + 1} Y)) (hW : W ∈ liftedParacompactOpens (TopCat.of Y)),
        (b.map (sheafEvaluation spaces.{u} W)).edge =
          (spacesEdgeOfHom
            (X := ⟨relativeSingularSet (productOver |K.obj| Y)
                (liftedParacompactOpensIso (TopCat.of Y) ⟨W, hW⟩).1,
              relativeSingularSet_kanComplex _ _⟩)
            (Y := ⟨relativeSingularSet (productOver |K.obj| X)
                (preimageOpens p (liftedParacompactOpensIso (TopCat.of Y) ⟨W, hW⟩).1),
              relativeSingularSet_kanComplex _ _⟩)
            (ObjectProperty.homMk (singularPrecomp (T := |K.obj|)
              (openPreimageMap p (liftedParacompactOpensIso (TopCat.of Y) ⟨W, hW⟩).1)))).edge := by
  intro p' RY RX pStarRX
  let BY := paracompactOpens (TopCat.of Y)
  let BY' := liftedParacompactOpens (TopCat.of Y)
  let BX := paracompactOpens (TopCat.of X)
  let BX' := liftedParacompactOpens (TopCat.of X)
  let φY := liftedParacompactOpensIso (TopCat.of Y)
  let φX := liftedParacompactOpensIso (TopCat.of X)
  let FY := relativeSingularBasisPresheaf BY (trivialRealizationOver (TopCat.of Y) K.obj)
  let FX := relativeSingularBasisPresheaf BX (trivialRealizationOver (TopCat.of X) K.obj)
  let H : BYᵒᵖ ⥤ SSet.{u} := (preimageParacompactOpens p).monotone.functor.op ⋙ FX
  have hFY : ∀ c, (FY.obj c).KanComplex := relativeSingularBasisPresheaf_kan _
  have hFX : ∀ c, (FX.obj c).KanComplex := relativeSingularBasisPresheaf_kan _
  have hH : ∀ c, (H.obj c).KanComplex := fun c ↦ hFX _
  let α : FY ⟶ H := basisSingularPrecompNatTrans p K.obj
  -- Identify the basis restrictions of `RY` and `pStarRX` with `strictPresheafDiagram φY FY/H`.
  let resY := paracompactSheafBasisRestriction (TopCat.of Y)
  have hResY_RY : (resY.app (op ⦋0⦌) RY).val =
      functionSpaceVertexEquiv (nerve BY'ᵒᵖ) spaces.{u} (strictPresheafDiagram φY FY hFY) := by
    have hι := ConcreteCategory.congr_hom
      (NatTrans.congr_app (sheafBasisRestriction_ι (X := ULift.{u + 1} Y)
        (fun _ hV _ hW ↦ inf_mem_liftedParacompactOpens (TopCat.of Y) hV hW) spaces.{u})
        (op ⦋0⦌)) RY
    change (resY.app (op ⦋0⦌) RY).val =
      ((pre (basisInclusion BY')).app spaces.{u}).app (op ⦋0⦌) RY.val at hι
    have hdiag : functionSpaceVertexEquiv (nerve (Opens (ULift.{u + 1} Y))ᵒᵖ) spaces.{u}
        (sheafDiagram RY) = RY.val := Equiv.apply_symm_apply _ _
    rw [hι, ← hdiag, functionSpaceVertexEquiv_pre]
    dsimp only [RY, relativeSingularSheaf]
    rw [basisInclusion_comp_sheafDiagram_sheafOfBasis]
    rfl
  have hBasisPre : basisInclusion BY' ≫ nerveMap (preimageOpens p').monotone.functor.op =
      nerveMap (preimageLiftedParacompactOpens p).monotone.functor.op ≫ basisInclusion BX' := by
    refine NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hIsoPre : nerveMap (preimageLiftedParacompactOpens p).monotone.functor.op ≫
      (nerveOpLiftIso φX).hom =
      (nerveOpLiftIso φY).hom ≫
        SSet.uliftFunctor.{u + 1, u}.map
          (nerveMap (preimageParacompactOpens p).monotone.functor.op) := by
    refine NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
    apply ULift.ext
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hResY_pStarRX : (resY.app (op ⦋0⦌) pStarRX).val =
      functionSpaceVertexEquiv (nerve BY'ᵒᵖ) spaces.{u} (strictPresheafDiagram φY H hH) := by
    have hι := ConcreteCategory.congr_hom
      (NatTrans.congr_app (sheafBasisRestriction_ι (X := ULift.{u + 1} Y)
        (fun _ hV _ hW ↦ inf_mem_liftedParacompactOpens (TopCat.of Y) hV hW) spaces.{u})
        (op ⦋0⦌)) pStarRX
    change (resY.app (op ⦋0⦌) pStarRX).val =
      ((pre (basisInclusion BY')).app spaces.{u}).app (op ⦋0⦌) pStarRX.val at hι
    have hdiag : functionSpaceVertexEquiv (nerve (Opens (ULift.{u + 1} Y))ᵒᵖ) spaces.{u}
        (sheafDiagram pStarRX) = pStarRX.val := Equiv.apply_symm_apply _ _
    rw [hι, ← hdiag, functionSpaceVertexEquiv_pre]
    apply congrArg (functionSpaceVertexEquiv (nerve BY'ᵒᵖ) spaces.{u})
    dsimp only [pStarRX]
    rw [sheafDiagram_sheafDirectImage, ← Category.assoc, hBasisPre, Category.assoc]
    dsimp only [RX, relativeSingularSheaf]
    rw [basisInclusion_comp_sheafDiagram_sheafOfBasis]
    dsimp only [relativeSingularBasisDiagram, strictPresheafDiagram]
    rw [← Category.assoc, hIsoPre, Category.assoc, strictKanDiagramNerve_restrict]
  -- Build the strict basis arrow edge and restrict it into the full subcategory `basisSheaves`.
  obtain ⟨eFun, heFun⟩ := exists_strictBasisArrowEdge φY hFY hH α
  have heMem : eFun.edge ∈ (paracompactBasisSheaves (TopCat.of Y)).obj (op ⦋1⦌) := by
    rw [paracompactBasisSheaves, basisSheaves, mem_fullSubcategory_obj]
    intro v
    have hv : v = SimplexCategory.δ (1 : Fin 2) ∨ v = SimplexCategory.δ (0 : Fin 2) := by
      rcases Fin.eq_zero_or_eq_succ (v.toOrderHom 0) with hj | ⟨k, hj⟩
      · left
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        rw [Fin.eq_zero i, hj]; rfl
      · right
        have hk : k = 0 := Fin.eq_zero k
        subst hk
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        rw [Fin.eq_zero i, hj]; rfl
    rcases hv with rfl | rfl
    · change basisSheafObjects BY' spaces.{u}
        (HomotopyCategory.mk (((ihom (nerve BY'ᵒᵖ)).obj spaces.{u}).δ (1 : Fin 2) eFun.edge))
      rw [eFun.src_eq, ← hResY_RY]
      exact (mem_fullSubcategory_obj_zero _ _).1 (resY.app (op ⦋0⦌) RY).property
    · change basisSheafObjects BY' spaces.{u}
        (HomotopyCategory.mk (((ihom (nerve BY'ᵒᵖ)).obj spaces.{u}).δ (0 : Fin 2) eFun.edge))
      rw [eFun.tgt_eq, ← hResY_pStarRX]
      exact (mem_fullSubcategory_obj_zero _ _).1 (resY.app (op ⦋0⦌) pStarRX).property
  let eBasis : Edge (resY.app (op ⦋0⦌) RY) (resY.app (op ⦋0⦌) pStarRX) :=
    { edge := ⟨eFun.edge, heMem⟩
      src_eq := Subtype.ext (eFun.src_eq.trans hResY_RY.symm)
      tgt_eq := Subtype.ext (eFun.tgt_eq.trans hResY_pStarRX.symm) }
  -- Lift `eBasis` along the trivial Kan fibration `paracompactSheafBasisRestriction` with prescribed
  -- endpoints `RY` and `pStarRX`.
  obtain ⟨b, hb⟩ := exists_edge_lift_of_trivialKanFibrations
    (trivialKanFibrations_paracompactSheafBasisRestriction (TopCat.of Y)) RY pStarRX eBasis
  refine ⟨b, ?_, fun W hW ↦ ?_⟩
  rotate_left
  · let WB : BY' := ⟨W, hW⟩
    have hIncl : (basisInclusion BY').app (op ⦋0⦌) (posetOpVertex WB) = posetOpVertex W :=
      ComposableArrows.ext₀ rfl
    have hFac : sheafEvaluation spaces.{u} W =
        resY ≫ (paracompactBasisSheaves (TopCat.of Y)).ι ≫
          evalAtVertex (posetOpVertex WB) spaces.{u} := by
      rw [sheafEvaluation, sheafBasisRestriction_ι_assoc, evalAtVertex_pre_local, hIncl]
    change (sheafEvaluation spaces.{u} W).app (op ⦋1⦌) b.edge = _
    rw [hFac]
    change (evalAtVertex (posetOpVertex WB) spaces.{u}).app (op ⦋1⦌)
      ((resY.app (op ⦋1⦌) b.edge).val) = _
    rw [hb]
    exact heFun WB
  let topBY' : BY' := ⟨⊤, top_mem_liftedParacompactOpens Y⟩
  have hTopIncl : (basisInclusion BY').app (op ⦋0⦌) (posetOpVertex topBY') =
      posetOpVertex (⊤ : Opens (ULift.{u + 1} Y)) :=
    ComposableArrows.ext₀ rfl
  have hΓFac : sheafGlobalSections (ULift.{u + 1} Y) spaces.{u} =
      resY ≫ (paracompactBasisSheaves (TopCat.of Y)).ι ≫
        evalAtVertex (posetOpVertex topBY') spaces.{u} := by
    rw [sheafGlobalSections, sheafEvaluation, sheafBasisRestriction_ι_assoc,
      evalAtVertex_pre_local, hTopIncl]
  have hMapEq : (b.map (sheafGlobalSections (ULift.{u + 1} Y) spaces.{u})).edge =
      (eFun.map (evalAtVertex (posetOpVertex topBY') spaces.{u})).edge := by
    change (sheafGlobalSections (ULift.{u + 1} Y) spaces.{u}).app (op ⦋1⦌) b.edge =
      (evalAtVertex (posetOpVertex topBY') spaces.{u}).app (op ⦋1⦌) eFun.edge
    rw [hΓFac]
    change (evalAtVertex (posetOpVertex topBY') spaces.{u}).app (op ⦋1⦌)
      ((resY.app (op ⦋1⦌) b.edge).val) = _
    rw [hb]
    rfl
  rw [hMapEq, heFun topBY']
  -- Identify `α.app (op (φY topBY'))` with `singularPrecomp (topPreimageMap p)`.
  have hφTop : (φY topBY').1 = (⊤ : Opens (TopCat.of Y)) := by
    apply Opens.ext; rfl
  have hPreTop : preimageOpens p (φY topBY').1 = (⊤ : Opens (TopCat.of X)) := by
    apply Opens.ext; rfl
  have hEdgeEq : ∀ (V : Opens (TopCat.of Y)) (hV : V = ⊤) (U : Opens (TopCat.of X))
      (hU : U = ⊤) (g : C(U, V)) (hg : ∀ x : U, (g x).1 = p x.1),
      (spacesEdgeOfHom
        (X := ⟨relativeSingularSet (productOver |K.obj| Y) V,
          relativeSingularSet_kanComplex _ V⟩)
        (Y := ⟨relativeSingularSet (productOver |K.obj| X) U,
          relativeSingularSet_kanComplex _ U⟩)
        (ObjectProperty.homMk (singularPrecomp (T := |K.obj|) g))).edge =
      (spacesEdgeOfHom
        (X := ⟨relativeSingularSet (productOver |K.obj| Y) ⊤,
          relativeSingularSet_kanComplex _ ⊤⟩)
        (Y := ⟨relativeSingularSet (productOver |K.obj| X) ⊤,
          relativeSingularSet_kanComplex _ ⊤⟩)
        (ObjectProperty.homMk (singularPrecomp (T := |K.obj|) (topPreimageMap p)))).edge := by
    rintro V rfl U rfl g hg
    have hgEq : g = topPreimageMap p := by
      ext x
      exact hg x
    rw [hgEq]
  exact hEdgeEq (φY topBY').1 hφTop (preimageOpens p (φY topBY').1) hPreTop
    (openPreimageMap p (φY topBY').1) (fun _ ↦ rfl)

end SheafLift

/-! ### Step 3: Unit square via composite ordinary homotopy-category adjunctions -/

section UnitSquare

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]

omit [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y] in
/-- Composing `constantSections Y K ⊤` with `singularPrecomp (topPreimageMap p)` yields
`constantSections X K ⊤` strictly. -/
private theorem constantSections_comp_singularPrecomp (p : C(X, Y)) (K : SSet.{u}) :
    constantSections (TopCat.of Y) K ⊤ ≫ singularPrecomp (T := |K|) (topPreimageMap p) =
      constantSections (TopCat.of X) K ⊤ := by
  ext n a
  apply Subtype.ext
  ext z
  rfl

private theorem isIso_iff_of_commSq_isIso {C : Type*} [Category C]
    {w x y z : C} {a : w ⟶ x} {b : x ⟶ z} {f : w ⟶ y} {c : y ⟶ z}
    (ha : IsIso a) (hc : IsIso c) (h : a ≫ b = f ≫ c) :
    IsIso f ↔ IsIso b := by
  constructor
  · intro hf
    have : IsIso (a ≫ b) := h ▸ IsIso.comp_isIso' hf hc
    exact IsIso.of_isIso_comp_left a b
  · intro hb
    have : IsIso (f ≫ c) := h.symm ▸ IsIso.comp_isIso' ha hb
    exact IsIso.of_isIso_comp_right f c

/-- Abstract unit-square criterion for a composite adjunction: given adjunctions `adjY : LY ⊣ ΓY`,
`adjP : pL ⊣ pR`, and `adjX : LX ⊣ ΓX` compatible via `eL : LX ≅ LY ⋙ pL` and
`eR : pR ⋙ ΓY ≅ ΓX`, if `b : RY ⟶ pR(RX)` intertwines the mates of isomorphisms `aY : LY(K) ≅ RY`
and `aX : LX(K) ≅ RX`, then for every functor `G` out of `M`, `G(η^p_{LY K})` is an isomorphism
if and only if `G(b)` is an isomorphism. -/
private theorem unit_square_isIso_iff
    {S M N : Type*} [Category S] [Category M] [Category N]
    {LY : S ⥤ M} {ΓY : M ⥤ S} {pL : M ⥤ N} {pR : N ⥤ M} {LX : S ⥤ N} {ΓX : N ⥤ S}
    (adjY : LY ⊣ ΓY) (adjP : pL ⊣ pR) (adjX : LX ⊣ ΓX)
    (eL : LX ≅ LY ⋙ pL) (eR : pR ⋙ ΓY ≅ ΓX)
    (hadjX : ∀ {A : S} {B : N} (f : LX.obj A ⟶ B),
      adjX.homEquiv A B f =
        adjY.homEquiv A (pR.obj B) (adjP.homEquiv (LY.obj A) B (eL.inv.app A ≫ f)) ≫ eR.hom.app B)
    {K : S} {RY : M} {RX : N}
    (aY : LY.obj K ≅ RY) (aX : LX.obj K ≅ RX) (b : RY ⟶ pR.obj RX)
    (hComp : adjY.homEquiv K RY aY.hom ≫ ΓY.map b ≫ eR.hom.app RX = adjX.homEquiv K RX aX.hom)
    {S' : Type*} [Category S'] (G : M ⥤ S') :
    IsIso (G.map (adjP.unit.app (LY.obj K))) ↔ IsIso (G.map b) := by
  have hUnitSq : aY.hom ≫ b = adjP.unit.app (LY.obj K) ≫ pR.map (eL.inv.app K ≫ aX.hom) := by
    apply (adjY.homEquiv K (pR.obj RX)).injective
    apply (cancel_mono (eR.hom.app RX)).1
    rw [Adjunction.homEquiv_naturality_right, Category.assoc, hComp, hadjX aX.hom,
      adjP.homEquiv_unit]
  have hGSq : G.map aY.hom ≫ G.map b =
      G.map (adjP.unit.app (LY.obj K)) ≫ G.map (pR.map (eL.inv.app K ≫ aX.hom)) := by
    rw [← G.map_comp, ← G.map_comp, hUnitSq]
  exact isIso_iff_of_commSq_isIso inferInstance inferInstance hGSq

/-- Transport of `HasSimplicialHomotopyInverse` across strict simplicial isomorphisms. -/
private theorem hasSimplicialHomotopyInverse_iff_of_commSq_iso
    {A B A' B' : SSet.{u}} [A.KanComplex] [B.KanComplex] [A'.KanComplex] [B'.KanComplex]
    {f : A ⟶ B} {f' : A' ⟶ B'} (eA : A ≅ A') (eB : B ≅ B') (h : f ≫ eB.hom = eA.hom ≫ f') :
    HasSimplicialHomotopyInverse f ↔ HasSimplicialHomotopyInverse f' := by
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan f,
    ← isIso_toKanHomotopyCategory_map_iff_of_kan f']
  have hm : toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map eB.hom =
      toKanHomotopyCategory.map eA.hom ≫ toKanHomotopyCategory.map f' := by
    rw [← toKanHomotopyCategory.map_comp, ← toKanHomotopyCategory.map_comp, h]
  have : IsIso (toKanHomotopyCategory.map eA.hom) :=
    (toKanHomotopyCategory.mapIso eA).isIso_hom
  have : IsIso (toKanHomotopyCategory.map eB.hom) :=
    (toKanHomotopyCategory.mapIso eB).isIso_hom
  constructor
  · intro hf
    have : IsIso (toKanHomotopyCategory.map eA.hom ≫ toKanHomotopyCategory.map f') :=
      hm ▸ inferInstance
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map eA.hom) _
  · intro hf'
    have : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map eB.hom) :=
      hm.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map eB.hom)

/-- **Unit edge.** For any geometric morphism `gp : Shv(ULift X) ⟶ Shv(ULift Y)` whose pushforward
is `sheafDirectImage (uliftContinuousMap p) spaces`, any unit transformation `η` of
`gp.inverseImage ⊣ gp.pushforward`, and any Kan complex `K`, there is an edge
`b : R_Y(K) ⟶ p_* R_X(K)` whose sections over every open `Fσ` subset `V ⊆ Y` are the precomposition
`Map_Top(V, |K|) ⟶ Map_Top(p⁻¹ V, |K|)`, and such that for every functor `F : Shv(ULift Y) ⟶ 𝒮` the
image `F(η_{L_Y K})` is an equivalence if and only if `F(b)` is an equivalence. -/
private theorem exists_unitEdge (p : C(X, Y))
    (gp : GeometricMorphism.{u, u + 1}
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}))
    (hp : gp.pushforward = sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u})
    (η : AdjunctionUnitTransformation gp.inverseImage gp.pushforward) (hη : η.IsUnit)
    (K : KanCat.{u}) :
    ∃ b : Edge
        (relativeSingularSheaf (X := TopCat.of Y) (trivialRealizationOver (TopCat.of Y) K.obj))
        (gp.pushforward.app (op ⦋0⦌)
          (relativeSingularSheaf (X := TopCat.of X) (trivialRealizationOver (TopCat.of X) K.obj))),
      (b.map (sheafGlobalSections (ULift.{u + 1} Y) spaces.{u})).edge =
        (spacesEdgeOfHom
          (X := ⟨relativeSingularSet (productOver |K.obj| Y) ⊤,
            relativeSingularSet_kanComplex _ ⊤⟩)
          (Y := ⟨relativeSingularSet (productOver |K.obj| X) ⊤,
            relativeSingularSet_kanComplex _ ⊤⟩)
          (ObjectProperty.homMk (singularPrecomp (T := |K.obj|) (topPreimageMap p)))).edge ∧
      (∀ (W : Opens (ULift.{u + 1} Y)) (hW : W ∈ liftedParacompactOpens (TopCat.of Y)),
        (b.map (sheafEvaluation spaces.{u} W)).edge =
          (spacesEdgeOfHom
            (X := ⟨relativeSingularSet (productOver |K.obj| Y)
                (liftedParacompactOpensIso (TopCat.of Y) ⟨W, hW⟩).1,
              relativeSingularSet_kanComplex _ _⟩)
            (Y := ⟨relativeSingularSet (productOver |K.obj| X)
                (preimageOpens p (liftedParacompactOpensIso (TopCat.of Y) ⟨W, hW⟩).1),
              relativeSingularSet_kanComplex _ _⟩)
            (ObjectProperty.homMk (singularPrecomp (T := |K.obj|)
              (openPreimageMap p (liftedParacompactOpensIso (TopCat.of Y) ⟨W, hW⟩).1)))).edge) ∧
      ∀ F : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶ spaces.{u},
        IsIso (homMk ((η.component
          ((constantSheafFunctor (ULift.{u + 1} Y)).app (op ⦋0⦌) (spaces.ofKan K))).map F)) ↔
          IsIso (homMk (b.map F)) := by
  let p' := uliftContinuousMap.{u, u + 1} p
  let ShvX : SSet.{u + 1} := sheavesOfSpace (ULift.{u + 1} X) spaces.{u}
  let ShvY : SSet.{u + 1} := sheavesOfSpace (ULift.{u + 1} Y) spaces.{u}
  let : ShvX.Quasicategory := inferInstance
  let : ShvY.Quasicategory := inferInstance
  let ΓY := sheafGlobalSections (ULift.{u + 1} Y) spaces.{u}
  let ΓX := sheafGlobalSections (ULift.{u + 1} X) spaces.{u}
  let LY := constantSheafFunctor (ULift.{u + 1} Y)
  have hΓ : gp.pushforward ≫ ΓY = ΓX := by
    rw [hp]
    exact sheafDirectImage_sheafGlobalSections p' spaces.{u}
  -- Obtain the ordinary homotopy-category adjunctions `adjY`, `adjP` (with unit `η`), and `adjX`.
  obtain ⟨adjY⟩ := (constantSheafFunctor_isLeftAdjoint (ULift.{u + 1} Y)).nonempty_adjunction
  obtain ⟨adjP, hadjP⟩ := hη.hasPointwiseCounit.exists_adjunction
  let eL : mapHomotopyCategory (LY ≫ gp.inverseImage) ≅
      mapHomotopyCategory LY ⋙ mapHomotopyCategory gp.inverseImage :=
    mapHomotopyCategoryCompIso LY gp.inverseImage
  let eR : mapHomotopyCategory (gp.pushforward ≫ ΓY) ≅
      mapHomotopyCategory gp.pushforward ⋙ mapHomotopyCategory ΓY :=
    mapHomotopyCategoryCompIso gp.pushforward ΓY
  let adjX : mapHomotopyCategory (LY ≫ gp.inverseImage) ⊣ mapHomotopyCategory ΓX :=
    ((adjY.comp adjP).ofNatIsoLeft eL.symm).ofNatIsoRight
      (eR.symm ≪≫ eqToIso (congrArg mapHomotopyCategory hΓ))
  -- Universal arrows and lifted sheaf precomposition edge `b : R_Y(K) ⟶ gp.pushforward R_X(K)`.
  let RY := relativeSingularSheaf (X := TopCat.of Y) (trivialRealizationOver (TopCat.of Y) K.obj)
  let RX := relativeSingularSheaf (X := TopCat.of X) (trivialRealizationOver (TopCat.of X) K.obj)
  let sY : KanCat.{u} := ⟨relativeSingularSet (productOver |K.obj| Y) ⊤,
    relativeSingularSet_kanComplex _ ⊤⟩
  let sX : KanCat.{u} := ⟨relativeSingularSet (productOver |K.obj| X) ⊤,
    relativeSingularSet_kanComplex _ ⊤⟩
  let fTop : sY ⟶ sX := ObjectProperty.homMk (singularPrecomp (T := |K.obj|) (topPreimageMap p))
  obtain ⟨b0, hb0, hgen0⟩ := exists_sheafPrecompEdge p K
  let b : Edge RY (gp.pushforward.app (op ⦋0⦌) RX) :=
    Edge.mk b0.edge b0.src_eq (b0.tgt_eq.trans (by rw [hp]))
  have hb : (b.map ΓY).edge = (spacesEdgeOfHom fTop).edge := hb0
  let aY := leftAdjointConstantSectionsIso Y adjY K
  let aX := leftAdjointConstantSectionsIso X adjX K
  -- Check that `aY.hom ≫ homMk b` and `η_{L_Y K} ≫ p_*(aX.hom)` have the same `adjY.homEquiv`
  -- transpose, namely `constantSectionsSheafEdge X K` (transported along `hΓ`).
  have hΓRX : ΓY.app (op ⦋0⦌) (gp.pushforward.app (op ⦋0⦌) RX) = ΓX.app (op ⦋0⦌) RX :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hΓ (op ⦋0⦌)) RX
  let eqTarget : HomotopyCategory.mk (ΓY.app (op ⦋0⦌) (gp.pushforward.app (op ⦋0⦌) RX)) ≅
      HomotopyCategory.mk (ΓX.app (op ⦋0⦌) RX) :=
    eqToIso (congrArg HomotopyCategory.mk hΓRX)
  have hCompose :
      homMk (constantSectionsSheafEdge (TopCat.of Y) K) ≫
          homMk (b.map ΓY) ≫ eqTarget.hom =
        homMk (constantSectionsSheafEdge (TopCat.of X) K) := by
    have hCompAux : ∀ {x y z z' : spaces.{u} _⦋0⦌}
        {P Q R : KanCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R)
        (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z')
        (hzz' : z = z')
        (he₁ : e₁.edge = (spacesEdgeOfHom f).edge)
        (he₂ : e₂.edge = (spacesEdgeOfHom g).edge)
        (he₃ : e₃.edge = (spacesEdgeOfHom (f ≫ g)).edge),
        homMk e₁ ≫ homMk e₂ ≫ eqToHom (congrArg HomotopyCategory.mk hzz') = homMk e₃ := by
      intro x y z z' P Q R f g e₁ e₂ e₃ hzz' he₁ he₂ he₃
      subst hzz'
      rw [eqToHom_refl, Category.comp_id]
      obtain rfl : x = spaces.ofKan P := by rw [← e₁.src_eq, he₁, (spacesEdgeOfHom f).src_eq]
      obtain rfl : y = spaces.ofKan Q := by rw [← e₁.tgt_eq, he₁, (spacesEdgeOfHom f).tgt_eq]
      obtain rfl : z = spaces.ofKan R := by rw [← e₂.tgt_eq, he₂, (spacesEdgeOfHom g).tgt_eq]
      obtain rfl : e₁ = spacesEdgeOfHom f := Edge.ext he₁
      obtain rfl : e₂ = spacesEdgeOfHom g := Edge.ext he₂
      obtain rfl : e₃ = spacesEdgeOfHom (f ≫ g) := Edge.ext he₃
      exact (homMk_spacesEdgeOfHom_comp f g).symm
    exact hCompAux
      (P := K)
      (Q := ⟨relativeSingularSet (productOver |K.obj| Y) ⊤, relativeSingularSet_kanComplex _ ⊤⟩)
      (R := ⟨relativeSingularSet (productOver |K.obj| X) ⊤, relativeSingularSet_kanComplex _ ⊤⟩)
      (ObjectProperty.homMk (constantSections (TopCat.of Y) K.obj ⊤))
      (ObjectProperty.homMk (singularPrecomp (T := |K.obj|) (topPreimageMap p)))
      (constantSectionsSheafEdge (TopCat.of Y) K) (b.map ΓY)
      (constantSectionsSheafEdge (TopCat.of X) K) hΓRX
      (constantSectionsSheafEdge_edge (TopCat.of Y) K) hb
      (by
        rw [constantSectionsSheafEdge_edge]
        have hEq :
            (ObjectProperty.homMk (constantSections (TopCat.of Y) K.obj ⊤) :
              K ⟶ ⟨relativeSingularSet (productOver |K.obj| Y) ⊤,
                relativeSingularSet_kanComplex _ ⊤⟩) ≫
            ObjectProperty.homMk (singularPrecomp (T := |K.obj|) (topPreimageMap p)) =
            (ObjectProperty.homMk (constantSections (TopCat.of X) K.obj ⊤) :
              K ⟶ ⟨relativeSingularSet (productOver |K.obj| X) ⊤,
                relativeSingularSet_kanComplex _ ⊤⟩) := by
          apply ObjectProperty.hom_ext
          exact constantSections_comp_singularPrecomp p K.obj
        rw [hEq]
        rfl)
  -- Identify the action of `adjX.homEquiv` with `adjY.homEquiv ∘ adjP.homEquiv` followed by
  -- `eR' := eR.symm ≪≫ eqToIso (congrArg mapHomotopyCategory hΓ)`.
  let eR' : mapHomotopyCategory gp.pushforward ⋙ mapHomotopyCategory ΓY ≅
      mapHomotopyCategory ΓX :=
    eR.symm ≪≫ eqToIso (congrArg mapHomotopyCategory hΓ)
  have hAdjX_homEquiv : ∀ {A : spaces.{u}.HomotopyCategory} {B : ShvX.HomotopyCategory}
      (f : (mapHomotopyCategory (LY ≫ gp.inverseImage)).obj A ⟶ B),
      adjX.homEquiv A B f =
        adjY.homEquiv A ((mapHomotopyCategory gp.pushforward).obj B)
          (adjP.homEquiv ((mapHomotopyCategory LY).obj A) B (eL.inv.app A ≫ f)) ≫
          eR'.hom.app B := by
    intro A B f
    rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_ofNatIsoLeft_apply]
    congr 1
    rw [Adjunction.comp_homEquiv]
    rfl
  have heR'_app : eR'.hom.app (HomotopyCategory.mk RX) = eqTarget.hom := by
    have hEqToIso_app :
        (eqToIso (congrArg mapHomotopyCategory hΓ)).hom.app (HomotopyCategory.mk RX) =
          eqTarget.hom := by
      have aux : ∀ {F₁ F₂ : ShvX ⟶ spaces.{u}} (h : F₁ = F₂) (z : ShvX _⦋0⦌),
          (eqToIso (congrArg mapHomotopyCategory h)).hom.app (HomotopyCategory.mk z) =
            eqToHom (congrArg HomotopyCategory.mk
              (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) z)) := by
        rintro F₁ _ rfl z
        simp
      exact aux hΓ RX
    dsimp only [eR', Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    have heR : eR.inv.app (HomotopyCategory.mk RX) = 𝟙 _ := rfl
    rw [heR, Category.id_comp, hEqToIso_app]
  have hComp' :
      adjY.homEquiv (HomotopyCategory.mk (spaces.ofKan K)) (HomotopyCategory.mk RY) aY.hom ≫
          (mapHomotopyCategory ΓY).map (homMk b) ≫ eR'.hom.app (HomotopyCategory.mk RX) =
        adjX.homEquiv (HomotopyCategory.mk (spaces.ofKan K)) (HomotopyCategory.mk RX) aX.hom := by
    rw [leftAdjointConstantSectionsIso_spec Y adjY K,
      leftAdjointConstantSectionsIso_spec X adjX K, heR'_app]
    exact hCompose
  have hUnitEq : adjP.unit.app ((mapHomotopyCategory LY).obj
      (HomotopyCategory.mk (spaces.ofKan K))) =
      homMk (η.component (LY.app (op ⦋0⦌) (spaces.ofKan K))) :=
    hadjP (LY.app (op ⦋0⦌) (spaces.ofKan K))
  refine ⟨b, hb, fun W hW ↦ hgen0 W hW, fun F ↦ ?_⟩
  have hAbs := unit_square_isIso_iff adjY adjP adjX eL eR' hAdjX_homEquiv
    (K := HomotopyCategory.mk (spaces.ofKan K))
    (RY := HomotopyCategory.mk RY)
    (RX := HomotopyCategory.mk RX)
    aY aX (homMk b) hComp' (mapHomotopyCategory F)
  rw [hUnitEq] at hAbs
  exact hAbs

/-- **Pointwise shape-map criterion.** For any geometric morphism `gp : Shv(ULift X) ⟶ Shv(ULift Y)`
whose pushforward is `sheafDirectImage (uliftContinuousMap p) spaces`, any unit transformation `η`
of `gp.inverseImage ⊣ gp.pushforward`, and any Kan complex `K`, the global-sections image
`Γ_Y(η_{L_Y K})` is an equivalence in `𝒮` if and only if `ShapeMappingTests.pre p` has a
simplicial homotopy inverse at target `|K|`. -/
private theorem isIso_unit_globalSections_iff (p : C(X, Y))
    (gp : GeometricMorphism.{u, u + 1}
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}))
    (hp : gp.pushforward = sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u})
    (η : AdjunctionUnitTransformation gp.inverseImage gp.pushforward) (hη : η.IsUnit)
    (K : KanCat.{u}) :
    IsIso (homMk ((η.component
      ((constantSheafFunctor (ULift.{u + 1} Y)).app (op ⦋0⦌) (spaces.ofKan K))).map
        (sheafGlobalSections (ULift.{u + 1} Y) spaces.{u}))) ↔
      HasSimplicialHomotopyInverse (ShapeMappingTests.pre (T := |K.obj|) p) := by
  let ΓY := sheafGlobalSections (ULift.{u + 1} Y) spaces.{u}
  let sY : KanCat.{u} := ⟨relativeSingularSet (productOver |K.obj| Y) ⊤,
    relativeSingularSet_kanComplex _ ⊤⟩
  let sX : KanCat.{u} := ⟨relativeSingularSet (productOver |K.obj| X) ⊤,
    relativeSingularSet_kanComplex _ ⊤⟩
  let fTop : sY ⟶ sX := ObjectProperty.homMk (singularPrecomp (T := |K.obj|) (topPreimageMap p))
  obtain ⟨b, hb, -, hF⟩ := exists_unitEdge p gp hp η hη K
  -- Identify `IsIso (homMk (b.map ΓY))` with `HasSimplicialHomotopyInverse (pre p)`.
  have hTopIso : IsIso (homMk (b.map ΓY)) ↔ HasSimplicialHomotopyInverse fTop.hom := by
    constructor
    · intro hIso
      exact hasSimplicialHomotopyInverse_of_isIso_homMk fTop
        (isIso_homMk_of_edge_eq (b.map ΓY) (spacesEdgeOfHom fTop) hb hIso)
    · intro hInv
      exact isIso_homMk_of_edge_eq (spacesEdgeOfHom fTop) (b.map ΓY) hb.symm
        (isIso_homMk_spacesEdgeOfHom fTop hInv)
  have : (relativeSingularSet (productOver |K.obj| Y) ⊤).KanComplex :=
    relativeSingularSet_kanComplex _ ⊤
  have : (relativeSingularSet (productOver |K.obj| X) ⊤).KanComplex :=
    relativeSingularSet_kanComplex _ ⊤
  have : (ShapeMappingTests.family Y |K.obj|).KanComplex := family_kanComplex Y |K.obj|
  have : (ShapeMappingTests.family X |K.obj|).KanComplex := family_kanComplex X |K.obj|
  exact (hF ΓY).trans (hTopIso.trans
    (hasSimplicialHomotopyInverse_iff_of_commSq_iso
      (topSectionIso Y |K.obj|) (topSectionIso X |K.obj|) (topSectionIso_pre p)))

/-- **Sections of the unit over an open subset.** Let `p : X → Y` be a continuous map of
paracompact Hausdorff spaces, let `gp` be a geometric morphism with pushforward
`sheafDirectImage (uliftContinuousMap p) spaces`, let `η` be a unit transformation of
`gp.inverseImage ⊣ gp.pushforward`, and let `K` be a Kan complex. For every open `Fσ` subset
`V ⊆ Y`, the unit `η_{L_Y K}` is an equivalence on sections over `V` if and only if the
precomposition `Map_Top(V, |K|) ⟶ Map_Top(p⁻¹ V, |K|)` along `p⁻¹ V ⟶ V` admits a simplicial
homotopy inverse. For `V = Y` this is the pointwise criterion behind HTT Proposition 7.1.6.8; the
general case applies it to the restriction of `p` over `V`. -/
theorem isIso_unit_sheafEvaluation_iff (p : C(X, Y))
    (gp : GeometricMorphism.{u, u + 1}
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}))
    (hp : gp.pushforward = sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u})
    (η : AdjunctionUnitTransformation gp.inverseImage gp.pushforward) (hη : η.IsUnit)
    (K : KanCat.{u}) (V : Opens Y) (hV : (V : Set Y) ∈ paracompactOpenBasis Y) :
    IsIso (homMk ((η.component
      ((constantSheafFunctor (ULift.{u + 1} Y)).app (op ⦋0⦌) (spaces.ofKan K))).map
        (sheafEvaluation spaces.{u}
          (⟨ULift.down ⁻¹' V, V.isOpen.preimage continuous_uliftDown⟩ :
            Opens (ULift.{u + 1} Y))))) ↔
      HasSimplicialHomotopyInverse (ShapeMappingTests.pre (T := |K.obj|) (p.restrictPreimage V)) := by
  let W : Opens (ULift.{u + 1} Y) := ⟨ULift.down ⁻¹' V, V.isOpen.preimage continuous_uliftDown⟩
  have hW : W ∈ liftedParacompactOpens (TopCat.of Y) := hV
  let V' : Opens (TopCat.of Y) := (liftedParacompactOpensIso (TopCat.of Y) ⟨W, hW⟩).1
  let sY : KanCat.{u} := ⟨relativeSingularSet (productOver |K.obj| Y) V',
    relativeSingularSet_kanComplex _ _⟩
  let sX : KanCat.{u} := ⟨relativeSingularSet (productOver |K.obj| X) (preimageOpens p V'),
    relativeSingularSet_kanComplex _ _⟩
  let fV : sY ⟶ sX :=
    ObjectProperty.homMk (singularPrecomp (T := |K.obj|) (openPreimageMap p V'))
  obtain ⟨b, -, hgen, hF⟩ := exists_unitEdge p gp hp η hη K
  have hb := hgen W hW
  have hVIso : IsIso (homMk (b.map (sheafEvaluation spaces.{u} W))) ↔
      HasSimplicialHomotopyInverse fV.hom := by
    constructor
    · intro hIso
      exact hasSimplicialHomotopyInverse_of_isIso_homMk fV
        (isIso_homMk_of_edge_eq _ (spacesEdgeOfHom fV) hb hIso)
    · intro hInv
      exact isIso_homMk_of_edge_eq (spacesEdgeOfHom fV) _ hb.symm
        (isIso_homMk_spacesEdgeOfHom fV hInv)
  have : (relativeSingularSet (productOver |K.obj| Y) V').KanComplex :=
    relativeSingularSet_kanComplex _ _
  have : (relativeSingularSet (productOver |K.obj| X) (preimageOpens p V')).KanComplex :=
    relativeSingularSet_kanComplex _ _
  have : (ShapeMappingTests.family V' |K.obj|).KanComplex := family_kanComplex _ _
  have : (ShapeMappingTests.family (preimageOpens p V') |K.obj|).KanComplex :=
    family_kanComplex _ _
  have : (ShapeMappingTests.family V |K.obj|).KanComplex := family_kanComplex _ _
  have : (ShapeMappingTests.family (p ⁻¹' V) |K.obj|).KanComplex := family_kanComplex _ _
  exact (hF _).trans (hVIso.trans
    (hasSimplicialHomotopyInverse_iff_of_commSq_iso
      (ShapeMappingTests.sectionIso V') (ShapeMappingTests.sectionIso (preimageOpens p V'))
      (ShapeMappingTests.sectionIso_pre (openPreimageMap p V'))))

end UnitSquare

/-! ### Step 4: HTT Proposition 7.1.6.8 -/

section MainTheorem

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]

/-- **HTT Proposition 7.1.6.8.** Let `p : X → Y` be a continuous map of paracompact Hausdorff
topological spaces, let `gp : Shv(ULift X) ⟶ Shv(ULift Y)` be a geometric morphism whose
pushforward is `sheafDirectImage (uliftContinuousMap p) spaces`, and let `q : Shv(ULift Y) ⟶ 𝒮`
be any geometric morphism to spaces. Then `gp` is a shape equivalence if and only if, for every Kan
complex `K`, the induced precomposition map `Map_Top(Y, |K|) ⟶ Map_Top(X, |K|)`
(`ShapeMappingTests.pre p`) admits a simplicial homotopy inverse. -/
theorem isShapeEquivalence_iff_forall_hasSimplicialHomotopyInverse (p : C(X, Y))
    (gp : GeometricMorphism.{u, u + 1}
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}))
    (hp : gp.pushforward = sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u})
    (q : GeometricMorphism.{u, u + 1}
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) spaces.{u}) :
    IsShapeEquivalence gp q ↔
      ∀ (K : SSet.{u}) [K.KanComplex],
        HasSimplicialHomotopyInverse (ShapeMappingTests.pre (T := |K|) p) := by
  let qY := globalSectionsMorphism (ULift.{u + 1} Y)
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 gp.adjunction
  obtain ⟨e, he, hEval⟩ := exists_shapeClass_eq_homMk gp qY η hη
  rw [isShapeEquivalence_iff gp q qY (gp.comp qY), isIso_shapeMap_iff gp qY (gp.comp qY),
    ← he, LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
  constructor
  · intro h K _
    let K' : KanCat.{u} := ⟨K, inferInstance⟩
    have hK := h (spaces.ofKan K')
    have hUnit : IsIso (homMk ((η.component
        ((constantSheafFunctor (ULift.{u + 1} Y)).app (op ⦋0⦌) (spaces.ofKan K'))).map
          (sheafGlobalSections (ULift.{u + 1} Y) spaces.{u}))) :=
      isIso_homMk_of_edge_eq _ _ (hEval (spaces.ofKan K')) hK
    exact (isIso_unit_globalSections_iff p gp hp η hη K').1 hUnit
  · intro h K0
    obtain ⟨K, rfl⟩ := spaces.vertexEquiv.symm.surjective K0
    let : K.obj.KanComplex := K.property
    have hUnit := (isIso_unit_globalSections_iff p gp hp η hη K).2 (h K.obj)
    exact isIso_homMk_of_edge_eq _ _ (hEval (spaces.ofKan K)).symm hUnit

/-- **HTT Proposition 7.1.6.8** for `sheafGeometricMorphism (uliftContinuousMap p)`. -/
theorem isShapeEquivalence_sheafGeometricMorphism_iff (p : C(X, Y)) :
    IsShapeEquivalence (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))
      (globalSectionsMorphism (ULift.{u + 1} Y)) ↔
      ∀ (K : SSet.{u}) [K.KanComplex],
        HasSimplicialHomotopyInverse (ShapeMappingTests.pre (T := |K|) p) :=
  isShapeEquivalence_iff_forall_hasSimplicialHomotopyInverse p _ rfl _

/-- **HTT Proposition 7.1.6.8** for `geometricMorphismOfContinuousMap (uliftContinuousMap p)`. -/
theorem isShapeEquivalence_geometricMorphismOfContinuousMap_iff (p : C(X, Y)) :
    IsShapeEquivalence (geometricMorphismOfContinuousMap (uliftContinuousMap.{u, u + 1} p))
      (globalSectionsMorphism (ULift.{u + 1} Y)) ↔
      ∀ (K : SSet.{u}) [K.KanComplex],
        HasSimplicialHomotopyInverse (ShapeMappingTests.pre (T := |K|) p) :=
  isShapeEquivalence_iff_forall_hasSimplicialHomotopyInverse p _ rfl _

/-- **HTT Proposition 7.1.6.8** stated in terms of `simplicialGeometricWeakEquivalences`. -/
theorem isShapeEquivalence_sheafGeometricMorphism_iff_weakEquivalences (p : C(X, Y)) :
    IsShapeEquivalence (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))
      (globalSectionsMorphism (ULift.{u + 1} Y)) ↔
      ∀ (K : SSet.{u}) [K.KanComplex],
        simplicialGeometricWeakEquivalences (ShapeMappingTests.pre (T := |K|) p) := by
  rw [isShapeEquivalence_sheafGeometricMorphism_iff p]
  exact forall₂_congr fun K _ ↦
    (simplicialGeometricWeakEquivalences_pre_iff_hasSimplicialHomotopyInverse p).symm

/-- Any homotopy equivalence between paracompact Hausdorff spaces induces a shape equivalence. -/
theorem isShapeEquivalence_sheafGeometricMorphism_of_homotopyEquiv
    (e : ContinuousMap.HomotopyEquiv X Y) :
    IsShapeEquivalence (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} e.toFun))
      (globalSectionsMorphism (ULift.{u + 1} Y)) :=
  (isShapeEquivalence_sheafGeometricMorphism_iff e.toFun).2 fun _ _ ↦
    hasSimplicialHomotopyInverse_pre_of_homotopyEquiv e

/-- A shape equivalence between paracompact Hausdorff spaces induces a bijection on
`π₀ (Map_Top(Y, |K|)) → π₀ (Map_Top(X, |K|))` for every Kan complex `K`. -/
theorem bijective_mapπ₀_pre_of_isShapeEquivalence (p : C(X, Y))
    (hp : IsShapeEquivalence (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))
      (globalSectionsMorphism (ULift.{u + 1} Y)))
    (K : SSet.{u}) [K.KanComplex] :
    Function.Bijective (SSet.mapπ₀ (ShapeMappingTests.pre (T := |K|) p)) :=
  bijective_mapπ₀_of_hasSimplicialHomotopyInverse
    ((isShapeEquivalence_sheafGeometricMorphism_iff p).1 hp K)

end MainTheorem

end

end HigherToposTheory.ToposShape
