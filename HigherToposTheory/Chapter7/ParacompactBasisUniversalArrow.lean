module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
public import HigherToposTheory.Chapter7.CoherentGlobalSections
public import HigherToposTheory.Chapter7.DirectImageSheaves
public import HigherToposTheory.Chapter7.ConstantRealizationProduct
public import HigherToposTheory.Chapter7.RelativeSheafificationMappingSpace
public import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
public import HigherToposTheory.Chapter7.StrictPresheafMappingComparison
public import Mathlib.Topology.Homotopy.Basic

import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionOppositeInterval
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import HigherToposTheory.Chapter5.ConsecutiveCocartesianLifts
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter7.BasisSheaves
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter7.SpacesPointClasses
import HigherToposTheory.Chapter7.StrictSheafPresentations
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.StrictArrowDiagrams
import all HigherToposTheory.Chapter7.BasisSheaves
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf
import all HigherToposTheory.Chapter7.StrictPresheafMappingComparison
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import Mathlib.Topology.UnitInterval

/-!
# The basis universal arrow for constant presheaves on a paracompact space

Let `X` be a paracompact Hausdorff space, `B` its basis of open `Fσ` subsets and `K` a Kan complex.
Combining [HTT Theorem 7.1.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=720)
(relative sheafification), [HTT Proposition 7.1.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=722)
(base change for the constant presheaf) and the strict-to-∞-categorical mapping comparison, the
relative singular presheaf of `X × |K| ⟶ X` receives an edge from `K` (evaluated at `X`) which is a
universal arrow against evaluation at the top element for every strict Kan sheaf on `B`. This is
the main input of HTT §7.1.5 for Theorem 7.1.0.1.

## Main result

- `exists_basis_universalArrow_of_kan`.
-/

public section

open CategoryTheory Convexity EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet TopologicalSpace
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.SpacesOverBaseModel
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse rightMappingSpaceMap_comp rightMappingSpacePostcompose
    toKanHomotopyCategory quasicategory_op)
open scoped Simplicial unitInterval SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false


section BasisUniversalArrow

/-- If `e : Edge x y` is an equivalence in a quasicategory `C`, postcomposition with `opEdge e`
on right mapping spaces in `C.op` is an isomorphism in `toKanHomotopyCategory`. -/
private theorem isIso_rightMappingSpacePostcompose_opEdge_of_isIso {C : SSet.{u}}
    [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (he : IsIso (HomotopyCategory.homMk e))
    (z : C.op _⦋0⦌) :
    letI : C.op.Quasicategory := quasicategory_op
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose z (opEdge e))) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [← isIso_geometricMap_iff]
  let z₀ : C _⦋0⦌ := opObjEquiv z
  have hz : z = opObjEquiv.symm z₀ := (Equiv.symm_apply_apply _ z).symm
  rw [hz]
  have heEnr : IsIso (eEdge e) := (isIso_eEdge_iff e).2 he
  have hPre : IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
      (SimplicialMap.homotopyEnrichmentVertex C z₀)) := by
    change IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory.{u} (eEdge e) _)
    exact ⟨eHomWhiskerRight _ (inv (eEdge e)) _,
      by rw [← eHomWhiskerRight_comp, IsIso.inv_hom_id, eHomWhiskerRight_id],
      by rw [← eHomWhiskerRight_comp, IsIso.hom_inv_id, eHomWhiskerRight_id]⟩
  have h1 := rightMappingSpaceHomotopyIso_postcompose (opObjEquiv.symm z₀) (opEdge e)
  have h2 := geometricHomOppositeIso_postcompose (a := x) (b := y) (c := z₀)
    (homotopyEnrichmentEdge (opEdge e))
  rw [geometricHomOppositeIso_edge] at h2
  have hcomp : toSimplicialGeometricHomotopyCategory.map
        (rightMappingSpacePostcompose (opObjEquiv.symm z₀) (opEdge e)) ≫
      (rightMappingSpaceHomotopyIso (opObjEquiv.symm z₀) (opObjEquiv.symm x)).hom ≫
        (geometricHomOppositeIso x z₀).hom =
      (rightMappingSpaceHomotopyIso (opObjEquiv.symm z₀) (opObjEquiv.symm y)).hom ≫
        (geometricHomOppositeIso y z₀).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e)
          (SimplicialMap.homotopyEnrichmentVertex C z₀) := by
    rw [← Category.assoc, h1, Category.assoc, h2]
  have : IsIso (toSimplicialGeometricHomotopyCategory.map
        (rightMappingSpacePostcompose (opObjEquiv.symm z₀) (opEdge e)) ≫
      (rightMappingSpaceHomotopyIso (opObjEquiv.symm z₀) (opObjEquiv.symm x)).hom ≫
        (geometricHomOppositeIso x z₀).hom) := by
    rw [hcomp]; infer_instance
  exact IsIso.of_isIso_comp_right _
    ((rightMappingSpaceHomotopyIso (opObjEquiv.symm z₀) (opObjEquiv.symm x)).hom ≫
      (geometricHomOppositeIso x z₀).hom)

/-- Evaluating `strictPresheafArrowEdge hF hH α` at any vertex `s` yields an edge in `spaces.{u}`
whose underlying Kan map is `α.app c`. -/
private theorem strictPresheafArrowEdge_evalAtVertex_edge {P : Type u} [PartialOrder P]
    {F H : Pᵒᵖ ⥤ SSet.{u}} (hF : ∀ c, (F.obj c).KanComplex) (hH : ∀ c, (H.obj c).KanComplex)
    (α : F ⟶ H) (s : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op) _⦋0⦌) :
    let c : Pᵒᵖ := (nerveEquiv (((uliftNerveOpPosetIso P).hom.app (Opposite.op ⦋0⦌) s).down))
    ((strictPresheafArrowEdge hF hH α).map (evalAtVertex s spaces.{u})).edge =
      (spacesEdgeOfHom (X := (strictKanDiagram F hF).obj c) (Y := (strictKanDiagram H hH).obj c)
        (ObjectProperty.homMk (α.app c))).edge := by
  intro c
  let S := (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op
  have hEdge : SSet.yonedaEquiv.symm
      (((strictPresheafArrowEdge hF hH α).map (evalAtVertex s spaces.{u})).edge) =
      lift (SSet.const s) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        uncurry (strictPresheafArrowDiagram hF hH α) := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    have h1 : SSet.yonedaEquiv.symm (strictPresheafArrowEdge hF hH α).edge =
        strictPresheafArrowDiagram hF hH α := Equiv.symm_apply_apply _ _
    rw [h1, comp_evalAtVertex]
  apply SSet.yonedaEquiv.symm.injective
  rw [hEdge]
  dsimp only [strictPresheafArrowDiagram, strictKanArrowDiagram]
  rw [uncurry_curry]
  change (lift (SSet.const s) (𝟙 Δ[1]) ≫
      ((uliftNerveOpPosetIso P).hom ▷ Δ[1]) ≫
      (nerveProdIntervalIso Pᵒᵖ).hom) ≫
    strictKanDiagramNerve (strictArrowDiagram α) _ = _
  let m : ((c, ULift.up (0 : Fin 2)) : Pᵒᵖ × ULift.{u} (Fin 2)) ⟶ (c, ULift.up (1 : Fin 2)) :=
    (𝟙 c, homOfLE (ULift.up_le.2 (show (0 : Fin 2) ≤ 1 by decide)))
  have : Quiver.IsThin (Pᵒᵖ × ULift.{u} (Fin 2)) := fun _ _ ↦
    ⟨fun f g ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have hMap : (lift (SSet.const s) (𝟙 Δ[1]) ≫
      ((uliftNerveOpPosetIso P).hom ▷ Δ[1]) ≫ (nerveProdIntervalIso Pᵒᵖ).hom) =
      SSet.yonedaEquiv.symm (ULift.up (ComposableArrows.mk₁ m)) := by
    apply uliftNerve_hom_ext
    intro v
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    apply ULift.ext
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    subst hi
    fin_cases j <;> rfl
  rw [hMap]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change (strictKanDiagramNerve (strictArrowDiagram α) _).app (Opposite.op ⦋1⦌)
      (ULift.up (ComposableArrows.mk₁ m)) = _
  change (ordinaryToSimplicialNerve KanCat.{u}).app (Opposite.op ⦋1⦌)
      (ComposableArrows.mk₁ m ⋙ strictKanDiagram (strictArrowDiagram α) _) = _
  congr 1
  refine ComposableArrows.ext₁ rfl rfl ?_
  apply ObjectProperty.hom_ext
  change eqToHom _ ≫ F.map (𝟙 c) ≫ α.app c ≫ eqToHom _ = 𝟙 _ ≫ α.app c ≫ 𝟙 _
  simp [F.map_id]

/-- An objectwise weak equivalence between objectwise Kan presheaves induces an equivalence in
`Fun(ULift (nerve P).op, spaces.{u})`. -/
private theorem isIso_homMk_strictPresheafArrowEdge {P : Type u} [PartialOrder P]
    {F H : Pᵒᵖ ⥤ SSet.{u}} (hF : ∀ c, (F.obj c).KanComplex) (hH : ∀ c, (H.obj c).KanComplex)
    (α : F ⟶ H) (hα : ∀ c, simplicialGeometricWeakEquivalences (α.app c)) :
    letI : ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op)).obj spaces.{u}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    IsIso (HomotopyCategory.homMk (strictPresheafArrowEdge hF hH α)) := by
  let : ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2 fun s ↦ ?_
  let c : Pᵒᵖ := nerveEquiv (((uliftNerveOpPosetIso P).hom.app (op ⦋0⦌) s).down)
  let : (F.obj c).KanComplex := hF c
  let : (H.obj c).KanComplex := hH c
  have hInv : HasSimplicialHomotopyInverse (α.app c) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan (α.app c)).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map (α.app c)).1 (hα c))
  have hSp : IsIso (HomotopyCategory.homMk
      (spacesEdgeOfHom (X := (strictKanDiagram F hF).obj c) (Y := (strictKanDiagram H hH).obj c)
        (ObjectProperty.homMk (α.app c)))) :=
    isIso_homMk_spacesEdgeOfHom _ hInv
  exact isIso_homMk_of_edge_eq _ _ (strictPresheafArrowEdge_evalAtVertex_edge hF hH α s).symm hSp

/-- Transport of the universal-arrow comparison along an equality of source objects. -/
private theorem isIso_universalMappingMap_of_source_eq {C D : SSet.{u}} [C.Quasicategory]
    (g : D ⟶ C) {x x' : C _⦋0⦌} (h : x' = x) (y z : D _⦋0⦌)
    (u : Edge x' (g.app (op ⦋0⦌) y)) (u' : Edge x (g.app (op ⦋0⦌) y)) (hu : u.edge = u'.edge)
    (hiso : letI : C.op.Quasicategory := quasicategory_op
      IsIso (toKanHomotopyCategory.map (UniversalMappingMap g x' y z u))) :
    letI : C.op.Quasicategory := quasicategory_op
    IsIso (toKanHomotopyCategory.map (UniversalMappingMap g x y z u')) := by
  subst h
  obtain rfl := Edge.ext hu
  exact hiso

/-- If two composable edges of `spaces` are given by maps `f` and `g` of Kan complexes, every edge
which has the underlying simplex of a composite is homotopic to the edge of `f ≫ g`. -/
private theorem exists_edge_eq_spacesEdgeOfHom_comp {P Q R : KanCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R)
    {x x' y z : spaces.{u} _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (h : Edge.CompStruct a b c) (ha : a.edge = (spacesEdgeOfHom f).edge)
    (hb : b.edge = (spacesEdgeOfHom g).edge) (u : Edge x' z) (hu : u.edge = c.edge) :
    ∃ v : Edge x' z, v.edge = (spacesEdgeOfHom (f ≫ g)).edge ∧
      HomotopyCategory.homMk u = HomotopyCategory.homMk v := by
  obtain rfl : x' = x := by rw [← u.src_eq, hu, c.src_eq]
  obtain rfl : u = c := Edge.ext hu
  obtain rfl : x' = spaces.ofKan P := by rw [← a.src_eq, ha, (spacesEdgeOfHom f).src_eq]
  obtain rfl : y = spaces.ofKan Q := by rw [← a.tgt_eq, ha, (spacesEdgeOfHom f).tgt_eq]
  obtain rfl : z = spaces.ofKan R := by rw [← b.tgt_eq, hb, (spacesEdgeOfHom g).tgt_eq]
  obtain rfl := Edge.ext ha
  obtain rfl := Edge.ext hb
  exact ⟨spacesEdgeOfHom (f ≫ g), rfl,
    (HomotopyCategory.homMk_comp_homMk h).symm.trans (homMk_spacesEdgeOfHom_comp f g).symm⟩

/-- The edge of `spaces` given by the map `constantSections X K ⊤` from `K` to the space of global
sections of `X × |K| ⟶ X`. -/
@[expose] def constantSectionsEdge (X : TopCat.{u}) (K : KanCat.{u}) :
    Edge (spaces.ofKan K) (spaces.ofKan ⟨relativeSingularSet (trivialRealizationOver X K.obj) ⊤,
      relativeSingularSet_kanComplex _ ⊤⟩) :=
  spacesEdgeOfHom (X := K) (Y := ⟨relativeSingularSet (trivialRealizationOver X K.obj) ⊤,
    relativeSingularSet_kanComplex _ ⊤⟩) (ObjectProperty.homMk (constantSections X K.obj ⊤))

/-- For a paracompact Hausdorff space `X` and a Kan complex `K`, there exists a morphism
`u_K : K ⟶ Sing_X(⊤, X × |K|)` in `spaces.{u}` which satisfies the universal-arrow condition
against `evalAtVertex (posetOpTopVertex (paracompactOpens X)) spaces.{u}` for EVERY strict Kan
basis sheaf on `paracompactOpens X`. -/
theorem exists_basis_universalArrow_of_kan {X : TopCat.{u}}
    [T2Space X] [ParacompactSpace X] (K : KanCat.{u}) :
    let B := paracompactOpens X
    let S := (SSet.uliftFunctor.{u + 1, u}).obj (nerve B).op
    let pK := trivialRealizationOver X K.obj
    let RK := relativeSingularBasisPresheaf B pK
    let vRK := functionSpaceVertexEquiv S spaces.{u}
      ((uliftNerveOpPosetIso B).hom ≫ strictKanDiagramNerve RK (relativeSingularBasisPresheaf_kan pK))
    let evTop := evalAtVertex (posetOpTopVertex B) spaces.{u}
    ∃ u : Edge (spaces.ofKan K) (evTop.app (op ⦋0⦌) vRK),
      u.edge = (constantSectionsEdge X K).edge ∧
      ∀ (G : Bᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex),
        IsBasisSheaf (liftedParacompactOpens X)
          (strictPresheafDiagram (liftedParacompactOpensIso X) G hG) →
        letI : spaces.{u}.op.Quasicategory := quasicategory_op
        let vG := functionSpaceVertexEquiv S spaces.{u}
          ((uliftNerveOpPosetIso B).hom ≫ strictKanDiagramNerve G hG)
        IsIso (toKanHomotopyCategory.map (UniversalMappingMap evTop (spaces.ofKan K) vRK vG u)) := by
  intro B S pK RK vRK evTop
  let _ := projectiveKanQuillenModelCategory Bᵒᵖ
  let _ := spacesOverBaseModelCategory X B
  let : ((ihom S).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom S).obj spaces.{u}).op.Quasicategory := quasicategory_op
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let FK := constantBasisPresheaf X K.obj
  have hFK_cof : IsCofibrant FK := isCofibrant_constantBasisPresheaf X K.obj
  have hFK_kan : ∀ c : Bᵒᵖ, (FK.obj c).KanComplex := fun _ ↦ K.property
  -- Step 1: Cofibrant relative sheafification `FK ⟶ Q ⟶ Sing_X(|FK|_X)`.
  obtain ⟨Q, hQ_cof, q, u0, hq_weq, hu0q⟩ := exists_cofibrant_relativeSheafification FK hFK_cof
  -- Step 2: Compose `q` with `Sing_X(|FK|_X ⟶ X × |K|)` (weak equivalence by HTT Prop 7.1.5.1).
  have hBC : WeakEquivalence (constantRealizationToProduct X K.obj) :=
    constantRealizationToProduct_weakEquivalence K.obj
  let w : relativeSingularBasisPresheaf B (RelativeRealization.obj FK) ⟶ RK :=
    Functor.whiskerLeft (RelativeRealization.inclusion B).op
      ((relativeSingularPresheafFunctor X).map (constantRealizationToProduct X K.obj))
  have hw_weq : ∀ U : Bᵒᵖ, simplicialGeometricWeakEquivalences (w.app U) := by
    have h := (weakEquivalence_iff _).1 hBC
    rw [spacesOverBaseModelCategory_weakEquivalences] at h
    exact fun U ↦ h U.unop
  -- Step 3: Factor `q ≫ w : Q ⟶ RK` as cofibration `i : Q ⟶ Q'` + trivial fibration `r : Q' ⟶ RK`.
  let fac := factorizationData (cofibrations (Bᵒᵖ ⥤ SSet.{u}))
    (trivialFibrations (Bᵒᵖ ⥤ SSet.{u})) (q ≫ w)
  let Q' := fac.Z
  let i : Q ⟶ Q' := fac.i
  let r : Q' ⟶ RK := fac.p
  have hi_cof : Cofibration i := (cofibration_iff _).2 fac.hi
  have : IsCofibrant Q := hQ_cof
  have hQ'_cof : IsCofibrant Q' := isCofibrant_of_cofibration i
  have hr_weq : ∀ U : Bᵒᵖ, simplicialGeometricWeakEquivalences (r.app U) := by
    have h := fac.hp.2
    rwa [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  have hi_weq : ∀ U : Bᵒᵖ, simplicialGeometricWeakEquivalences (i.app U) := fun U ↦ by
    have hqw : simplicialGeometricWeakEquivalences ((q ≫ w).app U) :=
      simplicialGeometricWeakEquivalences.comp_mem _ _ (hq_weq U) (hw_weq U)
    rw [← fac.fac] at hqw
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ (hr_weq U) hqw
  have hQ'_kan : ∀ U : Bᵒᵖ, (Q'.obj U).KanComplex := fun U ↦ by
    have h := fac.hp.1
    rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp] at h
    have : Fibration (r.app U) := (SSet.modelCategoryQuillen.fibration_iff _).2 (h U)
    have : (RK.obj U).KanComplex := relativeSingularBasisPresheaf_kan pK U
    exact isFibrant_of_fibration (r.app U)
  -- Step 4: Compose edges `FK → Q' → RK` in `Fun(S, spaces)` by filling an inner horn `Λ[2, 1]`.
  let e1 := strictPresheafArrowEdge hFK_kan hQ'_kan (u0 ≫ i)
  let e2 := strictPresheafArrowEdge hQ'_kan (relativeSingularBasisPresheaf_kan pK) r
  let e3 := e1.comp e2
  have hComp123 : Edge.CompStruct e1 e2 e3 := Edge.compStruct e1 e2
  -- Step 5: Identify the source of `e3` with the constant diagram `SSet.const (spaces.ofKan K)`.
  have hConstDiag : (uliftNerveOpPosetIso B).hom ≫ strictKanDiagramNerve FK hFK_kan =
      SSet.const (spaces.ofKan K) := by
    apply SSet.hom_ext; intro n
    apply ConcreteCategory.hom_ext; intro x
    change (ordinaryToSimplicialNerve KanCat.{u}).app n _ = _
    have h1 : (SSet.const (spaces.ofKan K) : S ⟶ spaces.{u}).app n x =
        (ordinaryToSimplicialNerve KanCat.{u}).app n
          ((Functor.const _).obj K) := by
      have hc : (SSet.const (spaces.ofKan K) : S ⟶ spaces.{u}) =
          SSet.const (ComposableArrows.mk₀ K) ≫ ordinaryToSimplicialNerve KanCat.{u} := by
        rw [SSet.const_comp]
        congr 1
        apply spaces.vertexEquiv.injective
        rfl
      rw [hc]
      rfl
    rw [h1]
    congr 1
  have hvFK_eq : functionSpaceVertexEquiv S spaces.{u}
      ((uliftNerveOpPosetIso B).hom ≫ strictKanDiagramNerve FK hFK_kan) =
      functionSpaceVertexEquiv S spaces.{u} (SSet.const (spaces.ofKan K)) :=
    congrArg (functionSpaceVertexEquiv S spaces.{u}) hConstDiag
  have hev_const : evTop.app (op ⦋0⦌) (functionSpaceVertexEquiv S spaces.{u}
      (SSet.const (spaces.ofKan K))) = spaces.ofKan K := by
    change ((SSet.const (spaces.ofKan K) : S ⟶ spaces.{u})).app (op ⦋0⦌) (posetOpTopVertex B) = _
    rfl
  have hev_FK : evTop.app (op ⦋0⦌) (functionSpaceVertexEquiv S spaces.{u}
      ((uliftNerveOpPosetIso B).hom ≫ strictKanDiagramNerve FK hFK_kan)) = spaces.ofKan K := by
    rw [hvFK_eq]; exact hev_const
  let uEdge : Edge (spaces.ofKan K) (evTop.app (op ⦋0⦌) vRK) :=
    Edge.mk ((e3.map evTop).edge) ((e3.map evTop).src_eq.trans hev_FK) (e3.map evTop).tgt_eq
  have hcomp : (u0 ≫ i) ≫ r = constantSectionsHom X K.obj := by
    rw [Category.assoc, show i ≫ r = q ≫ w from fac.fac, ← Category.assoc, hu0q]
    exact unit_comp_constantRealizationToProduct X K.obj
  obtain ⟨v, hv, huv⟩ := exists_edge_eq_spacesEdgeOfHom_comp _ _ (hComp123.map evTop)
    (strictPresheafArrowEdge_evalAtVertex_edge hFK_kan hQ'_kan (u0 ≫ i) (posetOpTopVertex B))
    (strictPresheafArrowEdge_evalAtVertex_edge hQ'_kan (relativeSingularBasisPresheaf_kan pK) r
      (posetOpTopVertex B)) uEdge rfl
  have hTop (c : Bᵒᵖ) (hc : c = Opposite.op ⊤) :
      (spacesEdgeOfHom (X := (strictKanDiagram FK hFK_kan).obj c)
        (Y := (strictKanDiagram RK (relativeSingularBasisPresheaf_kan pK)).obj c)
        (ObjectProperty.homMk ((constantSectionsHom X K.obj).app c))).edge =
        (constantSectionsEdge X K).edge := by
    subst hc; rfl
  refine ⟨v, hv.trans (Eq.trans ?_ (hTop (nerveEquiv ((uliftNerveOpPosetIso B).hom.app
    (Opposite.op ⦋0⦌) (posetOpTopVertex B)).down) rfl)), fun G hG hGBasis ↦ ?_⟩
  · rw [← hcomp]
    rfl
  let vG := functionSpaceVertexEquiv S spaces.{u}
    ((uliftNerveOpPosetIso B).hom ≫ strictKanDiagramNerve G hG)
  -- Show `G` is a strict simplicial sheaf on `B`.
  have hG_sheaf : IsSimplicialPresheafSheaf (fun (U : B) (T : Set B) ↦
      ∀ x : U.1, ∃ V ∈ T, x.1 ∈ (V.1 : Set X)) G := by
    rw [isSimplicialPresheafSheaf_iff_isLimitDiagram_posetCone (liftedParacompactOpensIso X) _ G hG]
    intro U T hTlow hTle hTcov
    refine hGBasis U T hTlow hTle fun x hx ↦ ?_
    obtain ⟨V, hVT, hxV⟩ := hTcov ⟨x.down, hx⟩
    exact Set.mem_iUnion₂.2 ⟨(liftedParacompactOpensIso X).symm V, hVT, hxV⟩
  -- Step 6: `u0 ≫ i` induces a weak equivalence on `Map(-, G)` by HTT Theorem 7.1.4.3 + Brown.
  have hu0_weq : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp G u0) :=
    relativeSheafification_mappingPrecomp_weakEquivalence FK hFK_cof hQ_cof q hq_weq u0 hu0q
      G hG hG_sheaf
  have hi_map_weq : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp G i) :=
    have : WeakEquivalence i := by
      rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
      exact hi_weq
    weakEquivalence_mappingPrecomp hG i
  have hu0i_weq : simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp G (u0 ≫ i)) := by
    have hcomp : simplicialPresheafMappingPrecomp G (u0 ≫ i) =
        simplicialPresheafMappingPrecomp G i ≫ simplicialPresheafMappingPrecomp G u0 :=
      simplicialPresheafMappingPrecomp_comp G u0 i
    rw [hcomp]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hi_map_weq hu0_weq
  -- Step 7: Therefore `rightMappingSpacePostcompose (op vG) (opEdge e1)` is an iso.
  have he1_iso : IsIso (toKanHomotopyCategory.map
      (rightMappingSpacePostcompose (opObjEquiv.symm vG) (opEdge e1))) :=
    (isIso_opPostcompose_strictPresheafArrow_iff hFK_kan hQ'_kan (u0 ≫ i) G hG).2 hu0i_weq
  -- Step 8: `e2` is an equivalence in `Fun(S, spaces)`, so postcompose with `opEdge e2` is an iso.
  have he2_iso : IsIso (toKanHomotopyCategory.map
      (rightMappingSpacePostcompose (opObjEquiv.symm vG) (opEdge e2))) :=
    isIso_rightMappingSpacePostcompose_opEdge_of_isIso e2
      (isIso_homMk_strictPresheafArrowEdge hQ'_kan (relativeSingularBasisPresheaf_kan pK) r hr_weq)
      (opObjEquiv.symm vG)
  -- Step 9: By `hComp123`, postcompose with `opEdge e3` (hence `opEdge e3'`) is an iso.
  have he3_iso : IsIso (toKanHomotopyCategory.map
      (rightMappingSpacePostcompose (opObjEquiv.symm vG) (opEdge e3))) := by
    rw [← rightMappingSpacePostcompose_comp_in_homotopyCategory (opObjEquiv.symm vG)
      (opCompStruct hComp123)]
    infer_instance
  -- Step 10: Naturality of `rightMappingSpacePostcompose` with `evTop.op` + `isIso_rightMappingSpaceMap_op_evalAtTop_const`.
  have hConstIso : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map evTop)
        (opObjEquiv.symm vG)
        (opObjEquiv.symm (functionSpaceVertexEquiv S spaces.{u}
          ((uliftNerveOpPosetIso B).hom ≫ strictKanDiagramNerve FK hFK_kan))))) := by
    rw [hvFK_eq]
    exact isIso_rightMappingSpaceMap_op_evalAtTop_const (spaces.ofKan K)
      ((uliftNerveOpPosetIso B).hom ≫ strictKanDiagramNerve G hG)
  have hNat := rightMappingSpacePostcompose_naturality_in_homotopyCategory
    (opFunctor.map evTop) (opObjEquiv.symm vG) (opEdge e3)
  have hOpMap : (opEdge e3).map (opFunctor.map evTop) = opEdge (e3.map evTop) := Edge.ext rfl
  rw [hOpMap] at hNat
  have hProd : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map evTop)
          (opObjEquiv.symm vG) (opObjEquiv.symm vRK) ≫
        rightMappingSpacePostcompose (opObjEquiv.symm (evTop.app (Opposite.op ⦋0⦌) vG))
          (opEdge (e3.map evTop)))) := by
    rw [toKanHomotopyCategory.map_comp]
    have h' : IsIso (toKanHomotopyCategory.map
        (rightMappingSpacePostcompose (opObjEquiv.symm vG) (opEdge e3)) ≫
      toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (opFunctor.map evTop) (opObjEquiv.symm vG)
        (opObjEquiv.symm (functionSpaceVertexEquiv S spaces.{u}
          ((uliftNerveOpPosetIso B).hom ≫ strictKanDiagramNerve FK hFK_kan))))) :=
      inferInstance
    rw [← hNat] at h'
    exact h'
  exact (isIso_universalMappingMap_iff_of_homMk_eq evTop (spaces.ofKan K) vRK vG huv).1
    (isIso_universalMappingMap_of_source_eq evTop hev_FK vRK vG (e3.map evTop) uEdge rfl hProd)

end BasisUniversalArrow

end

end HigherToposTheory
