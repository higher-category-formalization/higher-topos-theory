module

public import HigherToposTheory.Chapter6.ProductDiagramLegs
public import HigherToposTheory.Chapter7.CellLikeShapeEquivalence
public import HigherToposTheory.Chapter7.LocallyCompactLocales
public import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback.FrameHomSurjectivity
public import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback.LocalicRepresentability
public import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback.SubterminalFinality
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms

import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter4.FatUndercategoryFibres
import HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter6.SquareShapeCharts
import HigherToposTheory.Chapter7.ProductFiniteLimits
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter7.GeometricMorphismClasses
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanFiberEquivalence
import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.MappingSpaceTransport
import LeanFormalizations.Quasicategories.RightConeAnodyne
import LeanFormalizations.Quasicategories.SimplicialComponentCategory
import LeanFormalizations.Quasicategories.StandardCylinderPointJoin
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all LeanFormalizations.Quasicategories.CoherentSquareShapes
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import all LeanFormalizations.Quasicategories.KanReplacement
import all LeanFormalizations.Quasicategories.SimplicialJoin

/-!
# Pullback square of sheaf ∞-topoi for locally compact products (HTT Proposition 7.3.1.11)

Formalization of
[HTT Proposition 7.3.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=771)
(April 9, 2017 IAS edition, printed pp. 753–754, PDF pp. 771–772):
for topological spaces `X` and `Y` with `X` locally compact (`IsLocallyCompactHTT X`), the diagram
```
  Shv(X × Y)  ──(π_X)_*──▶  Shv(X)
       │                       │
   (π_Y)_*                 (Γ_X)_*
       ▼                       ▼
     Shv(Y)   ──(Γ_Y)_*──▶  Shv(*)
```
is a pullback square in the ∞-category `RTop` (`ProperGeometricMorphisms.rTop`) of ∞-topoi.

## Architecture

1. `SubterminalFinality.lean`: the locale/frame structure on `SubterminalClass Z`
   (`subterminalClassFrame`), induced frame homomorphisms `geometricMorphismFrameHom` along
   geometric morphisms `Z ⟶ Shv(X)`, and finality of `spaces` and `Shv(*)` in `RTop`
   (`isFinal_spaces_rTop`, `isFinal_sheavesOfSpace_punit_rTop`).
2. `LocalicRepresentability.lean`: `0`-truncation of `Shv(X)` in `RTop`
   (`isTruncatedObject_zero_sheavesOfSpace_rTop`) and homotopy-level injectivity of
   `geometricMorphismFrameHom` (`areHomotopic_of_geometricMorphismFrameHom_eq`).
3. `FrameHomSurjectivity.lean`: surjectivity of `geometricMorphismFrameHom`
   (`exists_geometricMorphism_of_frameHom`), realizing every frame homomorphism
   `Opens X →_Frm SubterminalClass Z` as a geometric morphism `Z ⟶ Shv(X)`.
4. This capstone module:
   - `isLimitDiagram_binaryProduct_of_isTruncatedObject_zero`: a binary product cone on
     `0`-truncated objects of a quasicategory is a limit diagram iff its legs exhibit a binary
     product in the homotopy category.
   - `homotopyHomEquivFrameHom`: natural bijection
     `Hom_{Ho(RTop)}(Z, Shv(X)) ≃ FrameHom (Opens X) (SubterminalClass Z)`.
   - `isPullbackSquare_of_locallyCompactProduct_sides`,
     `exists_isPullbackSquare_locallyCompactProduct`,
     `exists_isPullbackSquare_locallyCompactProduct_spaces`, and
     `exists_isPullbackSquare_locallyCompactProduct_ulift`:
     unconditional formalization of **HTT Proposition 7.3.1.11** via the locale coproduct
     universal property (`LocallyCompactLocales.opensProdFrameDesc`).

## Attribution

Builds on the locale/frame coproduct core mounted in
`HigherToposTheory/Chapter7/LocallyCompactLocales.lean` (`opensProdFrameDesc`,
`isPullback_opensProd_locale`). The meet-colimit cofinality strategy for covering sieves in
`FrameHomSurjectivity.lean` was inspired by Yonoha's mathematical notes on Hub `#3372`
(`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3372#issuecomment-7941869111`
and
`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3372#issuecomment-8026403030`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Order SSet
  TopologicalSpace
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.CellLikeShapeEquivalence
open LeanFormalizations.Quasicategories
  (IsFinal HasSimplicialHomotopyInverse KanHomotopyCategory
    isIso_toKanHomotopyCategory_map_iff_of_kan
    leftFibrations
    leftMappingSpace leftMappingSpace_kanComplex leftMappingSpaceHomEquiv
    rightMappingSpace rightMappingSpace_kanComplex
    leftMappingSpaceToCylinderFiber hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber
    rightMappingSpaceToCylinderFiber hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
    cylinderMappingFiber cylinderMappingFiber_kanComplex cylinderMappingFiberHomEquiv
    cylinderMappingFiberHomEquiv_naturality
    cylinderMappingFiberVertexEquiv cylinderMappingFiberComponentsEquiv
    cylinderMappingFiberComponentsEquiv_mk
    leftMappingSpaceToCylinderFiber_computation cylinderToPrefixPointJoin_zero_comp_std
    kanComplex_sectionSpace_left leftAnodyneExtensions_simplicialJoinInl_point
    rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    pointSectionSpaceIso pointSectionEvaluation sectionSpace sectionSpaceRestriction
    sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter
    joinExtensions joinExtensionsProjection joinExtensionsSimplexEquiv leftCylinderEndpoint
    simplicialJoin simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr
    simplicialJoinInl_naturality simplicialJoinInr_naturality
    simplicialJoinStdIso simplicialJoinStdIso_naturality
    exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
  (evaluatedEdge evaluatedEdge_edge_uncurry)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod Topology

namespace HigherToposTheory.LocallyCompactProductToposPullback

universe u v

noncomputable section

/-! ### Section 5A: Binary product limit criterion for `0`-truncated objects -/

section TruncatedBinaryProduct

private theorem bijective_mapπ₀_of_homotopyInverse {A B : SSet.{v}} {f : A ⟶ B}
    (hf : HasSimplicialHomotopyInverse f) : Function.Bijective (SSet.mapπ₀ f) :=
  (isIso_iff_bijective (SSet.π₀Functor.map f)).mp
    (simplicialGeometricWeakEquivalences_invertedBy_components f
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hf))

private theorem hasSimplicialHomotopyInverse_of_bijective_mapπ₀ {A B : SSet.{v}}
    [A.KanComplex] [B.KanComplex]
    (hA : IsHomotopyTruncated 0 A) (hB : IsHomotopyTruncated 0 B)
    (f : A ⟶ B) (hf : Function.Bijective (SSet.mapπ₀ f)) :
    HasSimplicialHomotopyInverse f := by
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  refine ⟨?_, fun x d ↦ ?_⟩
  · have hEq : zerothHomotopyMap (toTop.map f).hom ∘ realizationComponentEquiv A =
        realizationComponentEquiv B ∘ SSet.mapπ₀ f :=
      funext fun a ↦ (realizationComponentEquiv_naturality f a).symm
    exact (Function.Bijective.of_comp_iff _ (realizationComponentEquiv A).bijective).1
      (hEq.symm ▸ (realizationComponentEquiv B).bijective.comp hf)
  · have : Subsingleton (π_ (d + 1) |A| x) :=
      (by simpa [IsHomotopyTruncated] using hA :
        ∀ (d : ℕ) (_ : (0 : ℤ) < (d : ℤ) + 1) (x : |A|),
          Subsingleton (π_ (d + 1) |A| x)) d (by omega) x
    have : Subsingleton (π_ (d + 1) |B| ((toTop.map f).hom x)) :=
      (by simpa [IsHomotopyTruncated] using hB :
        ∀ (d : ℕ) (_ : (0 : ℤ) < (d : ℤ) + 1) (x : |B|),
          Subsingleton (π_ (d + 1) |B| x)) d (by omega) _
    exact Function.bijective_of_subsingleton' _

private theorem kanComplex_prod (A B : SSet.{v}) [A.KanComplex] [B.KanComplex] :
    (A ⊗ B).KanComplex :=
  LeanFormalizations.Quasicategories.kanComplex_tensor A B

private theorem isHomotopyTruncated_zero_leftMappingSpace {C : SSet.{v}} [C.Quasicategory]
    {z x : C _⦋0⦌} (hx : IsTruncatedObject 0 x) :
    IsHomotopyTruncated 0 (leftMappingSpace z x) := by
  have : (leftMappingSpace z x).KanComplex := leftMappingSpace_kanComplex z x
  have : (rightMappingSpace z x).KanComplex := rightMappingSpace_kanComplex z x
  have : (cylinderMappingFiber z x).KanComplex := cylinderMappingFiber_kanComplex z x
  have hCyl : IsHomotopyTruncated 0 (cylinderMappingFiber z x) :=
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
      (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion z x) 0).1
      (hx z)
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
    (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber z x) 0).2 hCyl

private theorem isHomotopyTruncated_zero_prod {A B : SSet.{v}} [A.KanComplex] [B.KanComplex]
    (hA : IsHomotopyTruncated 0 A) (hB : IsHomotopyTruncated 0 B) :
    IsHomotopyTruncated 0 (A ⊗ B) := by
  have hAB : (A ⊗ B).KanComplex := kanComplex_prod A B
  let cF : Cone (Discrete.functor (Bool.rec A B)) :=
    Fan.mk (A ⊗ B) (Bool.rec (fst A B) (snd A B))
  let hF : IsLimit cF :=
    Fan.IsLimit.mk _
      (fun s ↦ lift (s.proj false) (s.proj true))
      (fun s b ↦ by cases b <;> simp [cF])
      (fun s m hm ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · exact (hm false).trans (by simp)
        · exact (hm true).trans (by simp))
  let DA : SSet.{v} := (Functor.const SimplexCategoryᵒᵖ).obj (SSet.π₀ A)
  let DB : SSet.{v} := (Functor.const SimplexCategoryᵒᵖ).obj (SSet.π₀ B)
  let DAB : SSet.{v} := (Functor.const SimplexCategoryᵒᵖ).obj (SSet.π₀ A × SSet.π₀ B)
  let cG : Cone (Discrete.functor (Bool.rec DA DB)) :=
    Fan.mk DAB (Bool.rec
      ((Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom Prod.fst))
      ((Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom Prod.snd)))
  let hG : IsLimit cG :=
    Fan.IsLimit.mk _
      (fun s ↦
        { app := fun n ↦ TypeCat.ofHom fun x ↦ ((s.proj false).app n x, (s.proj true).app n x)
          naturality := fun _ _ f ↦ by
            ext x
            exact Prod.ext
              (by
                have h := ConcreteCategory.congr_hom ((s.proj false).naturality f) x
                dsimp only [NatTrans.comp_app, ConcreteCategory.comp_apply, DA] at h
                exact h)
              (by
                have h := ConcreteCategory.congr_hom ((s.proj true).naturality f) x
                dsimp only [NatTrans.comp_app, ConcreteCategory.comp_apply, DB] at h
                exact h) })
      (fun s b ↦ by cases b <;> rfl)
      (fun s m hm ↦ by
        refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
        exact Prod.ext
          (by
            have h := ConcreteCategory.congr_hom (congr_app (hm false) n) x
            dsimp only [NatTrans.comp_app, ConcreteCategory.comp_apply, cG, Fan.mk_π_app] at h
            exact h)
          (by
            have h := ConcreteCategory.congr_hom (congr_app (hm true) n) x
            dsimp only [NatTrans.comp_app, ConcreteCategory.comp_apply, cG, Fan.mk_π_app] at h
            exact h))
  let φ : A ⊗ B ⟶ DAB :=
    { app := fun n ↦ TypeCat.ofHom fun p ↦
        ((componentLabel A).app n p.1, (componentLabel B).app n p.2)
      naturality := fun _ _ f ↦ by
        ext ⟨a, b⟩
        change ((componentLabel A).app _ (A.map f a), (componentLabel B).app _ (B.map f b)) =
          ((componentLabel A).app _ a, (componentLabel B).app _ b)
        exact Prod.ext
          (ConcreteCategory.congr_hom ((componentLabel A).naturality f) a)
          (ConcreteCategory.congr_hom ((componentLabel B).naturality f) b) }
  have hφ : HasSimplicialHomotopyInverse φ :=
    hasSimplicialHomotopyInverse_of_isLimit_of_isDiscrete
      (Discrete.natTrans fun b ↦ by rcases b with ⟨_ | _⟩; exact componentLabel A; exact componentLabel B)
      hF hG φ
      (fun b ↦ by rcases b with ⟨_ | _⟩ <;> rfl)
      (fun b ↦ by
        rcases b with ⟨_ | _⟩
        · exact (@isHomotopyTruncated_zero_iff_componentLabel _ ‹A.KanComplex›).1 hA
        · exact (@isHomotopyTruncated_zero_iff_componentLabel _ ‹B.KanComplex›).1 hB)
  exact (@isHomotopyTruncated_zero_iff_equivalent_const _ hAB).2 ⟨SSet.π₀ A × SSet.π₀ B, φ, hφ⟩

private def leftMappingComponentsEquiv {C : SSet.{v}} [C.Quasicategory] (z x : C _⦋0⦌) :
    SSet.π₀ (leftMappingSpace z x) ≃ (HomotopyCategory.mk z ⟶ HomotopyCategory.mk x) :=
  (Equiv.ofBijective _ (bijective_mapπ₀_of_homotopyInverse
    (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber z x))).trans
    (cylinderMappingFiberComponentsEquiv z x)

private theorem leftMappingComponentsEquiv_mk_edge {C : SSet.{v}} [C.Quasicategory]
    (z x : C _⦋0⦌) (v : (leftMappingSpace z x) _⦋0⦌) :
    ∃ e : C.Edge z x,
      leftMappingComponentsEquiv z x (SSet.π₀.mk v) = homMk e ∧
      e.edge = SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        (leftMappingSpaceHomEquiv (Δ[0] : SSet.{v}) z x (SSet.yonedaEquiv.symm v)).val) := by
  let e : C.Edge z x := cylinderMappingFiberVertexEquiv z x
    ((leftMappingSpaceToCylinderFiber z x).app (op ⦋0⦌) v)
  refine ⟨e, ?_, ?_⟩
  · dsimp only [leftMappingComponentsEquiv, e]
    rw [Equiv.trans_apply, Equiv.ofBijective_apply, SSet.mapπ₀_mk,
      cylinderMappingFiberComponentsEquiv_mk]
  · change (cylinderMappingFiberVertexEquiv z x
      ((leftMappingSpaceToCylinderFiber z x).app (op ⦋0⦌) v)).edge = _
    have hUnit : (SSet.unitHomEquiv (cylinderMappingFiber z x)).symm
        ((leftMappingSpaceToCylinderFiber z x).app (op ⦋0⦌) v) =
        (SSet.unitHomEquiv (Δ[0] : SSet.{v})).symm (stdSimplex.obj₀Equiv.symm 0) ≫
          SSet.yonedaEquiv.symm v ≫ leftMappingSpaceToCylinderFiber z x := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      change _ = ((SSet.yonedaEquiv.symm v ≫ leftMappingSpaceToCylinderFiber z x).app (op ⦋0⦌))
        ((SSet.unitHomEquiv (Δ[0] : SSet.{v}))
          ((SSet.unitHomEquiv (Δ[0] : SSet.{v})).symm (stdSimplex.obj₀Equiv.symm 0)))
      rw [Equiv.apply_symm_apply, NatTrans.comp_app, ConcreteCategory.comp_apply]
      congr 1
      have h0Id : (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{v}) _⦋0⦌) =
          stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      rw [← h0Id]
      exact (Equiv.apply_symm_apply SSet.yonedaEquiv v).symm
    have hEdge : e.edge = SSet.yonedaEquiv ((ρ_ (Δ[1] : SSet.{v})).inv ≫
        (cylinderMappingFiberHomEquiv z x
          ((SSet.unitHomEquiv _).symm ((leftMappingSpaceToCylinderFiber z x).app (op ⦋0⦌) v))).val) := by
      have hArr := LeanFormalizations.Quasicategories.evaluatedEdge_arrowVertexOfEdge_edge e
      have hV : LeanFormalizations.Quasicategories.arrowVertexOfEdge e =
          (LeanFormalizations.Quasicategories.cylinderMappingFiberInclusion z x).app (op ⦋0⦌)
            ((leftMappingSpaceToCylinderFiber z x).app (op ⦋0⦌) v) := by
        dsimp only [LeanFormalizations.Quasicategories.arrowVertexOfEdge, e]
        rw [Equiv.symm_apply_apply]
      rw [← hArr, hV, evaluatedEdge_edge_uncurry]
      congr 1
      change (ρ_ (Δ[1] : SSet.{v})).inv ≫
          uncurry ((SSet.unitHomEquiv _).symm
            ((LeanFormalizations.Quasicategories.cylinderMappingFiberInclusion z x).app (op ⦋0⦌)
              ((leftMappingSpaceToCylinderFiber z x).app (op ⦋0⦌) v))) = _
      congr 1
      have hInc : (SSet.unitHomEquiv _).symm
            ((LeanFormalizations.Quasicategories.cylinderMappingFiberInclusion z x).app (op ⦋0⦌)
              ((leftMappingSpaceToCylinderFiber z x).app (op ⦋0⦌) v)) =
          (SSet.unitHomEquiv _).symm ((leftMappingSpaceToCylinderFiber z x).app (op ⦋0⦌) v) ≫
            LeanFormalizations.Quasicategories.cylinderMappingFiberInclusion z x := by
        apply (SSet.unitHomEquiv _).injective
        rw [Equiv.apply_symm_apply]
        change _ = ((LeanFormalizations.Quasicategories.cylinderMappingFiberInclusion z x).app (op ⦋0⦌))
          ((SSet.unitHomEquiv _) ((SSet.unitHomEquiv _).symm
            ((leftMappingSpaceToCylinderFiber z x).app (op ⦋0⦌) v)))
        rw [Equiv.apply_symm_apply]
      rw [hInc]
      exact (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_uncurry z x _).symm
    rw [hEdge, hUnit]
    have hNat : (cylinderMappingFiberHomEquiv z x
        ((SSet.unitHomEquiv (Δ[0] : SSet.{v})).symm (stdSimplex.obj₀Equiv.symm 0) ≫
          SSet.yonedaEquiv.symm v ≫ leftMappingSpaceToCylinderFiber z x)).val =
        ((Δ[1] : SSet.{v}) ◁ (SSet.unitHomEquiv (Δ[0] : SSet.{v})).symm (stdSimplex.obj₀Equiv.symm 0)) ≫
          (cylinderMappingFiberHomEquiv z x
            (SSet.yonedaEquiv.symm v ≫ leftMappingSpaceToCylinderFiber z x)).val :=
      cylinderMappingFiberHomEquiv_naturality z x _ _
    rw [hNat, leftMappingSpaceToCylinderFiber_computation]
    have hCyl : (ρ_ (Δ[1] : SSet.{v})).inv ≫
        ((Δ[1] : SSet.{v}) ◁ (SSet.unitHomEquiv (Δ[0] : SSet.{v})).symm (stdSimplex.obj₀Equiv.symm 0)) ≫
        LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin.{v} 0 =
        (simplicialJoinStdIso.{v} 0 0).inv := by
      apply (cancel_mono (simplicialJoinStdIso.{v} 0 0).hom).1
      have hL : ((ρ_ (Δ[1] : SSet.{v})).inv ≫
          ((Δ[1] : SSet.{v}) ◁ (SSet.unitHomEquiv (Δ[0] : SSet.{v})).symm (stdSimplex.obj₀Equiv.symm 0)) ≫
          LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin.{v} 0) ≫
          (simplicialJoinStdIso.{v} 0 0).hom =
          (ρ_ (Δ[1] : SSet.{v})).inv ≫
          ((Δ[1] : SSet.{v}) ◁ (SSet.unitHomEquiv (Δ[0] : SSet.{v})).symm (stdSimplex.obj₀Equiv.symm 0)) ≫
          (LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin.{v} 0 ≫
            (simplicialJoinStdIso.{v} 0 0).hom) :=
        (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
      exact hL.trans (by
        rw [Iso.inv_hom_id]
        dsimp only [simplicialJoinStdIso, simplicialJoinBifunctor]
        rw [cylinderToPrefixPointJoin_zero_comp_std.{v}, whiskerLeft_fst]
        simp)
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg SSet.yonedaEquiv (congrArg (· ≫ _) hCyl)

private theorem sectionSpace_leg_comp_homMk {C : SSet.{v}} [C.Quasicategory]
    {K : SSet.{v}} (q : simplicialJoin (Δ[0] : SSet.{v}) K ⟶ C) (z : C _⦋0⦌) (k : K _⦋0⦌)
    (s : (sectionSpace (simplicialUndercategoryProjection (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)) q) _⦋0⦌) :
    let p := simplicialUndercategoryProjection (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)
    let P := limitConeApex q
    let W := (simplicialJoinInr (Δ[0] : SSet.{v}) K ≫ q).app (op ⦋0⦌) k
    let evPt : sectionSpace p q ⟶ leftMappingSpace z P :=
      pointSectionEvaluation p q (simplicialJoinInl (Δ[0] : SSet.{v}) K) ≫
        eqToHom (congrArg (fun a : (Δ[0] : SSet.{v}) ⟶ C ↦ pullback p a)
          (by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const])) ≫
        (simplicialUndercategoryPointFiberIsoLeftMappingSpace z P).hom
    let evK : sectionSpace p q ⟶ leftMappingSpace z W :=
      pointSectionEvaluation p q (SSet.const k ≫ simplicialJoinInr (Δ[0] : SSet.{v}) K) ≫
        eqToHom (congrArg (fun a : (Δ[0] : SSet.{v}) ⟶ C ↦ pullback p a)
          (by rw [Category.assoc, SSet.const_comp])) ≫
        (simplicialUndercategoryPointFiberIsoLeftMappingSpace z W).hom
    leftMappingComponentsEquiv z P (SSet.π₀.mk (evPt.app (op ⦋0⦌) s)) ≫
      homMk (limitConeLeg q k) =
      leftMappingComponentsEquiv z W (SSet.π₀.mk (evK.app (op ⦋0⦌) s)) := by
  intro p P W evPt evK
  -- Extract the 1-simplex in `joinExtensions (const z)` over `limitConeLeg q k`.
  let sMap : simplicialJoin (Δ[0] : SSet.{v}) K ⟶ simplicialUndercategory (SSet.const z) :=
    (ρ_ (simplicialJoin (Δ[0] : SSet.{v}) K)).inv ≫
      ((simplicialJoin (Δ[0] : SSet.{v}) K) ◁
        (SSet.unitHomEquiv (Δ[0] : SSet.{v})).symm (stdSimplex.obj₀Equiv.symm 0)) ≫
      (sectionSpaceHomEquiv p q (Δ[0] : SSet.{v}) (SSet.yonedaEquiv.symm s)).val
  have hsMap_proj : sMap ≫ p = q := by
    dsimp only [sMap]
    rw [Category.assoc, Category.assoc, (sectionSpaceHomEquiv p q _ _).property]
    rw [← Category.assoc (_ ◁ _), whiskerLeft_fst, ← Category.assoc]
    simp
  let legInCone : (Δ[1] : SSet.{v}) ⟶ simplicialJoin (Δ[0] : SSet.{v}) K :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ SSet.const k)
  let legLift : (Δ[1] : SSet.{v}) ⟶ joinExtensions (SSet.const z) :=
    legInCone ≫ sMap ≫ (simplicialUndercategoryIsoShared (SSet.const z)).hom
  let joinMap : simplicialJoin (Δ[0] : SSet.{v}) (Δ[1] : SSet.{v}) ⟶ C :=
    (SSet.yonedaEquiv legLift).right
  let τ : (Δ[2] : SSet.{v}) ⟶ C := (simplicialJoinStdIso 0 1).inv ≫ joinMap
  -- Compute the three faces of `τ`!
  have hFace1 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
    have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
        SimplexCategory.δ (2 : Fin 3) := by decide
    have hn := simplicialJoinStdIso_naturality.{v} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [h, CategoryTheory.Functor.map_id] at hn
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hn.symm
  have hFace2 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
    have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ (1 : Fin 3) := by decide
    have hn := simplicialJoinStdIso_naturality.{v} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    rw [h, CategoryTheory.Functor.map_id] at hn
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hn.symm
  have hFace0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{v} 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{v}) (Δ[1] : SSet.{v}) := by
    rw [Iso.comp_inv_eq]
    have h : SimplexCategory.δ (0 : Fin 3) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ := by decide
    change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) = _
    rw [h]
    exact (HigherToposTheory.simplicialJoinStdIso_inr.{v} 0 1).symm
  -- Helper: evaluate `evX` on `s` to recover the underlying `Δ[0] ⋆ Δ[0] ⟶ C` map!
  have hEvJoin (i : (Δ[0] : SSet.{v}) ⟶ simplicialJoin (Δ[0] : SSet.{v}) K)
      {x : C _⦋0⦌} (hi : i ≫ q = SSet.const x) :
      (leftMappingSpaceHomEquiv (Δ[0] : SSet.{v}) z x
        (SSet.yonedaEquiv.symm ((pointSectionEvaluation p q i ≫
          eqToHom (congrArg (fun a : (Δ[0] : SSet.{v}) ⟶ C ↦ pullback p a) hi) ≫
          (simplicialUndercategoryPointFiberIsoLeftMappingSpace z x).hom).app (op ⦋0⦌) s))).val =
        (SSet.yonedaEquiv (i ≫ sMap ≫ (simplicialUndercategoryIsoShared (SSet.const z)).hom)).right := by
    rw [← SSet.yonedaEquiv_symm_comp,
      LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv_standard_val]
    congr 2
    change SSet.yonedaEquiv.symm s ≫ pointSectionEvaluation p q i ≫
        eqToHom (congrArg (fun a : (Δ[0] : SSet.{v}) ⟶ C ↦ pullback p a) hi) ≫
        ((simplicialUndercategoryPointFiberIsoLeftMappingSpace z x).hom ≫
          pullback.fst (joinExtensionsProjection (SSet.const z)) (SSet.const x)) = _
    rw [simplicialUndercategoryPointFiberIsoLeftMappingSpace_fst,
      ← Category.assoc (eqToHom _),
      LeanFormalizations.Quasicategories.pullback_fst_after_point_cast p hi,
      ← Category.assoc, ← Category.assoc]
    have hFst : SSet.yonedaEquiv.symm s ≫ pointSectionEvaluation p q i ≫ pullback.fst p (i ≫ q) =
        i ≫ sMap := by
      rw [LeanFormalizations.Quasicategories.pointSectionEvaluation_fst_eq_family]
      dsimp only [sMap]
      have hL : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[0] : SSet.{v})) ≫
          (i ▷ (Δ[0] : SSet.{v})) =
          i ≫ (ρ_ (simplicialJoin (Δ[0] : SSet.{v}) K)).inv ≫
            ((simplicialJoin (Δ[0] : SSet.{v}) K) ◁
              (SSet.unitHomEquiv (Δ[0] : SSet.{v})).symm (stdSimplex.obj₀Equiv.symm 0)) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc,
            show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 Δ[0] from
              stdSimplex.isTerminalObj₀.hom_ext _ _,
            Category.id_comp, Category.assoc, Category.assoc, whiskerLeft_fst, ← Category.assoc]
          simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc, hL, Category.assoc, Category.assoc]
    rw [Category.assoc (SSet.yonedaEquiv.symm s), hFst, Category.assoc]
  have hδ1Join : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}) := by
    rw [Iso.comp_inv_eq]
    have h : SimplexCategory.δ (1 : Fin 2) = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ := by decide
    change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
    rw [h]
    exact (HigherToposTheory.simplicialJoinStdIso_inl.{v} 0 0).symm
  have hδ0Join : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}) := by
    rw [Iso.comp_inv_eq]
    have h : SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ := by decide
    change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = _
    rw [h]
    exact (HigherToposTheory.simplicialJoinStdIso_inr.{v} 0 0).symm
  obtain ⟨eP, heP_mk, heP_edge⟩ := leftMappingComponentsEquiv_mk_edge z P (evPt.app (op ⦋0⦌) s)
  obtain ⟨eW, heW_mk, heW_edge⟩ := leftMappingComponentsEquiv_mk_edge z W (evK.app (op ⦋0⦌) s)
  rw [heP_mk, heW_mk]
  have hComp : Edge.CompStruct eP (limitConeLeg q k) eW :=
    { simplex := SSet.yonedaEquiv τ
      d₂ := by
        change C.δ 2 (SSet.yonedaEquiv τ) = eP.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, heP_edge,
          hEvJoin (simplicialJoinInl (Δ[0] : SSet.{v}) K)
            (by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const])]
        congr 1
        change (stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv) ≫ joinMap = _
        rw [hFace1, Category.assoc]
        congr 1
        have hNat : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
            (SSet.yonedaEquiv legLift).right =
            (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ legLift)).right := by
          rw [stdSimplex.yonedaEquiv_δ_comp]; rfl
        rw [hNat]
        congr 2
        dsimp only [legLift, legInCone]
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc (stdSimplex.δ (1 : Fin 2)),
          hδ1Join, simplicialJoinInl_naturality, Category.id_comp, Category.assoc]
      d₀ := by
        change C.δ 0 (SSet.yonedaEquiv τ) = (limitConeLeg q k).edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, limitConeLeg_edge]
        congr 1
        change (stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv) ≫ joinMap = _
        rw [hFace0]
        apply SSet.yonedaEquiv.injective
        change (joinExtensionsProjection (SSet.const z)).app (op ⦋1⦌)
          (SSet.yonedaEquiv legLift) = SSet.yonedaEquiv (legInCone ≫ q)
        rw [← SSet.yonedaEquiv_comp]
        congr 1
        dsimp only [legLift]
        change legInCone ≫ sMap ≫
            ((simplicialUndercategoryIsoShared (SSet.const z)).hom ≫
              joinExtensionsProjection (SSet.const z)) = legInCone ≫ q
        rw [simplicialUndercategoryIsoShared_projection, hsMap_proj]
      d₁ := by
        change C.δ 1 (SSet.yonedaEquiv τ) = eW.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, heW_edge,
          hEvJoin (SSet.const k ≫ simplicialJoinInr (Δ[0] : SSet.{v}) K)
            (by rw [Category.assoc, SSet.const_comp])]
        congr 1
        change (stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv) ≫ joinMap = _
        rw [hFace2, Category.assoc]
        congr 1
        have hNat : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
            (SSet.yonedaEquiv legLift).right =
            (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ legLift)).right := by
          rw [stdSimplex.yonedaEquiv_δ_comp]; rfl
        rw [hNat]
        congr 2
        dsimp only [legLift, legInCone]
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc (stdSimplex.δ (0 : Fin 2)),
          hδ0Join, simplicialJoinInr_naturality, Category.assoc, Category.assoc] }
  exact HomotopyCategory.homMk_comp_homMk hComp

/-- **Binary product limit criterion for `0`-truncated objects.** Let `q : Δ⁰ ⋆ (Δ⁰ ⨿ Δ⁰) ⟶ C`
be a binary product cone in a quasicategory `C` whose apex and both factors are `0`-truncated
objects. If the two legs exhibit the apex as a binary product in `Ho(C)`, then `q` is a limit
diagram in `C`. -/
theorem isLimitDiagram_binaryProduct_of_isTruncatedObject_zero {C : SSet.{v}} [C.Quasicategory]
    (q : simplicialJoin (Δ[0] : SSet.{v}) ((Δ[0] : SSet.{v}) ⨿ (Δ[0] : SSet.{v})) ⟶ C)
    (hApex : IsTruncatedObject 0 (limitConeApex q))
    (hLeft : IsTruncatedObject 0 ((simplicialJoinInr (Δ[0] : SSet.{v}) ((Δ[0] : SSet.{v}) ⨿ (Δ[0] : SSet.{v})) ≫ q).app
      (op ⦋0⦌) ((coprod.inl : (Δ[0] : SSet.{v}) ⟶ (Δ[0] : SSet.{v}) ⨿ (Δ[0] : SSet.{v})).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))))
    (hRight : IsTruncatedObject 0 ((simplicialJoinInr (Δ[0] : SSet.{v}) ((Δ[0] : SSet.{v}) ⨿ (Δ[0] : SSet.{v})) ≫ q).app
      (op ⦋0⦌) ((coprod.inr : (Δ[0] : SSet.{v}) ⟶ (Δ[0] : SSet.{v}) ⨿ (Δ[0] : SSet.{v})).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))))
    (hUniv : ∀ z : C _⦋0⦌,
      Function.Bijective (fun f : HomotopyCategory.mk z ⟶ HomotopyCategory.mk (limitConeApex q) ↦
        (f ≫ homMk (limitConeLeg q ((coprod.inl : (Δ[0] : SSet.{v}) ⟶ (Δ[0] : SSet.{v}) ⨿ (Δ[0] : SSet.{v})).app
            (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))),
         f ≫ homMk (limitConeLeg q ((coprod.inr : (Δ[0] : SSet.{v}) ⟶ (Δ[0] : SSet.{v}) ⨿ (Δ[0] : SSet.{v})).app
            (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))))) :
    IsLimitDiagram q := by
  refine (isLimitDiagram_iff_representableSectionRestriction q).2 fun z ↦ ?_
  let p := simplicialUndercategoryProjection (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)
  have hp : leftFibrations p :=
    (isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection _)
  let P := limitConeApex q
  let k₀ : twoDiscrete.{v} _⦋0⦌ :=
    (coprod.inl : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let k₁ : twoDiscrete.{v} _⦋0⦌ :=
    (coprod.inr : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let W₀ := (simplicialJoinInr (Δ[0] : SSet.{v}) twoDiscrete.{v} ≫ q).app (op ⦋0⦌) k₀
  let W₁ := (simplicialJoinInr (Δ[0] : SSet.{v}) twoDiscrete.{v} ≫ q).app (op ⦋0⦌) k₁
  let S_cone := sectionSpace p q
  let S_base := sectionSpace p (simplicialLeftConeDiagram.app twoDiscrete.{v} ≫ q)
  let : S_cone.KanComplex := kanComplex_sectionSpace_left hp q
  let : S_base.KanComplex := kanComplex_sectionSpace_left hp _
  let : (leftMappingSpace z P).KanComplex := leftMappingSpace_kanComplex z P
  let : (leftMappingSpace z W₀).KanComplex := leftMappingSpace_kanComplex z W₀
  let : (leftMappingSpace z W₁).KanComplex := leftMappingSpace_kanComplex z W₁
  -- 1. Equivalence `evPt : S_cone ⟶ leftMappingSpace z P`.
  have hPtEq : simplicialLeftConePoint.app twoDiscrete.{v} ≫ q = SSet.const P := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
  let evPt : S_cone ⟶ leftMappingSpace z P :=
    pointSectionEvaluation p q (simplicialLeftConePoint.app twoDiscrete.{v}) ≫
      eqToHom (congrArg (fun a : (Δ[0] : SSet.{v}) ⟶ C ↦ pullback p a) hPtEq) ≫
      (simplicialUndercategoryPointFiberIsoLeftMappingSpace z P).hom
  have hRlpIso : ∀ {A B : SSet.{v}} (f : A ⟶ B) [IsIso f],
      MorphismProperty.rlp (MorphismProperty.monomorphisms SSet.{v}) f := fun f _ _ _ _ _ ↦
    ⟨fun {t b} sq ↦ ⟨⟨⟨b ≫ inv f,
      by rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id],
      by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩⟩⟩
  have hevPt : HasSimplicialHomotopyInverse evPt := by
    refine hasSimplicialHomotopyInverse_of_rlp_monomorphisms evPt ?_
    refine (MorphismProperty.rlp (MorphismProperty.monomorphisms SSet.{v})).comp_mem _ _
      (rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne p hp q _
        (leftAnodyneExtensions_simplicialJoinInl_point twoDiscrete.{v})) ?_
    exact (MorphismProperty.rlp (MorphismProperty.monomorphisms SSet.{v})).comp_mem _ _
      (hRlpIso _) (hRlpIso _)
  have hS_cone_trunc : IsHomotopyTruncated 0 S_cone :=
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hevPt 0).2
      (isHomotopyTruncated_zero_leftMappingSpace hApex)
  -- 2. Isomorphism `eBase : S_base ≅ leftMappingSpace z W₀ ⊗ leftMappingSpace z W₁`.
  let cCop : Cofan (fun _ : Bool ↦ (Δ[0] : SSet.{v})) :=
    Cofan.mk twoDiscrete.{v} fun b ↦ if b then coprod.inr else coprod.inl
  have hcCop : IsColimit cCop :=
    Cofan.IsColimit.mk _
      (fun s ↦ coprod.desc (s.inj false) (s.inj true))
      (fun s b ↦ by cases b <;> simp [cCop])
      (fun s m hm ↦ by
        apply coprod.hom_ext
        · exact (hm false).trans (by simp)
        · exact (hm true).trans (by simp))
  have hBaseFan := isLimitSectionSpaceFan hcCop p (simplicialLeftConeDiagram.app twoDiscrete.{v} ≫ q)
  have hConstK (b : Bool) :
      (if b then (coprod.inr : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}) else coprod.inl) =
        SSet.const (if b then k₁ else k₀) := by
    cases b
    · apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      exact congrArg ((coprod.inl : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _))
    · apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      exact congrArg ((coprod.inr : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _))
  have hBaseFootEq (b : Bool) :
      cCop.inj b ≫ simplicialLeftConeDiagram.app twoDiscrete.{v} ≫ q =
        SSet.const (Bool.rec W₀ W₁ b) := by
    change (if b then (coprod.inr : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}) else coprod.inl) ≫
      simplicialJoinInr (Δ[0] : SSet.{v}) twoDiscrete.{v} ≫ q = _
    rw [hConstK b, SSet.const_comp]
    cases b <;> rfl
  let eFoot (b : Bool) :
      sectionSpace p (cCop.inj b ≫ simplicialLeftConeDiagram.app twoDiscrete.{v} ≫ q) ≅
        leftMappingSpace z (Bool.rec W₀ W₁ b) :=
    pointSectionSpaceIso p _ ≪≫
      eqToIso (congrArg (fun a : (Δ[0] : SSet.{v}) ⟶ C ↦ pullback p a) (hBaseFootEq b)) ≪≫
      simplicialUndercategoryPointFiberIsoLeftMappingSpace z (Bool.rec W₀ W₁ b)
  let evBase (b : Bool) : S_base ⟶ leftMappingSpace z (Bool.rec W₀ W₁ b) :=
    sectionSpaceRestriction (cCop.inj b) p _ ≫ (eFoot b).hom
  let fanInv : Fan (fun b : Bool ↦ sectionSpace p (cCop.inj b ≫ simplicialLeftConeDiagram.app twoDiscrete.{v} ≫ q)) :=
    Fan.mk (leftMappingSpace z W₀ ⊗ leftMappingSpace z W₁)
      (Bool.rec (fst _ _ ≫ (eFoot false).inv) (snd _ _ ≫ (eFoot true).inv))
  have hFac (b : Bool) :
      hBaseFan.lift fanInv ≫ sectionSpaceRestriction (cCop.inj b) p
        (simplicialLeftConeDiagram.app twoDiscrete.{v} ≫ q) = fanInv.proj b :=
    hBaseFan.fac fanInv ⟨b⟩
  let eBase : S_base ≅ leftMappingSpace z W₀ ⊗ leftMappingSpace z W₁ :=
    { hom := lift (evBase false) (evBase true)
      inv := hBaseFan.lift fanInv
      hom_inv_id := by
        refine hBaseFan.hom_ext fun j ↦ ?_
        rcases j with ⟨_ | _⟩
        · change lift (evBase false) (evBase true) ≫
            (hBaseFan.lift fanInv ≫ sectionSpaceRestriction (cCop.inj false) p _) = _
          rw [hFac false]
          change lift (evBase false) (evBase true) ≫ fst _ _ ≫ (eFoot false).inv = _
          rw [← Category.assoc, lift_fst]; dsimp only [evBase]
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]; rfl
        · change lift (evBase false) (evBase true) ≫
            (hBaseFan.lift fanInv ≫ sectionSpaceRestriction (cCop.inj true) p _) = _
          rw [hFac true]
          change lift (evBase false) (evBase true) ≫ snd _ _ ≫ (eFoot true).inv = _
          rw [← Category.assoc, lift_snd]; dsimp only [evBase]
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]; rfl
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.id_comp]
          dsimp only [evBase]
          change (hBaseFan.lift fanInv ≫ sectionSpaceRestriction (cCop.inj false) p _) ≫ (eFoot false).hom = fst _ _
          rw [hFac false]
          change (fst _ _ ≫ (eFoot false).inv) ≫ (eFoot false).hom = fst _ _
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        · rw [Category.assoc, lift_snd, Category.id_comp]
          dsimp only [evBase]
          change (hBaseFan.lift fanInv ≫ sectionSpaceRestriction (cCop.inj true) p _) ≫ (eFoot true).hom = snd _ _
          rw [hFac true]
          change (snd _ _ ≫ (eFoot true).inv) ≫ (eFoot true).hom = snd _ _
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] }
  have hProdKan : (leftMappingSpace z W₀ ⊗ leftMappingSpace z W₁).KanComplex := kanComplex_prod _ _
  have heBase_inv : HasSimplicialHomotopyInverse eBase.hom :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms eBase.hom (@hRlpIso _ _ eBase.hom (Iso.isIso_hom eBase))
  have hS_base_trunc : IsHomotopyTruncated 0 S_base :=
    (@isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence _ _
      (kanComplex_sectionSpace_left hp _) hProdKan _ heBase_inv 0).2
      (isHomotopyTruncated_zero_prod
        (isHomotopyTruncated_zero_leftMappingSpace hLeft)
        (isHomotopyTruncated_zero_leftMappingSpace hRight))
  -- 3. Check `Function.Bijective (SSet.mapπ₀ (sectionSpaceRestriction _ p q))` using `hUniv z`!
  let rMap : S_cone ⟶ S_base :=
    sectionSpaceRestriction (simplicialLeftConeDiagram.app twoDiscrete.{v}) p q
  refine hasSimplicialHomotopyInverse_of_bijective_mapπ₀ hS_cone_trunc hS_base_trunc rMap ?_
  let eDom : SSet.π₀ S_cone ≃ (HomotopyCategory.mk z ⟶ HomotopyCategory.mk P) :=
    (Equiv.ofBijective _ (bijective_mapπ₀_of_homotopyInverse hevPt)).trans
      (leftMappingComponentsEquiv z P)
  let eProdπ₀ : SSet.π₀ (leftMappingSpace z W₀ ⊗ leftMappingSpace z W₁) ≃
      SSet.π₀ (leftMappingSpace z W₀) × SSet.π₀ (leftMappingSpace z W₁) :=
    LeanFormalizations.Quasicategories.SimplicialComponents.π₀ProdEquiv _ _
  let eCod : SSet.π₀ S_base ≃
      (HomotopyCategory.mk z ⟶ HomotopyCategory.mk W₀) ×
        (HomotopyCategory.mk z ⟶ HomotopyCategory.mk W₁) :=
    (Equiv.ofBijective _ (bijective_mapπ₀_of_homotopyInverse heBase_inv)).trans
      (eProdπ₀.trans ((leftMappingComponentsEquiv z W₀).prodCongr (leftMappingComponentsEquiv z W₁)))
  have hComm : ∀ x : SSet.π₀ S_cone,
      eCod (SSet.mapπ₀ rMap x) =
        (eDom x ≫ homMk (limitConeLeg q k₀), eDom x ≫ homMk (limitConeLeg q k₁)) := by
    intro x
    induction x using SSet.π₀.rec with
    | mk s =>
      have hFoot (b : Bool) :
          rMap ≫ evBase b =
            pointSectionEvaluation p q
              (SSet.const (Bool.rec k₀ k₁ b) ≫ simplicialJoinInr (Δ[0] : SSet.{v}) twoDiscrete.{v}) ≫
            eqToHom (congrArg (fun a : (Δ[0] : SSet.{v}) ⟶ C ↦ pullback p a)
              (by rw [Category.assoc, SSet.const_comp]; cases b <;> rfl)) ≫
            (simplicialUndercategoryPointFiberIsoLeftMappingSpace z (Bool.rec W₀ W₁ b)).hom := by
        dsimp only [rMap, evBase, eFoot, Iso.trans_hom, eqToIso]
        have hC : cCop.inj b ≫ simplicialLeftConeDiagram.app twoDiscrete.{v} =
            (SSet.const (Bool.rec k₀ k₁ b) : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}) ≫
              simplicialLeftConeDiagram.app twoDiscrete.{v} := by
          change (if b then (coprod.inr : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}) else coprod.inl) ≫ _ = _
          rw [hConstK b]; cases b <;> rfl
        have hEq : sectionSpaceRestriction (simplicialLeftConeDiagram.app twoDiscrete.{v}) p q ≫
            sectionSpaceRestriction (cCop.inj b) p (simplicialLeftConeDiagram.app twoDiscrete.{v} ≫ q) ≫
            (pointSectionSpaceIso p _).hom ≫
            eqToHom (congrArg (fun a : (Δ[0] : SSet.{v}) ⟶ C ↦ pullback p a) (hBaseFootEq b)) =
            pointSectionEvaluation p q
              (SSet.const (Bool.rec k₀ k₁ b) ≫ simplicialJoinInr (Δ[0] : SSet.{v}) twoDiscrete.{v}) ≫
            eqToHom (congrArg (fun a : (Δ[0] : SSet.{v}) ⟶ C ↦ pullback p a)
              (by rw [Category.assoc, SSet.const_comp]; cases b <;> rfl)) := by
          let qCone : simplicialLeftConeFunctor.obj twoDiscrete.{v} ⟶ C := q
          apply pullback.hom_ext
          · have hFootR : ((SSet.const (Bool.rec k₀ k₁ b) : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}) ≫
                simplicialLeftConeDiagram.app twoDiscrete.{v}) ≫ qCone =
                (SSet.const (Bool.rec W₀ W₁ b) : (Δ[0] : SSet.{v}) ⟶ C) := by
              rw [← hC, Category.assoc]; exact hBaseFootEq b
            have hLHS : (sectionSpaceRestriction (simplicialLeftConeDiagram.app twoDiscrete.{v}) p qCone ≫
                sectionSpaceRestriction (cCop.inj b) p (simplicialLeftConeDiagram.app twoDiscrete.{v} ≫ qCone) ≫
                (pointSectionSpaceIso p _).hom ≫
                eqToHom (congrArg (fun a : (Δ[0] : SSet.{v}) ⟶ C ↦ pullback p a) (hBaseFootEq b))) ≫
                pullback.fst p (SSet.const (Bool.rec W₀ W₁ b)) =
                pullback.fst ((ihom (simplicialLeftConeFunctor.obj twoDiscrete.{v})).map p)
                    (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint qCone) ≫
                  (MonoidalClosed.pre (cCop.inj b ≫ simplicialLeftConeDiagram.app twoDiscrete.{v})).app _ ≫
                  LeanFormalizations.Quasicategories.pointCotensorNatIso.hom.app _ := by
              have hStep1 : sectionSpaceRestriction (cCop.inj b) p
                    (simplicialLeftConeDiagram.app twoDiscrete.{v} ≫ qCone) ≫
                  pullback.fst ((ihom (Δ[0] : SSet.{v})).map p)
                    (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint
                      (cCop.inj b ≫ simplicialLeftConeDiagram.app twoDiscrete.{v} ≫ qCone)) =
                  pullback.fst ((ihom twoDiscrete.{v}).map p)
                    (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint
                      (simplicialLeftConeDiagram.app twoDiscrete.{v} ≫ qCone)) ≫
                    (MonoidalClosed.pre (cCop.inj b)).app (simplicialUndercategory (SSet.const z)) :=
                pullback.lift_fst _ _ _
              have hStep2 : sectionSpaceRestriction (simplicialLeftConeDiagram.app twoDiscrete.{v}) p qCone ≫
                  pullback.fst ((ihom twoDiscrete.{v}).map p)
                    (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint
                      (simplicialLeftConeDiagram.app twoDiscrete.{v} ≫ qCone)) =
                  pullback.fst ((ihom (simplicialLeftConeFunctor.obj twoDiscrete.{v})).map p)
                    (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint qCone) ≫
                    (MonoidalClosed.pre (simplicialLeftConeDiagram.app twoDiscrete.{v})).app
                      (simplicialUndercategory (SSet.const z)) :=
                pullback.lift_fst _ _ _
              simp only [Category.assoc]
              rw [LeanFormalizations.Quasicategories.pullback_fst_after_point_cast p (hBaseFootEq b),
                LeanFormalizations.Quasicategories.pointSectionSpaceIso_hom_fst,
                ← Category.assoc (sectionSpaceRestriction (cCop.inj b) _ _), hStep1,
                Category.assoc, ← Category.assoc (sectionSpaceRestriction _ _ _), hStep2]
              simp only [Category.assoc]
              congr 1
            have hRHS : (pointSectionEvaluation p qCone
                ((SSet.const (Bool.rec k₀ k₁ b) : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}) ≫
                  simplicialLeftConeDiagram.app twoDiscrete.{v}) ≫
                eqToHom (congrArg (fun a : (Δ[0] : SSet.{v}) ⟶ C ↦ pullback p a) hFootR)) ≫
                pullback.fst p (SSet.const (Bool.rec W₀ W₁ b)) =
                pullback.fst ((ihom (simplicialLeftConeFunctor.obj twoDiscrete.{v})).map p)
                    (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint qCone) ≫
                  (MonoidalClosed.pre ((SSet.const (Bool.rec k₀ k₁ b) : (Δ[0] : SSet.{v}) ⟶ twoDiscrete.{v}) ≫
                    simplicialLeftConeDiagram.app twoDiscrete.{v})).app _ ≫
                  LeanFormalizations.Quasicategories.pointCotensorNatIso.hom.app _ := by
              dsimp only [pointSectionEvaluation, sectionSpaceRestriction]
              simp only [Category.assoc]
              rw [LeanFormalizations.Quasicategories.pullback_fst_after_point_cast p hFootR,
                LeanFormalizations.Quasicategories.pointSectionSpaceIso_hom_fst,
                pullback.lift_fst_assoc, Category.assoc]
            exact hLHS.trans (by rw [hC]; exact hRHS.symm)
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        simp only [← Category.assoc] at hEq ⊢
        exact congrArg (· ≫ (simplicialUndercategoryPointFiberIsoLeftMappingSpace z (Bool.rec W₀ W₁ b)).hom) hEq
      have hDomVal : eDom (SSet.π₀.mk s) =
          leftMappingComponentsEquiv z P (SSet.π₀.mk (evPt.app (op ⦋0⦌) s)) := by
        dsimp only [eDom]
        rw [Equiv.trans_apply, Equiv.ofBijective_apply, SSet.mapπ₀_mk]
      have h0 : (eCod (SSet.mapπ₀ rMap (SSet.π₀.mk s))).1 =
          eDom (SSet.π₀.mk s) ≫ homMk (limitConeLeg q k₀) := by
        rw [hDomVal]
        dsimp only [eCod, eProdπ₀, eBase]
        rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.ofBijective_apply,
          SSet.mapπ₀_mk, SSet.mapπ₀_mk,
          LeanFormalizations.Quasicategories.SimplicialComponents.π₀ProdEquiv_mk,
          Equiv.prodCongr_apply]
        dsimp only [Prod.map]
        change leftMappingComponentsEquiv z W₀
          (SSet.π₀.mk ((rMap ≫ evBase false).app (op ⦋0⦌) s)) = _
        rw [hFoot false]
        exact (sectionSpace_leg_comp_homMk q z k₀ s).symm
      have h1 : (eCod (SSet.mapπ₀ rMap (SSet.π₀.mk s))).2 =
          eDom (SSet.π₀.mk s) ≫ homMk (limitConeLeg q k₁) := by
        rw [hDomVal]
        dsimp only [eCod, eProdπ₀, eBase]
        rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.ofBijective_apply,
          SSet.mapπ₀_mk, SSet.mapπ₀_mk,
          LeanFormalizations.Quasicategories.SimplicialComponents.π₀ProdEquiv_mk,
          Equiv.prodCongr_apply]
        dsimp only [Prod.map]
        change leftMappingComponentsEquiv z W₁
          (SSet.π₀.mk ((rMap ≫ evBase true).app (op ⦋0⦌) s)) = _
        rw [hFoot true]
        exact (sectionSpace_leg_comp_homMk q z k₁ s).symm
      exact Prod.ext h0 h1
  have hCompBij : Function.Bijective (eCod ∘ SSet.mapπ₀ rMap ∘ eDom.symm) := by
    have hEqFun : (eCod ∘ SSet.mapπ₀ rMap ∘ eDom.symm) =
        fun f ↦ (f ≫ homMk (limitConeLeg q k₀), f ≫ homMk (limitConeLeg q k₁)) := by
      funext f
      dsimp only [Function.comp_apply]
      rw [hComm, Equiv.apply_symm_apply]
    rw [hEqFun]
    exact hUniv z
  have h1 := hCompBij.comp eDom.bijective
  have h2 : Function.Bijective (eCod.symm ∘
      (eCod ∘ SSet.mapπ₀ rMap ∘ eDom.symm) ∘ eDom) := eCod.symm.bijective.comp h1
  have hEqId : eCod.symm ∘ (eCod ∘ SSet.mapπ₀ rMap ∘ eDom.symm) ∘ eDom = SSet.mapπ₀ rMap := by
    funext x
    dsimp only [Function.comp_apply]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hEqId ▸ h2

end TruncatedBinaryProduct

/-! ### Section 5B: Natural bijection `Hom_{Ho(RTop)}(Z, Shv(X)) ≃ FrameHom (Opens X) (SubterminalClass Z)` -/

section HomotopyHomEquivFrameHom

private theorem vertexCarrier_toposVertex {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    vertexCarrier (toposVertex hX).1 = X := by
  dsimp only [vertexCarrier, toposVertex]
  rw [Equiv.apply_symm_apply]
  rfl

private def transportGeometricMorphism {X X' Y Y' : SSet.{u + 1}}
    (hX : X = X') (hY : Y = Y') (p : GeometricMorphism.{u, u + 1} X Y) :
    GeometricMorphism.{u, u + 1} X' Y' := by
  subst hX; subst hY; exact p

private theorem transportGeometricMorphism_pushforward {X X' Y Y' : SSet.{u + 1}}
    (hX : X = X') (hY : Y = Y') (p : GeometricMorphism.{u, u + 1} X Y) :
    (transportGeometricMorphism hX hY p).pushforward =
      eqToHom hX.symm ≫ p.pushforward ≫ eqToHom hY := by
  subst hX; subst hY; simp [transportGeometricMorphism]

/-- The edge in `rTop.{u}` associated to a geometric morphism `p : X ⟶ Y`. -/
def geometricMorphismToEdge {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    (rTop.{u} : SSet.{u + 2}).Edge (toposVertex p.sourceTopos) (toposVertex p.targetTopos) :=
  Edge.mk (SSet.yonedaEquiv (geometricMorphismEdge p))
    (by
      apply Subtype.ext
      apply catInfinity.vertexEquiv.{u + 1}.injective
      change catInfinity.vertexEquiv.{u + 1}
        ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.ι))) =
        catInfinity.vertexEquiv.{u + 1} (toposVertex p.sourceTopos).1
      rw [geometricMorphismEdge_ι]
      have h1 := ((catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory p.sourceTopos)
        (toSmallQuasicategory p.targetTopos)).symm p.pushforward).property.1
      change catInfinity.vertexEquiv.{u + 1} (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ _)) = _ at h1
      rw [stdSimplex.yonedaEquiv_δ_comp] at h1
      dsimp only [toposVertex]; rw [Equiv.apply_symm_apply]
      exact h1)
    (by
      apply Subtype.ext
      apply catInfinity.vertexEquiv.{u + 1}.injective
      change catInfinity.vertexEquiv.{u + 1}
        ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.ι))) =
        catInfinity.vertexEquiv.{u + 1} (toposVertex p.targetTopos).1
      rw [geometricMorphismEdge_ι]
      have h0 := ((catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory p.sourceTopos)
        (toSmallQuasicategory p.targetTopos)).symm p.pushforward).property.2
      change catInfinity.vertexEquiv.{u + 1} (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ _)) = _ at h0
      rw [stdSimplex.yonedaEquiv_δ_comp] at h0
      dsimp only [toposVertex]; rw [Equiv.apply_symm_apply]
      exact h0)

private theorem edgePushforward_geometricMorphismToEdge {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) :
    edgePushforward (geometricMorphismToEdge p) =
      eqToHom (vertexCarrier_toposVertex p.sourceTopos) ≫ p.pushforward ≫
        eqToHom (vertexCarrier_toposVertex p.targetTopos).symm := by
  have h1 : vertexCarrier (toposVertex p.sourceTopos).1 = X := vertexCarrier_toposVertex _
  have h2 : vertexCarrier (toposVertex p.targetTopos).1 = Y := vertexCarrier_toposVertex _
  have hEq : (catInfinity.vertexEquiv.{u + 1} (toposVertex p.sourceTopos).1) =
      toSmallQuasicategory p.sourceTopos := by
    dsimp only [toposVertex]; exact Equiv.apply_symm_apply _ _
  have hEq2 : (catInfinity.vertexEquiv.{u + 1} (toposVertex p.targetTopos).1) =
      toSmallQuasicategory p.targetTopos := by
    dsimp only [toposVertex]; exact Equiv.apply_symm_apply _ _
  have hgen : ∀ (A B : catInfinitySimplicial.{u + 1}) (hA : A = toSmallQuasicategory p.sourceTopos)
      (hB : B = toSmallQuasicategory p.targetTopos)
      (c : CoherentNerveEdge A B)
      (hc : c.val = ((catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory p.sourceTopos)
        (toSmallQuasicategory p.targetTopos)).symm p.pushforward).val),
      catInfinity.edgeEquiv.{u + 1} A B c =
        eqToHom (congrArg Subtype.val hA) ≫ p.pushforward ≫ eqToHom (congrArg Subtype.val hB).symm := by
    rintro _ _ rfl rfl c hc
    have hc' : c = (catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory p.sourceTopos)
        (toSmallQuasicategory p.targetTopos)).symm p.pushforward := Subtype.ext hc
    rw [hc']
    have hA : (catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory p.sourceTopos)
        (toSmallQuasicategory p.targetTopos))
        ((catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory p.sourceTopos)
          (toSmallQuasicategory p.targetTopos)).symm p.pushforward) = p.pushforward :=
      Equiv.apply_symm_apply _ _
    exact hA.trans (by
      change p.pushforward = eqToHom rfl ≫ p.pushforward ≫ eqToHom rfl
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id])
  exact hgen _ _ hEq hEq2 _ (by
    change SSet.yonedaEquiv.symm (geometricMorphismToEdge p).edge.1 = _
    change SSet.yonedaEquiv.symm (rTop.ι.app (op ⦋1⦌) (SSet.yonedaEquiv (geometricMorphismEdge p))) = _
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, geometricMorphismEdge_ι])

/-- **Homotopy-category representability of `Shv(X)` in `RTop` by `Opens X` (HTT 6.4.5.7 for
spatial locales).** For every ∞-topos `v` in `RTop` and every `u`-small topological space `X`,
morphisms `v ⟶ Shv(X)` in `Ho(RTop)` correspond bijectively to frame homomorphisms
`Opens X →_Frm SubterminalClass(v)`. -/
def homotopyHomEquivFrameHom (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    letI : (vertexCarrier v.1).Quasicategory :=
      quasicategory_of_isInfinityTopos (isInfinityTopos_of_mem_rTop v)
    letI : Order.Frame (SubterminalClass (vertexCarrier v.1)) :=
      subterminalClassFrame (isInfinityTopos_of_mem_rTop v)
    (HomotopyCategory.mk v ⟶ HomotopyCategory.mk (toposVertex (isInfinityTopos_sheavesOfSpace X))) ≃
      FrameHom (Opens X) (SubterminalClass (vertexCarrier v.1)) := by
  let hv : IsInfinityTopos.{u, u + 1} (vertexCarrier v.1) := isInfinityTopos_of_mem_rTop v
  let : (vertexCarrier v.1).Quasicategory := quasicategory_of_isInfinityTopos hv
  let : Order.Frame (SubterminalClass (vertexCarrier v.1)) := subterminalClassFrame hv
  let hShv := isInfinityTopos_sheavesOfSpace X
  let hCarry : vertexCarrier (toposVertex hShv).1 = (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
    vertexCarrier_toposVertex hShv
  -- Extract a geometric morphism `vertexCarrier v.1 ⟶ Shv(X)` from an edge `v ⟶ toposVertex hShv`.
  let geomOfEdge (e : (rTop.{u} : SSet.{u + 2}).Edge v (toposVertex hShv)) :
      GeometricMorphism.{u, u + 1} (vertexCarrier v.1) (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
    transportGeometricMorphism rfl hCarry (exists_geometricMorphism_edgePushforward e).choose
  have hGeomPush (e : (rTop.{u} : SSet.{u + 2}).Edge v (toposVertex hShv)) :
      (geomOfEdge e).pushforward = edgePushforward e ≫ eqToHom hCarry := by
    dsimp only [geomOfEdge]
    rw [transportGeometricMorphism_pushforward, eqToHom_refl, Category.id_comp,
      (exists_geometricMorphism_edgePushforward e).choose_spec]
  let toFun : (HomotopyCategory.mk v ⟶ HomotopyCategory.mk (toposVertex hShv)) →
      FrameHom (Opens X) (SubterminalClass (vertexCarrier v.1)) := fun g ↦
    geometricMorphismFrameHom hv (geomOfEdge (exists_edge_of_homotopyCategory_hom g).choose)
  have hToFun_mk (e : (rTop.{u} : SSet.{u + 2}).Edge v (toposVertex hShv)) :
      toFun (homMk e) = geometricMorphismFrameHom hv (geomOfEdge e) := by
    let e' := (exists_edge_of_homotopyCategory_hom (homMk e)).choose
    have he' : homMk e' = homMk e := (exists_edge_of_homotopyCategory_hom (homMk e)).choose_spec
    have hAre : AreHomotopic (edgePushforward e') (edgePushforward e) :=
      (homMk_eq_homMk_rTop_iff e' e).1 he'
    have hAreG : AreHomotopic (geomOfEdge e').pushforward (geomOfEdge e).pushforward := by
      rw [hGeomPush e', hGeomPush e]
      exact AreHomotopic.comp_right (eqToHom hCarry) hAre
    exact geometricMorphismFrameHom_eq_of_areHomotopic hv hAreG
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro g₁ g₂ hEq
    obtain ⟨e₁, he₁⟩ := exists_edge_of_homotopyCategory_hom g₁
    obtain ⟨e₂, he₂⟩ := exists_edge_of_homotopyCategory_hom g₂
    let e₁' : (rTop.{u} : SSet.{u + 2}).Edge v (toposVertex hShv) := e₁
    let e₂' : (rTop.{u} : SSet.{u + 2}).Edge v (toposVertex hShv) := e₂
    have hg₁ : g₁ = homMk e₁' := he₁.symm
    have hg₂ : g₂ = homMk e₂' := he₂.symm
    rw [hg₁, hg₂] at hEq ⊢
    rw [hToFun_mk e₁', hToFun_mk e₂'] at hEq
    have hAreG : AreHomotopic (geomOfEdge e₁').pushforward (geomOfEdge e₂').pushforward :=
      areHomotopic_of_geometricMorphismFrameHom_eq hv hEq
    have hAre : AreHomotopic (edgePushforward e₁') (edgePushforward e₂') := by
      have h1 := AreHomotopic.comp_right (eqToHom hCarry.symm) hAreG
      rw [hGeomPush e₁', hGeomPush e₂', Category.assoc, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id, Category.comp_id] at h1
      exact h1
    exact (homMk_eq_homMk_rTop_iff e₁' e₂').2 hAre
  · intro φ
    obtain ⟨p, hp⟩ := exists_geometricMorphism_of_frameHom hv φ
    let p' : GeometricMorphism.{u, u + 1} (vertexCarrier v.1) (vertexCarrier (toposVertex hShv).1) :=
      transportGeometricMorphism rfl hCarry.symm p
    obtain ⟨e, he⟩ := exists_edgePushforward_eq p'
    refine ⟨homMk e, ?_⟩
    rw [hToFun_mk e]
    have hPushEq : (geomOfEdge e).pushforward = p.pushforward := by
      rw [hGeomPush e, he]
      dsimp only [p']
      rw [transportGeometricMorphism_pushforward]
      simp
    exact (geometricMorphismFrameHom_eq_of_areHomotopic hv (hPushEq ▸ AreHomotopic.refl _)).trans hp

/-- Naturality of `homotopyHomEquivFrameHom` under postcomposition with `sheafGeometricMorphism f`
for any continuous map `f : C(X, Y)`. -/
theorem homotopyHomEquivFrameHom_comp_sheafGeometricMorphism
    (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌)
    {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y] [Small.{u} X] [Small.{u} Y]
    (f : C(X, Y))
    (g : HomotopyCategory.mk v ⟶ HomotopyCategory.mk (toposVertex (isInfinityTopos_sheavesOfSpace X))) :
    letI : (vertexCarrier v.1).Quasicategory :=
      quasicategory_of_isInfinityTopos (isInfinityTopos_of_mem_rTop v)
    letI : Order.Frame (SubterminalClass (vertexCarrier v.1)) :=
      subterminalClassFrame (isInfinityTopos_of_mem_rTop v)
    homotopyHomEquivFrameHom v Y (g ≫ homMk (geometricMorphismToEdge (sheafGeometricMorphism f))) =
      (homotopyHomEquivFrameHom v X g).comp (Opens.comap f) := by
  let hv : IsInfinityTopos.{u, u + 1} (vertexCarrier v.1) := isInfinityTopos_of_mem_rTop v
  let : (vertexCarrier v.1).Quasicategory := quasicategory_of_isInfinityTopos hv
  let : Order.Frame (SubterminalClass (vertexCarrier v.1)) := subterminalClassFrame hv
  let hShvX := isInfinityTopos_sheavesOfSpace X
  let hShvY := isInfinityTopos_sheavesOfSpace Y
  let hCarryX : vertexCarrier (toposVertex hShvX).1 = (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
    vertexCarrier_toposVertex hShvX
  let hCarryY : vertexCarrier (toposVertex hShvY).1 = (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) :=
    vertexCarrier_toposVertex hShvY
  obtain ⟨eX₀, heX₀⟩ := exists_edge_of_homotopyCategory_hom g
  let eX : (rTop.{u} : SSet.{u + 2}).Edge v (toposVertex hShvX) := eX₀
  have hg : g = homMk eX := heX₀.symm
  rw [hg]
  let eF := geometricMorphismToEdge (sheafGeometricMorphism f)
  obtain ⟨eComp₀, heComp₀⟩ := exists_edge_of_homotopyCategory_hom (homMk eX ≫ homMk eF)
  let eComp : (rTop.{u} : SSet.{u + 2}).Edge v (toposVertex hShvY) := eComp₀
  have heComp : homMk eComp = homMk eX ≫ homMk eF := heComp₀
  have hAreComp : AreHomotopic (edgePushforward eComp) (edgePushforward eX ≫ edgePushforward eF) :=
    (homMk_comp_homMk_rTop_iff eX eF eComp).1 heComp.symm
  -- Express both sides via `geometricMorphismFrameHom`!
  let pX : GeometricMorphism.{u, u + 1} (vertexCarrier v.1) (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
    transportGeometricMorphism rfl hCarryX (exists_geometricMorphism_edgePushforward eX).choose
  have hpX_push : pX.pushforward = edgePushforward eX ≫ eqToHom hCarryX := by
    have hT := transportGeometricMorphism_pushforward rfl hCarryX
      (exists_geometricMorphism_edgePushforward eX).choose
    rw [eqToHom_refl, Category.id_comp, (exists_geometricMorphism_edgePushforward eX).choose_spec] at hT
    exact hT
  let pComp : GeometricMorphism.{u, u + 1} (vertexCarrier v.1) (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) :=
    transportGeometricMorphism rfl hCarryY (exists_geometricMorphism_edgePushforward eComp).choose
  have hpComp_push : pComp.pushforward = edgePushforward eComp ≫ eqToHom hCarryY := by
    have hT := transportGeometricMorphism_pushforward rfl hCarryY
      (exists_geometricMorphism_edgePushforward eComp).choose
    rw [eqToHom_refl, Category.id_comp, (exists_geometricMorphism_edgePushforward eComp).choose_spec] at hT
    exact hT
  have hAreFull : AreHomotopic pComp.pushforward (pX.comp (sheafGeometricMorphism f)).pushforward := by
    change AreHomotopic pComp.pushforward (pX.pushforward ≫ (sheafGeometricMorphism f).pushforward)
    rw [hpComp_push, hpX_push]
    have h1 := AreHomotopic.comp_right (eqToHom hCarryY) hAreComp
    dsimp only [eF] at h1
    rw [Category.assoc, edgePushforward_geometricMorphismToEdge (sheafGeometricMorphism f),
      Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h1
    simpa only [Category.assoc] using h1
  have hEqVal : ∀ (Z : Type (u + 1)) [TopologicalSpace Z] [Small.{u} Z]
      (e : (rTop.{u} : SSet.{u + 2}).Edge v (toposVertex (isInfinityTopos_sheavesOfSpace Z))),
      homotopyHomEquivFrameHom v Z (homMk e) =
        geometricMorphismFrameHom hv (transportGeometricMorphism rfl
          (vertexCarrier_toposVertex (isInfinityTopos_sheavesOfSpace Z))
          (exists_geometricMorphism_edgePushforward e).choose) := by
    intro Z _ _ e
    let e'0 := (exists_edge_of_homotopyCategory_hom (homMk e)).choose
    let e' : (rTop.{u} : SSet.{u + 2}).Edge v (toposVertex (isInfinityTopos_sheavesOfSpace Z)) := e'0
    have he' : homMk e' = homMk e := (exists_edge_of_homotopyCategory_hom (homMk e)).choose_spec
    have hAre := (homMk_eq_homMk_rTop_iff e' e).1 he'
    change geometricMorphismFrameHom hv (transportGeometricMorphism rfl
        (vertexCarrier_toposVertex (isInfinityTopos_sheavesOfSpace Z))
        (exists_geometricMorphism_edgePushforward e').choose) = _
    refine geometricMorphismFrameHom_eq_of_areHomotopic hv ?_
    rw [transportGeometricMorphism_pushforward, transportGeometricMorphism_pushforward,
      eqToHom_refl, Category.id_comp, Category.id_comp,
      (exists_geometricMorphism_edgePushforward e').choose_spec,
      (exists_geometricMorphism_edgePushforward e).choose_spec]
    exact AreHomotopic.comp_right _ hAre
  change homotopyHomEquivFrameHom v Y (homMk eX ≫ homMk eF) = _
  rw [← heComp, hEqVal Y eComp, hEqVal X eX]
  exact (geometricMorphismFrameHom_eq_of_areHomotopic hv hAreFull).trans
    (geometricMorphismFrameHom_comp_sheafGeometricMorphism hv pX f)

end HomotopyHomEquivFrameHom

/-! ### Section 5C: HTT Proposition 7.3.1.11 — Pullback square in `RTop` for locally compact `X` -/

section PullbackSquare

private theorem homMk_eq_of_edge_eq {C : SSet.{v}} [C.Quasicategory] {x y x' y' : C _⦋0⦌}
    (e : C.Edge x y) (e' : C.Edge x' y') (hx : x = x') (hy : y = y') (he : e.edge = e'.edge) :
    homMk e = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e' ≫
      eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
  subst hx; subst hy
  have : e = e' := Edge.ext he
  subst this; simp

private theorem productSpanOfSquare_leg_inl
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ
        (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2})) ≫
      productSpanOfSquare σ = squareTopEdge σ := by
  dsimp only [productSpanOfSquare, squareTopEdge]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  have hMap : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ
        (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2})) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ twoDiscreteToHorn22.{u + 2}) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ
        (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)) := by
    rw [← Functor.map_comp, prod_comp, Category.id_comp, twoDiscreteToHorn22, coprod.inl_desc]
  rw [Category.assoc (simplicialJoinStdIso 0 0).inv, hMap]
  have hFace : (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)) =
      stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.horn₂₂.ι₀₂) := by
    have h1 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
          SimplexCategory.δ (2 : Fin 3) := by decide
      have hn := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
      rw [h, CategoryTheory.Functor.map_id] at hn
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact hn.symm
    rw [← Category.assoc, h1, Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
  rw [hFace, horn22LeftConeIsoSquare_hom_eq]
  have hCT : (simplicialJoinStdIso.{u + 2} 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.horn₂₂.ι₀₂) =
      LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₀₂ := by
    dsimp only [LeanFormalizations.Quasicategories.cospanConeTriangle,
      LeanFormalizations.Quasicategories.simplicialJoinUnderLeft,
      Functor.comp_map, Under.forget_map, Under.lift_map, Functor.prod'_map,
      Functor.const_obj_map, Functor.id_map, simplicialJoinStdIso, simplicialJoinBifunctor]
    rfl
  rw [hCT]
  calc (stdSimplex.δ (2 : Fin 3) ≫ LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₀₂) ≫
          cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom
      = stdSimplex.δ (2 : Fin 3) ≫
          (LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₀₂ ≫
            cospanConeProductIso.hom) ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom := by
        simp only [Category.assoc]
    _ = stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 0 ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom := by
        rw [cospanConeProductIso_triangleZero]
    _ = SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, braiding_hom_fst, SSet.ι₀_fst]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.ext; intro i; fin_cases i <;> rfl
        · rw [Category.assoc, Category.assoc, braiding_hom_snd, SSet.ι₀_snd]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.ext; intro i; fin_cases i <;> rfl

private theorem productSpanOfSquare_leg_inr
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ
        (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2})) ≫
      productSpanOfSquare σ = squareLeftEdge σ := by
  dsimp only [productSpanOfSquare, squareLeftEdge]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  have hMap : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ
        (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2})) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ twoDiscreteToHorn22.{u + 2}) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ
        (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)) := by
    rw [← Functor.map_comp, prod_comp, Category.id_comp, twoDiscreteToHorn22, coprod.inr_desc]
  rw [Category.assoc (simplicialJoinStdIso 0 0).inv, hMap]
  have hFace : (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)) =
      stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.horn₂₂.ι₁₂) := by
    have h1 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
          SimplexCategory.δ (2 : Fin 3) := by decide
      have hn := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
      rw [h, CategoryTheory.Functor.map_id] at hn
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact hn.symm
    rw [← Category.assoc, h1, Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
  rw [hFace, horn22LeftConeIsoSquare_hom_eq]
  have hCT : (simplicialJoinStdIso.{u + 2} 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.horn₂₂.ι₁₂) =
      LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₁₂ := by
    dsimp only [LeanFormalizations.Quasicategories.cospanConeTriangle,
      LeanFormalizations.Quasicategories.simplicialJoinUnderLeft,
      Functor.comp_map, Under.forget_map, Under.lift_map, Functor.prod'_map,
      Functor.const_obj_map, Functor.id_map, simplicialJoinStdIso, simplicialJoinBifunctor]
    rfl
  rw [hCT]
  calc (stdSimplex.δ (2 : Fin 3) ≫ LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₁₂) ≫
          cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom
      = stdSimplex.δ (2 : Fin 3) ≫
          (LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₁₂ ≫
            cospanConeProductIso.hom) ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom := by
        simp only [Category.assoc]
    _ = stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 1 ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom := by
        rw [cospanConeProductIso_triangleOne]
    _ = leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, braiding_hom_fst]
          change _ = leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ fst (Δ[1] : SSet.{u + 2}) Δ[1]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.ext; intro i; fin_cases i <;> rfl
        · rw [Category.assoc, Category.assoc, braiding_hom_snd]
          change _ = leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ snd (Δ[1] : SSet.{u + 2}) Δ[1]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.ext; intro i; fin_cases i <;> rfl

/-- **HTT Proposition 7.3.1.11 (general square form).** Let `X` and `Y` be `u`-small topological
spaces with `X` locally compact (`IsLocallyCompactHTT X`). Any commutative square
`σ : Δ¹ ⊗ Δ¹ ⟶ RTop` whose top edge is `(π_X)_* : Shv(X × Y) ⟶ Shv(X)`, whose left edge is
`(π_Y)_* : Shv(X × Y) ⟶ Shv(Y)`, and whose `(1, 1)`-corner is final in `RTop` is a pullback square
in `RTop`. -/
theorem isPullbackSquare_of_locallyCompactProduct_sides
    {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y] [Small.{u} X] [Small.{u} Y]
    (hX : IsLocallyCompactHTT X)
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hTop : squareTopEdge σ = geometricMorphismEdge (sheafGeometricMorphism (ContinuousMap.fst : C(X × Y, X))))
    (hLeft : squareLeftEdge σ = geometricMorphismEdge (sheafGeometricMorphism (ContinuousMap.snd : C(X × Y, Y))))
    (hFin : IsFinal (rTop.{u} : SSet.{u + 2}) (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) :
    IsPullbackSquare σ := by
  rw [isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal σ hFin]
  let q := productSpanOfSquare σ
  let k₀ : twoDiscrete.{u + 2} _⦋0⦌ :=
    (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let k₁ : twoDiscrete.{u + 2} _⦋0⦌ :=
    (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let eFst := geometricMorphismToEdge (sheafGeometricMorphism (ContinuousMap.fst : C(X × Y, X)))
  let eSnd := geometricMorphismToEdge (sheafGeometricMorphism (ContinuousMap.snd : C(X × Y, Y)))
  have hConstK₀ : (SSet.const k₀ : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}) = coprod.inl := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    exact congrArg ((coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _).symm)
  have hConstK₁ : (SSet.const k₁ : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}) = coprod.inr := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    exact congrArg ((coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _).symm)
  have hLeg0_edge : (limitConeLeg q k₀).edge = eFst.edge := by
    rw [limitConeLeg_edge, hConstK₀, productSpanOfSquare_leg_inl, hTop]; rfl
  have hLeg1_edge : (limitConeLeg q k₁).edge = eSnd.edge := by
    rw [limitConeLeg_edge, hConstK₁, productSpanOfSquare_leg_inr, hLeft]; rfl
  have hApexEq : limitConeApex q = toposVertex (isInfinityTopos_sheavesOfSpace (X × Y)) := by
    have h := (limitConeLeg q k₀).src_eq.symm.trans
      ((congrArg ((rTop.{u} : SSet.{u + 2}).δ 1) hLeg0_edge).trans eFst.src_eq)
    exact h
  have hLeftEq : (simplicialJoinInr (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫ q).app (op ⦋0⦌) k₀ =
      toposVertex (isInfinityTopos_sheavesOfSpace X) :=
    (limitConeLeg q k₀).tgt_eq.symm.trans
      ((congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) hLeg0_edge).trans eFst.tgt_eq)
  have hRightEq : (simplicialJoinInr (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫ q).app (op ⦋0⦌) k₁ =
      toposVertex (isInfinityTopos_sheavesOfSpace Y) :=
    (limitConeLeg q k₁).tgt_eq.symm.trans
      ((congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) hLeg1_edge).trans eSnd.tgt_eq)
  have hApexTrunc : IsTruncatedObject 0 (limitConeApex q) :=
    hApexEq.symm ▸ isTruncatedObject_zero_sheavesOfSpace_rTop (X × Y)
  have hLeftTrunc : IsTruncatedObject 0
      ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫ q).app (op ⦋0⦌) k₀) :=
    hLeftEq.symm ▸ isTruncatedObject_zero_sheavesOfSpace_rTop X
  have hRightTrunc : IsTruncatedObject 0
      ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫ q).app (op ⦋0⦌) k₁) :=
    hRightEq.symm ▸ isTruncatedObject_zero_sheavesOfSpace_rTop Y
  refine isLimitDiagram_binaryProduct_of_isTruncatedObject_zero q hApexTrunc hLeftTrunc hRightTrunc
    fun v ↦ ?_
  -- Transport along the literal vertex equalities `hApexEq`, `hLeftEq`, `hRightEq` and apply
  -- `homotopyHomEquivFrameHom` + `LocallyCompactLocales.opensProdFrameDesc`!
  have hLeg0_hom : homMk (limitConeLeg q k₀) =
      eqToHom (congrArg HomotopyCategory.mk hApexEq) ≫ homMk eFst ≫
        eqToHom (congrArg HomotopyCategory.mk hLeftEq.symm) :=
    homMk_eq_of_edge_eq (limitConeLeg q k₀) eFst hApexEq hLeftEq hLeg0_edge
  have hLeg1_hom : homMk (limitConeLeg q k₁) =
      eqToHom (congrArg HomotopyCategory.mk hApexEq) ≫ homMk eSnd ≫
        eqToHom (congrArg HomotopyCategory.mk hRightEq.symm) :=
    homMk_eq_of_edge_eq (limitConeLeg q k₁) eSnd hApexEq hRightEq hLeg1_edge
  let hv : IsInfinityTopos.{u, u + 1} (vertexCarrier v.1) := isInfinityTopos_of_mem_rTop v
  let : (vertexCarrier v.1).Quasicategory := quasicategory_of_isInfinityTopos hv
  let : Order.Frame (SubterminalClass (vertexCarrier v.1)) := subterminalClassFrame hv
  -- The frame-homomorphism product universal property is an explicit `Equiv`!
  let eFrame : FrameHom (Opens (X × Y)) (SubterminalClass (vertexCarrier v.1)) ≃
      FrameHom (Opens X) (SubterminalClass (vertexCarrier v.1)) ×
        FrameHom (Opens Y) (SubterminalClass (vertexCarrier v.1)) :=
    { toFun := fun φ ↦ (φ.comp (Opens.comap ContinuousMap.fst), φ.comp (Opens.comap ContinuousMap.snd))
      invFun := fun fg ↦ opensProdFrameDesc hX fg.1 fg.2
      left_inv := fun φ ↦ (opensProdFrameDesc_unique hX _ _ φ rfl rfl).symm
      right_inv := fun ⟨f, g⟩ ↦ Prod.ext (opensProdFrameDesc_comp_fst hX f g)
        (opensProdFrameDesc_comp_snd hX f g) }
  let eDom : (HomotopyCategory.mk v ⟶ HomotopyCategory.mk (limitConeApex q)) ≃
      FrameHom (Opens (X × Y)) (SubterminalClass (vertexCarrier v.1)) :=
    (Equiv.cast (congrArg (fun x ↦ HomotopyCategory.mk v ⟶ HomotopyCategory.mk x) hApexEq)).trans
      (homotopyHomEquivFrameHom v (X × Y))
  let eCod : ((HomotopyCategory.mk v ⟶
        HomotopyCategory.mk ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫ q).app
          (op ⦋0⦌) k₀)) ×
      (HomotopyCategory.mk v ⟶
        HomotopyCategory.mk ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫ q).app
          (op ⦋0⦌) k₁))) ≃
      FrameHom (Opens X) (SubterminalClass (vertexCarrier v.1)) ×
        FrameHom (Opens Y) (SubterminalClass (vertexCarrier v.1)) :=
    ((Equiv.cast (congrArg (fun x ↦ HomotopyCategory.mk v ⟶ HomotopyCategory.mk x) hLeftEq)).trans
      (homotopyHomEquivFrameHom v X)).prodCongr
      ((Equiv.cast (congrArg (fun x ↦ HomotopyCategory.mk v ⟶ HomotopyCategory.mk x) hRightEq)).trans
        (homotopyHomEquivFrameHom v Y))
  have hFactor : (fun f : HomotopyCategory.mk v ⟶ HomotopyCategory.mk (limitConeApex q) ↦
      (f ≫ homMk (limitConeLeg q k₀), f ≫ homMk (limitConeLeg q k₁))) =
      eCod.symm ∘ eFrame ∘ eDom := by
    funext f
    apply eCod.injective
    rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply]
    have hCast : ∀ {a b : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (hab : a = b)
        (m : HomotopyCategory.mk v ⟶ HomotopyCategory.mk a),
        Equiv.cast (congrArg (fun x ↦ HomotopyCategory.mk v ⟶ HomotopyCategory.mk x) hab) m =
          m ≫ eqToHom (congrArg HomotopyCategory.mk hab) := by
      rintro a _ rfl m; simp
    dsimp only [eCod, eDom, eFrame]
    rw [Equiv.prodCongr_apply, Prod.map_apply, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.trans_apply, hCast hLeftEq, hCast hRightEq, hCast hApexEq,
      hLeg0_hom, hLeg1_hom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← Category.assoc f, ← Category.assoc f]
    exact Prod.ext
      (homotopyHomEquivFrameHom_comp_sheafGeometricMorphism v (ContinuousMap.fst : C(X × Y, X)) _)
      (homotopyHomEquivFrameHom_comp_sheafGeometricMorphism v (ContinuousMap.snd : C(X × Y, Y)) _)
  rw [hFactor]
  exact eCod.symm.bijective.comp (eFrame.bijective.comp eDom.bijective)

/-- **HTT Proposition 7.3.1.11 (canonical pullback square with `Shv(*)` corner).** For `u`-small
topological spaces `X` and `Y` with `X` locally compact (`IsLocallyCompactHTT X`), there exists a
pullback square `σ : Δ¹ ⊗ Δ¹ ⟶ RTop`
```
  Shv(X × Y)  ──(π_X)_*──▶  Shv(X)
       │                       │
   (π_Y)_*                 (Γ_X)_*
       ▼                       ▼
     Shv(Y)   ──(Γ_Y)_*──▶  Shv(*)
```
in `RTop`. -/
theorem exists_isPullbackSquare_locallyCompactProduct
    {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y] [Small.{u} X] [Small.{u} Y]
    (hX : IsLocallyCompactHTT X) :
    ∃ σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      squareTopEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism (ContinuousMap.fst : C(X × Y, X))) ∧
      squareLeftEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism (ContinuousMap.snd : C(X × Y, Y))) ∧
      squareRightEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism (ContinuousMap.const X (PUnit.unit : PUnit.{u + 2}))) ∧
      squareBottomEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism (ContinuousMap.const Y (PUnit.unit : PUnit.{u + 2}))) ∧
      IsPullbackSquare σ := by
  let q' := sheafGeometricMorphism (ContinuousMap.fst : C(X × Y, X))
  let p' := sheafGeometricMorphism (ContinuousMap.snd : C(X × Y, Y))
  let p := sheafGeometricMorphism (ContinuousMap.const X (PUnit.unit : PUnit.{u + 2}))
  let q := sheafGeometricMorphism (ContinuousMap.const Y (PUnit.unit : PUnit.{u + 2}))
  have hPushEq : q'.pushforward ≫ p.pushforward = p'.pushforward ≫ q.pushforward := by
    have h1 : (q'.comp p).pushforward =
        (sheafGeometricMorphism ((ContinuousMap.const X (PUnit.unit : PUnit.{u + 2})).comp
          (ContinuousMap.fst : C(X × Y, X)))).pushforward := by
      dsimp only [q', p, GeometricMorphism.comp, sheafGeometricMorphism]
      exact (sheafDirectImage_comp _ _ _).symm
    have h2 : (p'.comp q).pushforward =
        (sheafGeometricMorphism ((ContinuousMap.const Y (PUnit.unit : PUnit.{u + 2})).comp
          (ContinuousMap.snd : C(X × Y, Y)))).pushforward := by
      dsimp only [p', q, GeometricMorphism.comp, sheafGeometricMorphism]
      exact (sheafDirectImage_comp _ _ _).symm
    have hMap : (ContinuousMap.const X (PUnit.unit : PUnit.{u + 2})).comp
        (ContinuousMap.fst : C(X × Y, X)) =
        (ContinuousMap.const Y (PUnit.unit : PUnit.{u + 2})).comp
          (ContinuousMap.snd : C(X × Y, Y)) := by
      ext _
    exact h1.trans ((congrArg (fun f ↦ (sheafGeometricMorphism f).pushforward) hMap).trans h2.symm)
  obtain ⟨σ, hTop, hBot, hLeft, hRight⟩ :=
    exists_toposSquare_of_areHomotopic q' p' p q (hPushEq ▸ AreHomotopic.refl _)
  have hCorner : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) =
      toposVertex (isInfinityTopos_sheavesOfSpace PUnit.{u + 2}) := by
    have h0 : (stdSimplex.δ (0 : Fin 2) ≫ squareRightEdge σ) =
        SSet.const (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
      dsimp only [squareRightEdge]
      rw [← Category.assoc]
      have hV : stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) =
          SSet.const (squareShapeVertex 1 1) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        exact Prod.ext (stdSimplex.obj₀Equiv.injective rfl)
          (stdSimplex.obj₀Equiv.injective rfl)
      rw [hV, SSet.const_comp]
    have h1 := congrArg SSet.yonedaEquiv h0
    rw [SSet.yonedaEquiv_const, hRight, stdSimplex.yonedaEquiv_δ_comp] at h1
    exact h1.symm.trans (geometricMorphismToEdge p).tgt_eq
  refine ⟨σ, hTop, hLeft, hRight, hBot,
    isPullbackSquare_of_locallyCompactProduct_sides hX σ hTop hLeft
      (hCorner.symm ▸ isFinal_sheavesOfSpace_punit_rTop)⟩

/-- **HTT Proposition 7.3.1.11 (spaces corner form).** Variant of
`exists_isPullbackSquare_locallyCompactProduct` whose `(1, 1)`-corner is the ∞-topos `spaces.{u}`
with global-sections morphisms `sheafGlobalSectionsGeometricMorphism X` and
`sheafGlobalSectionsGeometricMorphism Y`. -/
theorem exists_isPullbackSquare_locallyCompactProduct_spaces
    {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y] [Small.{u} X] [Small.{u} Y]
    (hX : IsLocallyCompactHTT X) :
    ∃ σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      squareTopEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism (ContinuousMap.fst : C(X × Y, X))) ∧
      squareLeftEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism (ContinuousMap.snd : C(X × Y, Y))) ∧
      squareRightEdge σ =
        geometricMorphismEdge (sheafGlobalSectionsGeometricMorphism X) ∧
      squareBottomEdge σ =
        geometricMorphismEdge (sheafGlobalSectionsGeometricMorphism Y) ∧
      IsPullbackSquare σ := by
  let q' := sheafGeometricMorphism (ContinuousMap.fst : C(X × Y, X))
  let p' := sheafGeometricMorphism (ContinuousMap.snd : C(X × Y, Y))
  let p := sheafGlobalSectionsGeometricMorphism X
  let q := sheafGlobalSectionsGeometricMorphism Y
  have hPushEq : q'.pushforward ≫ p.pushforward = p'.pushforward ≫ q.pushforward :=
    (sheafGeometricMorphism_comp_globalSections_pushforward
      (ContinuousMap.fst : C(X × Y, X))).trans
      (sheafGeometricMorphism_comp_globalSections_pushforward
        (ContinuousMap.snd : C(X × Y, Y))).symm
  obtain ⟨σ, hTop, hBot, hLeft, hRight⟩ :=
    exists_toposSquare_of_areHomotopic q' p' p q (hPushEq ▸ AreHomotopic.refl _)
  have hCorner : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) =
      toposVertex isInfinityTopos_spaces.{u} := by
    have h0 : (stdSimplex.δ (0 : Fin 2) ≫ squareRightEdge σ) =
        SSet.const (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
      dsimp only [squareRightEdge]
      rw [← Category.assoc]
      have hV : stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) =
          SSet.const (squareShapeVertex 1 1) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        exact Prod.ext (stdSimplex.obj₀Equiv.injective rfl)
          (stdSimplex.obj₀Equiv.injective rfl)
      rw [hV, SSet.const_comp]
    have h1 := congrArg SSet.yonedaEquiv h0
    rw [SSet.yonedaEquiv_const, hRight, stdSimplex.yonedaEquiv_δ_comp] at h1
    exact h1.symm.trans (geometricMorphismToEdge p).tgt_eq
  refine ⟨σ, hTop, hLeft, hRight, hBot,
    isPullbackSquare_of_locallyCompactProduct_sides hX σ hTop hLeft
      (hCorner.symm ▸ isFinal_spaces_rTop)⟩

/-- **HTT Proposition 7.3.1.11 (`Type u` wrapper).** For small topological spaces `X, Y : Type u`
with `IsLocallyCompactHTT X`, the lifted spaces `ULift.{u + 1} X` and `ULift.{u + 1} Y` form a
pullback square of sheaf ∞-topoi in `RTop`. -/
theorem exists_isPullbackSquare_locallyCompactProduct_ulift
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X) :
    ∃ σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      squareTopEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism
          (ContinuousMap.fst : C(ULift.{u + 1} X × ULift.{u + 1} Y, ULift.{u + 1} X))) ∧
      squareLeftEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism
          (ContinuousMap.snd : C(ULift.{u + 1} X × ULift.{u + 1} Y, ULift.{u + 1} Y))) ∧
      squareRightEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism
          (ContinuousMap.const (ULift.{u + 1} X) (PUnit.unit : PUnit.{u + 2}))) ∧
      squareBottomEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism
          (ContinuousMap.const (ULift.{u + 1} Y) (PUnit.unit : PUnit.{u + 2}))) ∧
      IsPullbackSquare σ := by
  have hX' : IsLocallyCompactHTT (ULift.{u + 1} X) := by
    intro U hU x hxU
    obtain ⟨K, hK, hKsub, V, hVo, hxV, hVK⟩ :=
      hX (ULift.up ⁻¹' U) (hU.preimage continuous_uliftUp) x.down hxU
    refine ⟨ULift.up '' K, hK.image continuous_uliftUp, ?_, ULift.down ⁻¹' V,
      hVo.preimage continuous_uliftDown, hxV, ?_⟩
    · rintro _ ⟨y, hyK, rfl⟩; exact hKsub hyK
    · intro z hzV; exact ⟨z.down, hVK hzV, rfl⟩
  exact exists_isPullbackSquare_locallyCompactProduct hX'

end PullbackSquare

end

end HigherToposTheory.LocallyCompactProductToposPullback
