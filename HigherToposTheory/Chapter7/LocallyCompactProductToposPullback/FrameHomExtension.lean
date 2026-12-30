module

public import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback.LocalicRepresentability

import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
import HigherToposTheory.Chapter2.FirstOuterHornEquivalences
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.PresheafConeComparison
import HigherToposTheory.Chapter6.PresheafMappingContractibility
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.ClosedComplementLocality
import HigherToposTheory.Chapter7.MonotoneCollage
import HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.UniversalColimitProducts
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.ULift
import all HigherToposTheory.Chapter5.Presheaves
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.SiftedColimitProducts
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter6.ZeroToposTheorem
import all HigherToposTheory.Chapter7.ClosedComplementSubtopos
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Frame-homomorphism surjectivity onto geometric morphisms `Z ⟶ Shv(X)`

Internal support module for
`HigherToposTheory/Chapter7/LocallyCompactProductToposPullback.lean` (HTT Proposition 7.3.1.11).

Establishes `exists_geometricMorphism_of_frameHom`: for every ∞-topos `Z`, every `u`-small
topological space `X`, and every frame homomorphism `φ : Opens X →_Frm SubterminalClass Z`,
there exists a geometric morphism `p : Z ⟶ Shv(X)` with `geometricMorphismFrameHom hZ p = φ`.

The proof avoids any dependency on HTT Proposition 6.1.5.2 by:
1. Constructing a left exact left adjoint `L̃ : P(Opens X) ⟶ Z` (with right adjoint `R̃`)
   as a composite of `MonotoneCollage.exists_leftAdjoint_collage` along the sieve-support map
   `m : Opens X →o LowerSet (SievePoset C)`, precomposition along `principalLowerSetMap C`,
   and the ∞-topos localization `L : P(C) ⟶ Z`.
2. Identifying `L̃ (y_U) ≃ Φ U` via `SubterminalPresheaves.subterminalPresheafClassesEquivSieve`.
3. Proving that `R̃ z` is a sheaf for every `z : Z _⦋0⦌` via
   `PresheafConeComparison.exists_colimitComparison`, `SmallSetLocalityTransfer.isLocal_rightAdjoint_iff`,
   and a 2-step `IsInfinityTopos.binaryProductPreservesColimitsSeparately` + meet-cofinality
   argument (inspired by Yonoha's notes on Hub `#3372`,
   `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3372#issuecomment-7941869111`
   and `#issuecomment-8026403030`) showing that the colimit `W = colim_{V ∈ S} L̃(y_V)` over
   any covering sieve `S` of `U` is `(-1)`-truncated and hence equivalent to `L̃(y_U)`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Order
  SSet TopologicalSpace
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.CellLikeShapeEquivalence
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial leftMappingSpace rightMappingSpace rightMappingSpace_kanComplex
    HasSimplicialHomotopyInverse exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial Topology CategoryTheory.Prod

universe u v

namespace HigherToposTheory.LocallyCompactProductToposPullback

noncomputable section

/-! ### Subsection 4A: General helpers (adjunction lifting, colimits of initial spaces,
pointwise equivalence of colimit cones, diagonal criterion for `(-1)`-truncatedness) -/

section GeneralHelpers

/-- Restrict an adjunction `L ⊣ R` when the right adjoint `R` factors through a full subcategory
`F = fullSubcategory Y P`. -/
private theorem isQuasicategoryLeftAdjoint_lift_fullSubcategory
    {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    (P : ObjectProperty Y.HomotopyCategory)
    {L : Y ⟶ X} (R' : X ⟶ (fullSubcategory Y P : SSet.{v}))
    (hAdj : IsQuasicategoryLeftAdjoint L (R' ≫ (fullSubcategory Y P).ι)) :
    IsQuasicategoryLeftAdjoint ((fullSubcategory Y P).ι ≫ L) R' := by
  let F := fullSubcategory Y P
  let : (F : SSet.{v}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨η, hη⟩ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L (R' ≫ F.ι)).1 hAdj
  apply (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
  let hCyl : (F : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) ⟶ Y := (F.ι ▷ Δ[1]) ≫ η.h
  have hCylRange : Subcomplex.range hCyl ≤ F := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨a, b⟩
    have hb : b = stdSimplex.obj₀Equiv.symm 0 ∨ b = stdSimplex.obj₀Equiv.symm 1 := by
      rcases Fin.eq_zero_or_eq_succ (stdSimplex.obj₀Equiv b) with h0 | ⟨j, hj⟩
      · exact Or.inl ((Equiv.eq_symm_apply _).2 h0)
      · have hj0 : j = 0 := Fin.eq_zero j
        subst hj0
        exact Or.inr ((Equiv.eq_symm_apply _).2 hj)
    rcases hb with rfl | rfl
    · have h0 : hCyl.app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm 0) = F.ι.app (op ⦋0⦌) a :=
        ConcreteCategory.congr_hom (NatTrans.congr_app η.h₀ (op ⦋0⦌)) (F.ι.app (op ⦋0⦌) a)
      rw [h0]
      exact (mem_fullSubcategory_obj_zero P _).1 a.property
    · have h1 : hCyl.app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm 1) =
          F.ι.app (op ⦋0⦌) (R'.app (op ⦋0⦌) (L.app (op ⦋0⦌) (F.ι.app (op ⦋0⦌) a))) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app η.h₁ (op ⦋0⦌)) (F.ι.app (op ⦋0⦌) a)
      rw [h1]
      exact (mem_fullSubcategory_obj_zero P _).1
        (R'.app (op ⦋0⦌) (L.app (op ⦋0⦌) (F.ι.app (op ⦋0⦌) a))).property
  let η' : AdjunctionUnitTransformation (F.ι ≫ L) R' :=
    { h := Subcomplex.lift hCyl hCylRange
      h₀ := (cancel_mono F.ι).1 (by
        rw [Category.assoc, Subcomplex.lift_ι]
        dsimp only [hCyl]
        rw [← Category.assoc]
        have hι0 : SSet.ι₀ ≫ (F.ι ▷ Δ[1]) = F.ι ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [hι0, Category.assoc, η.h₀]
        change F.ι ≫ 𝟙 Y = 𝟙 (F : SSet.{v}) ≫ F.ι
        rw [Category.comp_id, Category.id_comp])
      h₁ := (cancel_mono F.ι).1 (by
        rw [Category.assoc, Subcomplex.lift_ι]
        dsimp only [hCyl]
        rw [← Category.assoc]
        have hι1 : SSet.ι₁ ≫ (F.ι ▷ Δ[1]) = F.ι ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [hι1, Category.assoc, η.h₁]
        change F.ι ≫ L ≫ R' ≫ F.ι = (F.ι ≫ L ≫ R') ≫ F.ι
        rw [Category.assoc, Category.assoc])
      rel := ((Subcomplex.isInitialBot (X := (F : SSet.{v}))).isInitialObj
        (tensorRight (Δ[1] : SSet.{v}))).hom_ext _ _ }
  refine ⟨η', fun a x ↦ ?_⟩
  let : (F : SSet.{v}).op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  have hEdge : (η'.component a).map F.ι = η.component (F.ι.app (op ⦋0⦌) a) := by
    apply SSet.Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    have hL : SSet.yonedaEquiv.symm ((η'.component a).map F.ι).edge =
        SSet.yonedaEquiv.symm (η'.component a).edge ≫ F.ι :=
      (SSet.yonedaEquiv_symm_comp (η'.component a).edge F.ι).symm
    rw [hL, η'.component_yoneda, η.component_yoneda, Category.assoc]
    change IntervalCorrespondence.intervalEdge a ≫ Subcomplex.lift hCyl hCylRange ≫ F.ι = _
    rw [Subcomplex.lift_ι]
    dsimp only [hCyl]
    rw [← Category.assoc]
    congr 1
  have hOpEdge : (opEdge (η'.component a)).map (SSet.opFunctor.map F.ι) =
      opEdge (η.component (F.ι.app (op ⦋0⦌) a)) := by
    apply SSet.Edge.ext
    rw [← hEdge]
    rfl
  let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map F.ι)
    (SSet.opObjEquiv.symm (R'.app (op ⦋0⦌) x)) (SSet.opObjEquiv.symm a)
  have hm_iso : IsIso m := isIso_rightMappingSpaceMap_op_fullSubcategory_ι P _ _
  have hEq : LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (η'.mappingSpaceComparison a x) ≫
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map m =
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (η.mappingSpaceComparison (F.ι.app (op ⦋0⦌) a) x) := by
    let : X.op.Quasicategory := quasicategory_op
    have : ∀ {A : SSet.{v}} [A.Quasicategory] (u v : A _⦋0⦌),
        (LeanFormalizations.Quasicategories.rightMappingSpace u v).KanComplex := fun u v ↦
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex u v
    let p1 := LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map R')
      (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm ((F.ι ≫ L).app (op ⦋0⦌) a))
    let q1 := LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
      (SSet.opObjEquiv.symm (R'.app (op ⦋0⦌) x)) (opEdge (η'.component a))
    let p2 := LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map F.ι)
      (SSet.opObjEquiv.symm (R'.app (op ⦋0⦌) x))
      (SSet.opObjEquiv.symm (((F.ι ≫ L) ≫ R').app (op ⦋0⦌) a))
    let q2 := LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
      ((SSet.opFunctor.map F.ι).app (op ⦋0⦌) (SSet.opObjEquiv.symm (R'.app (op ⦋0⦌) x)))
      (opEdge (η.component (F.ι.app (op ⦋0⦌) a)))
    have hNat : LeanFormalizations.Quasicategories.toKanHomotopyCategory.map q1 ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map m =
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map p2 ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map q2 := by
      have h := (rightMappingSpacePostcompose_naturality_in_homotopyCategory
        (SSet.opFunctor.map F.ι) (SSet.opObjEquiv.symm (R'.app (op ⦋0⦌) x))
        (opEdge (η'.component a))).symm
      rw [hOpEdge] at h
      exact h
    have hComp : p1 ≫ p2 = LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (SSet.opFunctor.map (R' ≫ F.ι))
        (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm ((F.ι ≫ L).app (op ⦋0⦌) a)) := by
      dsimp only [p1, p2]
      exact (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp
        (SSet.opFunctor.map R') (SSet.opFunctor.map F.ι)
        (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm ((F.ι ≫ L).app (op ⦋0⦌) a))).symm
    change LeanFormalizations.Quasicategories.toKanHomotopyCategory.map (p1 ≫ q1) ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map m =
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map (R' ≫ F.ι))
          (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm ((F.ι ≫ L).app (op ⦋0⦌) a)) ≫ q2)
    have hMapComp : ∀ {A B D : SSet.{v}} [A.KanComplex] [B.KanComplex] [D.KanComplex]
        (f : A ⟶ B) (g : B ⟶ D),
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map (f ≫ g) =
          LeanFormalizations.Quasicategories.toKanHomotopyCategory.map f ≫
            LeanFormalizations.Quasicategories.toKanHomotopyCategory.map g := fun f g ↦
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map_comp f g
    have h1 : LeanFormalizations.Quasicategories.toKanHomotopyCategory.map (p1 ≫ q1) ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map m =
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map p1 ≫
          (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map q1 ≫
            LeanFormalizations.Quasicategories.toKanHomotopyCategory.map m) :=
      (congrArg (· ≫ _) (hMapComp p1 q1)).trans (Category.assoc _ _ _)
    have h2 : LeanFormalizations.Quasicategories.toKanHomotopyCategory.map p1 ≫
        (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map q1 ≫
          LeanFormalizations.Quasicategories.toKanHomotopyCategory.map m) =
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map p1 ≫
          (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map p2 ≫
            LeanFormalizations.Quasicategories.toKanHomotopyCategory.map q2) :=
      congrArg (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map p1 ≫ ·) hNat
    have h3 : LeanFormalizations.Quasicategories.toKanHomotopyCategory.map p1 ≫
        (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map p2 ≫
          LeanFormalizations.Quasicategories.toKanHomotopyCategory.map q2) =
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map (p1 ≫ p2) ≫
          LeanFormalizations.Quasicategories.toKanHomotopyCategory.map q2 :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hMapComp p1 p2).symm)
    have h4 : LeanFormalizations.Quasicategories.toKanHomotopyCategory.map (p1 ≫ p2) ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map q2 =
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map (R' ≫ F.ι))
            (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm ((F.ι ≫ L).app (op ⦋0⦌) a)) ≫ q2) :=
      (congrArg (· ≫ _) (congrArg LeanFormalizations.Quasicategories.toKanHomotopyCategory.map hComp)).trans
        (hMapComp _ _).symm
    exact h1.trans (h2.trans (h3.trans h4))
  have hRHS : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (η.mappingSpaceComparison (F.ι.app (op ⦋0⦌) a) x)) := hη (F.ι.app (op ⦋0⦌) a) x
  have hM : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map m) :=
    LeanFormalizations.Quasicategories.toKanHomotopyCategory.map_isIso m
  have : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (η'.mappingSpaceComparison a x) ≫
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map m) := hEq.symm ▸ hRHS
  exact IsIso.of_isIso_comp_right
    (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map (η'.mappingSpaceComparison a x))
    (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map m)

/-- A colimit in `spaces.{u}` of a diagram whose values are all empty is itself empty. -/
private theorem isEmpty_of_colimit_of_isEmpty_spaces {K : SSet.{u + 1}}
    (c : simplicialRightCone K ⟶ spaces.{u}) (hc : IsColimitDiagram c)
    (hEmpty : ∀ k : K _⦋0⦌,
      IsEmpty ((spaces.vertexEquiv ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)).obj _⦋0⦌)) :
    IsEmpty ((spaces.vertexEquiv
      (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))).obj _⦋0⦌) := by
  let E : spaces.{u} _⦋0⦌ := spaces.ofKan presheaves.emptySpace
  have hE_empty : IsEmpty ((spaces.vertexEquiv E).obj _⦋0⦌) := by
    rw [spaces.vertexEquiv_ofKan]; exact ⟨fun x ↦ x.elim⟩
  have hInitOfEmpty : ∀ {w : spaces.{u} _⦋0⦌},
      IsEmpty ((spaces.vertexEquiv w).obj _⦋0⦌) → IsInitial spaces.{u} w := fun {w} hw ↦ by
    rw [← spaces.ofKan_vertexEquiv w]
    refine spaces_initial_of_empty _ (Limits.IsInitial.ofUniqueHom (fun _ ↦
      { app := fun n ↦ TypeCat.ofHom fun a ↦
          (hw.false ((spaces.vertexEquiv w).obj.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a)).elim
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦ (hw.false
          ((spaces.vertexEquiv w).obj.map (SimplexCategory.const ⦋0⦌ _ 0).op a)).elim })
      fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦ (hw.false
        ((spaces.vertexEquiv w).obj.map (SimplexCategory.const ⦋0⦌ _ 0).op a)).elim)
  let EmptySub := fullSubcategory spaces.{u}
    (fun z ↦ IsInitial spaces.{u} (HomotopyCategory.objEquiv z))
  let : (EmptySub : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let E' : (EmptySub : SSet.{u + 1}) _⦋0⦌ :=
    ⟨E, (mem_fullSubcategory_obj_zero _ E).2 (hInitOfEmpty hE_empty)⟩
  have hFinE' : IsFinal (EmptySub : SSet.{u + 1}) E' := by
    refine (isTruncatedObject_neg_two_iff_isFinal E').1 fun x ↦ ?_
    have hff := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
      EmptySub.ι).1 (isFullyFaithful_fullSubcategory_ι _) x E'
    let : (rightMappingSpace x E').KanComplex := rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace (EmptySub.ι.app (op ⦋0⦌) x) (EmptySub.ι.app (op ⦋0⦌) E')).KanComplex :=
      rightMappingSpace_kanComplex _ _
    rw [isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hff]
    have hxInit : IsInitial spaces.{u} (EmptySub.ι.app (op ⦋0⦌) x) :=
      (mem_fullSubcategory_obj_zero _ _).1 x.property
    have hContr : IsHomotopyTruncated (-2) (rightMappingSpace (EmptySub.ι.app (op ⦋0⦌) x) E) := by
      have h1 : IsHomotopyTruncated (-2) (leftMappingSpace (EmptySub.ι.app (op ⦋0⦌) x) E) := by
        simpa [IsHomotopyTruncated] using
          (isInitial_iff_forall_isWeaklyContractible_leftMappingSpace _).1 hxInit E
      exact (isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace _ _ (-2)).1 h1
    exact hContr
  let d : K ⟶ spaces.{u} := simplicialRightConeDiagram.app K ≫ c
  let d' : K ⟶ (EmptySub : SSet.{u + 1}) := Subcomplex.lift d
    (range_le_fullSubcategory_of_vertices _ _ fun k ↦ hInitOfEmpty (hEmpty k))
  have hTriv : trivialKanFibrations
      (simplicialOvercategoryProjection (SSet.const E' : (Δ[0] : SSet.{u + 1}) ⟶ EmptySub)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection E').1 hFinE'
  obtain ⟨sec, hsec⟩ := exists_section_of_trivialKanFibrations hTriv
  let q' : simplicialRightCone K ⟶ (EmptySub : SSet.{u + 1}) :=
    (simplicialOvercategoryHomEquiv (SSet.const E') K (d' ≫ sec)).val
  have hq'_base : simplicialRightConeDiagram.app K ≫ q' = d' := by
    have h := simplicialOvercategoryProjection_homEquiv (SSet.const E') (d' ≫ sec)
    have h' : (d' ≫ sec) ≫ simplicialOvercategoryProjection (SSet.const E') = d' := by
      rw [Category.assoc, hsec, Category.comp_id]
    exact h.symm.trans h'
  have hq'_apex : simplicialRightConePoint.app K ≫ q' = SSet.const E' :=
    (simplicialOvercategoryHomEquiv (SSet.const E') K (d' ≫ sec)).property
  let q : simplicialRightCone K ⟶ spaces.{u} := q' ≫ EmptySub.ι
  have hq_base : simplicialRightConeDiagram.app K ≫ q = d := by
    rw [← Category.assoc, hq'_base, Subcomplex.lift_ι]
  have hq_apex : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q) = E := by
    rw [← Category.assoc, hq'_apex, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  -- Since `c` is initial in `spaces_{d/}`, there is a morphism `c ⟶ q` in `spaces_{d/}`,
  -- projecting to an edge `apex c ⟶ E` in `spaces.{u}`.
  let vc : (simplicialUndercategory d) _⦋0⦌ := (simplicialUndercategoryVertexEquiv d).symm ⟨c, rfl⟩
  let vq : (simplicialUndercategory d) _⦋0⦌ := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq_base⟩
  have hInitC : IsInitial (simplicialUndercategory d) vc :=
    (isInfinityColimit_iff_isColimitDiagram d vc).2 (by
      change IsColimitDiagram ((simplicialUndercategoryVertexEquiv d)
        ((simplicialUndercategoryVertexEquiv d).symm ⟨c, rfl⟩)).val
      rw [Equiv.apply_symm_apply]; exact hc)
  obtain ⟨eUnd, hsrc, htgt⟩ := hInitC.exists_hom vq
  let eEdge : spaces.{u}.Edge
      ((simplicialUndercategoryProjection d).app (op ⦋0⦌) vc)
      ((simplicialUndercategoryProjection d).app (op ⦋0⦌) vq) :=
    (SSet.Edge.mk eUnd hsrc htgt).map (simplicialUndercategoryProjection d)
  have hSrcEq : (simplicialUndercategoryProjection d).app (op ⦋0⦌) vc =
      SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) := by
    dsimp only [vc]
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    rfl
  have hTgtEq : (simplicialUndercategoryProjection d).app (op ⦋0⦌) vq = E := by
    dsimp only [vq]
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact hq_apex
  exact not_nonempty_iff.1 fun hNe ↦
    hE_empty.false (presheaves.spaceNonempty_of_edge (eEdge.ofEq hSrcEq hTgtEq) hNe).some

private theorem isLimitDiagram_precomp_iso_iff {K K' C : SSet.{v}} (e : K' ≅ K)
    (q : simplicialLeftCone K ⟶ C) :
    IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ e.hom) ≫ q) ↔
      IsLimitDiagram q := by
  let q' := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ e.hom) ≫ q
  let d₁ := simplicialJoinInr (Δ[0] : SSet.{v}) K ≫ q
  let d₂ := simplicialJoinInr (Δ[0] : SSet.{v}) K' ≫ q'
  have hd : e.hom ≫ d₁ = d₂ :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ q) (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{v})) e.hom)).symm).trans
      (Category.assoc _ _ _)
  let φ := simplicialOvercategoryChange d₁ e.hom (𝟙 C) (by rw [Category.comp_id, hd])
  let ψ := simplicialOvercategoryChange d₂ e.inv (𝟙 C)
    (by rw [Category.comp_id, ← hd, Iso.inv_hom_id_assoc])
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv d₁ _).injective
    apply Subtype.ext
    have h1 := (simplicialOvercategoryHomEquiv_change d₂ e.inv (𝟙 C)
      (by rw [Category.comp_id, ← hd, Iso.inv_hom_id_assoc]) φ).trans (by rw [Category.comp_id])
    have h2 := (simplicialOvercategoryHomEquiv_change d₁ e.hom (𝟙 C)
      (by rw [Category.comp_id, hd]) (𝟙 _)).trans (by rw [Category.comp_id])
    rw [Category.id_comp] at h2
    rw [h1, h2, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Iso.inv_hom_id]
    have hid : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory d₁) ×ₘ 𝟙 K) = 𝟙 _ := by
      rw [← prod_id]; exact CategoryTheory.Functor.map_id simplicialJoinBifunctor _
    rw [hid, Category.id_comp]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv d₂ _).injective
    apply Subtype.ext
    have h1 := (simplicialOvercategoryHomEquiv_change d₁ e.hom (𝟙 C)
      (by rw [Category.comp_id, hd]) ψ).trans (by rw [Category.comp_id])
    have h2 := (simplicialOvercategoryHomEquiv_change d₂ e.inv (𝟙 C)
      (by rw [Category.comp_id, ← hd, Iso.inv_hom_id_assoc]) (𝟙 _)).trans (by rw [Category.comp_id])
    rw [Category.id_comp] at h2
    rw [h1, h2, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Iso.hom_inv_id]
    have hid : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory d₂) ×ₘ 𝟙 K') = 𝟙 _ := by
      rw [← prod_id]; exact CategoryTheory.Functor.map_id simplicialJoinBifunctor _
    rw [hid, Category.id_comp]
  let iso : simplicialOvercategory d₁ ≅ simplicialOvercategory d₂ := ⟨φ, ψ, hφψ, hψφ⟩
  have hTriv : trivialKanFibrations iso.hom := fun _ _ _ _ ↦
    ⟨fun {f g} sq ↦ ⟨⟨{
      l := g ≫ iso.inv
      fac_left := by rw [← sq.w_assoc, iso.hom_inv_id, Category.comp_id]
      fac_right := by rw [Category.assoc, iso.inv_hom_id, Category.comp_id] }⟩⟩⟩
  let v₁ := (simplicialOvercategoryVertexEquiv d₁).symm ⟨q, rfl⟩
  let v₂ := (simplicialOvercategoryVertexEquiv d₂).symm ⟨q', rfl⟩
  have hv : iso.hom.app (op ⦋0⦌) v₁ = v₂ := by
    apply (simplicialOvercategoryVertexEquiv d₂).injective
    apply Subtype.ext
    have h1 := (simplicialOvercategoryHomEquiv_change d₁ e.hom (𝟙 C)
      (by rw [Category.comp_id, hd]) (SSet.yonedaEquiv.symm v₁)).trans (by rw [Category.comp_id])
    have hy : SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) v₁) = SSet.yonedaEquiv.symm v₁ ≫ φ := by
      apply SSet.yonedaEquiv.injective; simp
    have hv₁ : (simplicialOvercategoryHomEquiv d₁ Δ[0] (SSet.yonedaEquiv.symm v₁)).val = q := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₁) _)
    have hv₂ : (simplicialOvercategoryVertexEquiv d₂ v₂).val = q' :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₂) _)
    calc (simplicialOvercategoryVertexEquiv d₂ (iso.hom.app (op ⦋0⦌) v₁)).val
        = (simplicialOvercategoryHomEquiv d₂ Δ[0] (SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) v₁))).val :=
          simplicialOvercategoryVertexEquiv_apply_val _ _
      _ = (simplicialOvercategoryHomEquiv d₂ Δ[0] (SSet.yonedaEquiv.symm v₁ ≫ φ)).val := by rw [hy]
      _ = q' := by rw [h1, hv₁]
      _ = (simplicialOvercategoryVertexEquiv d₂ v₂).val := hv₂.symm
  have hL : IsLimitDiagram q ↔ IsInfinityLimit d₁ v₁ := by
    have h := isInfinityLimit_iff_isLimitDiagram d₁ v₁
    have hvq : (simplicialOvercategoryVertexEquiv d₁ v₁).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₁) _)
    rw [hvq] at h; exact h.symm
  have hR : IsLimitDiagram q' ↔ IsInfinityLimit d₂ v₂ := by
    have h := isInfinityLimit_iff_isLimitDiagram d₂ v₂
    have hvq : (simplicialOvercategoryVertexEquiv d₂ v₂).val = q' :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₂) _)
    rw [hvq] at h; exact h.symm
  rw [hR, hL]
  change IsFinal (simplicialOvercategory d₂) v₂ ↔ IsFinal (simplicialOvercategory d₁) v₁
  rw [← hv]
  exact (Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations iso.hom hTriv v₁).symm

private def mapHomotopyCategory_iso_transport_local {A B : SSet.{v}} (F : A ⟶ B)
    {x y : A _⦋0⦌} {x' y' : B _⦋0⦌}
    (hx : x' = F.app (op ⦋0⦌) x) (hy : F.app (op ⦋0⦌) y = y')
    (iso : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    HomotopyCategory.mk x' ≅ HomotopyCategory.mk y' := by
  subst hx; subst hy
  exact (mapHomotopyCategory F).mapIso iso

/-- Two colimit diagrams in a quasicategory `E` whose bases are homotopic have isomorphic apices. -/
private theorem colimit_apices_iso_of_areHomotopic {K E : SSet.{v}} [E.Quasicategory]
    (hCol : ∀ d : K ⟶ E, ∃ c : simplicialRightCone K ⟶ E,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    {c₀ c₁ : simplicialRightCone K ⟶ E} (h₀ : IsColimitDiagram c₀) (h₁ : IsColimitDiagram c₁)
    (hbase : AreHomotopic (simplicialRightConeDiagram.app K ≫ c₀)
      (simplicialRightConeDiagram.app K ≫ c₁)) :
    Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c₀)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c₁))) := by
  obtain ⟨s, hs⟩ := exists_colimitDiagramSection_of_colimits (K := K) (X := E) hCol
  let : ((ihom K).obj E).Quasicategory := functorSimplicialSet_quasicategory K E
  obtain ⟨isoBase⟩ := hbase
  let p₀ := (functorSimplicialSetVertexEquiv K E).symm (simplicialRightConeDiagram.app K ≫ c₀)
  let p₁ := (functorSimplicialSetVertexEquiv K E).symm (simplicialRightConeDiagram.app K ≫ c₁)
  have hS₀ := colimitFunctorFromSection_vertex hs p₀
  have hS₁ := colimitFunctorFromSection_vertex hs p₁
  have hb₀ : simplicialRightConeDiagram.app K ≫
      functorSimplicialSetVertexEquiv (simplicialJoin K Δ[0]) E (s.app (op ⦋0⦌) p₀).val =
      simplicialRightConeDiagram.app K ≫ c₀ :=
    hS₀.1.trans (Equiv.apply_symm_apply _ _)
  have hb₁ : simplicialRightConeDiagram.app K ≫
      functorSimplicialSetVertexEquiv (simplicialJoin K Δ[0]) E (s.app (op ⦋0⦌) p₁).val =
      simplicialRightConeDiagram.app K ≫ c₁ :=
    hS₁.1.trans (Equiv.apply_symm_apply _ _)
  obtain ⟨i₀⟩ := colimit_apices_iso hb₀.symm h₀ hS₀.2.1
  obtain ⟨i₁⟩ := colimit_apices_iso hb₁ hS₁.2.1 h₁
  have iMid : HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫
        functorSimplicialSetVertexEquiv (simplicialJoin K Δ[0]) E (s.app (op ⦋0⦌) p₀).val)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫
        functorSimplicialSetVertexEquiv (simplicialJoin K Δ[0]) E (s.app (op ⦋0⦌) p₁).val)) :=
    mapHomotopyCategory_iso_transport_local (colimitFunctorFromSection s)
      hS₀.2.2.symm hS₁.2.2 isoBase
  exact ⟨i₀ ≪≫ iMid ≪≫ i₁⟩

private theorem isEquivalenceEdge_const_local {Z : SSet.{v}} [Z.Quasicategory] (x : Z _⦋0⦌) :
    IsEquivalenceEdge (SSet.const x : (Δ[1] : SSet.{v}) ⟶ Z) := by
  unfold IsEquivalenceEdge
  refine isIso_homMk_of_edge_eq (Edge.id x) (Edge.mk' (SSet.yonedaEquiv (SSet.const x))) ?_
    (by rw [HomotopyCategory.homMk_id]; infer_instance)
  rw [Edge.id_edge, Edge.mk'_edge]
  exact congrArg (fun f ↦ Z.map f x) (Quiver.Hom.unop_inj
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))))

/-- The `min` map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` sending `(i, j) ↦ i ⊓ j`. -/
private def stdSimplexOneMin : (Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) where
  app n := TypeCat.ofHom fun p ↦
    stdSimplex.objMk
      { toFun := fun k ↦ min ((stdSimplex.asOrderHom p.1) k) ((stdSimplex.asOrderHom p.2) k)
        monotone' := fun k l hkl ↦
          min_le_min ((stdSimplex.asOrderHom p.1).monotone hkl)
            ((stdSimplex.asOrderHom p.2).monotone hkl) }
  naturality _ _ _ := by
    ext ⟨p1, p2⟩
    apply stdSimplex.ext
    intro k
    rfl

private theorem stdSimplexOneMin_zero_right :
    lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
      stdSimplexOneMin = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  ext n s; apply stdSimplex.ext; intro i
  change min ((stdSimplex.asOrderHom s) i) (0 : Fin 2) = 0
  exact min_eq_right (Fin.zero_le _)

private theorem stdSimplexOneMin_one_right :
    lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      stdSimplexOneMin = 𝟙 (Δ[1] : SSet.{v}) := by
  ext n s; apply stdSimplex.ext; intro i
  change min ((stdSimplex.asOrderHom s) i) (1 : Fin 2) = (stdSimplex.asOrderHom s) i
  exact min_eq_left (Fin.le_last _)

private theorem stdSimplexOneMin_zero_left :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
      stdSimplexOneMin = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  ext n s; apply stdSimplex.ext; intro i
  change min (0 : Fin 2) ((stdSimplex.asOrderHom s) i) = 0
  exact min_eq_left (Fin.zero_le _)

private theorem stdSimplexOneMin_one_left :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
      stdSimplexOneMin = 𝟙 (Δ[1] : SSet.{v}) := by
  ext n s; apply stdSimplex.ext; intro i
  change min (1 : Fin 2) ((stdSimplex.asOrderHom s) i) = (stdSimplex.asOrderHom s) i
  exact min_eq_right (Fin.le_last _)

private def minDiagCyl {K Z : SSet.{v}} (Q : simplicialRightCone K ⊗ (Δ[1] : SSet.{v}) ⟶ Z) :
    K ⊗ (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj Z :=
  curry (lift (snd (Δ[1] : SSet.{v}) (K ⊗ Δ[1]) ≫ fst K Δ[1] ≫ simplicialRightConeDiagram.app K)
    (lift (fst (Δ[1] : SSet.{v}) (K ⊗ Δ[1]))
      (snd (Δ[1] : SSet.{v}) (K ⊗ Δ[1]) ≫ snd K Δ[1]) ≫ stdSimplexOneMin) ≫ Q)

private theorem minDiagCyl_eval_zero {K Z : SSet.{v}}
    (Q : simplicialRightCone K ⊗ (Δ[1] : SSet.{v}) ⟶ Z) (k : K _⦋0⦌) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
      uncurry (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})) ≫ minDiagCyl Q) =
      SSet.const ((SSet.ι₀ ≫ Q).app (op ⦋0⦌) ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k)) := by
  dsimp only [minDiagCyl]
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
  have hStep : (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
      ((Δ[1] : SSet.{v}) ◁ lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})))) ≫
      lift (snd Δ[1] (K ⊗ Δ[1]) ≫ fst K Δ[1] ≫ simplicialRightConeDiagram.app K)
        (lift (fst Δ[1] (K ⊗ Δ[1])) (snd Δ[1] (K ⊗ Δ[1]) ≫ snd K Δ[1]) ≫ stdSimplexOneMin) =
      SSet.const ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, whiskerLeft_snd_assoc,
        lift_snd_assoc, lift_fst_assoc, SSet.const_comp, Category.assoc, SSet.ι₀_fst,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, lift_snd, Category.assoc (SSet.const _), SSet.ι₀_snd, ← Category.assoc]
      have hLift : ((lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
          ((Δ[1] : SSet.{v}) ◁ lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})))) ≫
          lift (fst Δ[1] (K ⊗ Δ[1])) (snd Δ[1] (K ⊗ Δ[1]) ≫ snd K Δ[1])) =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.assoc, whiskerLeft_fst, lift_fst]
        · rw [Category.assoc, lift_snd, Category.assoc, whiskerLeft_snd_assoc,
            lift_snd_assoc, lift_snd, Category.comp_id, lift_snd]
      rw [hLift, stdSimplexOneMin_zero_left]; rfl
  rw [hStep, Category.assoc, SSet.const_comp]

private theorem minDiagCyl_eval_one {K Z : SSet.{v}}
    (Q : simplicialRightCone K ⊗ (Δ[1] : SSet.{v}) ⟶ Z) (k : K _⦋0⦌) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
      uncurry (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})) ≫ minDiagCyl Q) =
      lift (SSet.const ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k)) (𝟙 (Δ[1] : SSet.{v})) ≫ Q := by
  dsimp only [minDiagCyl]
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, whiskerLeft_snd_assoc,
      lift_snd_assoc, lift_fst_assoc, SSet.const_comp, lift_fst, Category.id_comp]
  · rw [Category.assoc, lift_snd, lift_snd]
    have hLift : ((lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
        ((Δ[1] : SSet.{v}) ◁ lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})))) ≫
        lift (fst Δ[1] (K ⊗ Δ[1])) (snd Δ[1] (K ⊗ Δ[1]) ≫ snd K Δ[1])) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [Category.assoc, lift_snd, Category.assoc, whiskerLeft_snd_assoc,
          lift_snd_assoc, lift_snd, Category.comp_id, lift_snd]
    rw [← Category.assoc (lift _ _ ≫ _), hLift, stdSimplexOneMin_one_left]

set_option maxHeartbeats 1200000 in
/-- **Pointwise equivalence of colimit cones induces an equivalence on apices** (in any
quasicategory `Z` admitting colimits of shape `K`), proved via `stdSimplexOneMin` in
`Fun(Δ[1], Z)`. -/
private theorem isIso_apex_of_pointwise_isIso_colimitDiagrams {K Z : SSet.{v}} [Z.Quasicategory]
    (hCol : ∀ d : K ⟶ Z, ∃ c : simplicialRightCone K ⟶ Z,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (Q : simplicialRightCone K ⊗ (Δ[1] : SSet.{v}) ⟶ Z)
    (h₀ : IsColimitDiagram (SSet.ι₀ ≫ Q)) (h₁ : IsColimitDiagram (SSet.ι₁ ≫ Q))
    (hpt : ∀ k : K _⦋0⦌,
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k)) (𝟙 Δ[1]) ≫ Q))))) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫ Q)))) := by
  let E := (ihom (Δ[1] : SSet.{v})).obj Z
  let : E.Quasicategory := functorSimplicialSet_quasicategory (Δ[1] : SSet.{v}) Z
  have hColE : ∀ d : K ⟶ E, ∃ c : simplicialRightCone K ⟶ E,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c := fun d ↦
    exists_colimitDiagram_functorSimplicialSet d fun _ ↦ hCol _
  let Q' : simplicialRightCone K ⟶ E := curry ((β_ (Δ[1] : SSet.{v}) _).hom ≫ Q)
  let cDiag : Z ⟶ E := curry (snd (Δ[1] : SSet.{v}) Z)
  let F₀ : simplicialRightCone K ⟶ Z := SSet.ι₀ ≫ Q
  let C₀ : simplicialRightCone K ⟶ E := F₀ ≫ cDiag
  have hEvQ (i : Fin 2) : Q' ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) Z =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Q := by
    dsimp only [Q']
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
    congr 1
  have hQ'_col : IsColimitDiagram Q' := by
    refine (isColimitDiagram_functorSimplicialSet_iff Q' fun _ ↦ hCol _).2 fun i ↦ ?_
    rcases Fin.eq_zero_or_eq_succ (stdSimplex.obj₀Equiv i) with hi | ⟨m, hm⟩
    · have hi' : i = stdSimplex.obj₀Equiv.symm (0 : Fin 2) := (Equiv.eq_symm_apply _).2 hi
      rw [hi']
      have h0 : Q' ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Z = SSet.ι₀ ≫ Q :=
        (hEvQ 0).trans (by congr 1)
      exact h0.symm ▸ h₀
    · have hm0 : m = 0 := Fin.eq_zero m; subst hm0
      have hi' : i = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := (Equiv.eq_symm_apply _).2 hm
      rw [hi']
      have h1 : Q' ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) Z = SSet.ι₁ ≫ Q :=
        (hEvQ 1).trans (by congr 1)
      exact h1.symm ▸ h₁
  have hEvDiag (i : (Δ[1] : SSet.{v}) _⦋0⦌) : cDiag ≫ evalAtVertex i Z = 𝟙 Z := by
    dsimp only [cDiag]
    rw [comp_evalAtVertex, uncurry_curry, lift_snd]
  have hC₀_col : IsColimitDiagram C₀ := by
    refine (isColimitDiagram_functorSimplicialSet_iff C₀ fun _ ↦ hCol _).2 fun i ↦ ?_
    have hEq : C₀ ≫ evalAtVertex i Z = F₀ := by
      dsimp only [C₀]
      rw [Category.assoc, hEvDiag, Category.comp_id]
    exact hEq.symm ▸ h₀
  let j := simplicialRightConeDiagram.app K
  let H : K ⊗ (Δ[1] : SSet.{v}) ⟶ E := minDiagCyl Q
  have hH₀ : SSet.ι₀ ≫ H = j ≫ C₀ := by
    apply uncurry_injective
    dsimp only [H, minDiagCyl, C₀, F₀, cDiag]
    have hLhs : uncurry (SSet.ι₀ ≫ curry (lift (snd (Δ[1] : SSet.{v}) (K ⊗ Δ[1]) ≫
          fst K Δ[1] ≫ j)
          (lift (fst (Δ[1] : SSet.{v}) (K ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{v}) (K ⊗ Δ[1]) ≫ snd K Δ[1]) ≫ stdSimplexOneMin) ≫ Q)) =
        (((Δ[1] : SSet.{v}) ◁ SSet.ι₀) ≫ lift (snd (Δ[1] : SSet.{v}) (K ⊗ Δ[1]) ≫
          fst K Δ[1] ≫ j)
          (lift (fst (Δ[1] : SSet.{v}) (K ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{v}) (K ⊗ Δ[1]) ≫ snd K Δ[1]) ≫ stdSimplexOneMin)) ≫ Q := by
      rw [uncurry_natural_left, uncurry_curry, Category.assoc]
    have hRhs : uncurry (j ≫ (SSet.ι₀ ≫ Q) ≫ curry (snd (Δ[1] : SSet.{v}) Z)) =
        (snd (Δ[1] : SSet.{v}) K ≫ j ≫ SSet.ι₀) ≫ Q := by
      rw [← Category.assoc j, uncurry_natural_left, uncurry_curry, whiskerLeft_snd,
        Category.assoc, Category.assoc]; rfl
    rw [hLhs, hRhs]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, whiskerLeft_snd_assoc, SSet.ι₀_fst_assoc, Category.assoc,
        Category.assoc, SSet.ι₀_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, Category.assoc, Category.assoc, SSet.ι₀_snd, ← Category.assoc]
      have hL : (((Δ[1] : SSet.{v}) ◁ SSet.ι₀) ≫
          lift (fst (Δ[1] : SSet.{v}) (K ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{v}) (K ⊗ Δ[1]) ≫ snd K Δ[1])) =
          fst (Δ[1] : SSet.{v}) K ≫
            lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
        · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, SSet.ι₀_snd,
            Category.assoc, lift_snd, SSet.comp_const]; rfl
      rw [hL, Category.assoc, stdSimplexOneMin_zero_right, SSet.comp_const]; rfl
  have hH₁ : SSet.ι₁ ≫ H = j ≫ Q' := by
    apply uncurry_injective
    let lhs₁ := (Δ[1] : SSet.{v}) ◁ SSet.ι₁ ≫
      lift (snd (Δ[1] : SSet.{v}) (K ⊗ Δ[1]) ≫ fst K Δ[1] ≫ j)
        (lift (fst (Δ[1] : SSet.{v}) (K ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{v}) (K ⊗ Δ[1]) ≫ snd K Δ[1]) ≫ stdSimplexOneMin)
    let rhs₁ := (Δ[1] : SSet.{v}) ◁ j ≫ (β_ (Δ[1] : SSet.{v}) (simplicialRightCone K)).hom
    have hLhs : uncurry (SSet.ι₁ ≫ H) = lhs₁ ≫ Q := by
      dsimp only [H, minDiagCyl, lhs₁]
      rw [uncurry_natural_left, uncurry_curry, Category.assoc]
    have hRhs : uncurry (j ≫ Q') = rhs₁ ≫ Q := by
      dsimp only [Q', rhs₁]
      rw [uncurry_natural_left, uncurry_curry, Category.assoc]
    rw [hLhs, hRhs]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [lhs₁, rhs₁]
      rw [Category.assoc, lift_fst, whiskerLeft_snd_assoc, SSet.ι₁_fst_assoc, Category.assoc,
        braiding_hom_fst, whiskerLeft_snd]; rfl
    · dsimp only [lhs₁, rhs₁]
      rw [Category.assoc, lift_snd, Category.assoc, braiding_hom_snd, whiskerLeft_fst]
      have hL : (((Δ[1] : SSet.{v}) ◁ SSet.ι₁) ≫
          lift (fst (Δ[1] : SSet.{v}) (K ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{v}) (K ⊗ Δ[1]) ≫ snd K Δ[1])) =
          fst (Δ[1] : SSet.{v}) K ≫
            lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
        · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, SSet.ι₁_snd,
            Category.assoc, lift_snd, SSet.comp_const]; rfl
      rw [← Category.assoc ((Δ[1] : SSet.{v}) ◁ SSet.ι₁), hL, Category.assoc,
        stdSimplexOneMin_one_right, Category.comp_id]; rfl
  have hAreBase : AreHomotopic (j ≫ C₀) (j ≫ Q') := by
    let : ((ihom K).obj E).Quasicategory := functorSimplicialSet_quasicategory K E
    let a : (Δ[1] : SSet.{v}) ⟶ (ihom K).obj E := curry H
    have hEqEdge : IsEquivalenceEdge a := by
      rw [isEquivalenceEdge_iff_pointwise]
      intro k
      have hk : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})) ≫ uncurry a =
          lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})) ≫ minDiagCyl Q := by
        rw [uncurry_curry]
      rw [hk, isEquivalenceEdge_iff_pointwise]
      intro i
      rcases Fin.eq_zero_or_eq_succ (stdSimplex.obj₀Equiv i) with hi | ⟨m, hm⟩
      · have hi' : i = stdSimplex.obj₀Equiv.symm 0 := (Equiv.eq_symm_apply _).2 hi
        subst hi'
        rw [minDiagCyl_eval_zero Q k]
        exact isEquivalenceEdge_const_local _
      · have hm0 : m = 0 := Fin.eq_zero m; subst hm0
        have hi' : i = stdSimplex.obj₀Equiv.symm 1 := (Equiv.eq_symm_apply _).2 hm
        subst hi'
        rw [minDiagCyl_eval_one Q k]
        exact hpt k
    have hSrcA : ((ihom K).obj E).δ 1 (SSet.yonedaEquiv a) =
        (functorSimplicialSetVertexEquiv K E).symm (j ≫ C₀) := by
      apply SSet.yonedaEquiv.symm.injective
      apply uncurry_injective
      have h1 : SSet.yonedaEquiv.symm (((ihom K).obj E).δ 1 (SSet.yonedaEquiv a)) =
          stdSimplex.δ 1 ≫ a := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
      rw [h1, uncurry_natural_left, uncurry_curry]
      have h2 : uncurry (SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv K E).symm (j ≫ C₀))) =
          fst K (Δ[0] : SSet.{v}) ≫ j ≫ C₀ := by
        rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
        rfl
      rw [h2, ← hH₀]
      have h0 : stdSimplex.δ (1 : Fin 2) =
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply stdSimplex.ext; intro i; fin_cases i; rfl
      have hIso : (K ◁ stdSimplex.δ (1 : Fin 2)) = fst K (Δ[0] : SSet.{v}) ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [whiskerLeft_fst, Category.assoc, SSet.ι₀_fst, Category.comp_id]
        · rw [whiskerLeft_snd, Category.assoc, SSet.ι₀_snd, h0, SSet.comp_const, SSet.comp_const]
      rw [hIso, Category.assoc]
    have hTgtA : ((ihom K).obj E).δ 0 (SSet.yonedaEquiv a) =
        (functorSimplicialSetVertexEquiv K E).symm (j ≫ Q') := by
      apply SSet.yonedaEquiv.symm.injective
      apply uncurry_injective
      have h1 : SSet.yonedaEquiv.symm (((ihom K).obj E).δ 0 (SSet.yonedaEquiv a)) =
          stdSimplex.δ 0 ≫ a := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
      rw [h1, uncurry_natural_left, uncurry_curry]
      have h2 : uncurry (SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv K E).symm (j ≫ Q'))) =
          fst K (Δ[0] : SSet.{v}) ≫ j ≫ Q' := by
        rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
        rfl
      rw [h2, ← hH₁]
      have h1' : stdSimplex.δ (0 : Fin 2) =
          (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply stdSimplex.ext; intro i; fin_cases i; rfl
      have hIso : (K ◁ stdSimplex.δ (0 : Fin 2)) = fst K (Δ[0] : SSet.{v}) ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [whiskerLeft_fst, Category.assoc, SSet.ι₁_fst, Category.comp_id]
        · rw [whiskerLeft_snd, Category.assoc, SSet.ι₁_snd, h1', SSet.comp_const, SSet.comp_const]
      rw [hIso, Category.assoc]
    let eA : ((ihom K).obj E).Edge
        ((functorSimplicialSetVertexEquiv K E).symm (j ≫ C₀))
        ((functorSimplicialSetVertexEquiv K E).symm (j ≫ Q')) :=
      SSet.Edge.mk (SSet.yonedaEquiv a) hSrcA hTgtA
    have hIsoA : IsIso (homMk eA) :=
      isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv a)) eA rfl hEqEdge
    exact ⟨@asIso _ _ _ _ (homMk eA) hIsoA⟩
  obtain ⟨isoApex⟩ := colimit_apices_iso_of_areHomotopic hColE hC₀_col hQ'_col hAreBase
  obtain ⟨eIso, heIso⟩ := exists_edge_of_homotopyCategory_hom isoApex.hom
  have : IsIso (homMk eIso) := heIso ▸ isoApex.isIso_hom
  -- Uncurry `eIso` to a square `S : Δ[1] ⊗ Δ[1] ⟶ Z` whose left vertical edge is `id_{W₀}`
  -- and horizontal edges are isos, so the right vertical edge `Q(∞, -)` is an iso.
  let S : (Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) ⟶ Z := uncurry (SSet.yonedaEquiv.symm eIso.edge)
  let σ₁ : (Δ[2] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) :=
    lift (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
      (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
  let σ₂ : (Δ[2] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) :=
    lift (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
      (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
  have hS_left : lift (𝟙 (Δ[1] : SSet.{v}))
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ S =
      SSet.const (F₀.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eIso.edge =
        SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ C₀)) := by
      rw [← SSet.yonedaEquiv_symm_zero, eIso.δ_one_yonedaEquiv_symm]; rfl
    have hUn := congrArg uncurry h0
    rw [uncurry_natural_left] at hUn
    have hL : lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
        lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ ((Δ[1] : SSet.{v}) ◁ stdSimplex.δ (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
        have hδ : stdSimplex.δ (1 : Fin 2) =
            (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.ext; intro i; fin_cases i; rfl
        rw [hδ, SSet.comp_const]
    rw [hL, Category.assoc, hUn]
    change lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
      uncurry (SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ C₀))) = _
    have hc : SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ C₀)) =
        simplicialRightConePoint.app K ≫ C₀ := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [hc]
    dsimp only [C₀, cDiag]
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, whiskerLeft_snd,
      whiskerLeft_snd_assoc, lift_snd_assoc]
    have hpt : simplicialRightConePoint.app K = SSet.const (simplicialRightConeVertex K) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
    rw [hpt, SSet.const_comp, SSet.comp_const]
  have hS_right : lift (𝟙 (Δ[1] : SSet.{v}))
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ S =
      lift (SSet.const (simplicialRightConeVertex K)) (𝟙 (Δ[1] : SSet.{v})) ≫ Q := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eIso.edge =
        SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ Q')) := by
      rw [← SSet.yonedaEquiv_symm_zero, eIso.δ_zero_yonedaEquiv_symm]; rfl
    have hUn := congrArg uncurry h1
    rw [uncurry_natural_left] at hUn
    have hR : lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
        lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ ((Δ[1] : SSet.{v}) ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
        have hδ : stdSimplex.δ (0 : Fin 2) =
            (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.ext; intro i; fin_cases i; rfl
        rw [hδ, SSet.comp_const]
    rw [hR, Category.assoc, hUn]
    have hc : SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ Q')) =
        simplicialRightConePoint.app K ≫ Q' := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [hc]
    dsimp only [Q']
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, braiding_hom_fst, whiskerLeft_snd, lift_fst, lift_snd_assoc]
      have hpt : simplicialRightConePoint.app K = SSet.const (simplicialRightConeVertex K) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
      rw [hpt, SSet.comp_const]
    · simp
  have hS_top_iso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫ S)))) := by
    have hEv := (isEquivalenceEdge_iff_pointwise (SSet.yonedaEquiv.symm eIso.edge)).1
      (by
        change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm eIso.edge))))
        rw [Equiv.apply_symm_apply]
        exact isIso_homMk_of_edge_eq eIso (Edge.mk' eIso.edge) rfl inferInstance)
      (stdSimplex.obj₀Equiv.symm 0)
    exact hEv
  have hS_bot_iso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫ S)))) := by
    have hEv := (isEquivalenceEdge_iff_pointwise (SSet.yonedaEquiv.symm eIso.edge)).1
      (by
        change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm eIso.edge))))
        rw [Equiv.apply_symm_apply]
        exact isIso_homMk_of_edge_eq eIso (Edge.mk' eIso.edge) rfl inferInstance)
      (stdSimplex.obj₀Equiv.symm 1)
    exact hEv
  -- Compose around both triangles of `S`: `left ≫ bot = diag = top ≫ right`.
  let d1 := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ₁ ≫ S))
  let d2 := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ₁ ≫ S))
  let dg := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ₁ ≫ S))
  let u1 := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ₂ ≫ S))
  let u2 := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ₂ ≫ S))
  have hConstEdge (i : Fin 2) (f : ⦋1⦌ ⟶ ⦋1⦌)
      (hf : ∀ k : Fin 2, f.toOrderHom k = i) :
      SSet.stdSimplex.map f = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    have hfac : f = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i := by
      ext k; exact congrArg Fin.val (hf k)
    rw [hfac, SSet.stdSimplex.map_comp]
    have h0 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) =
        SSet.const (stdSimplex.obj₀Equiv.symm i) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
    rw [h0, SSet.comp_const]
  have hd1_eq : stdSimplex.δ (2 : Fin 3) ≫ σ₁ =
      lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      have h : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext i; fin_cases i <;> rfl
      exact (SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg SSet.stdSimplex.map h).trans
        (SSet.stdSimplex.map_id _))
    · rw [Category.assoc, lift_snd, lift_snd]
      exact (SSet.stdSimplex.map_comp _ _).symm.trans
        (hConstEdge 0 _ fun k ↦ by fin_cases k <;> rfl)
  have hd2_eq : stdSimplex.δ (0 : Fin 3) ≫ σ₁ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      exact (SSet.stdSimplex.map_comp _ _).symm.trans
        (hConstEdge 1 _ fun k ↦ by fin_cases k <;> rfl)
    · rw [Category.assoc, lift_snd, lift_snd]
      have h : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext i; fin_cases i <;> rfl
      exact (SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg SSet.stdSimplex.map h).trans
        (SSet.stdSimplex.map_id _))
  have hu1_eq : stdSimplex.δ (2 : Fin 3) ≫ σ₂ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      exact (SSet.stdSimplex.map_comp _ _).symm.trans
        (hConstEdge 0 _ fun k ↦ by fin_cases k <;> rfl)
    · rw [Category.assoc, lift_snd, lift_snd]
      have h : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext i; fin_cases i <;> rfl
      exact (SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg SSet.stdSimplex.map h).trans
        (SSet.stdSimplex.map_id _))
  have hu2_eq : stdSimplex.δ (0 : Fin 3) ≫ σ₂ =
      lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      have h : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext i; fin_cases i <;> rfl
      exact (SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg SSet.stdSimplex.map h).trans
        (SSet.stdSimplex.map_id _))
    · rw [Category.assoc, lift_snd, lift_snd]
      exact (SSet.stdSimplex.map_comp _ _).symm.trans
        (hConstEdge 1 _ fun k ↦ by fin_cases k <;> rfl)
  have hdiag_eq : stdSimplex.δ (1 : Fin 3) ≫ σ₁ = stdSimplex.δ (1 : Fin 3) ≫ σ₂ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst]
      exact (SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg SSet.stdSimplex.map (by
        ext i; fin_cases i <;> rfl)).trans (SSet.stdSimplex.map_comp _ _))
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd]
      exact (SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg SSet.stdSimplex.map (by
        ext i; fin_cases i <;> rfl)).trans (SSet.stdSimplex.map_comp _ _))
  have hface (τ : (Δ[2] : SSet.{v}) ⟶ Z) {i k : Fin 2} {j l : Fin 3}
      (hij : SimplexCategory.δ i ≫ SimplexCategory.δ j = SimplexCategory.δ k ≫ SimplexCategory.δ l) :
      Z.δ i (SSet.yonedaEquiv (stdSimplex.δ j ≫ τ)) = Z.δ k (SSet.yonedaEquiv (stdSimplex.δ l ≫ τ)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc]
    have hcomp : stdSimplex.δ i ≫ stdSimplex.δ j = stdSimplex.δ k ≫ stdSimplex.δ l :=
      (SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg SSet.stdSimplex.map hij).trans
        (SSet.stdSimplex.map_comp _ _))
    rw [hcomp]
  have hd_mid : Z.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ₁ ≫ S)) =
      Z.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ₁ ≫ S)) :=
    hface (σ₁ ≫ S) (by ext i; fin_cases i; rfl)
  have hd_src : Z.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ₁ ≫ S)) =
      Z.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ₁ ≫ S)) :=
    hface (σ₁ ≫ S) (by ext i; fin_cases i; rfl)
  have hd_tgt : Z.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ₁ ≫ S)) =
      Z.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ₁ ≫ S)) :=
    hface (σ₁ ≫ S) (by ext i; fin_cases i; rfl)
  have hu_mid : Z.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ₂ ≫ S)) =
      Z.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ₂ ≫ S)) :=
    hface (σ₂ ≫ S) (by ext i; fin_cases i; rfl)
  have hu_src : Z.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ₁ ≫ S)) =
      Z.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ₂ ≫ S)) := by
    rw [← Category.assoc, hdiag_eq, Category.assoc]
    exact hface (σ₂ ≫ S) (by ext i; fin_cases i; rfl)
  have hu_tgt : Z.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ₁ ≫ S)) =
      Z.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ₂ ≫ S)) := by
    rw [← Category.assoc, hdiag_eq, Category.assoc]
    exact hface (σ₂ ≫ S) (by ext i; fin_cases i; rfl)
  have hc1 : Edge.CompStruct d1 (d2.ofEq hd_mid rfl) (dg.ofEq hd_src hd_tgt) :=
    { simplex := SSet.yonedaEquiv (σ₁ ≫ S)
      d₂ := by change Z.δ 2 (SSet.yonedaEquiv (σ₁ ≫ S)) = _; rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
      d₀ := by change Z.δ 0 (SSet.yonedaEquiv (σ₁ ≫ S)) = _; rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
      d₁ := by change Z.δ 1 (SSet.yonedaEquiv (σ₁ ≫ S)) = _; rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl }
  have hc2 : Edge.CompStruct u1 (u2.ofEq hu_mid rfl) (dg.ofEq hu_src hu_tgt) :=
    { simplex := SSet.yonedaEquiv (σ₂ ≫ S)
      d₂ := by change Z.δ 2 (SSet.yonedaEquiv (σ₂ ≫ S)) = _; rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
      d₀ := by change Z.δ 0 (SSet.yonedaEquiv (σ₂ ≫ S)) = _; rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
      d₁ := by
        change Z.δ 1 (SSet.yonedaEquiv (σ₂ ≫ S)) = SSet.yonedaEquiv (stdSimplex.δ 1 ≫ σ₁ ≫ S)
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← hdiag_eq, Category.assoc] }
  have hd1_iso : IsIso (homMk d1) := by
    have heq : d1.edge = (Edge.mk' (SSet.yonedaEquiv
        (SSet.const (F₀.app (op ⦋0⦌) (simplicialRightConeVertex K))))).edge := by
      dsimp only [d1]; rw [← Category.assoc, hd1_eq, hS_left]
    exact isIso_homMk_of_edge_eq _ _ heq.symm (isEquivalenceEdge_const_local _)
  have hd2_iso : IsIso (homMk (d2.ofEq hd_mid rfl)) := by
    have heq : (d2.ofEq hd_mid rfl).edge = (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫ S))).edge := by
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ₁ ≫ S) = _
      rw [← Category.assoc, hd2_eq]; rfl
    exact isIso_homMk_of_edge_eq _ _ heq.symm hS_bot_iso
  have hu1_iso : IsIso (homMk u1) := by
    have heq : u1.edge = (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫ S))).edge := by
      change SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ₂ ≫ S) = _
      rw [← Category.assoc, hu1_eq]; rfl
    exact isIso_homMk_of_edge_eq _ _ heq.symm hS_top_iso
  have hdg_iso1 : IsIso (homMk (dg.ofEq hd_src hd_tgt)) := by
    rw [← HomotopyCategory.homMk_comp_homMk hc1]
    exact inferInstance
  have hdg_iso2 : IsIso (homMk (dg.ofEq hu_src hu_tgt)) :=
    isIso_homMk_of_edge_eq (dg.ofEq hd_src hd_tgt) (dg.ofEq hu_src hu_tgt) rfl hdg_iso1
  have hu2_iso : IsIso (homMk (u2.ofEq hu_mid rfl)) := by
    have hcomp := HomotopyCategory.homMk_comp_homMk hc2
    rw [← hcomp] at hdg_iso2
    exact IsIso.of_isIso_comp_left (homMk u1) (homMk (u2.ofEq hu_mid rfl))
  have heqR : (u2.ofEq hu_mid rfl).edge = (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫ Q))).edge := by
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ₂ ≫ S) = _
    rw [← Category.assoc, hu2_eq, hS_right]; rfl
  exact isIso_homMk_of_edge_eq _ _ heqR hu2_iso

set_option maxHeartbeats 800000 in
/-- **Diagonal criterion for `(-1)`-truncated objects.** If `q` is a binary product cone for
`(W, W)` in a quasicategory `Z` whose second projection `P ⟶ W` is an equivalence, then `W` is
`(-1)`-truncated. -/
private theorem isTruncatedObject_neg_one_of_isIso_snd_binaryProduct
    {Z : SSet.{v}} [Z.Quasicategory] {W : Z _⦋0⦌}
    (q : simplicialLeftCone binaryProductShape.{v} ⟶ Z) (hq : IsLimitDiagram q)
    (hfst : (coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
        simplicialLeftConeDiagram.app binaryProductShape ≫ q = SSet.const W)
    (hsnd : (coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
        simplicialLeftConeDiagram.app binaryProductShape ≫ q = SSet.const W)
    (hIsoSnd : IsIso (homMk (limitConeLeg q
      ((coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))))) :
    IsTruncatedObject (-1) W := by
  let ePair : ClosedComplementLocality.pairIndex.{v} ≅ binaryProductShape.{v} :=
    { hom := Sigma.desc (fun b ↦ Bool.rec coprod.inl coprod.inr b)
      inv := coprod.desc
        (Sigma.ι (fun _ : Bool ↦ (Δ[0] : SSet.{v})) false)
        (Sigma.ι (fun _ : Bool ↦ (Δ[0] : SSet.{v})) true)
      hom_inv_id := by apply Sigma.hom_ext; rintro (_ | _) <;> simp
      inv_hom_id := by apply coprod.hom_ext <;> simp }
  let qPair : simplicialLeftCone ClosedComplementLocality.pairIndex.{v} ⟶ Z :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ ePair.hom) ≫ q
  have hqPair : IsLimitDiagram qPair := (isLimitDiagram_precomp_iso_iff ePair q).2 hq
  let d := simplicialLeftConeDiagram.app ClosedComplementLocality.pairIndex ≫ qPair
  let q' := ClosedComplementLocality.originalProductCone (Edge.id W)
  have hfstPair : Sigma.ι (fun _ : Bool ↦ (Δ[0] : SSet.{v})) false ≫ d = SSet.const W := by
    dsimp only [d, qPair]
    have hNat : simplicialJoinInr (Δ[0] : SSet.{v}) ClosedComplementLocality.pairIndex ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ ePair.hom) =
        ePair.hom ≫ simplicialJoinInr (Δ[0] : SSet.{v}) binaryProductShape :=
      simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{v})) ePair.hom
    have h1 : Sigma.ι (fun _ : Bool ↦ (Δ[0] : SSet.{v})) false ≫ ePair.hom = coprod.inl :=
      Sigma.ι_comp_desc (fun b ↦ Bool.rec coprod.inl coprod.inr b) false
    have h2 : simplicialJoinInr (Δ[0] : SSet.{v}) ClosedComplementLocality.pairIndex ≫
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ ePair.hom) ≫ q) =
        ePair.hom ≫ simplicialLeftConeDiagram.app binaryProductShape ≫ q :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hNat).trans (Category.assoc _ _ _))
    change Sigma.ι (fun _ : Bool ↦ (Δ[0] : SSet.{v})) false ≫
      simplicialJoinInr (Δ[0] : SSet.{v}) ClosedComplementLocality.pairIndex ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ ePair.hom) ≫ q) = SSet.const W
    rw [h2, ← Category.assoc, h1]; exact hfst
  have hsndPair : Sigma.ι (fun _ : Bool ↦ (Δ[0] : SSet.{v})) true ≫ d = SSet.const W := by
    dsimp only [d, qPair]
    have hNat : simplicialJoinInr (Δ[0] : SSet.{v}) ClosedComplementLocality.pairIndex ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ ePair.hom) =
        ePair.hom ≫ simplicialJoinInr (Δ[0] : SSet.{v}) binaryProductShape :=
      simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{v})) ePair.hom
    have h1 : Sigma.ι (fun _ : Bool ↦ (Δ[0] : SSet.{v})) true ≫ ePair.hom = coprod.inr :=
      Sigma.ι_comp_desc (fun b ↦ Bool.rec coprod.inl coprod.inr b) true
    have h2 : simplicialJoinInr (Δ[0] : SSet.{v}) ClosedComplementLocality.pairIndex ≫
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ ePair.hom) ≫ q) =
        ePair.hom ≫ simplicialLeftConeDiagram.app binaryProductShape ≫ q :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hNat).trans (Category.assoc _ _ _))
    change Sigma.ι (fun _ : Bool ↦ (Δ[0] : SSet.{v})) true ≫
      simplicialJoinInr (Δ[0] : SSet.{v}) ClosedComplementLocality.pairIndex ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ ePair.hom) ≫ q) = SSet.const W
    rw [h2, ← Category.assoc, h1]; exact hsnd
  have hPairLegTgt (b : Bool) :
      stdSimplex.δ (0 : Fin 2) ≫ ClosedComplementLocality.pairLeg.{v} b =
        Sigma.ι (fun _ : Bool ↦ (Δ[0] : SSet.{v})) b ≫
          simplicialLeftConeDiagram.app ClosedComplementLocality.pairIndex.{v} := by
    have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}) := by
      apply (cancel_mono (simplicialJoinStdIso.{v} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hδ : SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ := by
        ext i; fin_cases i; rfl
      exact (congrArg SSet.stdSimplex.map hδ).trans (simplicialJoinStdIso_inr.{v} 0 0).symm
    change stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ Sigma.ι (fun _ : Bool ↦ (Δ[0] : SSet.{v})) b) = _
    rw [← Category.assoc, hδ0]
    exact simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{v})) _
  have hBaseEq : simplicialLeftConeDiagram.app ClosedComplementLocality.pairIndex ≫ q' = d := by
    apply Sigma.hom_ext
    intro b
    cases b
    · rw [← Category.assoc, ← hPairLegTgt false, Category.assoc,
        ClosedComplementLocality.originalProductCone_leg0, SSet.comp_const]
      exact hfstPair.symm
    · rw [← Category.assoc, ← hPairLegTgt true, Category.assoc,
        ClosedComplementLocality.originalProductCone_leg1]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (Edge.id W).edge =
          SSet.const W := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        exact (Edge.id W).tgt_eq
      exact h0.trans hsndPair.symm
  -- `qPair` is final in `Z_{/d}`, so there is a morphism `α : q' ⟶ qPair` in `Z_{/d}`.
  let vq : (simplicialOvercategory d) _⦋0⦌ := (simplicialOvercategoryVertexEquiv d).symm ⟨qPair, rfl⟩
  let vq' : (simplicialOvercategory d) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv d).symm ⟨q', hBaseEq⟩
  have hFinQ : IsFinal (simplicialOvercategory d) vq :=
    (isInfinityLimit_iff_isLimitDiagram d vq).2 (by
      change IsLimitDiagram ((simplicialOvercategoryVertexEquiv d)
        ((simplicialOvercategoryVertexEquiv d).symm ⟨qPair, rfl⟩)).val
      rw [Equiv.apply_symm_apply]; exact hqPair)
  obtain ⟨eOver, hsrc, htgt⟩ := hFinQ.exists_hom vq'
  let α : (simplicialOvercategory d).Edge vq' vq := SSet.Edge.mk eOver hsrc htgt
  -- Projecting `α` to `Z` gives `diag : W ⟶ apex q` with `diag ≫ snd = id_W`.
  let proj := simplicialOvercategoryProjection d
  let diagEdge : Z.Edge (proj.app (op ⦋0⦌) vq') (proj.app (op ⦋0⦌) vq) := α.map proj
  have hDiagSrc : proj.app (op ⦋0⦌) vq' = W := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv]
    change simplicialLeftConePoint.app ClosedComplementLocality.pairIndex ≫
      (simplicialOvercategoryVertexEquiv d vq').val = SSet.yonedaEquiv.symm W
    have hvq' : (simplicialOvercategoryVertexEquiv d vq').val = q' :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) ⟨q', hBaseEq⟩)
    rw [hvq', ClosedComplementLocality.originalProductCone_apex]
    exact (SSet.yonedaEquiv_symm_zero W).symm
  have hDiagTgt : proj.app (op ⦋0⦌) vq = limitConeApex q := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv]
    change simplicialJoinInl (Δ[0] : SSet.{v}) ClosedComplementLocality.pairIndex ≫
      (simplicialOvercategoryVertexEquiv d vq).val = SSet.yonedaEquiv.symm (limitConeApex q)
    have hvq : (simplicialOvercategoryVertexEquiv d vq).val = qPair :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) ⟨qPair, rfl⟩)
    rw [hvq]
    have hNat : simplicialJoinInl (Δ[0] : SSet.{v}) ClosedComplementLocality.pairIndex ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ ePair.hom) =
        simplicialJoinInl (Δ[0] : SSet.{v}) binaryProductShape :=
      (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{v})) ePair.hom).trans (Category.id_comp _)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) hNat)).trans
      (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  -- Restrict the join map `Δ[1] ⋆ pairIndex ⟶ Z` classified by `α` to the second foot `true`.
  let joinα : simplicialJoin (Δ[1] : SSet.{v}) ClosedComplementLocality.pairIndex.{v} ⟶ Z :=
    (simplicialOvercategoryHomEquiv d (Δ[1] : SSet.{v}) (SSet.yonedaEquiv.symm α.edge)).val
  let inrPair : (Δ[0] : SSet.{v}) ⟶ ClosedComplementLocality.pairIndex.{v} :=
    Sigma.ι (fun _ : Bool ↦ (Δ[0] : SSet.{v})) true
  let tri : (Δ[2] : SSet.{v}) ⟶ Z :=
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{v}) ×ₘ inrPair) ≫ joinα
  have hTri2 : stdSimplex.δ (2 : Fin 3) ≫ tri = SSet.yonedaEquiv.symm diagEdge.edge := by
    have hJoin2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) := by
      apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hδ : SimplexCategory.δ (2 : Fin 3) = AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ := by
        ext i; fin_cases i <;> rfl
      exact (congrArg SSet.stdSimplex.map hδ).trans (simplicialJoinStdIso_inl.{v} 1 0).symm
    dsimp only [tri]
    rw [← Category.assoc, hJoin2, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    have hProj := simplicialOvercategoryProjection_homEquiv d (SSet.yonedaEquiv.symm α.edge)
    exact hProj.symm.trans (SSet.yonedaEquiv_symm_comp α.edge proj)
  have hTri0 : stdSimplex.δ (0 : Fin 3) ≫ tri =
      SSet.yonedaEquiv.symm (limitConeLeg q
        ((coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))).edge := by
    have hJoin0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{v})) := by
      have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
          SimplexCategory.δ (0 : Fin 3) := by ext i; fin_cases i <;> decide
      have hn := simplicialJoinStdIso_naturality.{v} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
      rw [h, CategoryTheory.Functor.map_id] at hn
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact hn.symm
    dsimp only [tri]
    rw [← Category.assoc, hJoin0, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
    have hTgt : simplicialJoinBifunctor.map
        (stdSimplex.δ (0 : Fin 2) ×ₘ inrPair) ≫ joinα =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ inrPair) ≫ qPair := by
      have hSplit : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ inrPair) =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ inrPair) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ
            𝟙 ClosedComplementLocality.pairIndex.{v}) := by
        rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
      rw [hSplit, Category.assoc]
      congr 1
      have hNat := simplicialOvercategoryHomEquiv_naturality d (stdSimplex.δ (0 : Fin 2))
        (SSet.yonedaEquiv.symm α.edge)
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge =
          SSet.yonedaEquiv.symm vq := α.δ_zero_yonedaEquiv_symm
      rw [h0] at hNat
      exact hNat.symm.trans (by
        change (simplicialOvercategoryVertexEquiv d vq).val = qPair
        exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) ⟨qPair, rfl⟩))
    rw [hTgt]
    have hInr : inrPair ≫ ePair.hom = coprod.inr := by simp [inrPair, ePair]
    have hMapComp : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ inrPair) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ ePair.hom) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ coprod.inr) := by
      rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, hInr]
    have hMid : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ inrPair) ≫ qPair =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ coprod.inr) ≫ q :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) hMapComp)
    rw [hMid]
    have hc : SSet.const ((coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = coprod.inr := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      exact congrArg ((coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _).symm)
    have hLeg : (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ coprod.inr) ≫ q =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ
            SSet.const ((coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0))) ≫ q := by
      rw [hc]
    exact hLeg.trans (by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact (limitConeLeg_edge q _).symm)
  have hTri1 : stdSimplex.δ (1 : Fin 3) ≫ tri = SSet.yonedaEquiv.symm (Edge.id W).edge := by
    have hJoin1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{v})) := by
      have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) =
          SimplexCategory.δ (1 : Fin 3) := by ext i; fin_cases i <;> decide
      have hn := simplicialJoinStdIso_naturality.{v} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
      rw [h, CategoryTheory.Functor.map_id] at hn
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact hn.symm
    dsimp only [tri]
    rw [← Category.assoc, hJoin1, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
    have hSrc : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ inrPair) ≫ joinα =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ inrPair) ≫ q' := by
      have hSplit : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ inrPair) =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ inrPair) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ
            𝟙 ClosedComplementLocality.pairIndex.{v}) := by
        rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
      rw [hSplit, Category.assoc]
      congr 1
      have hNat := simplicialOvercategoryHomEquiv_naturality d (stdSimplex.δ (1 : Fin 2))
        (SSet.yonedaEquiv.symm α.edge)
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge =
          SSet.yonedaEquiv.symm vq' := α.δ_one_yonedaEquiv_symm
      rw [h1] at hNat
      exact hNat.symm.trans (by
        change (simplicialOvercategoryVertexEquiv d vq').val = q'
        exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) ⟨q', hBaseEq⟩))
    rw [hSrc]
    exact ClosedComplementLocality.originalProductCone_leg1 (Edge.id W)
  -- `diagEdge ≫ sndLeg = Edge.id W` in `Ho(Z)`.
  let sndLeg := limitConeLeg q
    ((coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))
  have hSndTgt : (simplicialLeftConeDiagram.app binaryProductShape ≫ q).app (op ⦋0⦌)
      ((coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = W := by
    have h := congrArg (fun m : (Δ[0] : SSet.{v}) ⟶ Z ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hsnd
    simpa [SSet.const_app] using h
  have hComp : Edge.CompStruct (diagEdge.ofEq hDiagSrc hDiagTgt)
      (sndLeg.ofEq rfl hSndTgt) (Edge.id W) :=
    { simplex := SSet.yonedaEquiv tri
      d₂ := by
        change Z.δ 2 (SSet.yonedaEquiv tri) = diagEdge.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, hTri2, Equiv.apply_symm_apply]
      d₀ := by
        change Z.δ 0 (SSet.yonedaEquiv tri) = sndLeg.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, hTri0, Equiv.apply_symm_apply]
      d₁ := by
        change Z.δ 1 (SSet.yonedaEquiv tri) = (Edge.id W).edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, hTri1, Equiv.apply_symm_apply] }
  have hSndIso' : IsIso (homMk (sndLeg.ofEq rfl hSndTgt)) :=
    isIso_homMk_of_edge_eq sndLeg (sndLeg.ofEq rfl hSndTgt) rfl hIsoSnd
  have hCompEq := HomotopyCategory.homMk_comp_homMk hComp
  rw [HomotopyCategory.homMk_id] at hCompEq
  have hDiagIso' : IsIso (homMk (diagEdge.ofEq hDiagSrc hDiagTgt)) := by
    have : IsIso (homMk (diagEdge.ofEq hDiagSrc hDiagTgt) ≫ homMk (sndLeg.ofEq rfl hSndTgt)) :=
      hCompEq ▸ inferInstance
    exact IsIso.of_isIso_comp_right (homMk (diagEdge.ofEq hDiagSrc hDiagTgt))
      (homMk (sndLeg.ofEq rfl hSndTgt))
  have hDiagIso : IsIso (homMk diagEdge) :=
    isIso_homMk_of_edge_eq (diagEdge.ofEq hDiagSrc hDiagTgt) diagEdge rfl hDiagIso'
  -- Since `simplicialOvercategoryProjection d` is a right fibration, it reflects isomorphisms!
  have hαIso : IsIso (homMk α) :=
    isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection d) α hDiagIso
  have hFinQ' : IsFinal (simplicialOvercategory d) vq' :=
    isFinal_of_nonempty_iso hFinQ ⟨(asIso (homMk α)).symm⟩
  have hLimQ' : IsLimitDiagram q' := by
    have h := (isInfinityLimit_iff_isLimitDiagram d vq').1 hFinQ'
    change IsLimitDiagram ((simplicialOvercategoryVertexEquiv d)
      ((simplicialOvercategoryVertexEquiv d).symm ⟨q', hBaseEq⟩)).val at h
    rwa [Equiv.apply_symm_apply] at h
  have hTriv := (ClosedComplementLocality.isLimitDiagram_originalProductCone_iff (Edge.id W)).1 hLimQ'
  intro z
  by_cases hNe : Nonempty (Z.Edge z W)
  · have hNegTwoL : IsHomotopyTruncated (-2) (leftMappingSpace z W) := by
      simpa [IsHomotopyTruncated] using hTriv z hNe
    have hNegTwo : IsHomotopyTruncated (-2) (rightMappingSpace z W) :=
      (isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace z W (-2)).1 hNegTwoL
    let : (rightMappingSpace z W).KanComplex := rightMappingSpace_kanComplex z W
    exact hNegTwo.mono (by decide)
  · have hEmpty : IsEmpty ((rightMappingSpace z W) _⦋0⦌) :=
      not_nonempty_iff.1 fun ⟨p⟩ ↦ hNe ⟨rightMappingSpaceEdgeEquiv z W p⟩
    let : (rightMappingSpace z W).KanComplex := rightMappingSpace_kanComplex z W
    exact isHomotopyTruncated_of_isEmpty (by decide)

end GeneralHelpers

/-! ### Subsection 4B: Sieve poset, `sieveToLowerSet`, and `principalLowerSetMap` -/

section SieveLowerSet

/-- Vertices of a quasicategory `C` equipped with the morphism-existence preorder. -/
private structure ObjPreorder (C : SSet.{u}) where
  val : C _⦋0⦌

private instance (C : SSet.{u}) : Preorder (ObjPreorder C) where
  le c₁ c₂ := Nonempty (HomotopyCategory.mk c₁.val ⟶ HomotopyCategory.mk c₂.val)
  le_refl _ := ⟨𝟙 _⟩
  le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ ↦ ⟨f ≫ g⟩

/-- The `u`-small partial order obtained by antisymmetrizing `ObjPreorder C`. -/
private abbrev SievePoset (C : SSet.{u}) : Type u :=
  Antisymmetrization (ObjPreorder C) (· ≤ ·)

private def sievePosetMk (C : SSet.{u}) (c : C _⦋0⦌) : SievePoset C :=
  toAntisymmetrization (· ≤ ·) ⟨c⟩

private theorem sievePosetMk_le_iff {C : SSet.{u}} (c₁ c₂ : C _⦋0⦌) :
    sievePosetMk C c₁ ≤ sievePosetMk C c₂ ↔
      Nonempty (HomotopyCategory.mk c₁ ⟶ HomotopyCategory.mk c₂) := Iff.rfl

private theorem sievePosetMk_surjective (C : SSet.{u}) : Function.Surjective (sievePosetMk C) := by
  intro a
  obtain ⟨⟨c⟩, rfl⟩ := Quotient.exists_rep a
  exact ⟨c, rfl⟩

/-- Convert an `InfinitySieve C` into a `LowerSet (ULift.{u + 1} (SievePoset C))`. -/
private def sieveToLowerSet {C : SSet.{u}} (S : InfinitySieve C) :
    LowerSet (ULift.{u + 1} (SievePoset C)) where
  carrier := { a | ∃ c : C _⦋0⦌, ULift.up (sievePosetMk C c) = a ∧ S.obj (HomotopyCategory.mk c) }
  lower' := by
    rintro ⟨b⟩ ⟨a⟩ hab ⟨c₂, hEq, hS₂⟩
    obtain ⟨c₁, rfl⟩ := sievePosetMk_surjective C a
    have hEq' : sievePosetMk C c₂ = b := congrArg ULift.down hEq
    subst hEq'
    obtain ⟨f⟩ := (sievePosetMk_le_iff c₁ c₂).1 hab
    exact ⟨c₁, rfl, S.closed f hS₂⟩

private theorem mem_sieveToLowerSet_iff {C : SSet.{u}} (S : InfinitySieve C) (c : C _⦋0⦌) :
    ULift.up (sievePosetMk C c) ∈ sieveToLowerSet S ↔ S.obj (HomotopyCategory.mk c) := by
  constructor
  · rintro ⟨c', hEq, hS⟩
    have hle : sievePosetMk C c ≤ sievePosetMk C c' := (congrArg ULift.down hEq).symm.le
    obtain ⟨f⟩ := (sievePosetMk_le_iff c c').1 hle
    exact S.closed f hS
  · intro hS
    exact ⟨c, rfl, hS⟩

private theorem sieveToLowerSet_mono {C : SSet.{u}} {S T : InfinitySieve C} (h : S ≤ T) :
    sieveToLowerSet S ≤ sieveToLowerSet T := by
  rintro a ⟨c, rfl, hS⟩
  exact ⟨c, rfl, h _ hS⟩

private theorem small_lowerSet_ulift_sievePoset (C : SSet.{u}) :
    Small.{u} (LowerSet (ULift.{u + 1} (SievePoset C))) := by
  have hSet : Small.{u} (Set (ULift.{u + 1} (SievePoset C))) :=
    small_of_injective (β := Set (SievePoset C)) (f := fun S ↦ { a | ULift.up a ∈ S })
      fun S T h ↦ by
        ext ⟨a⟩
        exact Set.ext_iff.1 h a
  exact small_of_injective (β := Set (ULift.{u + 1} (SievePoset C)))
    (f := fun T : LowerSet (ULift.{u + 1} (SievePoset C)) ↦ (T : Set _)) SetLike.coe_injective

private def lowerSetULiftOrderIso (P : Type u) [PartialOrder P] :
    LowerSet P ≃o LowerSet (ULift.{u + 1} P) where
  toFun S :=
    { carrier := { a | a.down ∈ S }
      lower' := fun _ _ h hb ↦ S.lower' h hb }
  invFun T :=
    { carrier := { a | ULift.up a ∈ T }
      lower' := fun _ _ h hb ↦ T.lower' h hb }
  left_inv S := by ext a; rfl
  right_inv T := by ext ⟨a⟩; rfl
  map_rel_iff' := by
    intro S₁ S₂
    constructor
    · intro h a ha; exact h (a := ULift.up a) ha
    · intro h ⟨a⟩ ha; exact h ha

/-- The canonical simplicial map `ulift(Cᵒᵖ) ⟶ nerve (LowerSet (ULift (SievePoset C)))ᵒᵖ`
sending each object `c` of `C` to the principal lower set `↓[c]`. -/
private def principalLowerSetMap (C : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶
      nerve (LowerSet (ULift.{u + 1} (SievePoset C)))ᵒᵖ := by
  let principalF : C.HomotopyCategory ⥤ LowerSet (SievePoset C) :=
    { obj := fun x ↦ LowerSet.Iic (sievePosetMk C (HomotopyCategory.objEquiv x))
      map := fun {x y} f ↦ homOfLE fun a ha ↦ le_trans ha (by
        have hf : HomotopyCategory.mk (HomotopyCategory.objEquiv x) ⟶
            HomotopyCategory.mk (HomotopyCategory.objEquiv y) :=
          eqToHom (Equiv.symm_apply_apply HomotopyCategory.objEquiv x) ≫ f ≫
            eqToHom (Equiv.symm_apply_apply HomotopyCategory.objEquiv y).symm
        exact (sievePosetMk_le_iff _ _).2 ⟨hf⟩)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  let q₀ : C.op ⟶ nerve (LowerSet (SievePoset C))ᵒᵖ :=
    opFunctor.map (nerveAdjunction.unit.app C ≫ nerveMap principalF) ≫
      (nerveOpIso (LowerSet (SievePoset C))).inv
  let eLift : (SSet.uliftFunctor.{u + 1, u}).obj (nerve (LowerSet (SievePoset C))ᵒᵖ) ≅
      nerve (LowerSet (ULift.{u + 1} (SievePoset C)))ᵒᵖ :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun x ↦ x.down ⋙ (lowerSetULiftOrderIso (SievePoset C)).monotone.functor.op
        invFun := fun y ↦ ULift.up (y ⋙ (lowerSetULiftOrderIso (SievePoset C)).symm.monotone.functor.op)
        left_inv := fun x ↦ by
          apply ULift.ext
          refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
          exact congrArg op ((lowerSetULiftOrderIso (SievePoset C)).symm_apply_apply _)
        right_inv := fun y ↦ by
          refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
          exact congrArg op ((lowerSetULiftOrderIso (SievePoset C)).apply_symm_apply _) })
      (fun _ ↦ by ext _; rfl)
  exact (SSet.uliftFunctor.{u + 1, u}).map q₀ ≫ eLift.hom

private theorem principalLowerSetMap_vertex (C : SSet.{u}) (c : C _⦋0⦌) :
    (principalLowerSetMap C).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm c)) =
      posetOpVertex (LowerSet.Iic (ULift.up (sievePosetMk C c))) := by
  dsimp only [principalLowerSetMap, NatTrans.comp_app, types_comp_apply]
  apply ComposableArrows.ext₀
  apply congrArg op
  ext ⟨a⟩
  change a ≤ sievePosetMk C (HomotopyCategory.objEquiv
      (nerveEquiv ((nerveAdjunction.unit.app C).app (op ⦋0⦌) c))) ↔
    a ≤ sievePosetMk C c
  rw [nerveAdjunction_unit_vertex]
  rfl

end SieveLowerSet

/-! ### Subsection 4C: Binary product cone on `y_{V ⊓ V₀} → (y_V, y_{V₀})` and meet-cofinality -/

section CoveringSieveColimit

/-- The 3-element binary-product-cone poset `{bot < left, bot < right}` indexing a binary product
cone as the nerve of a partial order. -/
private inductive BinaryConePosetCore : Type where
  | bot
  | left
  | right

private instance : PartialOrder BinaryConePosetCore where
  le a b := match a, b with
    | .bot, _ => True
    | .left, .left => True
    | .right, .right => True
    | _, _ => False
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all

private abbrev BinaryConePoset : Type (u + 1) := ULift.{u + 1} BinaryConePosetCore

private def binaryConePosetBaseIso :
    binaryProductShape.{u + 1} ≅ nerve (Discrete (ULift.{u + 1} Bool)) :=
  { hom := coprod.desc
      (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨false⟩)
      (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨true⟩)
    inv := Sigma.desc fun b ↦ if b.down then coprod.inr else coprod.inl
    hom_inv_id := by apply coprod.hom_ext <;> simp
    inv_hom_id := by apply Sigma.hom_ext; rintro ⟨_ | _⟩ <;> simp } ≪≫
  (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)).symm

private def binaryConePosetJoinIso :
    simplicialJoinBifunctor.obj ((Δ[0] : SSet.{u + 1}), binaryProductShape.{u + 1}) ≅
      nerve (Join (Discrete PUnit.{u + 2}) (Discrete (ULift.{u + 1} Bool))) :=
  simplicialJoinBifunctor.mapIso
    { hom := stdZeroIsoNervePUnit.hom ×ₘ binaryConePosetBaseIso.hom
      inv := stdZeroIsoNervePUnit.inv ×ₘ binaryConePosetBaseIso.inv
      hom_inv_id := by simp
      inv_hom_id := by simp } ≪≫
  (LeanFormalizations.Quasicategories.nerveJoinIso (Discrete PUnit.{u + 2})
    (Discrete (ULift.{u + 1} Bool))).symm

private def binaryConePosetF :
    Join (Discrete PUnit.{u + 2}) (Discrete (ULift.{u + 1} Bool)) ⥤ BinaryConePoset.{u} where
  obj x :=
    match x with
    | Join.left _ => ULift.up BinaryConePosetCore.bot
    | Join.right b =>
      if b.as.down then ULift.up BinaryConePosetCore.right
      else ULift.up BinaryConePosetCore.left
  map {x y} f := by
    cases x with
    | left _ =>
      cases y with
      | left _ => exact 𝟙 _
      | right b =>
        cases b.as.down
        · exact homOfLE (show BinaryConePosetCore.bot ≤ BinaryConePosetCore.left from trivial)
        · exact homOfLE (show BinaryConePosetCore.bot ≤ BinaryConePosetCore.right from trivial)
    | right a =>
      cases y with
      | left _ => exact f.elim
      | right b =>
        have hab : a = b := Discrete.ext (Discrete.eq_of_hom f.down)
        subst hab; exact 𝟙 _
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def binaryConePosetG :
    BinaryConePoset.{u} ⥤ Join (Discrete PUnit.{u + 2}) (Discrete (ULift.{u + 1} Bool)) where
  obj x :=
    match x.down with
    | BinaryConePosetCore.bot => Join.left (⟨PUnit.unit⟩ : Discrete PUnit.{u + 2})
    | BinaryConePosetCore.left => Join.right (⟨⟨false⟩⟩ : Discrete (ULift.{u + 1} Bool))
    | BinaryConePosetCore.right => Join.right (⟨⟨true⟩⟩ : Discrete (ULift.{u + 1} Bool))
  map {x y} f := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    cases x with
    | bot =>
      cases y with
      | bot => exact 𝟙 _
      | left => exact Join.edge (⟨PUnit.unit⟩ : Discrete PUnit.{u + 2}) (⟨⟨false⟩⟩ : Discrete (ULift.{u + 1} Bool))
      | right => exact Join.edge (⟨PUnit.unit⟩ : Discrete PUnit.{u + 2}) (⟨⟨true⟩⟩ : Discrete (ULift.{u + 1} Bool))
    | left =>
      cases y with
      | bot => exact (leOfHom f).elim
      | left => exact 𝟙 _
      | right => exact (leOfHom f).elim
    | right =>
      cases y with
      | bot => exact (leOfHom f).elim
      | left => exact (leOfHom f).elim
      | right => exact 𝟙 _
  map_id := fun ⟨x⟩ ↦ by cases x <;> rfl
  map_comp := fun {x y z} f g ↦ by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    cases x <;> cases y <;> cases z <;> try exact (leOfHom f).elim
    all_goals try exact (leOfHom g).elim
    all_goals rfl

private def binaryConePosetNerveIso :
    simplicialLeftCone binaryProductShape.{u + 1} ≅ nerve BinaryConePoset.{u} :=
  binaryConePosetJoinIso ≪≫
    { hom := nerveMap binaryConePosetF
      inv := nerveMap binaryConePosetG
      hom_inv_id := by
        change nerveMap (binaryConePosetF ⋙ binaryConePosetG) = nerveMap (𝟭 _)
        congr 1
        refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
        · cases x with
          | left a => rcases a with ⟨⟨⟩⟩; rfl
          | right b => rcases b with ⟨⟨_ | _⟩⟩ <;> rfl
        · cases x with
          | left a =>
            rcases a with ⟨⟨⟩⟩
            cases y with
            | left a' => rcases a' with ⟨⟨⟩⟩; rfl
            | right b => rcases b with ⟨⟨_ | _⟩⟩ <;> rfl
          | right a =>
            cases y with
            | left _ => exact f.elim
            | right b =>
              have hab : a = b := Discrete.ext (Discrete.eq_of_hom f.down)
              subst hab; rcases a with ⟨⟨_ | _⟩⟩ <;> rfl
      inv_hom_id := by
        change nerveMap (binaryConePosetG ⋙ binaryConePosetF) = nerveMap (𝟭 _)
        congr 1
        refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        rcases x with ⟨x⟩; cases x <;> rfl }

private theorem binaryConePosetNerveIso_hom_vertex :
    binaryConePosetNerveIso.{u}.hom.app (op ⦋0⦌)
      (simplicialLeftConeVertex binaryProductShape.{u + 1}) =
      nerveVertex (ULift.up BinaryConePosetCore.bot) := by
  have h1 : simplicialLeftConePoint.app binaryProductShape.{u + 1} ≫ binaryConePosetNerveIso.{u}.hom =
      SSet.const (nerveVertex (ULift.up BinaryConePosetCore.bot)) := by
    let jInv : simplicialJoinBifunctor.obj (nerve (Discrete PUnit.{u + 2}),
        nerve (Discrete (ULift.{u + 1} Bool))) ⟶
        nerve (Join (Discrete PUnit.{u + 2}) (Discrete (ULift.{u + 1} Bool))) :=
      (LeanFormalizations.Quasicategories.nerveJoinIso (Discrete PUnit.{u + 2})
        (Discrete (ULift.{u + 1} Bool))).inv
    have hInl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} ≫
        simplicialJoinBifunctor.map (stdZeroIsoNervePUnit.hom ×ₘ binaryConePosetBaseIso.hom) =
        stdZeroIsoNervePUnit.hom ≫ simplicialJoinInl (nerve (Discrete PUnit.{u + 2}))
          (nerve (Discrete (ULift.{u + 1} Bool))) :=
      simplicialJoinInl_naturality stdZeroIsoNervePUnit.hom binaryConePosetBaseIso.hom
    have hJ : simplicialJoinInl (nerve (Discrete PUnit.{u + 2})) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
        jInv = nerveMap (Join.inclLeft (Discrete PUnit.{u + 2}) (Discrete (ULift.{u + 1} Bool))) :=
      LeanFormalizations.Quasicategories.nerveJoinIso_inl _ _
    have hComp : simplicialLeftConePoint.app binaryProductShape.{u + 1} ≫ binaryConePosetNerveIso.{u}.hom =
        stdZeroIsoNervePUnit.hom ≫
          nerveMap (Join.inclLeft (Discrete PUnit.{u + 2}) (Discrete (ULift.{u + 1} Bool))) ≫
          nerveMap binaryConePosetF := by
      calc simplicialLeftConePoint.app binaryProductShape.{u + 1} ≫ binaryConePosetNerveIso.{u}.hom
          = ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} ≫
              simplicialJoinBifunctor.map (stdZeroIsoNervePUnit.hom ×ₘ binaryConePosetBaseIso.hom)) ≫
              jInv) ≫ nerveMap binaryConePosetF := by
            change simplicialJoinInl (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} ≫
              (simplicialJoinBifunctor.map (stdZeroIsoNervePUnit.hom ×ₘ binaryConePosetBaseIso.hom) ≫
              jInv) ≫ nerveMap binaryConePosetF = _
            simp only [Category.assoc]
        _ = (stdZeroIsoNervePUnit.hom ≫
              (simplicialJoinInl (nerve (Discrete PUnit.{u + 2})) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
                jInv)) ≫ nerveMap binaryConePosetF := by
            rw [hInl]; simp only [Category.assoc]
        _ = _ := by rw [hJ, Category.assoc]
    rw [hComp]
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    exact ComposableArrows.ext₀ rfl
  have hY := congrArg SSet.yonedaEquiv h1
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hY
  exact hY

private theorem binaryConePosetNerveIso_hom_foot (b : Bool) :
    binaryConePosetNerveIso.{u}.hom.app (op ⦋0⦌) (binaryProductFoot b) =
      nerveVertex (ULift.up (if b then BinaryConePosetCore.right else BinaryConePosetCore.left)) := by
  let ι : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1} :=
    if b then coprod.inr else coprod.inl
  have h1 : (ι ≫ simplicialLeftConeDiagram.app binaryProductShape.{u + 1}) ≫
      binaryConePosetNerveIso.{u}.hom =
      SSet.const (nerveVertex (ULift.up (if b then BinaryConePosetCore.right else BinaryConePosetCore.left))) := by
    let jInv : simplicialJoinBifunctor.obj (nerve (Discrete PUnit.{u + 2}),
        nerve (Discrete (ULift.{u + 1} Bool))) ⟶
        nerve (Join (Discrete PUnit.{u + 2}) (Discrete (ULift.{u + 1} Bool))) :=
      (LeanFormalizations.Quasicategories.nerveJoinIso (Discrete PUnit.{u + 2})
        (Discrete (ULift.{u + 1} Bool))).inv
    have hInr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} ≫
        simplicialJoinBifunctor.map (stdZeroIsoNervePUnit.hom ×ₘ binaryConePosetBaseIso.hom) =
        binaryConePosetBaseIso.hom ≫ simplicialJoinInr (nerve (Discrete PUnit.{u + 2}))
          (nerve (Discrete (ULift.{u + 1} Bool))) :=
      simplicialJoinInr_naturality stdZeroIsoNervePUnit.hom binaryConePosetBaseIso.hom
    have hJ : simplicialJoinInr (nerve (Discrete PUnit.{u + 2})) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
        jInv = nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) (Discrete (ULift.{u + 1} Bool))) :=
      LeanFormalizations.Quasicategories.nerveJoinIso_inr _ _
    have hι : ι ≫ binaryConePosetBaseIso.hom =
        SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) := by
      cases b
      · dsimp only [ι, binaryConePosetBaseIso, Iso.trans_hom, Iso.symm_hom]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← Category.assoc, coprod.inl_desc, discreteNerveIsoCoproduct_inv_comp_ι]
        exact SSet.yonedaEquiv_symm_zero _
      · dsimp only [ι, binaryConePosetBaseIso, Iso.trans_hom, Iso.symm_hom]
        simp only [↓reduceIte]
        rw [← Category.assoc, coprod.inr_desc, discreteNerveIsoCoproduct_inv_comp_ι]
        exact SSet.yonedaEquiv_symm_zero _
    have hComp : (ι ≫ simplicialLeftConeDiagram.app binaryProductShape.{u + 1}) ≫
        binaryConePosetNerveIso.{u}.hom =
        (ι ≫ binaryConePosetBaseIso.hom) ≫
          nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) (Discrete (ULift.{u + 1} Bool))) ≫
          nerveMap binaryConePosetF := by
      calc (ι ≫ simplicialLeftConeDiagram.app binaryProductShape.{u + 1}) ≫ binaryConePosetNerveIso.{u}.hom
          = (ι ≫ ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} ≫
              simplicialJoinBifunctor.map (stdZeroIsoNervePUnit.hom ×ₘ binaryConePosetBaseIso.hom)) ≫
              jInv)) ≫ nerveMap binaryConePosetF := by
            change (ι ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1}) ≫
              (simplicialJoinBifunctor.map (stdZeroIsoNervePUnit.hom ×ₘ binaryConePosetBaseIso.hom) ≫
              jInv) ≫ nerveMap binaryConePosetF = _
            simp only [Category.assoc]
        _ = (ι ≫ binaryConePosetBaseIso.hom ≫
              (simplicialJoinInr (nerve (Discrete PUnit.{u + 2})) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
                jInv)) ≫ nerveMap binaryConePosetF := by
            rw [hInr]; simp only [Category.assoc]
        _ = _ := by rw [hJ]; simp only [Category.assoc]
    rw [hComp, hι, SSet.const_comp]
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    cases b <;> exact ComposableArrows.ext₀ rfl
  have hY := congrArg SSet.yonedaEquiv h1
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hY
  exact hY

set_option maxHeartbeats 800000 in
/-- Every meet cone `y_{V ⊓ V₀} → (y_V, y_{V₀})` in `printedPresheaves (nerve (OpensSmall X))`
is a binary product diagram. -/
private theorem isLimitDiagram_meetCone_printedPresheaves
    {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (u v : OpensSmall X) (q : simplicialLeftCone binaryProductShape.{u + 1} ⟶
      printedPresheaves (nerve (OpensSmall X)))
    (hApex : limitConeApex q = printedYonedaVertex (nerveVertex
      ((opensSmallOrderIso X).symm (opensSmallOrderIso X u ⊓ opensSmallOrderIso X v))))
    (hFst : (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}) ≫
        simplicialLeftConeDiagram.app binaryProductShape ≫ q =
      SSet.const (printedYonedaVertex (nerveVertex u)))
    (hSnd : (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}) ≫
        simplicialLeftConeDiagram.app binaryProductShape ≫ q =
      SSet.const (printedYonedaVertex (nerveVertex v))) :
    IsLimitDiagram q := by
  let A := nerve (OpensSmall X)
  let : A.Quasicategory := (isNCategory_zero_nerve (OpensSmall X)).quasicategory
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let U := opensSmallOrderIso X u
  let V := opensSmallOrderIso X v
  let uv := (opensSmallOrderIso X).symm (U ⊓ V)
  -- Compare `q` with a genuine binary product cone `q₀` over the same base in `printedPresheaves A`!
  let d := simplicialLeftConeDiagram.app binaryProductShape ≫ q
  have : SSet.Finite binaryProductShape.{u + 1} := inferInstance
  obtain ⟨cObj, hcLim⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
    (admitsFiniteColimits_op_functorSpaces _) binaryProductShape.{u + 1} d
  let q₀ := (simplicialOvercategoryVertexEquiv d cObj).val
  have hq₀_base : simplicialLeftConeDiagram.app binaryProductShape ≫ q₀ = d :=
    (simplicialOvercategoryVertexEquiv d cObj).property
  have hq₀_lim : IsLimitDiagram q₀ := (isInfinityLimit_iff_isLimitDiagram d cObj).1 hcLim
  -- `q₀` is final in `(printedPresheaves A)_{/d}`, so there is `α : q ⟶ q₀` in `_{/d}`!
  let vq : (simplicialOvercategory d) _⦋0⦌ := (simplicialOvercategoryVertexEquiv d).symm ⟨q, rfl⟩
  let vq₀ : (simplicialOvercategory d) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv d).symm ⟨q₀, hq₀_base⟩
  have hFinQ₀ : IsFinal (simplicialOvercategory d) vq₀ :=
    (isInfinityLimit_iff_isLimitDiagram d vq₀).2 (by
      change IsLimitDiagram ((simplicialOvercategoryVertexEquiv d)
        ((simplicialOvercategoryVertexEquiv d).symm ⟨q₀, hq₀_base⟩)).val
      rw [Equiv.apply_symm_apply]; exact hq₀_lim)
  obtain ⟨eOver, hsrc, htgt⟩ := hFinQ₀.exists_hom vq
  let α : (simplicialOvercategory d).Edge vq vq₀ := SSet.Edge.mk eOver hsrc htgt
  -- Both `limitConeApex q` and `limitConeApex q₀` are `(-1)`-truncated presheaves with the same
  -- support sieve `{w | w ≤ u ⊓ v}`, so `α` projects to an equivalence in `printedPresheaves A`!
  have hU_trunc := (printedYonedaVertex_isTruncated_and_support
    (isNCategory_zero_nerve (OpensSmall X)) (nerveVertex u))
  have hV_trunc := (printedYonedaVertex_isTruncated_and_support
    (isNCategory_zero_nerve (OpensSmall X)) (nerveVertex v))
  have hUV_trunc := (printedYonedaVertex_isTruncated_and_support
    (isNCategory_zero_nerve (OpensSmall X)) (nerveVertex uv))
  have hApex₀_trunc : IsTruncatedObject (-1) (limitConeApex q₀) := by
    let eB : nerve (Discrete (ULift.{u + 1} Bool)) ≅ binaryProductShape.{u + 1} :=
      (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)) ≪≫
        { hom := Sigma.desc fun b ↦ if b.down then coprod.inr else coprod.inl
          inv := coprod.desc
            (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨false⟩)
            (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨true⟩)
          hom_inv_id := by apply Sigma.hom_ext; rintro ⟨_ | _⟩ <;> simp
          inv_hom_id := by apply coprod.hom_ext <;> simp }
    let q₀' : simplicialLeftCone (nerve (Discrete (ULift.{u + 1} Bool))) ⟶ printedPresheaves A :=
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ q₀
    have hq₀'_lim : IsProductDiagram q₀' :=
      (isLimitDiagram_precomp_iso_iff eB q₀).2 hq₀_lim
    intro w
    have hApexEq : limitConeApex q₀' = limitConeApex q₀ := by
      dsimp only [limitConeApex, q₀']
      have hNat : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) =
          simplicialJoinInl (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} :=
        (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u + 1})) eB.hom).trans (Category.id_comp _)
      change SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ q₀) =
        SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} ≫ q₀)
      rw [← Category.assoc, hNat]
    rw [← hApexEq]
    refine hq₀'_lim.isHomotopyTruncated_rightMappingSpace fun k ↦ ?_
    obtain ⟨⟨b⟩, rfl⟩ : ∃ b : ULift.{u + 1} Bool, discreteVertex b = k :=
      ⟨(nerveEquiv k).as, ComposableArrows.ext₀ rfl⟩
    have hfoot : (simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ q₀').app (op ⦋0⦌) (discreteVertex ⟨b⟩) =
        if b then printedYonedaVertex (nerveVertex v) else printedYonedaVertex (nerveVertex u) := by
      have hc : (SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
          (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ q₀' =
          if b then SSet.const (printedYonedaVertex (nerveVertex v))
          else SSet.const (printedYonedaVertex (nerveVertex u)) := by
        dsimp only [q₀']
        have hNat : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) =
            eB.hom ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} :=
          simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u + 1})) eB.hom
        have hι : (SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
            (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫ eB.hom =
            if b then coprod.inr else coprod.inl := by
          have h1 : (SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
              (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
              (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)).hom =
              Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨b⟩ :=
            (Iso.eq_comp_inv _).1 ((SSet.yonedaEquiv_symm_zero _).symm.trans
              (discreteNerveIsoCoproduct_inv_comp_ι _ _).symm)
          change ((SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
              (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
              (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)).hom ≫
              Sigma.desc fun b' : ULift.{u + 1} Bool ↦ if b'.down then coprod.inr else coprod.inl) = _
          rw [← Category.assoc, h1, colimit.ι_desc]; rfl
        have h2 : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
            (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ q₀) =
            eB.hom ≫ d :=
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ q₀) hNat).trans (Category.assoc _ _ _))).trans
            (congrArg (eB.hom ≫ ·) hq₀_base)
        change (SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
            (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
            simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
            (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ q₀) = _
        rw [h2, ← Category.assoc, hι]
        cases b <;> [exact hFst; exact hSnd]
      have hEval := congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves A ↦
        m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hc
      cases b <;> simpa using hEval
    change IsHomotopyTruncated (-1) (rightMappingSpace w
      ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ q₀').app (op ⦋0⦌) (discreteVertex ⟨b⟩)))
    rw [hfoot]
    cases b
    · exact hU_trunc.1 w
    · exact hV_trunc.1 w
  have hSuppEq : presheaves.supportSieve (limitConeApex q₀) =
      presheaves.supportSieve (printedYonedaVertex (nerveVertex uv)) := by
    apply InfinitySieve.ext
    intro c
    obtain ⟨w, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
    change (presheaves.supportSieve (limitConeApex q₀)).obj (HomotopyCategory.mk w) ↔
      (presheaves.supportSieve (printedYonedaVertex (nerveVertex uv))).obj (HomotopyCategory.mk w)
    rw [hUV_trunc.2 w]
    -- `w ∈ supportSieve (limitConeApex q₀)` iff `Nonempty (y_w ⟶ limitConeApex q₀)` iff
    -- `Nonempty (y_w ⟶ y_u)` and `Nonempty (y_w ⟶ y_v)` iff `w ≤ u ⊓ v`!
    have hMem_iff : ∀ (P : (presheaves A) _⦋0⦌),
        (presheaves.supportSieve P).obj (HomotopyCategory.mk w) ↔
          Nonempty (HomotopyCategory.mk (printedYonedaVertex w) ⟶ HomotopyCategory.mk P) := fun P ↦ by
      rw [presheaves.supportSieve_obj_mk]
      exact (presheaves.nonempty_kanValue_iff_nonempty_edge P w).trans
        (nonempty_homotopyHom_iff_nonempty_edge _ _).symm
    rw [hMem_iff (limitConeApex q₀)]
    let eB : nerve (Discrete (ULift.{u + 1} Bool)) ≅ binaryProductShape.{u + 1} :=
      (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)) ≪≫
        { hom := Sigma.desc fun b ↦ if b.down then coprod.inr else coprod.inl
          inv := coprod.desc
            (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨false⟩)
            (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨true⟩)
          hom_inv_id := by apply Sigma.hom_ext; rintro ⟨_ | _⟩ <;> simp
          inv_hom_id := by apply coprod.hom_ext <;> simp }
    let q₀' : simplicialLeftCone (nerve (Discrete (ULift.{u + 1} Bool))) ⟶ printedPresheaves A :=
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ q₀
    have hq₀'_lim : IsProductDiagram q₀' :=
      (isLimitDiagram_precomp_iso_iff eB q₀).2 hq₀_lim
    have hApexEq : limitConeApex q₀' = limitConeApex q₀ := by
      dsimp only [limitConeApex, q₀']
      have hNat : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) =
          simplicialJoinInl (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} :=
        (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u + 1})) eB.hom).trans (Category.id_comp _)
      change SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ q₀) =
        SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} ≫ q₀)
      rw [← Category.assoc, hNat]
    have hfoot (b : Bool) : (simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ q₀').app (op ⦋0⦌)
        (discreteVertex ⟨b⟩) =
        if b then printedYonedaVertex (nerveVertex v) else printedYonedaVertex (nerveVertex u) := by
      have hc : (SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
          (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ q₀' =
          if b then SSet.const (printedYonedaVertex (nerveVertex v))
          else SSet.const (printedYonedaVertex (nerveVertex u)) := by
        dsimp only [q₀']
        have hNat : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) =
            eB.hom ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} :=
          simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u + 1})) eB.hom
        have hι : (SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
            (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫ eB.hom =
            if b then coprod.inr else coprod.inl := by
          have h1 : (SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
              (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
              (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)).hom =
              Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨b⟩ :=
            (Iso.eq_comp_inv _).1 ((SSet.yonedaEquiv_symm_zero _).symm.trans
              (discreteNerveIsoCoproduct_inv_comp_ι _ _).symm)
          change ((SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
              (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
              (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)).hom ≫
              Sigma.desc fun b' : ULift.{u + 1} Bool ↦ if b'.down then coprod.inr else coprod.inl) = _
          rw [← Category.assoc, h1, colimit.ι_desc]; rfl
        have h2 : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
            (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ q₀) =
            eB.hom ≫ d :=
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ q₀) hNat).trans (Category.assoc _ _ _))).trans
            (congrArg (eB.hom ≫ ·) hq₀_base)
        change (SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
            (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
            simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
            (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ q₀) = _
        rw [h2, ← Category.assoc, hι]
        cases b <;> [exact hFst; exact hSnd]
      have hEval := congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves A ↦
        m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hc
      cases b <;> simpa using hEval
    constructor
    · rintro ⟨f⟩
      have h1 : Nonempty (HomotopyCategory.mk (printedYonedaVertex w) ⟶
          HomotopyCategory.mk (printedYonedaVertex (nerveVertex u))) :=
        ⟨f ≫ eqToHom (congrArg HomotopyCategory.mk hApexEq.symm) ≫
          homMk ((limitConeLeg q₀' (discreteVertex ⟨false⟩)).ofEq rfl (hfoot false))⟩
      have h2 : Nonempty (HomotopyCategory.mk (printedYonedaVertex w) ⟶
          HomotopyCategory.mk (printedYonedaVertex (nerveVertex v))) :=
        ⟨f ≫ eqToHom (congrArg HomotopyCategory.mk hApexEq.symm) ≫
          homMk ((limitConeLeg q₀' (discreteVertex ⟨true⟩)).ofEq rfl (hfoot true))⟩
      have hwu : w.obj 0 ≤ u := by
        obtain ⟨g⟩ := (hU_trunc.2 w).1 ((hMem_iff _).2 h1)
        obtain ⟨e⟩ := (nonempty_homotopyHom_iff_nonempty_edge _ _).1 ⟨g⟩
        exact leOfHom (CategoryTheory.nerve.homEquiv e)
      have hwv : w.obj 0 ≤ v := by
        obtain ⟨g⟩ := (hV_trunc.2 w).1 ((hMem_iff _).2 h2)
        obtain ⟨e⟩ := (nonempty_homotopyHom_iff_nonempty_edge _ _).1 ⟨g⟩
        exact leOfHom (CategoryTheory.nerve.homEquiv e)
      have hwuv : w.obj 0 ≤ uv := (opensSmallOrderIso X).le_iff_le.1 (by
        have : opensSmallOrderIso X uv = U ⊓ V := (opensSmallOrderIso X).apply_symm_apply _
        rw [this]
        exact le_inf ((opensSmallOrderIso X).monotone hwu) ((opensSmallOrderIso X).monotone hwv))
      exact ⟨homMk (CategoryTheory.nerve.homEquiv.symm (homOfLE hwuv))⟩
    · rintro ⟨g⟩
      obtain ⟨e⟩ := (nonempty_homotopyHom_iff_nonempty_edge _ _).1 ⟨g⟩
      have hwuv : w.obj 0 ≤ uv := leOfHom (CategoryTheory.nerve.homEquiv e)
      have hW_le : opensSmallOrderIso X (w.obj 0) ≤ U ⊓ V := by
        have h1 := (opensSmallOrderIso X).monotone hwuv
        rwa [(opensSmallOrderIso X).apply_symm_apply] at h1
      have hw : w = nerveVertex (w.obj 0) := ComposableArrows.ext₀ rfl
      have hwu : w.obj 0 ≤ u := (opensSmallOrderIso X).le_iff_le.1 (hW_le.trans inf_le_left)
      have hwv : w.obj 0 ≤ v := (opensSmallOrderIso X).le_iff_le.1 (hW_le.trans inf_le_right)
      have huEdge : A.Edge w (nerveVertex u) :=
        (CategoryTheory.nerve.homEquiv.symm (homOfLE hwu)).ofEq hw.symm rfl
      have hvEdge : A.Edge w (nerveVertex v) :=
        (CategoryTheory.nerve.homEquiv.symm (homOfLE hwv)).ofEq hw.symm rfl
      obtain ⟨φu⟩ := (hMem_iff _).1 ((hU_trunc.2 w).2 ⟨homMk huEdge⟩)
      obtain ⟨φv⟩ := (hMem_iff _).1 ((hV_trunc.2 w).2 ⟨homMk hvEdge⟩)
      obtain ⟨χ, _⟩ := hq₀'_lim.exists_comp_leg (w := printedYonedaVertex w) fun b ↦
        match b with
        | ⟨false⟩ => φu ≫ eqToHom (congrArg HomotopyCategory.mk (hfoot false).symm)
        | ⟨true⟩ => φv ≫ eqToHom (congrArg HomotopyCategory.mk (hfoot true).symm)
      exact ⟨χ ≫ eqToHom (congrArg HomotopyCategory.mk hApexEq)⟩
  -- Hence `limitConeApex q ≅ limitConeApex q₀`, and since both are `(-1)`-truncated, the projection
  -- of `α` is an isomorphism!
  have hIsoApex : Nonempty (HomotopyCategory.mk (limitConeApex q) ≅
      HomotopyCategory.mk (limitConeApex q₀)) := by
    rw [hApex]
    have hq : presheaves.subterminalPresheafClass (printedYonedaVertex (nerveVertex uv)) hUV_trunc.1 =
        presheaves.subterminalPresheafClass (limitConeApex q₀) hApex₀_trunc := by
      apply (presheaves.subterminalPresheafClassesEquivSieve A).injective
      exact hSuppEq.symm
    exact Quotient.exact hq
  obtain ⟨iso⟩ := hIsoApex
  let proj := simplicialOvercategoryProjection d
  have hSrcEq : proj.app (op ⦋0⦌) vq = limitConeApex q := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv]
    change simplicialJoinInl (Δ[0] : SSet.{u + 1}) _ ≫
      (simplicialOvercategoryVertexEquiv d vq).val = SSet.yonedaEquiv.symm (limitConeApex q)
    have hvq : (simplicialOvercategoryVertexEquiv d vq).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) ⟨q, rfl⟩)
    rw [hvq, Equiv.symm_apply_apply]
  have hTgtEq : proj.app (op ⦋0⦌) vq₀ = limitConeApex q₀ := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv]
    change simplicialJoinInl (Δ[0] : SSet.{u + 1}) _ ≫
      (simplicialOvercategoryVertexEquiv d vq₀).val = SSet.yonedaEquiv.symm (limitConeApex q₀)
    have hvq₀ : (simplicialOvercategoryVertexEquiv d vq₀).val = q₀ :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) ⟨q₀, hq₀_base⟩)
    rw [hvq₀, Equiv.symm_apply_apply]
  have hSubHom : Subsingleton (HomotopyCategory.mk (limitConeApex q) ⟶
      HomotopyCategory.mk (limitConeApex q₀)) := by
    have htr := (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber (-1)
      (limitConeApex q) (limitConeApex q₀)).1 (hApex₀_trunc _)
    exact ((LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv _ _).symm.trans
      (realizationComponentEquiv _)).subsingleton_congr.mpr (htr.1 (by decide))
  have hProjIso' : IsIso (homMk ((α.map proj).ofEq hSrcEq hTgtEq)) := by
    rw [Subsingleton.elim (homMk ((α.map proj).ofEq hSrcEq hTgtEq)) iso.hom]
    exact inferInstance
  have hProjIso : IsIso (homMk (α.map proj)) :=
    isIso_homMk_of_edge_eq ((α.map proj).ofEq hSrcEq hTgtEq) (α.map proj) rfl hProjIso'
  have hαIso : IsIso (homMk α) :=
    isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection d) α hProjIso
  have hFinQ : IsFinal (simplicialOvercategory d) vq :=
    isFinal_of_nonempty_iso hFinQ₀ ⟨(asIso (homMk α)).symm⟩
  have h := (isInfinityLimit_iff_isLimitDiagram d vq).1 hFinQ
  change IsLimitDiagram ((simplicialOvercategoryVertexEquiv d)
    ((simplicialOvercategoryVertexEquiv d).symm ⟨q, rfl⟩)).val at h
  rwa [Equiv.apply_symm_apply] at h

end CoveringSieveColimit

/-! ### Subsection 4D: Surjectivity of `geometricMorphismFrameHom` -/

section Surjectivity

variable {Z : SSet.{u + 1}}

private theorem evalAtVertex_eq_presheaves_vertexEquiv
    {C : SSet.{u}} (P : (presheaves C) _⦋0⦌) (x : C _⦋0⦌) :
    (evalAtVertex (ULift.up.{u + 1} (SSet.opObjEquiv.symm x)) spaces.{u}).app (op ⦋0⦌) P =
      (presheaves.vertexEquiv C P).app (op ⦋0⦌) (presheaves.liftedVertex x) := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let f : K ⟶ spaces.{u} := presheaves.vertexEquiv C P
  have hP : (P : ((ihom K).obj spaces.{u}) _⦋0⦌) = functionSpaceVertexEquiv K spaces.{u} f :=
    (Equiv.symm_apply_apply (functorSimplicialSetVertexEquiv K spaces.{u}) P).symm.trans
      (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv K spaces.{u} f)
  rw [hP]
  exact evalAtVertex_app_functionSpaceVertexEquiv f (ULift.up.{u + 1} (SSet.opObjEquiv.symm x))

private theorem presheaves_spaceNonempty_of_edge_presheaf
    {C : SSet.{u}} {P₁ P₂ : (presheaves C) _⦋0⦌} (e : (presheaves C).Edge P₁ P₂) (x : C _⦋0⦌)
    (h : Nonempty ((presheaves.kanValue P₁ x).obj _⦋0⦌)) :
    Nonempty ((presheaves.kanValue P₂ x).obj _⦋0⦌) := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let ev : presheaves C ⟶ spaces.{u} :=
    evalAtVertex (ULift.up.{u + 1} (SSet.opObjEquiv.symm x)) spaces.{u}
  let eSp : spaces.{u}.Edge
      ((presheaves.vertexEquiv C P₁).app (op ⦋0⦌) (presheaves.liftedVertex x))
      ((presheaves.vertexEquiv C P₂).app (op ⦋0⦌) (presheaves.liftedVertex x)) :=
    SSet.Edge.mk (ev.app (op ⦋1⦌) e.edge)
      (by
        have h1 : spaces.{u}.δ 1 (ev.app (op ⦋1⦌) e.edge) = ev.app (op ⦋0⦌) ((presheaves C).δ 1 e.edge) :=
          (ConcreteCategory.congr_hom (ev.naturality (SimplexCategory.δ (1 : Fin 2)).op) e.edge).symm
        exact h1.trans ((congrArg (ev.app (op ⦋0⦌)) e.src_eq).trans
          (evalAtVertex_eq_presheaves_vertexEquiv P₁ x)))
      (by
        have h0 : spaces.{u}.δ 0 (ev.app (op ⦋1⦌) e.edge) = ev.app (op ⦋0⦌) ((presheaves C).δ 0 e.edge) :=
          (ConcreteCategory.congr_hom (ev.naturality (SimplexCategory.δ (0 : Fin 2)).op) e.edge).symm
        exact h0.trans ((congrArg (ev.app (op ⦋0⦌)) e.tgt_eq).trans
          (evalAtVertex_eq_presheaves_vertexEquiv P₂ x)))
  exact presheaves.spaceNonempty_of_edge eSp h

private theorem eq_of_app_zero_eq_nerve_op_poset {T : SSet.{v}} {P : Type v} [PartialOrder P]
    {f g : T ⟶ nerve Pᵒᵖ}
    (h : ∀ y : T _⦋0⦌, f.app (op ⦋0⦌) y = g.app (op ⦋0⦌) y) : f = g := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine ComposableArrows.ext (F := f.app n x) (G := g.app n x) (fun i ↦ ?_)
    (fun _ _ ↦ Subsingleton.elim _ _)
  let ι : ⦋0⦌ ⟶ n.unop := SimplexCategory.const ⦋0⦌ n.unop i
  have hf := congrArg (fun c : ComposableArrows Pᵒᵖ 0 ↦ c.obj 0)
    (ConcreteCategory.congr_hom (f.naturality ι.op) x)
  have hg := congrArg (fun c : ComposableArrows Pᵒᵖ 0 ↦ c.obj 0)
    (ConcreteCategory.congr_hom (g.naturality ι.op) x)
  exact hf.symm.trans ((congrArg (fun c : ComposableArrows Pᵒᵖ 0 ↦ c.obj 0) (h (T.map ι.op x))).trans hg)

private def mapHomotopyCategory_iso_transport {A B : SSet.{v}} (F : A ⟶ B)
    {x y : A _⦋0⦌} {x' y' : B _⦋0⦌}
    (hx : x' = F.app (op ⦋0⦌) x) (hy : F.app (op ⦋0⦌) y = y')
    (iso : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    HomotopyCategory.mk x' ≅ HomotopyCategory.mk y' := by
  subst hx; subst hy
  exact (mapHomotopyCategory F).mapIso iso

private theorem isLeftExact_evalAtVertex_spaces {K : SSet.{u + 1}} (k : K _⦋0⦌) :
    IsLeftExact (evalAtVertex k spaces.{u}) := by
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory K spaces.{u}
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_functorSpaces K) (evalAtVertex k spaces.{u})).2 fun J _ q hq ↦
    (isLimitDiagram_functor_iff q fun _ ↦
      (exists_limitDiagram_spaces _).imp fun _ h ↦ ⟨h.1, h.2.2⟩).1 hq k

set_option maxHeartbeats 1200000 in
/-- Steps 4.1–4.3 of frame-homomorphism surjectivity: extend `φ : Opens X →_Frm SubterminalClass Z`
to a left-exact left adjoint `Ltilde : P(Opens X) ⟶ Z` sending `openSubterminal U` to `Φobj U`. -/
private theorem exists_leftExact_presheafExtension_of_frameHom
    {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (φ : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
         letI : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
         FrameHom (Opens X) (SubterminalClass Z))
    (Φobj : Opens X → SubterminalObject Z)
    (hΦ_mk : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
             ∀ U : Opens X, subterminalClassMk (Φobj U) = φ U) :
    ∃ (Ltilde : (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} ⟶ Z)
      (Rtilde : Z ⟶ (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}),
      IsQuasicategoryLeftAdjoint Ltilde Rtilde ∧
      IsLeftExact Ltilde ∧
      ∀ U : Opens X,
        Nonempty (HomotopyCategory.mk
          (Ltilde.app (op ⦋0⦌) ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) (openSubterminal U))) ≅
          HomotopyCategory.mk (Φobj U).val) := by
  let : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  let : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
  have ⟨C, hC, L, R, hAdj, hRff, hLex, _, _⟩ := hZ
  let : C.Quasicategory := hC
  let ePC : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} (printedPresheaves C)
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  have hRLex : IsLeftExact R :=
    (isLeftExact_iff_preservesFiniteLimitDiagrams (IsInfinityTopos.admitsFiniteColimits_op hZ) R).2
      fun _ _ q hq ↦ hAdj.isLimitDiagram_comp q hq
  let ePC' : PresheafAmbient.presheaves.{u, u + 1} C ≅ presheaves C :=
    uliftFunctorSelfIso.{u + 1} (presheaves C)
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hFinLimAmb : AdmitsFiniteColimits (PresheafAmbient.presheaves.{u, u + 1} C).op := by
    refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ d ↦ ?_
    obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      (admitsFiniteColimits_op_functorSpaces _) K (d ≫ ePC.hom)
    let q := (simplicialOvercategoryVertexEquiv (d ≫ ePC.hom) c).val ≫ ePC.inv
    have hqBase : simplicialLeftConeDiagram.app K ≫ q = d := by
      dsimp only [q]
      change simplicialJoinInr (Δ[0] : SSet.{u + 1}) K ≫
        (simplicialOvercategoryVertexEquiv (d ≫ ePC.hom) c).val ≫ ePC.inv = d
      rw [← Category.assoc, (simplicialOvercategoryVertexEquiv (d ≫ ePC.hom) c).property,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hqLim : IsLimitDiagram q :=
      (isLeftExact_iff_preservesFiniteLimitDiagrams (admitsFiniteColimits_op_functorSpaces _)
        ePC.inv).1 (isLeftExact_of_isIso ePC.inv) K _
        ((isInfinityLimit_iff_isLimitDiagram (d ≫ ePC.hom) c).1 hc)
    exact ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hqBase⟩,
      (isInfinityLimit_iff_isLimitDiagram d _).2 (by
        rw [Equiv.apply_symm_apply]; exact hqLim)⟩
  let RΦ (U : Opens X) : (presheaves C) _⦋0⦌ :=
    ePC'.hom.app (op ⦋0⦌) (R.app (op ⦋0⦌) (Φobj U).val)
  have hRΦ_trunc (U : Opens X) : IsTruncatedObject (-1) (RΦ U) := by
    have h1 : IsTruncatedObject (-1) (R.app (op ⦋0⦌) (Φobj U).val) :=
      hRLex.isTruncatedObject_map
        (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
          (IsInfinityTopos.admitsFiniteColimits_op hZ)) (-1) (Φobj U).property
    exact (isLeftExact_of_isIso ePC'.hom).isTruncatedObject_map
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hFinLimAmb) (-1) h1
  -- Build the finite-meet-preserving monotone map `m : Opens X →o LowerSet (ULift (SievePoset C))`.
  let Q := LowerSet (ULift.{u + 1} (SievePoset C))
  let : Small.{u} Q := small_lowerSet_ulift_sievePoset C
  let : Small.{u} (Opens X) := small_opens_local X
  have hMonoM : Monotone (fun U : Opens X ↦ sieveToLowerSet (presheaves.supportSieve (RΦ U))) := by
    intro U V hUV
    apply sieveToLowerSet_mono
    have hle : subterminalClassMk (Φobj U) ≤ subterminalClassMk (Φobj V) := by
      rw [hΦ_mk, hΦ_mk]
      have hUeq : U ⊓ V = U := inf_eq_left.2 hUV
      have hInf : φ U = φ U ⊓ φ V := (congrArg φ hUeq.symm).trans (map_inf φ U V)
      exact (subterminalClassFrame_le_iff hZ (φ U) (φ V)).1 (hInf ▸ inf_le_right)
    obtain ⟨eZ⟩ := (subterminalClassMk_le_iff _ _).1 hle
    let eP : (presheaves C).Edge (RΦ U) (RΦ V) := (eZ.map R).map ePC'.hom
    intro c hc
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
    change (presheaves.supportSieve (RΦ U)).obj (HomotopyCategory.mk x) at hc
    change (presheaves.supportSieve (RΦ V)).obj (HomotopyCategory.mk x)
    rw [presheaves.supportSieve_obj_mk] at hc ⊢
    exact presheaves_spaceNonempty_of_edge_presheaf eP x hc
  let m : Opens X →o Q := ⟨fun U ↦ sieveToLowerSet (presheaves.supportSieve (RΦ U)), hMonoM⟩
  have hm_top : m ⊤ = ⊤ := by
    apply le_antisymm le_top
    rintro ⟨a⟩ -
    obtain ⟨c, rfl⟩ := sievePosetMk_surjective C a
    refine (mem_sieveToLowerSet_iff _ c).2 ?_
    rw [presheaves.supportSieve_obj_mk]
    have hFinTop : IsFinal Z (Φobj ⊤).val := by
      have hTopEq : subterminalClassMk (Φobj ⊤) = ⊤ := (hΦ_mk ⊤).trans (map_top φ)
      refine (isTruncatedObject_neg_two_iff_isFinal _).1 fun w ↦ ?_
      have hTr := (Φobj ⊤).property w
      -- Every object admits a map to a final object of `Z`.
      obtain ⟨t, ht⟩ := hZ.connectivityAmbient.exists_isFinal
      have ht_sub : IsTruncatedObject (-1) t :=
        ((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (by decide)
      have hle : subterminalClassMk ⟨t, ht_sub⟩ ≤ subterminalClassMk (Φobj ⊤) := by
        rw [hTopEq]; exact (subterminalClassFrame_le_iff hZ _ _).1 (OrderTop.le_top _)
      obtain ⟨eT⟩ := (subterminalClassMk_le_iff _ _).1 hle
      obtain ⟨eW, h1, h0⟩ := ht.exists_hom w
      have hNe : Nonempty ((rightMappingSpace w (Φobj ⊤).val) _⦋0⦌) := by
        obtain ⟨eComp⟩ := (nonempty_homotopyHom_iff_nonempty_edge w (Φobj ⊤).val).1
          ⟨homMk (SSet.Edge.mk eW h1 h0) ≫ homMk eT⟩
        exact ⟨(rightMappingSpaceEdgeEquiv w (Φobj ⊤).val).symm eComp⟩
      let : (rightMappingSpace w (Φobj ⊤).val).KanComplex := rightMappingSpace_kanComplex _ _
      exact isHomotopyTruncated_neg_two_of_neg_one_of_nonempty hTr hNe
    have hFinR : IsFinal (presheaves C) (RΦ ⊤) := by
      have h1 : IsFinal (PresheafAmbient.presheaves.{u, u + 1} C) (R.app (op ⦋0⦌) (Φobj ⊤).val) :=
        (isTruncatedObject_neg_two_iff_isFinal _).1 <|
          hRLex.isTruncatedObject_map
            (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
              (IsInfinityTopos.admitsFiniteColimits_op hZ)) (-2)
            ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinTop)
      exact (isTruncatedObject_neg_two_iff_isFinal _).1 <|
        (isLeftExact_of_isIso ePC'.hom).isTruncatedObject_map
          (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hFinLimAmb)
          (-2) ((isTruncatedObject_neg_two_iff_isFinal _).2 h1)
    have hFinVal : IsFinal spaces.{u} ((evalAtVertex (ULift.up (SSet.opObjEquiv.symm c)) spaces.{u}).app
        (op ⦋0⦌) (RΦ ⊤)) :=
      (isTruncatedObject_neg_two_iff_isFinal _).1 <|
        (isLeftExact_evalAtVertex_spaces _).isTruncatedObject_map
          (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
            (admitsFiniteColimits_op_functorSpaces _)) (-2)
          ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinR)
    obtain ⟨ePt, h1, h0⟩ := hFinVal.exists_hom (spaces.ofKan onePointSpace)
    have hPtNe : Nonempty ((spaces.vertexEquiv (spaces.ofKan onePointSpace)).obj _⦋0⦌) := by
      rw [spaces.vertexEquiv_ofKan]; exact ⟨PUnit.unit⟩
    exact presheaves.spaceNonempty_of_edge
      ((SSet.Edge.mk ePt h1 h0).ofEq rfl (evalAtVertex_eq_presheaves_vertexEquiv (RΦ ⊤) c)) hPtNe
  have hm_inf (U V : Opens X) : m (U ⊓ V) = m U ⊓ m V := by
    apply le_antisymm (le_inf (m.monotone inf_le_left) (m.monotone inf_le_right))
    rintro ⟨a⟩ ⟨hU, hV⟩
    obtain ⟨c, rfl⟩ := sievePosetMk_surjective C a
    have hUc := (mem_sieveToLowerSet_iff _ c).1 hU
    have hVc := (mem_sieveToLowerSet_iff _ c).1 hV
    refine (mem_sieveToLowerSet_iff _ c).2 ?_
    rw [presheaves.supportSieve_obj_mk] at hUc hVc ⊢
    -- Build binary product of `Φobj U` and `Φobj V` in `Z`, show its class is `φ (U ⊓ V)`,
    -- so `RΦ (U ⊓ V)` is the product of `RΦ U` and `RΦ V`, hence nonempty at `c`.
    let dB : binaryProductShape.{u + 1} ⟶ Z :=
      coprod.desc (SSet.const (Φobj U).val) (SSet.const (Φobj V).val)
    obtain ⟨qB, hqB_base, hqB_lim⟩ := hZ.exists_isLimitDiagram_binaryProduct dB
    have hFstZ : (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}) ≫
        simplicialLeftConeDiagram.app binaryProductShape ≫ qB = SSet.const (Φobj U).val := by
      rw [hqB_base, coprod.inl_desc]
    have hSndZ : (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}) ≫
        simplicialLeftConeDiagram.app binaryProductShape ≫ qB = SSet.const (Φobj V).val := by
      rw [hqB_base, coprod.inr_desc]
    -- Transport `qB` to `spaces.{u}` via `R ≫ ePC.hom ≫ evalAtVertex c` (left exact!).
    let evC : Z ⟶ spaces.{u} :=
      R ≫ ePC'.hom ≫ evalAtVertex (ULift.up (SSet.opObjEquiv.symm c)) spaces.{u}
    have hEvLex : IsLeftExact evC :=
      hRLex.comp ((isLeftExact_of_isIso ePC'.hom).comp (isLeftExact_evalAtVertex_spaces _))
    have hqB_sp : IsLimitDiagram (qB ≫ evC) :=
      (isLeftExact_iff_preservesFiniteLimitDiagrams
        (IsInfinityTopos.admitsFiniteColimits_op hZ) evC).1 hEvLex binaryProductShape qB hqB_lim
    have hEvVal (W : Opens X) :
        evC.app (op ⦋0⦌) (Φobj W).val =
          (presheaves.vertexEquiv C (RΦ W)).app (op ⦋0⦌) (presheaves.liftedVertex c) :=
      evalAtVertex_eq_presheaves_vertexEquiv (RΦ W) c
    -- Both factors of `qB ≫ evC` are nonempty at `c`, so `onePointSpace` maps into both, hence
    -- into `evC (limitConeApex qB)`!
    have hToU : Nonempty (HomotopyCategory.mk (spaces.ofKan onePointSpace) ⟶
        HomotopyCategory.mk (evC.app (op ⦋0⦌) (Φobj U).val)) := by
      obtain ⟨ptU⟩ := hUc
      let : (presheaves.kanValue (RΦ U) c).obj.KanComplex := (presheaves.kanValue (RΦ U) c).property
      let fMap : onePointSpace.obj ⟶ (presheaves.kanValue (RΦ U) c).obj := SSet.const ptU
      let eMap := spacesEdge fMap
      have hTgt : spaces.ofKan (presheaves.kanValue (RΦ U) c) = evC.app (op ⦋0⦌) (Φobj U).val :=
        (spaces.ofKan_vertexEquiv _).trans (hEvVal U).symm
      exact ⟨homMk (eMap.ofEq rfl hTgt)⟩
    have hToV : Nonempty (HomotopyCategory.mk (spaces.ofKan onePointSpace) ⟶
        HomotopyCategory.mk (evC.app (op ⦋0⦌) (Φobj V).val)) := by
      obtain ⟨ptV⟩ := hVc
      let : (presheaves.kanValue (RΦ V) c).obj.KanComplex := (presheaves.kanValue (RΦ V) c).property
      let fMap : onePointSpace.obj ⟶ (presheaves.kanValue (RΦ V) c).obj := SSet.const ptV
      let eMap := spacesEdge fMap
      have hTgt : spaces.ofKan (presheaves.kanValue (RΦ V) c) = evC.app (op ⦋0⦌) (Φobj V).val :=
        (spaces.ofKan_vertexEquiv _).trans (hEvVal V).symm
      exact ⟨homMk (eMap.ofEq rfl hTgt)⟩
    let eB : nerve (Discrete (ULift.{u + 1} Bool)) ≅ binaryProductShape.{u + 1} :=
      (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)) ≪≫
        { hom := Sigma.desc fun b ↦ if b.down then coprod.inr else coprod.inl
          inv := coprod.desc
            (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨false⟩)
            (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨true⟩)
          hom_inv_id := by apply Sigma.hom_ext; rintro ⟨_ | _⟩ <;> simp
          inv_hom_id := by apply coprod.hom_ext <;> simp }
    have hProdZ : IsProductDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ qB) :=
      (isLimitDiagram_precomp_iso_iff eB qB).2 hqB_lim
    have hProdSp : IsProductDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ (qB ≫ evC)) :=
      (isLimitDiagram_precomp_iso_iff eB (qB ≫ evC)).2 hqB_sp
    have hFootZ (b : Bool) :
        (simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ qB).app (op ⦋0⦌)
          (discreteVertex ⟨b⟩) = if b then (Φobj V).val else (Φobj U).val := by
      have hc : (SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
          (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ qB =
          if b then SSet.const (Φobj V).val else SSet.const (Φobj U).val := by
        have hNat : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) =
            eB.hom ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} :=
          simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u + 1})) eB.hom
        have h2 : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
            (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ qB) =
            eB.hom ≫ simplicialLeftConeDiagram.app binaryProductShape ≫ qB :=
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ qB) hNat).trans (Category.assoc _ _ _))
        have hι : (SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
            (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫ eB.hom =
            if b then coprod.inr else coprod.inl := by
          have h1 : (SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
              (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
              (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)).hom =
              Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨b⟩ :=
            (Iso.eq_comp_inv _).1 ((SSet.yonedaEquiv_symm_zero _).symm.trans
              (discreteNerveIsoCoproduct_inv_comp_ι _ _).symm)
          change (SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
              (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
            (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)).hom ≫
            Sigma.desc (fun b' : ULift.{u + 1} Bool ↦ if b'.down then coprod.inr else coprod.inl) = _
          rw [← Category.assoc, h1, colimit.ι_desc]; rfl
        have hStep : (SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
            (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
            simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ qB =
            (if b then coprod.inr else coprod.inl) ≫
              simplicialLeftConeDiagram.app binaryProductShape ≫ qB :=
          (congrArg ((SSet.const (discreteVertex (⟨b⟩ : ULift.{u + 1} Bool)) :
              (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫ ·) h2).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hι))
        rw [hStep]
        cases b <;> [exact hFstZ; exact hSndZ]
      have hEval := congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶ Z ↦
        m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hc
      cases b <;> simpa using hEval
    -- `limitConeApex qB` is `(-1)`-truncated with class `φ U ⊓ φ V = φ (U ⊓ V)`.
    have hEqA : limitConeApex (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ qB) =
        limitConeApex qB := by
      have hNat : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) =
          simplicialJoinInl (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} :=
        (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u + 1})) eB.hom).trans (Category.id_comp _)
      exact congrArg SSet.yonedaEquiv
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ qB) hNat))
    have hApexTrunc : IsTruncatedObject (-1) (limitConeApex qB) := by
      rw [← hEqA]
      intro w
      refine hProdZ.isHomotopyTruncated_rightMappingSpace fun k ↦ ?_
      obtain ⟨⟨b⟩, rfl⟩ : ∃ b : ULift.{u + 1} Bool, discreteVertex b = k :=
        ⟨(nerveEquiv k).as, ComposableArrows.ext₀ rfl⟩
      rw [hFootZ b]
      cases b <;> [exact (Φobj U).property w; exact (Φobj V).property w]
    have hApexLe : subterminalClassMk ⟨limitConeApex qB, hApexTrunc⟩ ≤ subterminalClassMk (Φobj (U ⊓ V)) := by
      rw [hΦ_mk (U ⊓ V), map_inf, ← hΦ_mk U, ← hΦ_mk V]
      refine (subterminalClassFrame_le_iff hZ _ _).1 (le_inf
        ((subterminalClassFrame_le_iff hZ _ _).2 ?_)
        ((subterminalClassFrame_le_iff hZ _ _).2 ?_))
      · rw [subterminalClassMk_le_iff]
        exact ⟨(limitConeLeg _ (discreteVertex ⟨false⟩)).ofEq hEqA (hFootZ false)⟩
      · rw [subterminalClassMk_le_iff]
        exact ⟨(limitConeLeg _ (discreteVertex ⟨true⟩)).ofEq hEqA (hFootZ true)⟩
    obtain ⟨eToInf⟩ := (subterminalClassMk_le_iff _ _).1 hApexLe
    obtain ⟨fU⟩ := hToU
    obtain ⟨fV⟩ := hToV
    obtain ⟨χ, _⟩ := hProdSp.exists_comp_leg (w := spaces.ofKan onePointSpace) fun b ↦
      match b with
      | ⟨false⟩ => fU ≫ eqToHom (congrArg HomotopyCategory.mk (by
          change evC.app (op ⦋0⦌) (Φobj U).val =
            evC.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ qB).app (op ⦋0⦌)
                (discreteVertex ⟨false⟩))
          rw [hFootZ false]; rfl))
      | ⟨true⟩ => fV ≫ eqToHom (congrArg HomotopyCategory.mk (by
          change evC.app (op ⦋0⦌) (Φobj V).val =
            evC.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ qB).app (op ⦋0⦌)
                (discreteVertex ⟨true⟩))
          rw [hFootZ true]; rfl))
    have hEqASp : limitConeApex (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫
        (qB ≫ evC)) = evC.app (op ⦋0⦌) (limitConeApex qB) := by
      have hNat : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) =
          simplicialJoinInl (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} :=
        (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u + 1})) eB.hom).trans (Category.id_comp _)
      have h1 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ qB ≫ evC =
          (simplicialJoinInl (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} ≫ qB) ≫ evC :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ qB ≫ evC) hNat).trans (Category.assoc _ _ _).symm)
      exact (congrArg SSet.yonedaEquiv h1).trans (SSet.yonedaEquiv_comp _ evC)
    obtain ⟨ePtInf⟩ := (nonempty_homotopyHom_iff_nonempty_edge _ _).1
      ⟨χ ≫ eqToHom (congrArg HomotopyCategory.mk hEqASp) ≫ homMk (eToInf.map evC)⟩
    have hPtNe : Nonempty ((spaces.vertexEquiv (spaces.ofKan onePointSpace)).obj _⦋0⦌) := by
      rw [spaces.vertexEquiv_ofKan]; exact ⟨PUnit.unit⟩
    exact presheaves.spaceNonempty_of_edge (ePtInf.ofEq rfl (hEvVal (U ⊓ V))) hPtNe
  -- Step 4.2: Build `Ltilde ⊣ Rtilde` via `MonotoneCollage` + `exists_rightAdjoint_pre_spaces` + `L`.
  obtain ⟨E, hAdjM, hLexM, hSecM, hColE⟩ := HigherToposTheory.exists_leftAdjoint_collage m
    (fun T ↦ ⟨⊤, hm_top.symm ▸ le_top⟩)
    (fun T U₁ U₂ h₁ h₂ ↦ ⟨U₁ ⊓ U₂, inf_le_left, inf_le_right, (hm_inf U₁ U₂).symm ▸ le_inf h₁ h₂⟩)
  let L_m := E ≫ (pre (nerveMap (MonotoneCollage.targetHom m).monotone.functor.op)).app spaces.{u}
  let R_m := (pre (nerveMap m.monotone.functor.op)).app spaces.{u}
  let : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj C.op) := fun _ ↦
    small_of_injective (f := ULift.down) ULift.down_injective
  let : FunctorToTypes.Small.{u} (nerve Qᵒᵖ) := small_nerve_op
  obtain ⟨R_q, hAdjQ⟩ := exists_rightAdjoint_pre_spaces (principalLowerSetMap C)
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve Qᵒᵖ)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hPreQLex : IsLeftExact ((pre (principalLowerSetMap C)).app spaces.{u}) := by
    refine (isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteColimits_op_functorSpaces _) _).2 fun K _ q hq ↦ ?_
    refine isLimitDiagram_functor_of_pointwise _ fun a ↦ ?_
    rw [Category.assoc, evalAtVertex_pre_local]
    exact (isLimitDiagram_functor_iff q fun _ ↦
      (exists_limitDiagram_spaces _).imp fun _ h ↦ ⟨h.1, h.2.2⟩).1 hq _
  let Ltilde : (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} ⟶ Z :=
    L_m ≫ (pre (principalLowerSetMap C)).app spaces.{u} ≫ ePC.inv ≫ L
  let Rtilde : Z ⟶ (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} :=
    R ≫ ePC.hom ≫ R_q ≫ R_m
  have hAdjTilde : IsQuasicategoryLeftAdjoint Ltilde Rtilde := by
    have h1 := isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjM hAdjQ
    have h2 := isQuasicategoryLeftAdjoint_comp _ _ _ _
      (isQuasicategoryLeftAdjoint_of_iso ePC.symm) hAdj
    have h3 := isQuasicategoryLeftAdjoint_comp _ _ _ _ h1 h2
    simpa only [Ltilde, Rtilde, L_m, R_m, Iso.symm_hom, Iso.symm_inv, Category.assoc] using h3
  have hLexTilde : IsLeftExact Ltilde :=
    hLexM.comp (hPreQLex.comp ((isLeftExact_of_isIso ePC.inv).comp hLex))
  -- Step 4.3: Verify `Ltilde (ι (openSubterminal U)) ≃ Φobj U` for every `U : Opens X`.
  have hLtilde_open (U : Opens X) :
      Nonempty (HomotopyCategory.mk
          (Ltilde.app (op ⦋0⦌) ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) (openSubterminal U))) ≅
        HomotopyCategory.mk (Φobj U).val) := by
    let yU : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}) _⦋0⦌ :=
      (sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) (openSubterminal U)
    let PU : (presheaves C) _⦋0⦌ :=
      ((pre (principalLowerSetMap C)).app spaces.{u}).app (op ⦋0⦌) (L_m.app (op ⦋0⦌) yU)
    have hyU_trunc : IsTruncatedObject (-1) yU := by
      obtain ⟨a, ha, _⟩ := exists_leftAdjoint_sheavesOfSpace_ι X
      have hιLex : IsLeftExact (sheavesOfSpace X spaces.{u}).ι :=
        (isLeftExact_iff_preservesFiniteLimitDiagrams
          (IsInfinityTopos.admitsFiniteColimits_op (isInfinityTopos_sheavesOfSpace X)) _).2
          fun _ _ q hq ↦ ha.isLimitDiagram_comp q hq
      exact hιLex.isTruncatedObject_map
        (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
          (IsInfinityTopos.admitsFiniteColimits_op (isInfinityTopos_sheavesOfSpace X)))
        (-1) (isTruncatedObject_openSubterminal U)
    have hLexMQ : IsLeftExact (L_m ≫ (pre (principalLowerSetMap C)).app spaces.{u}) :=
      hLexM.comp hPreQLex
    have hPU_trunc : IsTruncatedObject (-1) PU :=
      hLexMQ.isTruncatedObject_map
        (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
          (admitsFiniteColimits_op_functorSpaces _)) (-1) hyU_trunc
    have hPU_supp : presheaves.supportSieve PU = presheaves.supportSieve (RΦ U) := by
      apply InfinitySieve.ext
      intro x
      obtain ⟨c, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
      change (presheaves.supportSieve PU).obj (HomotopyCategory.mk c) ↔
        (presheaves.supportSieve (RΦ U)).obj (HomotopyCategory.mk c)
      let T : Q := LowerSet.Iic (ULift.up (sievePosetMk C c))
      have hT_le : T ≤ m U ↔ (presheaves.supportSieve (RΦ U)).obj (HomotopyCategory.mk c) := by
        rw [← mem_sieveToLowerSet_iff]
        exact ⟨fun h ↦ h (le_rfl : ULift.up.{u + 1} (sievePosetMk C c) ≤ _),
          fun h a ha ↦ (m U).lower' ha h⟩
      rw [← hT_le, presheaves.supportSieve_obj_mk]
      -- Identify `(presheaves.kanValue PU c).obj` with `(E yU)` at `target T`.
      let colCone := posetCocone (MonotoneCollage.IsSource m) (MonotoneCollage.target T) ≫
        (functionSpaceVertexEquiv _ spaces.{u}).symm (E.app (op ⦋0⦌) yU)
      have hColT : IsColimitDiagram colCone := hColE yU (MonotoneCollage.target T)
      have hApexT : SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ colCone) =
          spaces.ofKan (presheaves.kanValue PU c) := by
        dsimp only [presheaves.kanValue]
        rw [spaces.ofKan_vertexEquiv]
        have h1 : SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ colCone) =
            ((functionSpaceVertexEquiv _ spaces.{u}).symm (E.app (op ⦋0⦌) yU)).app (op ⦋0⦌)
              (posetOpVertex (MonotoneCollage.target T)) := by
          have hP : simplicialRightConePoint.app _ ≫ colCone =
              SSet.const (posetOpVertex (MonotoneCollage.target T)) ≫
                (functionSpaceVertexEquiv _ spaces.{u}).symm (E.app (op ⦋0⦌) yU) :=
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
              (posetCocone_inr (MonotoneCollage.IsSource m) (MonotoneCollage.target T)))
          rw [hP, SSet.const_comp, SSet.yonedaEquiv_const]
        rw [h1]
        have h2 : (presheaves.vertexEquiv C PU).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm c)) =
            ((functionSpaceVertexEquiv _ spaces.{u}).symm (E.app (op ⦋0⦌) yU)).app (op ⦋0⦌)
              (posetOpVertex (MonotoneCollage.target T)) := by
          dsimp only [PU, L_m]
          change ((functionSpaceVertexEquiv _ spaces.{u}).symm
              (((pre (principalLowerSetMap C)).app spaces.{u}).app (op ⦋0⦌)
                (((pre (nerveMap (MonotoneCollage.targetHom m).monotone.functor.op)).app spaces.{u}).app
                  (op ⦋0⦌) (E.app (op ⦋0⦌) yU)))).app (op ⦋0⦌) _ = _
          rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv _ spaces.{u}) (E.app (op ⦋0⦌) yU),
            functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
          change ((functionSpaceVertexEquiv _ spaces.{u}).symm (E.app (op ⦋0⦌) yU)).app (op ⦋0⦌)
            ((nerveMap (MonotoneCollage.targetHom m).monotone.functor.op).app (op ⦋0⦌)
              ((principalLowerSetMap C).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm c)))) = _
          rw [principalLowerSetMap_vertex]
          rfl
        exact h2.symm
      have hBaseVal : ∀ (V : Opens X) (hTV : T ≤ m V),
          (simplicialRightConeDiagram.app _ ≫ colCone).app (op ⦋0⦌)
            (posetOpVertex ⟨MonotoneCollage.source V, hTV, V, rfl⟩) =
            sheafValue (openSubterminal U) V := by
        intro V hTV
        have h1 : (simplicialRightConeDiagram.app _ ≫ colCone).app (op ⦋0⦌)
            (posetOpVertex ⟨MonotoneCollage.source V, hTV, V, rfl⟩) =
            ((functionSpaceVertexEquiv _ spaces.{u}).symm (E.app (op ⦋0⦌) yU)).app (op ⦋0⦌)
              ((nerveMap (MonotoneCollage.sourceOrderHom m).monotone.functor.op).app (op ⦋0⦌)
                (posetOpVertex V)) := by
          dsimp only [colCone]
          have hInl := ConcreteCategory.congr_hom
            (congr_app (posetCocone_inl (MonotoneCollage.IsSource m) (MonotoneCollage.target T))
              (op ⦋0⦌)) (posetOpVertex ⟨MonotoneCollage.source V, hTV, V, rfl⟩)
          change ((functionSpaceVertexEquiv _ spaces.{u}).symm (E.app (op ⦋0⦌) yU)).app (op ⦋0⦌)
            ((simplicialJoinInl _ (Δ[0] : SSet.{u + 1}) ≫
              posetCocone (MonotoneCollage.IsSource m) (MonotoneCollage.target T)).app (op ⦋0⦌)
              (posetOpVertex ⟨MonotoneCollage.source V, hTV, V, rfl⟩)) = _
          exact congrArg (((functionSpaceVertexEquiv _ spaces.{u}).symm (E.app (op ⦋0⦌) yU)).app (op ⦋0⦌))
            (hInl.trans (ComposableArrows.ext₀ rfl))
        rw [h1]
        have hSec := ConcreteCategory.congr_hom (congr_app hSecM (op ⦋0⦌)) yU
        change ((pre (nerveMap (MonotoneCollage.sourceOrderHom m).monotone.functor.op)).app spaces.{u}).app
            (op ⦋0⦌) (E.app (op ⦋0⦌) yU) = yU at hSec
        have hEq : (nerveMap (MonotoneCollage.sourceOrderHom m).monotone.functor.op ≫
            (functionSpaceVertexEquiv _ spaces.{u}).symm (E.app (op ⦋0⦌) yU)) =
            (functionSpaceVertexEquiv _ spaces.{u}).symm yU := by
          apply (functionSpaceVertexEquiv _ spaces.{u}).injective
          rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
          exact hSec
        exact ConcreteCategory.congr_hom (congr_app hEq (op ⦋0⦌)) (posetOpVertex V)
      constructor
      · intro hNe
        by_contra hNotLe
        have hEmptyBase : ∀ k : (nerve (posetSubAbove (MonotoneCollage.IsSource m)
            (MonotoneCollage.target T))ᵒᵖ) _⦋0⦌,
            IsEmpty ((spaces.vertexEquiv
              ((simplicialRightConeDiagram.app _ ≫ colCone).app (op ⦋0⦌) k)).obj _⦋0⦌) := by
          intro k
          obtain ⟨⟨_, hTV, V, rfl⟩, rfl⟩ : ∃ y, posetOpVertex y = k :=
            ⟨(k.obj 0).unop, ComposableArrows.ext₀ rfl⟩
          rw [hBaseVal V hTV]
          refine not_nonempty_iff.1 fun hVNe ↦ hNotLe ?_
          have hVU : V ≤ U := nonempty_sheafSections_openSubterminal_iff.1 hVNe
          exact le_trans hTV (m.monotone hVU)
        have hEmpApex := isEmpty_of_colimit_of_isEmpty_spaces colCone hColT hEmptyBase
        rw [hApexT, spaces.vertexEquiv_ofKan] at hEmpApex
        exact hEmpApex.false hNe.some
      · intro hTU
        let kU := posetOpVertex (⟨MonotoneCollage.source U, hTU, U, rfl⟩ :
          posetSubAbove (MonotoneCollage.IsSource m) (MonotoneCollage.target T))
        let legU := joinConeLeg colCone kU
        have hSrcU : (simplicialRightConeDiagram.app _ ≫ colCone).app (op ⦋0⦌) kU =
            sheafValue (openSubterminal U) U := hBaseVal U hTU
        have hU_ne : Nonempty ((spaces.vertexEquiv (sheafValue (openSubterminal U) U)).obj _⦋0⦌) :=
          nonempty_sheafSections_openSubterminal_iff.2 le_rfl
        have hApNe := presheaves.spaceNonempty_of_edge (legU.ofEq hSrcU hApexT) hU_ne
        rwa [spaces.vertexEquiv_ofKan] at hApNe
    have hIsoPre : Nonempty (HomotopyCategory.mk PU ≅ HomotopyCategory.mk (RΦ U)) := by
      have hq : presheaves.subterminalPresheafClass PU hPU_trunc =
          presheaves.subterminalPresheafClass (RΦ U) (hRΦ_trunc U) := by
        apply (presheaves.subterminalPresheafClassesEquivSieve C).injective
        exact hPU_supp
      exact Quotient.exact hq
    obtain ⟨isoPre⟩ := hIsoPre
    obtain ⟨adjLR⟩ := hAdj.nonempty_adjunction
    obtain ⟨ffR⟩ := hRff.ordinary
    have : (mapHomotopyCategory R).Full := ffR.full
    have : (mapHomotopyCategory R).Faithful := ffR.faithful
    have hIsoCounitNat : IsIso adjLR.counit := adjLR.counit_isIso_of_R_fully_faithful
    have hIsoCounit : IsIso (adjLR.counit.app (HomotopyCategory.mk (Φobj U).val)) :=
      @NatIso.isIso_app_of_isIso _ _ _ _ _ _ adjLR.counit hIsoCounitNat _
    have hInvHom : ePC.inv.app (op ⦋0⦌) (RΦ U) = R.app (op ⦋0⦌) (Φobj U).val :=
      ConcreteCategory.congr_hom (congr_app ePC.hom_inv_id (op ⦋0⦌)) _
    exact ⟨(mapHomotopyCategory (ePC.inv ≫ L)).mapIso isoPre ≪≫
      eqToIso (congrArg (fun v ↦ HomotopyCategory.mk (L.app (op ⦋0⦌) v)) hInvHom) ≪≫
      @asIso _ _ _ _ (adjLR.counit.app (HomotopyCategory.mk (Φobj U).val)) hIsoCounit⟩
  exact ⟨Ltilde, Rtilde, hAdjTilde, hLexTilde, hLtilde_open⟩


end Surjectivity

end

end HigherToposTheory.LocallyCompactProductToposPullback
