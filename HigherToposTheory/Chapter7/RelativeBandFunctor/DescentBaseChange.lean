module

import HigherToposTheory.Chapter6.TruncatedArrowSubcategories
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects

import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter2.NerveTriangleLifts
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.ArrowsOverEdge
import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Foundations.NaturalMonoidStructures
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import all HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import all HigherToposTheory.Chapter7.GerbeCohomologyClassification
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.DiscretePullbackHoms
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence

/-! # Comparisons for band descent under base change

The fully faithful map on discrete objects and the mate comparing two composite slice pullbacks.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.ConnectiveSliceTruncatedDescent
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge
    boundaryLastVertex componentSubcomplex componentSubcomplexMap componentSubcomplexMap_ι
    componentSubcomplex_kanComplex cylinderMappingFiberComponentsEquiv_mk
    cylinderMappingFiberHomEquiv cylinderMappingFiberVertexEquiv
    cylinderToPrefixPointJoin_zero_comp_std exists_edge_of_homotopyCategory_hom
    factors_componentSubcomplex_iff hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    leftMappingSpace leftMappingSpaceHomEquiv leftMappingSpaceHomEquiv_naturality
    leftMappingSpaceMap leftMappingSpaceMap_comp leftMappingSpaceMap_homEquiv
    leftMappingSpaceMap_id leftMappingSpaceToCylinderFiber
    leftMappingSpaceToCylinderFiber_computation leftMappingSpace_kanComplex
    mem_componentSubcomplex_iff mem_componentSubcomplex_obj_zero rightFibrations)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen MonObj

universe u v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

/-- Discrete descent along the source gerbe gives a bijection on morphisms. -/
private theorem GerbeBandDescentData.bijective_map_r {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (D : GerbeBandDescentData hX m f_u)
    {A B : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)) _⦋0⦌}
    (hA : letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
      IsTruncatedObject 0 A)
    (hB : letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
      IsTruncatedObject 0 B) :
    Function.Bijective (fun u : HomotopyCategory.mk A ⟶ HomotopyCategory.mk B ↦
      (SSet.mapHomotopyCategory D.r).map u) := by
  let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u
  have hconn := (isGerbe_unbandedGerbeSliceVertex hX f_u).isNConnectiveObject.mono
    (show ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ (((m + 2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) by
      exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (show (1 : ℕ) ≤ m + 2 by omega)))
  exact bijective_map_discrete_sliceRightAdjoint_of_oneConnective
    (isInfinityTopos_simplicialOvercategory hX S) hconn D.r D.hrAdj hA hB

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Natural transformation `θ_s : D_g.r ⋙ pointSliceMap P.functor g_s ⋙ P_ι.functor ⟶ P.functor ⋙ D_f.r`
defined by adjunction from `P_ι.edge ≫ P.functor (D_g.adj.counit)`. -/
private def bandDescentBaseChangeNatTrans {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X (m + 2))).edge))
    (P_ι : letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      SlicePullback
        (SSet.const (unbandedGerbeSliceVertex f_u))
        (SSet.const (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g_u)))
        (SSet.yonedaEquiv.symm (gerbeEdgeSliceEdge s P).edge)) :
    letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (sliceAt (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
      (unbandedGerbeSliceVertex f_u)).Quasicategory := quasicategory_simplicialOvercategory _
    letI : (sliceAt (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u))
      (unbandedGerbeSliceVertex g_u)).Quasicategory := quasicategory_simplicialOvercategory _
    SSet.mapHomotopyCategory (gerbeBandDescentData hX m g_u).r ⋙
        SSet.mapHomotopyCategory (pointSliceMap P.functor (unbandedGerbeSliceVertex g_u)) ⋙
        SSet.mapHomotopyCategory P_ι.functor ⟶
      SSet.mapHomotopyCategory P.functor ⋙
        SSet.mapHomotopyCategory (gerbeBandDescentData hX m f_u).r :=
  let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u
  let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u
  letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
  letI : (sliceAt (sliceAt X S) (unbandedGerbeSliceVertex f_u)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  letI : (sliceAt (sliceAt X Y) (unbandedGerbeSliceVertex g_u)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let D_f := gerbeBandDescentData hX m f_u
  let D_g := gerbeBandDescentData hX m g_u
  let pS := pointSliceMap P.functor (unbandedGerbeSliceVertex g_u)
  { app := fun Z ↦
      D_f.adj.homEquiv _ _
        (homMk (P_ι.edge (pS.app (op ⦋0⦌) (D_g.r.app (op ⦋0⦌) (HomotopyCategory.objEquiv Z)))) ≫
          eqToHom (congrArg HomotopyCategory.mk
            (ConcreteCategory.congr_hom (NatTrans.congr_app (pointSliceMap_projection P.functor
              (unbandedGerbeSliceVertex g_u)) (op ⦋0⦌))
              (D_g.r.app (op ⦋0⦌) (HomotopyCategory.objEquiv Z)))) ≫
          (SSet.mapHomotopyCategory P.functor).map (D_g.adj.counit.app Z))
    naturality := fun Z₁ Z₂ f ↦ by
      induction Z₁ using HomotopyCategory.rec with | mk a => ?_
      induction Z₂ using HomotopyCategory.rec with | mk b => ?_
      apply (D_f.adj.homEquiv _ _).symm.injective
      dsimp only [Functor.comp_map]
      rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      obtain ⟨ef, rfl⟩ := exists_edge_of_homMk_target f
      let e1 : Edge (pS.app (op ⦋0⦌) (D_g.r.app (op ⦋0⦌) a))
          (pS.app (op ⦋0⦌) (D_g.r.app (op ⦋0⦌) b)) := (ef.map D_g.r).map pS
      have hNat1 : homotopyCategoryMap (simplicialOvercategoryProjection _)
            (homotopyCategoryMap P_ι.functor (homMk e1)) ≫
          homMk (P_ι.edge (pS.app (op ⦋0⦌) (D_g.r.app (op ⦋0⦌) b))) =
          homMk (P_ι.edge (pS.app (op ⦋0⦌) (D_g.r.app (op ⦋0⦌) a))) ≫
            homotopyCategoryMap (simplicialOvercategoryProjection _) (homMk e1) := by
        rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
        exact (P_ι.homMk_edge_naturality e1).symm
      have hNat2 : homotopyCategoryMap (simplicialOvercategoryProjection _) (homMk e1) ≫
          eqToHom (congrArg HomotopyCategory.mk
            (ConcreteCategory.congr_hom (NatTrans.congr_app (pointSliceMap_projection P.functor
              (unbandedGerbeSliceVertex g_u)) (op ⦋0⦌)) (D_g.r.app (op ⦋0⦌) b))) =
          eqToHom (congrArg HomotopyCategory.mk
            (ConcreteCategory.congr_hom (NatTrans.congr_app (pointSliceMap_projection P.functor
              (unbandedGerbeSliceVertex g_u)) (op ⦋0⦌)) (D_g.r.app (op ⦋0⦌) a))) ≫
            (SSet.mapHomotopyCategory P.functor).map
              ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection _)).map
                ((SSet.mapHomotopyCategory D_g.r).map (homMk ef))) := by
        rw [homotopyCategoryMap_homMk]
        change homMk ((e1.map (simplicialOvercategoryProjection _))) ≫ eqToHom _ =
          eqToHom _ ≫ homMk (((ef.map D_g.r).map (simplicialOvercategoryProjection _)).map P.functor)
        have hEdge : (e1.map (simplicialOvercategoryProjection _)).edge =
            (((ef.map D_g.r).map (simplicialOvercategoryProjection _)).map P.functor).edge := by
          change ((pS ≫ simplicialOvercategoryProjection _).app (op ⦋1⦌)) (ef.map D_g.r).edge =
            ((simplicialOvercategoryProjection _ ≫ P.functor).app (op ⦋1⦌)) (ef.map D_g.r).edge
          rw [pointSliceMap_projection]
        have hKey {u₁ u₂ v₁ v₂ : (sliceAt X S) _⦋0⦌} (hu : u₁ = u₂) (hv : v₁ = v₂)
            (g₁ : Edge u₁ v₁) (g₂ : Edge u₂ v₂) (hg : g₁.edge = g₂.edge) :
            homMk g₁ ≫ eqToHom (congrArg HomotopyCategory.mk hv) =
              eqToHom (congrArg HomotopyCategory.mk hu) ≫ homMk g₂ := by
          subst hu hv; simp [Edge.ext hg]
        exact hKey
          (ConcreteCategory.congr_hom (NatTrans.congr_app (pointSliceMap_projection P.functor
            (unbandedGerbeSliceVertex g_u)) (op ⦋0⦌)) (D_g.r.app (op ⦋0⦌) a))
          (ConcreteCategory.congr_hom (NatTrans.congr_app (pointSliceMap_projection P.functor
            (unbandedGerbeSliceVertex g_u)) (op ⦋0⦌)) (D_g.r.app (op ⦋0⦌) b))
          _ _ hEdge
      have he1 : (SSet.mapHomotopyCategory pS).map ((SSet.mapHomotopyCategory D_g.r).map (homMk ef)) =
          homMk e1 := by
        change homotopyCategoryMap pS (homotopyCategoryMap D_g.r (homMk ef)) = homMk e1
        rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
      change (SSet.mapHomotopyCategory (simplicialOvercategoryProjection _)).map
            ((SSet.mapHomotopyCategory P_ι.functor).map
              ((SSet.mapHomotopyCategory pS).map ((SSet.mapHomotopyCategory D_g.r).map (homMk ef)))) ≫
          (homMk (P_ι.edge (pS.app (op ⦋0⦌) (D_g.r.app (op ⦋0⦌) b))) ≫
            eqToHom (congrArg HomotopyCategory.mk
              (ConcreteCategory.congr_hom (NatTrans.congr_app (pointSliceMap_projection P.functor
                (unbandedGerbeSliceVertex g_u)) (op ⦋0⦌)) (D_g.r.app (op ⦋0⦌) b))) ≫
            (SSet.mapHomotopyCategory P.functor).map (D_g.adj.counit.app (HomotopyCategory.mk b))) =
          (homMk (P_ι.edge (pS.app (op ⦋0⦌) (D_g.r.app (op ⦋0⦌) a))) ≫
            eqToHom (congrArg HomotopyCategory.mk
              (ConcreteCategory.congr_hom (NatTrans.congr_app (pointSliceMap_projection P.functor
                (unbandedGerbeSliceVertex g_u)) (op ⦋0⦌)) (D_g.r.app (op ⦋0⦌) a))) ≫
            (SSet.mapHomotopyCategory P.functor).map (D_g.adj.counit.app (HomotopyCategory.mk a))) ≫
          (SSet.mapHomotopyCategory P.functor).map (homMk ef)
      rw [he1]
      have hCounitNat : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection _)).map
            ((SSet.mapHomotopyCategory D_g.r).map (homMk ef)) ≫
            D_g.adj.counit.app (HomotopyCategory.mk b) =
          D_g.adj.counit.app (HomotopyCategory.mk a) ≫ homMk ef :=
        D_g.adj.counit.naturality (homMk ef)
      let ε (c : sliceAt X Y _⦋0⦌) :=
        (SSet.mapHomotopyCategory P.functor).map (D_g.adj.counit.app (HomotopyCategory.mk c))
      let edge (c : sliceAt X Y _⦋0⦌) :=
        homMk (P_ι.edge (pS.app (op ⦋0⦌) (D_g.r.app (op ⦋0⦌) c)))
      let projF := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const (unbandedGerbeSliceVertex f_u) : (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S))
      let projG := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g_u)) :
          (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S))
      let j (c : sliceAt X Y _⦋0⦌) := eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pointSliceMap_projection P.functor
          (unbandedGerbeSliceVertex g_u)) (op ⦋0⦌)) (D_g.r.app (op ⦋0⦌) c)))
      let w := (SSet.mapHomotopyCategory P.functor).map
        ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection
          (SSet.const (unbandedGerbeSliceVertex g_u) : (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X Y))).map
          ((SSet.mapHomotopyCategory D_g.r).map (homMk ef)))
      let efP := (SSet.mapHomotopyCategory P.functor).map (homMk ef)
      change projF.map ((SSet.mapHomotopyCategory P_ι.functor).map (homMk e1)) ≫
          (edge b ≫ j b ≫ ε b) = (edge a ≫ j a ≫ ε a) ≫ efP
      change projF.map ((SSet.mapHomotopyCategory P_ι.functor).map (homMk e1)) ≫ edge b =
        edge a ≫ projG.map (homMk e1) at hNat1
      change projG.map (homMk e1) ≫ j b = j a ≫ w at hNat2
      have hCounitMap : w ≫ ε b = ε a ≫ efP := by
        simpa only [w, ε, efP, Functor.map_comp] using
          congrArg (SSet.mapHomotopyCategory P.functor).map hCounitNat
      calc
        _ = edge a ≫ projG.map (homMk e1) ≫ j b ≫ ε b := by
          simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ j b ≫ ε b) hNat1
        _ = edge a ≫ j a ≫ w ≫ ε b := by
          simpa only [Category.assoc] using congrArg (fun k ↦ edge a ≫ k ≫ ε b) hNat2
        _ = _ := by rw [hCounitMap]; simp only [Category.assoc] }

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The right adjoint to the source slice projection reflects monoid maps from
the descended band into any discrete group object. -/
private theorem GerbeBandDescentData.isMonHom_of_map_r {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (D : GerbeBandDescentData hX m f)
    {B : (sliceAt X D.band.base) _⦋0⦌}
    (hB : letI : (sliceAt X D.band.base).Quasicategory := quasicategory_simplicialOvercategory _
      IsTruncatedObject 0 B)
    (mB : letI := sliceHomotopyCart hX D.band.base; MonObj (HomotopyCategory.mk B))
    (φ : HomotopyCategory.mk D.band.sliceVertex ⟶ HomotopyCategory.mk B)
    (hMap :
      letI := sliceHomotopyCart hX D.band.base
      letI := D.piData.cartSlice
      letI : PreservesLimits (SSet.mapHomotopyCategory D.r) := D.adj.rightAdjoint_preservesLimits
      letI : (SSet.mapHomotopyCategory D.r).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := D.band.sliceGrpObj
      letI := mB
      let mRA := (SSet.mapHomotopyCategory D.r).monObjObj (X := HomotopyCategory.mk D.band.sliceVertex)
      let mRB := (SSet.mapHomotopyCategory D.r).monObjObj (X := HomotopyCategory.mk B)
      @IsMonHom _ _ _ _ _ mRA mRB ((SSet.mapHomotopyCategory D.r).map φ)) :
    letI := sliceHomotopyCart hX D.band.base
    @IsMonHom _ _ _ _ _ D.band.sliceGrpObj.toMonObj mB φ := by
  let S := D.band.base
  let XS := sliceAt X S
  let : XS.Quasicategory := quasicategory_simplicialOvercategory _
  let hXS := isInfinityTopos_simplicialOvercategory hX S
  let := sliceHomotopyCart hX S
  let := D.piData.cartSlice
  let mAf := D.band.sliceGrpObj.toMonObj
  let : PreservesLimits (SSet.mapHomotopyCategory D.r) := D.adj.rightAdjoint_preservesLimits
  let : (SSet.mapHomotopyCategory D.r).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let := discSliceCart hX S
  let := discSliceBraided hX S
  have : PreservesFiniteProducts (discreteObjectsInclusion XS) :=
    preservesFiniteProducts_discreteObjectsInclusion hXS.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion XS).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let ιS := discreteObjectsInclusion XS
  let rF := SSet.mapHomotopyCategory D.r
  have hReflectDisc {X₀ : discreteObjectsCategory XS}
      {u v : ιS.obj X₀ ⟶ HomotopyCategory.mk B}
      (h : rF.map u = rF.map v) : u = v := by
    let x₀ : (truncatedObjects 0 XS : SSet.{u + 1}) _⦋0⦌ := HomotopyCategory.objEquiv X₀
    have hx₀_eq : ιS.obj X₀ = HomotopyCategory.mk x₀.val := by
      rw [← HomotopyCategory.objEquiv.symm_apply_apply X₀]; rfl
    have hx₀_trunc : IsTruncatedObject 0 x₀.val := (mem_fullSubcategory_obj_zero _ _).1 x₀.property
    apply (cancel_epi (eqToHom hx₀_eq.symm)).1
    apply (D.bijective_map_r hx₀_trunc hB).injective
    change rF.map (eqToHom hx₀_eq.symm ≫ u) = rF.map (eqToHom hx₀_eq.symm ≫ v)
    rw [rF.map_comp, rF.map_comp, h]
  refine @IsMonHom.mk _ _ _ _ _ mAf mB φ ?_ ?_
  · let eU : ιS.obj (𝟙_ (discreteObjectsCategory XS)) ≅ 𝟙_ XS.HomotopyCategory :=
      (Functor.Monoidal.εIso ιS).symm
    apply (cancel_epi eU.hom).1
    apply hReflectDisc
    rw [rF.map_comp, rF.map_comp, rF.map_comp]
    congr 1
    have h1 := hMap.one_hom
    change (Functor.LaxMonoidal.ε rF ≫ rF.map (@MonObj.one _ _ _ _ mAf)) ≫ rF.map φ =
      Functor.LaxMonoidal.ε rF ≫ rF.map (@MonObj.one _ _ _ _ mB) at h1
    rw [Category.assoc] at h1
    exact (cancel_epi (Functor.LaxMonoidal.ε rF)).1 h1
  · let aDisc : discreteObjectsCategory XS := D.band.group.X
    have haDisc_eq : ιS.obj aDisc = HomotopyCategory.mk D.band.sliceVertex := by
      rw [← HomotopyCategory.objEquiv.symm_apply_apply aDisc]; rfl
    let eP : ιS.obj (aDisc ⊗ aDisc) ≅
        HomotopyCategory.mk D.band.sliceVertex ⊗ HomotopyCategory.mk D.band.sliceVertex :=
      CartesianMonoidalCategory.prodComparisonIso ιS aDisc aDisc ≪≫
        tensorIso (eqToIso haDisc_eq) (eqToIso haDisc_eq)
    apply (cancel_epi eP.hom).1
    apply hReflectDisc
    rw [rF.map_comp, rF.map_comp, rF.map_comp, rF.map_comp]
    congr 1
    have h1 := hMap.mul_hom
    change (Functor.LaxMonoidal.μ rF _ _ ≫ rF.map (@MonObj.mul _ _ _ _ mAf)) ≫ rF.map φ =
      (rF.map φ ⊗ₘ rF.map φ) ≫ Functor.LaxMonoidal.μ rF _ _ ≫ rF.map (@MonObj.mul _ _ _ _ mB) at h1
    have hNat := Functor.LaxMonoidal.μ_natural rF φ φ
    apply (cancel_epi (Functor.LaxMonoidal.μ rF _ _)).1
    have hComp := congrArg (· ≫ rF.map (@MonObj.mul _ _ _ _ mB)) hNat
    simpa only [Category.assoc] using h1.trans (by simpa only [Category.assoc] using hComp)

end

end HigherToposTheory.RelativeBandFunctor
