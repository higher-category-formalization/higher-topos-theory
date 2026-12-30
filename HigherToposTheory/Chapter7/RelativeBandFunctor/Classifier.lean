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
public import HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FixedArrowCones
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CrossingEdges
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandCrossingLift
import HigherToposTheory.Chapter7.RelativeBandFunctor.SphereCotensorIsomorphisms
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceComparison
public import HigherToposTheory.Chapter7.RelativeBandFunctor.SliceMap
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceMap
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SphereCotensorMaps
import all HigherToposTheory.Chapter7.RelativeBandFunctor.DescentBaseChange

/-! # The relative band classifier

The relative band classifier on gerbes in degree at least two.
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
    boundaryLastVertex curry_arrowEndpoint componentSubcomplex componentSubcomplexMap componentSubcomplexMap_ι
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

/-- `P.factorOverEdge (bandOverEdge hX m s)` is an isomorphism in `h(X_{/S})`. -/
private theorem isIso_bandOverEdge_factorOverEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X (m + 2))).edge)) :
    letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsIso (P.factorOverEdge (bandOverEdge hX m s)) := by
  let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u
  let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
  let hXS := isInfinityTopos_simplicialOvercategory hX S
  let e := s.map (unbandedGerbesTarget X (m + 2))
  let D_f := gerbeBandDescentData hX m f_u
  let D_g := gerbeBandDescentData hX m g_u
  -- Step 1: `P.factorOverEdge (cotensorOverEdge hX m s)` is an isomorphism in `h(X_{/S})`.
  obtain ⟨Q_ι, hQ_ι, hQ_ι_lim, hQ_ι_lim₀, hQ_ι_lim₁⟩ :=
    exists_sphereCotensorArrowCone hXS (m + 2) (gerbeEdgeSliceEdge s P)
  have hIsoApex : IsIso (homMk (sphereCotensorApexEdge Q_ι)) :=
    isIso_sphereCotensorApexEdge (isIso_gerbeEdgeSliceEdge hX s P) hQ_ι hQ_ι_lim₀ hQ_ι_lim₁
  have : IsIso (P.factorOverEdge (cotensorOverEdge hX m s)) := by
    rw [cotensorOverEdge_factorOverEdge hX m s P hQ_ι hQ_ι_lim hQ_ι_lim₀ hQ_ι_lim₁]
    infer_instance
  -- Step 2: `P.functor (D_g.totalTruncationEdge)` has `1`-connective image in `X`.
  have hσ'_conn : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (D_g.totalTruncationEdge.map (simplicialOvercategoryProjection _)) := by
    have h := hX.isNConnective_map_of_isLocalizationMorphism_zero D_g.totalTruncationEdge
      D_g.isLocalizationMorphism_totalTruncationEdge
    rwa [show (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) by rfl, connectivityDegreeOfInt_natCast] at h
  have hPσ'_sq : IsSquareWithSides (P.morphismSquare (SSet.yonedaEquiv.symm D_g.totalTruncationEdge.edge))
      (P.edge D_g.cotensorApex)
      ((D_g.totalTruncationEdge.map P.functor).map (simplicialOvercategoryProjection _))
      (D_g.totalTruncationEdge.map (simplicialOvercategoryProjection _))
      (P.edge D_g.band.sliceVertex) :=
    ⟨P.yonedaEquiv_symm_edge_source D_g.totalTruncationEdge,
      P.yonedaEquiv_symm_map_functor D_g.totalTruncationEdge,
      P.yonedaEquiv_symm_map_projection D_g.totalTruncationEdge,
      P.yonedaEquiv_symm_edge_target D_g.totalTruncationEdge⟩
  have hPσ'_conn : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      ((D_g.totalTruncationEdge.map P.functor).map (simplicialOvercategoryProjection _)) :=
    hX.connectivityAmbient.isNConnective_of_isPullbackSquare
      ((isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare _))
      hPσ'_sq.swapSelfProduct hσ'_conn
  -- Step 3: The composite `ρ := P.factorOverEdge (cotensorOverEdge hX m s) ≫ P.functor D_g.totalTruncationEdge`
  -- is a `0`-truncation in `X_{/S}`.
  obtain ⟨γ, hγ⟩ := exists_edge_of_homMk_target (P.factorOverEdge (cotensorOverEdge hX m s))
  have hγ_iso : IsIso (homMk (γ.map (simplicialOvercategoryProjection _))) := by
    rw [← homotopyCategoryMap_homMk, hγ]
    exact (SSet.mapHomotopyCategory (simplicialOvercategoryProjection _)).map_isIso _
  have hγ_conn : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (γ.map (simplicialOvercategoryProjection _)) :=
    isNConnective_of_isIso _ hγ_iso _
  obtain ⟨ρ, hρ⟩ := exists_edge_of_homMk_target (homMk γ ≫ homMk (D_g.totalTruncationEdge.map P.functor))
  have hρ_proj : homMk (γ.map (simplicialOvercategoryProjection _)) ≫
      homMk ((D_g.totalTruncationEdge.map P.functor).map (simplicialOvercategoryProjection _)) =
      homMk (ρ.map (simplicialOvercategoryProjection _)) := by
    have h := congrArg (SSet.mapHomotopyCategory (simplicialOvercategoryProjection _)).map hρ
    rw [CategoryTheory.Functor.map_comp] at h
    exact h.symm
  have hρ_conn : IsNConnective (connectivityDegreeOfInt (0 + 1))
      (ρ.map (simplicialOvercategoryProjection _)) := by
    rw [show (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) by rfl, connectivityDegreeOfInt_natCast]
    exact hX.connectivityAmbient.isNConnective_comp hρ_proj hγ_conn hPσ'_conn
  have hPt' : IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) D_g.band.sliceVertex) :=
    isTruncatedObject_functor P D_g.band.isTruncatedObject_sliceVertex
  have hρ_loc : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm ρ.edge) :=
    hX.connectivityAmbient.isLocalizationMorphism_overcategory (n := 0) ρ hρ_conn hPt'
  -- Step 4: Verify `homMk D_f.totalTruncationEdge ≫ P.factorOverEdge (bandOverEdge hX m s) = homMk ρ`.
  have hσχ : homMk D_f.totalTruncationEdge ≫ P.factorOverEdge (bandOverEdge hX m s) = homMk ρ := by
    apply ((ArrowsOver.bijective_comp (P.overEdge D_g.band.sliceVertex)
      (P.isCartesianEdge_overEdge D_g.band.sliceVertex)
      (ArrowsOver.ofSource_app_toInterval e _ _)).comp
      (ArrowsOver.bijective_map_ofSource D_f.cotensorApex _)).1
    dsimp only [Function.comp_apply]
    rw [homotopyCategoryMap_comp, Category.assoc, P.factorOverEdge_spec, bandOverEdge_spec, hρ,
      homotopyCategoryMap_comp, Category.assoc,
      homotopyCategoryMap_homMk (ArrowsOver.ofSource e) (D_g.totalTruncationEdge.map P.functor),
      ← P.homMk_overEdge_naturality D_g.totalTruncationEdge, ← Category.assoc, hγ,
      P.factorOverEdge_spec]
    rfl
  -- Step 5: Both `D_f.totalTruncationEdge` and `ρ` are `0`-truncations, so `P.factorOverEdge (bandOverEdge hX m s)` is an iso.
  obtain ⟨ht, hbij_σ⟩ := (isLocalizationMorphism_zero_iff_bijective D_f.totalTruncationEdge).1
    D_f.isLocalizationMorphism_totalTruncationEdge
  obtain ⟨-, hbij_ρ⟩ := (isLocalizationMorphism_zero_iff_bijective ρ).1 hρ_loc
  obtain ⟨ψ, hψ⟩ := (hbij_ρ D_f.band.sliceVertex ht).2 (homMk D_f.totalTruncationEdge)
  dsimp only at hψ
  refine ⟨⟨ψ, (hbij_σ D_f.band.sliceVertex ht).1 ?_, (hbij_ρ _ hPt').1 ?_⟩⟩
  · dsimp only; rw [← Category.assoc, hσχ, hψ, Category.comp_id]
  · dsimp only; rw [← Category.assoc, hψ, hσχ, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Interpret the component of a natural transformation of Cartesian monoidal functors
as a monoid map with the structures obtained by mapping with each functor in turn. -/
private theorem isMonHom_natTrans_app_pointwise
    {C D E A B : Type*} [Category* C] [Category* D] [Category* E] [Category* A] [Category* B]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D] [CartesianMonoidalCategory E]
    [CartesianMonoidalCategory A] [CartesianMonoidalCategory B]
    (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) (L : C ⥤ A) (R : A ⥤ B)
    [F.Monoidal] [G.Monoidal] [H.Monoidal] [L.Monoidal] [R.Monoidal]
    (α : F ⋙ G ⋙ H ⟶ L ⋙ R) (x : Mon C) :
    IsMonHom (M := (H.mapMon.obj (G.mapMon.obj (F.mapMon.obj x))).X)
      (N := (R.mapMon.obj (L.mapMon.obj x)).X) (α.app x.X) := by
  let f :=
    (Functor.mapMonCompIso (F := G) (G := H)).inv.app (F.mapMon.obj x) ≫
      (Functor.mapMonCompIso (F := F) (G := G ⋙ H)).inv.app x ≫
      (Functor.mapMonNatTrans α).app x ≫
      (Functor.mapMonCompIso (F := L) (G := R)).hom.app x
  have h := f.isMonHom_hom
  change IsMonHom (M := (H.mapMon.obj (G.mapMon.obj (F.mapMon.obj x))).X)
    (N := (R.mapMon.obj (L.mapMon.obj x)).X)
    (𝟙 _ ≫ 𝟙 _ ≫ α.app x.X ≫ 𝟙 _) at h
  simpa only [Category.id_comp, Category.comp_id] using h

/-- Each coherent gerbe square induces an isomorphism to the pulled-back band. -/
theorem isIso_relativeBandSliceMap {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (P : SlicePullback (SSet.const (relativeBandOfGerbe hX m f).base)
      (SSet.const (relativeBandOfGerbe hX m g).base)
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X (m + 2))).edge)) :
    IsIso (relativeBandSliceMap hX m s P) :=
  isIso_bandOverEdge_factorOverEdge hX m s P

private theorem eq_of_transport_eq {C : Type u} [Category.{v} C]
    {x x' y y' : C} (e : x' = x) (e' : y = y')
    {f : x ⟶ y} {g : x' ⟶ y'} (h : eqToHom e ≫ f ≫ eqToHom e' = g) :
    f = eqToHom e.symm ≫ g ≫ eqToHom e'.symm := by
  subst e e'
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- `P.factorOverEdge (bandOverEdge hX m s)` is a monoid homomorphism in `h(X_{/S})`. -/
private theorem isMonHom_bandOverEdge_factorOverEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X (m + 2))).edge)) :
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u
    let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u
    letI := sliceHomotopyCart hX S
    letI := sliceHomotopyCart hX Y
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX P
    letI : (SSet.mapHomotopyCategory P.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI := (gerbeBandDescentData hX m f_u).band.sliceGrpObj
    letI := (gerbeBandDescentData hX m g_u).band.sliceGrpObj
    letI : MonObj (HomotopyCategory.mk
        (P.functor.app (op ⦋0⦌) (gerbeBandDescentData hX m g_u).band.sliceVertex)) :=
      (SSet.mapHomotopyCategory P.functor).monObjObj
        (HomotopyCategory.mk (gerbeBandDescentData hX m g_u).band.sliceVertex)
    IsMonHom (P.factorOverEdge (bandOverEdge hX m s)) := by
  let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u
  let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u
  let XS := sliceAt X S
  let XY := sliceAt X Y
  let : XS.Quasicategory := quasicategory_simplicialOvercategory _
  let : XY.Quasicategory := quasicategory_simplicialOvercategory _
  let hXS := isInfinityTopos_simplicialOvercategory hX S
  let hXY := isInfinityTopos_simplicialOvercategory hX Y
  let f_s := unbandedGerbeSliceVertex f_u
  let g_s := unbandedGerbeSliceVertex g_u
  let XSf := sliceAt XS f_s
  let XYg := sliceAt XY g_s
  let XSPg := sliceAt XS (P.functor.app (op ⦋0⦌) g_s)
  let : XSf.Quasicategory := quasicategory_simplicialOvercategory _
  let : XYg.Quasicategory := quasicategory_simplicialOvercategory _
  let : XSPg.Quasicategory := quasicategory_simplicialOvercategory _
  let D_f := gerbeBandDescentData hX m f_u
  let D_g := gerbeBandDescentData hX m g_u
  let e := s.map (unbandedGerbesTarget X (m + 2))
  let e_ι := gerbeEdgeSliceEdge s P
  let k := boundaryLastVertex (m + 2)
  obtain ⟨P_ι⟩ := nonempty_slicePullback hXS.connectivityAmbient.isCartesianFibration e_ι
  obtain ⟨Q_ι, hQ_ι, hQ_ι_lim, hQ_ι_lim₀, hQ_ι_lim₁⟩ :=
    exists_sphereCotensorArrowCone hXS (m + 2) e_ι
  let := sliceHomotopyCart hX S
  let := sliceHomotopyCart hX Y
  let := sliceHomotopyCart hXS f_s
  let := sliceHomotopyCart hXY g_s
  let := sliceHomotopyCart hXS (P.functor.app (op ⦋0⦌) g_s)
  have : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX P
  have : PreservesLimits (SSet.mapHomotopyCategory D_f.r) := D_f.adj.rightAdjoint_preservesLimits
  have : PreservesFiniteProducts (SSet.mapHomotopyCategory D_f.r) := inferInstance
  have : PreservesLimits (SSet.mapHomotopyCategory D_g.r) := D_g.adj.rightAdjoint_preservesLimits
  have : PreservesFiniteProducts (SSet.mapHomotopyCategory D_g.r) := inferInstance
  have : PreservesFiniteProducts (SSet.mapHomotopyCategory (pointSliceMap P.functor g_s)) :=
    preservesFiniteProducts_pointSliceMap hXY P.functor g_s
      (fun r hr ↦ P.isLimitDiagram_comp_functor hr)
  have : PreservesFiniteProducts (SSet.mapHomotopyCategory P_ι.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hXS P_ι
  let : (SSet.mapHomotopyCategory P.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory D_f.r).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory D_g.r).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory (pointSliceMap P.functor g_s)).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory P_ι.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let θ := bandDescentBaseChangeNatTrans hX m s P P_ι
  let φ := P.factorOverEdge (bandOverEdge hX m s)
  -- Define all monoid structures along the 6-step composite `ψ_bot : cotensorEvaluation D_f.q ⟶ D_f.r (P.functor D_g.band)`.
  let mAf : MonObj (HomotopyCategory.mk D_f.band.sliceVertex) := D_f.band.sliceGrpObj.toMonObj
  let mAg : MonObj (HomotopyCategory.mk D_g.band.sliceVertex) := D_g.band.sliceGrpObj.toMonObj
  let mPAg : MonObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) D_g.band.sliceVertex)) :=
    @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P.functor) _ _ mAg
  let mRfAf : MonObj ((SSet.mapHomotopyCategory D_f.r).obj (HomotopyCategory.mk D_f.band.sliceVertex)) :=
    @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory D_f.r) _ _ mAf
  let mRfPAg : MonObj ((SSet.mapHomotopyCategory D_f.r).obj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) D_g.band.sliceVertex))) :=
    @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory D_f.r) _ _ mPAg
  let mRgAg : MonObj ((SSet.mapHomotopyCategory D_g.r).obj (HomotopyCategory.mk D_g.band.sliceVertex)) :=
    @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory D_g.r) _ _ mAg
  let mTf : MonObj (HomotopyCategory.mk D_f.t) := D_f.grpObj.toMonObj
  let mTg : MonObj (HomotopyCategory.mk D_g.t) := D_g.grpObj.toMonObj
  have hq_gP : simplicialJoinInr _ _ ≫ (D_g.q ≫ P.functor) = SSet.const (P.functor.app (op ⦋0⦌) g_s) := by
    rw [← Category.assoc, D_g.hq, SSet.const_comp]
  let mCf : MonObj (HomotopyCategory.mk (cotensorEvaluation D_f.q D_f.hq k)) :=
    (@sphereEvaluationGrpObj XS _ f_s (m + 1) _ _ D_f.hq D_f.hlim).toMonObj
  let mQ0 : MonObj (HomotopyCategory.mk (cotensorEvaluation (Q_ι ≫ arrowEndpoint _ 0)
      (sphereCotensorArrowCone_base_zero hQ_ι) k)) :=
    (@sphereEvaluationGrpObj XS _ f_s (m + 1) _ _ (sphereCotensorArrowCone_base_zero hQ_ι) hQ_ι_lim₀).toMonObj
  let mQ1 : MonObj (HomotopyCategory.mk (cotensorEvaluation (Q_ι ≫ arrowEndpoint _ 1)
      (sphereCotensorArrowCone_base_one hQ_ι) k)) :=
    (@sphereEvaluationGrpObj XS _ (P.functor.app (op ⦋0⦌) g_s) (m + 1) _ _
      (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁).toMonObj
  let mCgP : MonObj (HomotopyCategory.mk (cotensorEvaluation (D_g.q ≫ P.functor) hq_gP k)) :=
    (@sphereEvaluationGrpObj XS _ (P.functor.app (op ⦋0⦌) g_s) (m + 1) _ _
      hq_gP (P.isLimitDiagram_comp_functor D_g.hlim)).toMonObj
  let mCg : MonObj (HomotopyCategory.mk (cotensorEvaluation D_g.q D_g.hq k)) :=
    (@sphereEvaluationGrpObj XY _ g_s (m + 1) _ _ D_g.hq D_g.hlim).toMonObj
  -- Build the 6 monoid-hom pieces of `ψ_bot`!
  let step1 := (cotensorComparisonIso D_f.hq D_f.hlim (sphereCotensorArrowCone_base_zero hQ_ι) hQ_ι_lim₀ k).hom
  let step2 := P_ι.factorOverEdge (homMk (sphereCotensorOverEdge hQ_ι k))
  let step3 := (SSet.mapHomotopyCategory P_ι.functor).map
    (cotensorComparisonIso (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁
      hq_gP (P.isLimitDiagram_comp_functor D_g.hlim) k).hom
  let step4 := (SSet.mapHomotopyCategory P_ι.functor).map
    (eqToIso (congrArg HomotopyCategory.mk (pointSliceMap_cotensorEvaluation P.functor D_g.hq hq_gP k))).inv
  let step5 := (SSet.mapHomotopyCategory P_ι.functor).map
    ((SSet.mapHomotopyCategory (pointSliceMap P.functor g_s)).map (homMk D_g.τ ≫ D_g.δ.inv))
  let step6 := θ.app (HomotopyCategory.mk D_g.band.sliceVertex)
  let ψ_bot := step1 ≫ step2 ≫ step3 ≫ step4 ≫ step5 ≫ step6
  have h1 : @IsMonHom _ _ _ _ _ mCf mQ0 step1 :=
    BandedGerbeEMAdapter.isMonHom_cotensorComparisonIso D_f.hq D_f.hlim (sphereCotensorArrowCone_base_zero hQ_ι) hQ_ι_lim₀
  have h2 : @IsMonHom _ _ _ _ _ mQ0
      (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _ mQ1) step2 :=
    isMonHom_sphereCotensorFactorOverEdge hXS P_ι hQ_ι hQ_ι_lim hQ_ι_lim₀ hQ_ι_lim₁
  have h3 : @IsMonHom _ _ _ _ _
      (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _ mQ1)
      (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _ mCgP) step3 :=
    @Functor.map.instIsMonHom _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _ _ mQ1 mCgP _
      (BandedGerbeEMAdapter.isMonHom_cotensorComparisonIso (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁
        hq_gP (P.isLimitDiagram_comp_functor D_g.hlim))
  have h4_base := isMonHom_pointSliceMap_cotensorEvaluation P.functor D_g.hq D_g.hlim hq_gP
    (P.isLimitDiagram_comp_functor D_g.hlim)
  have h4 : @IsMonHom _ _ _ _ _
      (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _ mCgP)
      (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _
        (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory (pointSliceMap P.functor g_s)) _ _ mCg))
      step4 :=
    @Functor.map.instIsMonHom _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _ _ mCgP
      (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory (pointSliceMap P.functor g_s)) _ _ mCg) _
      (@isMonHom_inv_of_iso _ _ _ _ _
        (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory (pointSliceMap P.functor g_s)) _ _ mCg)
        mCgP _ h4_base)
  have h5_inner : @IsMonHom _ _ _ _ _ mCg mRgAg (homMk D_g.τ ≫ D_g.δ.inv) :=
    @isMonHom_comp' _ _ _ _ _ _ mCg mTg mRgAg _ _ D_g.isMonHom_τ
      (@isMonHom_inv_of_iso _ _ _ _ _ mRgAg mTg D_g.δ D_g.hδ_mon)
  have h5 : @IsMonHom _ _ _ _ _
      (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _
        (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory (pointSliceMap P.functor g_s)) _ _ mCg))
      (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _
        (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory (pointSliceMap P.functor g_s)) _ _ mRgAg))
      step5 :=
    @Functor.map.instIsMonHom _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _ _
      (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory (pointSliceMap P.functor g_s)) _ _ mCg)
      (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory (pointSliceMap P.functor g_s)) _ _ mRgAg) _
      (@Functor.map.instIsMonHom _ _ _ _ _ _ (SSet.mapHomotopyCategory (pointSliceMap P.functor g_s))
        _ _ _ mCg mRgAg _ h5_inner)
  have h6 : @IsMonHom _ _ _ _ _
      (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _
        (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory (pointSliceMap P.functor g_s)) _ _ mRgAg))
      mRfPAg step6 := by
    let x : Mon XY.HomotopyCategory := @Mon.mk _ _ _ (HomotopyCategory.mk D_g.band.sliceVertex) mAg
    exact isMonHom_natTrans_app_pointwise (SSet.mapHomotopyCategory D_g.r)
      (SSet.mapHomotopyCategory (pointSliceMap P.functor g_s)) (SSet.mapHomotopyCategory P_ι.functor)
      (SSet.mapHomotopyCategory P.functor) (SSet.mapHomotopyCategory D_f.r) θ x
  let mPQ1 := @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _ mQ1
  let mPCgP := @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _ mCgP
  let mPCg := @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _
    (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory (pointSliceMap P.functor g_s)) _ _ mCg)
  let mPRgAg := @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P_ι.functor) _ _
    (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory (pointSliceMap P.functor g_s)) _ _ mRgAg)
  have hBot : @IsMonHom _ _ _ _ _ mCf mRfPAg ψ_bot :=
    @isMonHom_comp' _ _ _ _ _ _ mCf mQ0 mRfPAg _ _ h1
      (@isMonHom_comp' _ _ _ _ _ _ mQ0 mPQ1 mRfPAg _ _ h2
        (@isMonHom_comp' _ _ _ _ _ _ mPQ1 mPCgP mRfPAg _ _ h3
          (@isMonHom_comp' _ _ _ _ _ _ mPCgP mPCg mRfPAg _ _ h4
            (@isMonHom_comp' _ _ _ _ _ _ mPCg mPRgAg mRfPAg _ _ h5 h6))))
  -- Show `homMk D_f.τ ≫ (D_f.δ.inv ≫ D_f.r.map φ) = ψ_bot` by comparing their `D_f.adj.homEquiv.symm` transposes!
  have hSq : homMk D_f.τ ≫ (D_f.δ.inv ≫ (SSet.mapHomotopyCategory D_f.r).map φ) = ψ_bot := by
    apply (D_f.adj.homEquiv _ _).symm.injective
    -- LHS transpose is `homMk D_f.totalTruncationEdge ≫ φ`.
    have hLHS : (D_f.adj.homEquiv _ _).symm
        (homMk D_f.τ ≫ D_f.δ.inv ≫ (SSet.mapHomotopyCategory D_f.r).map φ) =
        homMk D_f.totalTruncationEdge ≫ φ := by
      rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm]
      exact congrArg (· ≫ φ) D_f.homMk_totalTruncationEdge.symm
    -- RHS transpose is `P.factorOverEdge (cotensorOverEdge hX m s) ≫ P.functor (homMk D_g.totalTruncationEdge)`!
    have hRHS : (D_f.adj.homEquiv _ _).symm ψ_bot =
        P.factorOverEdge (cotensorOverEdge hX m s) ≫
          (SSet.mapHomotopyCategory P.functor).map (homMk D_g.totalTruncationEdge) := by
      let w := step1 ≫ step2 ≫ step3 ≫ step4 ≫ step5
      have hBotEq : ψ_bot = w ≫ step6 := by simp only [ψ_bot, w, Category.assoc]
      let mate := homMk (P_ι.edge ((pointSliceMap P.functor g_s).app (op ⦋0⦌)
          (D_g.r.app (op ⦋0⦌) D_g.band.sliceVertex))) ≫
        eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pointSliceMap_projection P.functor g_s) (op ⦋0⦌))
          (D_g.r.app (op ⦋0⦌) D_g.band.sliceVertex))) ≫
        (SSet.mapHomotopyCategory P.functor).map (D_g.adj.counit.app (HomotopyCategory.mk D_g.band.sliceVertex))
      have hMate : (D_f.adj.homEquiv _ _).symm step6 = mate :=
        (D_f.adj.homEquiv _ _).symm_apply_apply _
      let proj := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const f_s : (Δ[0] : SSet.{u + 1}) ⟶ XS))
      have hTranspose : (D_f.adj.homEquiv _ _).symm ψ_bot = proj.map w ≫ mate :=
        (congrArg (D_f.adj.homEquiv _ _).symm hBotEq).trans
          ((Adjunction.homEquiv_naturality_left_symm D_f.adj w step6).trans
            (congrArg (proj.map w ≫ ·) hMate))
      rw [hTranspose]
      simp only [w, mate, CategoryTheory.Functor.map_comp, Category.assoc]
      let Jf := simplicialOvercategoryProjection (SSet.const f_s : (Δ[0] : SSet.{u + 1}) ⟶ XS)
      let L := simplicialOvercategoryProjection
        (SSet.const (P.functor.app (op ⦋0⦌) g_s) : (Δ[0] : SSet.{u + 1}) ⟶ XS)
      have hEdgeNat {a b : XSPg _⦋0⦌} (u : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
          proj.map ((SSet.mapHomotopyCategory P_ι.functor).map u) ≫ homMk (P_ι.edge b) =
            homMk (P_ι.edge a) ≫ (SSet.mapHomotopyCategory L).map u := by
        obtain ⟨eu, rfl⟩ := exists_edge_of_homotopyCategory_hom u
        change homotopyCategoryMap Jf (homotopyCategoryMap P_ι.functor (homMk eu)) ≫ _ =
          _ ≫ homotopyCategoryMap L (homMk eu)
        simp only [homotopyCategoryMap_homMk]
        exact (P_ι.homMk_edge_naturality eu).symm
      -- Identify `π_{f_s}(step2) ≫ P_ι.edge` with `homMk (sphereCotensorApexEdge Q_ι)`!
      have hStep2 : homotopyCategoryMap (simplicialOvercategoryProjection _) step2 ≫
          homMk (P_ι.edge (cotensorEvaluation (Q_ι ≫ arrowEndpoint _ 1)
            (sphereCotensorArrowCone_base_one hQ_ι) k)) =
          eqToHom (congrArg HomotopyCategory.mk
            (projection_cotensorEvaluation_eq_limitConeApex _ _ k)) ≫
          homMk (sphereCotensorApexEdge Q_ι) ≫
          eqToHom (congrArg HomotopyCategory.mk
            (projection_cotensorEvaluation_eq_limitConeApex _ _ k).symm) := by
        let v₀ := cotensorEvaluation (Q_ι ≫ arrowEndpoint _ 0) (sphereCotensorArrowCone_base_zero hQ_ι) k
        let v₁ := cotensorEvaluation (Q_ι ≫ arrowEndpoint _ 1) (sphereCotensorArrowCone_base_one hQ_ι) k
        let a := sphereCotensorOverEdge hQ_ι k
        have hApexEdge : (a.map (ArrowsOver.source e_ι)).edge = (sphereCotensorApexEdge Q_ι).edge := by
          apply SSet.yonedaEquiv.symm.injective
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
          change SSet.yonedaEquiv.symm (isSquareWithSides_sphereCotensorSquare hQ_ι k).overEdge.edge ≫
              ArrowsOver.source e_ι = _
          rw [ArrowsOver.source, IsSquareWithSides.yonedaEquiv_symm_overEdge, ← Category.assoc,
            pullback.lift_fst]
          rw [curry_arrowEndpoint]
          exact (isSquareWithSides_sphereCotensorSquare hQ_ι k).top.symm
        let h₀ := ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOver.ofSource_source e_ι) (op ⦋0⦌)) v₀
        let h₁ := ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOver.ofTarget_source e_ι) (op ⦋0⦌)) v₁
        let j₀ := projection_cotensorEvaluation_eq_limitConeApex (Q_ι ≫ arrowEndpoint _ 0)
          (sphereCotensorArrowCone_base_zero hQ_ι) k
        let j₁ := projection_cotensorEvaluation_eq_limitConeApex (Q_ι ≫ arrowEndpoint _ 1)
          (sphereCotensorArrowCone_base_one hQ_ι) k
        have hEdgeCast {a₀ a₁ b₀ b₁ : XS _⦋0⦌} (ha : a₀ = a₁) (hb : b₀ = b₁)
            {u : Edge a₀ b₀} {v : Edge a₁ b₁} (h : u.edge = v.edge) :
            homMk u = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk v ≫
              eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
          subst ha hb
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext h]
        have h := BandedGerbeSliceDescent.slicePullback_factorOverEdge_comp_edge P_ι a
        rw [hEdgeCast (h₀.trans j₀) (h₁.trans j₁) hApexEdge] at h
        change homotopyCategoryMap (simplicialOvercategoryProjection _) (P_ι.factorOverEdge (homMk a)) ≫
          homMk (P_ι.edge v₁) = _
        change homotopyCategoryMap (simplicialOvercategoryProjection _) (P_ι.factorOverEdge (homMk a)) ≫
          homMk (P_ι.edge v₁) = _ at h
        simpa only [h₀, h₁, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id] using h
      let J := simplicialOvercategoryProjection
        (SSet.const (P.functor.app (op ⦋0⦌) g_s) : (Δ[0] : SSet.{u + 1}) ⟶ XS)
      let Jg := simplicialOvercategoryProjection (SSet.const g_s : (Δ[0] : SSet.{u + 1}) ⟶ XY)
      let Φ := pointSliceMap P.functor g_s
      let RgA := D_g.r.app (op ⦋0⦌) D_g.band.sliceVertex
      let evg := cotensorEvaluation D_g.q D_g.hq k
      let evgP := cotensorEvaluation (D_g.q ≫ P.functor) hq_gP k
      let π := homMk D_g.τ ≫ D_g.δ.inv
      let eEval := pointSliceMap_cotensorEvaluation P.functor D_g.hq hq_gP k
      let pEq := pointSliceMap_projection P.functor g_s
      let κ (c : XYg _⦋0⦌) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app pEq (op ⦋0⦌)) c
      let εg := D_g.adj.counit.app (HomotopyCategory.mk D_g.band.sliceVertex)
      have hApexG : P.functor.app (op ⦋0⦌) D_g.cotensorApex = limitConeApex (D_g.q ≫ P.functor) := by
        dsimp only [D_g, GerbeBandDescentData.cotensorApex]
        rw [projection_cotensorEvaluation_eq_limitConeApex D_g.q D_g.hq k]
        dsimp only [limitConeApex]
        exact (SSet.yonedaEquiv_comp _ P.functor).symm.trans
          (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
      let hEvalG := projection_cotensorEvaluation_eq_limitConeApex (D_g.q ≫ P.functor) hq_gP k
      let hRight := hEvalG.trans hApexG.symm
      let β := eqToHom (congrArg HomotopyCategory.mk eEval.symm) ≫ homotopyCategoryMap Φ π
      have hProj45 : homotopyCategoryMap J β ≫ eqToHom (congrArg HomotopyCategory.mk (κ RgA)) ≫
            (SSet.mapHomotopyCategory P.functor).map εg =
          eqToHom (congrArg HomotopyCategory.mk hRight) ≫
            (SSet.mapHomotopyCategory P.functor).map (homMk D_g.totalTruncationEdge) := by
        have hn := homotopyCategoryMap_comp_eq_law pEq π
        change eqToHom (congrArg HomotopyCategory.mk (κ evg).symm) ≫
          homotopyCategoryMap J (homotopyCategoryMap Φ π) ≫ eqToHom (congrArg HomotopyCategory.mk (κ RgA)) =
          homotopyCategoryMap (Jg ≫ P.functor) π at hn
        rw [← homotopyCategoryMap_comp_law Jg P.functor] at hn
        have hn' := congrArg (eqToHom (congrArg HomotopyCategory.mk (κ evg)) ≫ ·) hn
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hn'
        have hρ : homotopyCategoryMap Jg π ≫ εg = homMk D_g.totalTruncationEdge := by
          change (D_g.adj.homEquiv _ _).symm π = _
          exact D_g.homMk_totalTruncationEdge.symm
        calc
          _ = homotopyCategoryMap J (eqToHom (congrArg HomotopyCategory.mk eEval.symm)) ≫
                eqToHom (congrArg HomotopyCategory.mk (κ evg)) ≫
                homotopyCategoryMap P.functor (homotopyCategoryMap Jg π) ≫
                (SSet.mapHomotopyCategory P.functor).map εg := by
              change homotopyCategoryMap J (_ ≫ _) ≫ _ ≫ _ = _
              rw [homotopyCategoryMap_comp J, Category.assoc,
                ← Category.assoc (homotopyCategoryMap J (homotopyCategoryMap Φ π)),
                hn', Category.assoc]
          _ = _ := by
              let M := SSet.mapHomotopyCategory P.functor
              have hm : homotopyCategoryMap P.functor (homotopyCategoryMap Jg π) ≫ M.map εg =
                  M.map (homMk D_g.totalTruncationEdge) :=
                (M.map_comp _ _).symm.trans (congrArg M.map hρ)
              rw [hm]
              change (SSet.mapHomotopyCategory J).map (eqToHom _) ≫ _ = _
              rw [eqToHom_map, eqToHom_trans_assoc]
      let θ₁ := (cotensorComparisonIso (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁
        hq_gP (P.isLimitDiagram_comp_functor D_g.hlim) k).hom
      let j₁ := projection_cotensorEvaluation_eq_limitConeApex (Q_ι ≫ arrowEndpoint _ 1)
        (sphereCotensorArrowCone_base_one hQ_ι) k
      have hSlide :
          homotopyCategoryMap (simplicialOvercategoryProjection _) (step3 ≫ step4 ≫ step5) ≫
            homMk (P_ι.edge (Φ.app (op ⦋0⦌) RgA)) ≫
            eqToHom (congrArg HomotopyCategory.mk (κ RgA)) ≫
            (SSet.mapHomotopyCategory P.functor).map εg =
          homMk (P_ι.edge (cotensorEvaluation (Q_ι ≫ arrowEndpoint _ 1)
              (sphereCotensorArrowCone_base_one hQ_ι) k)) ≫
            eqToHom (congrArg HomotopyCategory.mk j₁) ≫
            (limitConeApexIso (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁
              hq_gP (P.isLimitDiagram_comp_functor D_g.hlim)).hom ≫
            eqToHom (congrArg HomotopyCategory.mk hApexG.symm) ≫
            (SSet.mapHomotopyCategory P.functor).map (homMk D_g.totalTruncationEdge) := by
        let M := SSet.mapHomotopyCategory P_ι.functor
        let N := SSet.mapHomotopyCategory Φ
        have hParts : step3 ≫ step4 ≫ step5 = M.map (θ₁ ≫ β) := by
          change M.map θ₁ ≫ M.map (eqToHom (congrArg HomotopyCategory.mk eEval.symm)) ≫ M.map (N.map π) =
            M.map (θ₁ ≫ eqToHom (congrArg HomotopyCategory.mk eEval.symm) ≫ N.map π)
          simp only [M.map_comp]
        let v₁ := cotensorEvaluation (Q_ι ≫ arrowEndpoint _ 1)
          (sphereCotensorArrowCone_base_one hQ_ι) k
        let y := Φ.app (op ⦋0⦌) RgA
        have h : homotopyCategoryMap Jf (M.map (θ₁ ≫ β)) ≫ homMk (P_ι.edge y) =
            homMk (P_ι.edge v₁) ≫ homotopyCategoryMap J (θ₁ ≫ β) :=
          hEdgeNat (a := v₁) (b := y) (θ₁ ≫ β)
        change homotopyCategoryMap Jf (step3 ≫ step4 ≫ step5) ≫
          homMk (P_ι.edge y) ≫ _ = _
        calc
          _ = (homotopyCategoryMap Jf (M.map (θ₁ ≫ β)) ≫ homMk (P_ι.edge y)) ≫
              eqToHom (congrArg HomotopyCategory.mk (κ RgA)) ≫
              (SSet.mapHomotopyCategory P.functor).map εg := by
            rw [hParts, Category.assoc]
          _ = homMk (P_ι.edge v₁) ≫ homotopyCategoryMap J θ₁ ≫
              eqToHom (congrArg HomotopyCategory.mk hRight) ≫
              (SSet.mapHomotopyCategory P.functor).map (homMk D_g.totalTruncationEdge) := by
            rw [h, homotopyCategoryMap_comp J, Category.assoc, Category.assoc, hProj45]
          _ = _ := by
            have hRaw := cotensorComparisonIso_projection
              (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁
              hq_gP (P.isLimitDiagram_comp_functor D_g.hlim) k
            change eqToHom (congrArg HomotopyCategory.mk j₁.symm) ≫
              homotopyCategoryMap J θ₁ ≫ eqToHom (congrArg HomotopyCategory.mk hEvalG) = _ at hRaw
            have hProj3 := eq_of_transport_eq (C := XS.HomotopyCategory) _ _ hRaw
            simp only [hProj3, Category.assoc, eqToHom_trans_assoc]
            rfl
      have hSlide' := hSlide
      change proj.map (step3 ≫ step4 ≫ step5) ≫ _ = _ at hSlide'
      simp only [CategoryTheory.Functor.map_comp, Category.assoc] at hSlide'
      change proj.map step2 ≫ _ = _ at hStep2
      let j_f := projection_cotensorEvaluation_eq_limitConeApex D_f.q D_f.hq k
      let j₀ := projection_cotensorEvaluation_eq_limitConeApex (Q_ι ≫ arrowEndpoint _ 0)
        (sphereCotensorArrowCone_base_zero hQ_ι) k
      have hRaw := cotensorComparisonIso_projection D_f.hq D_f.hlim
        (sphereCotensorArrowCone_base_zero hQ_ι) hQ_ι_lim₀ k
      change eqToHom (congrArg HomotopyCategory.mk j_f.symm) ≫
        proj.map step1 ≫ eqToHom (congrArg HomotopyCategory.mk j₀) = _ at hRaw
      have hProj1 := eq_of_transport_eq (C := XS.HomotopyCategory) _ _ hRaw
      rw [hSlide', ← Category.assoc (proj.map step2), hStep2, hProj1,
        cotensorOverEdge_factorOverEdge hX m s P hQ_ι hQ_ι_lim hQ_ι_lim₀ hQ_ι_lim₁]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    refine hLHS.trans (Eq.trans ?_ hRHS.symm)
    exact relativeBandSliceMap_totalTruncation hX m s P
  -- Step 2: Reflect `IsMonHom` through `D_f.τ` (`0`-truncation), then compose with `D_f.δ.hom`!
  have hPAg_trunc : IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) D_g.band.sliceVertex) :=
    isTruncatedObject_functor P D_g.band.isTruncatedObject_sliceVertex
  have hRfPAg_trunc : IsTruncatedObject 0 (D_f.r.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) D_g.band.sliceVertex)) :=
    isTruncatedObject_sliceRightAdjoint D_f.r D_f.hrAdj 0 _ hPAg_trunc
  have hXSf := isInfinityTopos_simplicialOvercategory hXS f_s
  have hδφ : @IsMonHom _ _ _ _ _ mTf mRfPAg (D_f.δ.inv ≫ (SSet.mapHomotopyCategory D_f.r).map φ) := by
    let ψ := D_f.δ.inv ≫ (SSet.mapHomotopyCategory D_f.r).map φ
    refine @IsMonHom.mk _ _ _ _ _ mTf mRfPAg ψ ?_ ?_
    · have hOne := D_f.isMonHom_τ.one_hom
      change @MonObj.one _ _ _ _ mCf ≫ homMk D_f.τ = @MonObj.one _ _ _ _ mTf at hOne
      rw [← hOne, Category.assoc]
      change @MonObj.one _ _ _ _ mCf ≫
        (homMk D_f.τ ≫ (D_f.δ.inv ≫ (SSet.mapHomotopyCategory D_f.r).map φ)) = _
      rw [hSq]
      exact hBot.one_hom
    · apply (hXSf.bijective_tensorHom_zeroTruncation_comp D_f.hτ hRfPAg_trunc).1
      dsimp only
      have hMul := D_f.isMonHom_τ.mul_hom
      change @MonObj.mul _ _ _ _ mCf ≫ homMk D_f.τ =
        (homMk D_f.τ ⊗ₘ homMk D_f.τ) ≫ @MonObj.mul _ _ _ _ mTf at hMul
      change (homMk D_f.τ ⊗ₘ homMk D_f.τ) ≫ (@MonObj.mul _ _ _ _ mTf ≫ ψ) =
        (homMk D_f.τ ⊗ₘ homMk D_f.τ) ≫ ((ψ ⊗ₘ ψ) ≫ @MonObj.mul _ _ _ _ mRfPAg)
      calc
        _ = @MonObj.mul _ _ _ _ mCf ≫ ψ_bot := by
          calc
            _ = (@MonObj.mul _ _ _ _ mCf ≫ homMk D_f.τ) ≫ ψ := by
              rw [hMul, Category.assoc]
            _ = _ := by rw [Category.assoc, show homMk D_f.τ ≫ ψ = ψ_bot from hSq]
        _ = (ψ_bot ⊗ₘ ψ_bot) ≫ @MonObj.mul _ _ _ _ mRfPAg := hBot.mul_hom
        _ = _ := by
          rw [← show homMk D_f.τ ≫ ψ = ψ_bot from hSq]
          exact congrArg (· ≫ @MonObj.mul _ _ _ _ mRfPAg)
            (tensorHom_comp_tensorHom (homMk D_f.τ) (homMk D_f.τ) ψ ψ).symm |>.trans
              (Category.assoc _ _ _)

  have hRfφ : @IsMonHom _ _ _ _ _ mRfAf mRfPAg ((SSet.mapHomotopyCategory D_f.r).map φ) := by
    have h := @isMonHom_comp' _ _ _ _ _ _ mRfAf mTf mRfPAg D_f.δ.hom
      (D_f.δ.inv ≫ (SSet.mapHomotopyCategory D_f.r).map φ) D_f.hδ_mon hδφ
    rw [← Category.assoc, D_f.δ.hom_inv_id, Category.id_comp] at h
    exact h
  exact D_f.isMonHom_of_map_r hPAg_trunc mPAg φ hRfφ

/-! #### Lifting `bandOverEdge` into `RelativeBand hX`, the functor `χ`, and `bandedGerbes` -/

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lift the underlying band map to the discrete cartesian arrow subcategory. -/
private def relativeBandEdgeLift {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    let e := s.map (unbandedGerbesTarget X (m + 2))
    let w := (exists_edge_of_homMk_target (bandOverEdge hX m s)).choose
    {a : Edge (relativeBandOfGerbe hX m f).arrowVertex (relativeBandOfGerbe hX m g).arrowVertex //
      (a.map (discreteArrowCartIncl X)).edge = (w.map (ArrowsOver.toArrow e)).edge} := by
  intro e w
  let P := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration e).some
  have hw : homMk w = bandOverEdge hX m s := (exists_edge_of_homMk_target (bandOverEdge hX m s)).choose_spec
  have hIso : IsIso (P.factorOverEdge (homMk w)) :=
    (congrArg (P.factorOverEdge (f := e)) hw).symm ▸ isIso_bandOverEdge_factorOverEdge hX m s P
  exact bandEdgeOfCrossing (a := relativeBandOfGerbe hX m f) (b := relativeBandOfGerbe hX m g) e P w hIso

private def relativeBandEdgeOfEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    Edge (relativeBandOfGerbe hX m f).arrowVertex (relativeBandOfGerbe hX m g).arrowVertex :=
  (relativeBandEdgeLift hX m s).val

private theorem relativeBandEdgeOfEdge_crossing {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    let e := s.map (unbandedGerbesTarget X (m + 2))
    let w := (exists_edge_of_homMk_target (bandOverEdge hX m s)).choose
    ((relativeBandEdgeOfEdge hX m s).map (discreteArrowCartIncl X)).edge =
      (w.map (ArrowsOver.toArrow e)).edge :=
  (relativeBandEdgeLift hX m s).property

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem relativeBandEdgeOfEdge_map_incl {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    homMk ((relativeBandEdgeOfEdge hX m s).map (discreteArrowCartIncl X)) =
      ArrowsOver.arrowMap (s.map (unbandedGerbesTarget X (m + 2))) (bandOverEdge hX m s) := by
  let e := s.map (unbandedGerbesTarget X (m + 2))
  let D_f := gerbeBandDescentData hX m f_u
  let D_g := gerbeBandDescentData hX m g_u
  have hw := (exists_edge_of_homMk_target (bandOverEdge hX m s)).choose_spec
  let w := (exists_edge_of_homMk_target (bandOverEdge hX m s)).choose
  rw [← hw]
  dsimp only [ArrowsOver.arrowMap]
  rw [homotopyCategoryMap_homMk,
    ← homMk_ofEq_aux (e := w.map (ArrowsOver.toArrow e))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_toArrow e) (op ⦋0⦌))
        D_f.band.sliceVertex)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_toArrow e) (op ⦋0⦌))
        D_g.band.sliceVertex)]
  apply congrArg homMk
  apply Edge.ext
  exact relativeBandEdgeOfEdge_crossing hX m s

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem relativeBandEdgeOfEdge_target {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    (((relativeBandEdgeOfEdge hX m s).map (discreteArrowCartTarget X)).ofEq
        (relativeBandOfGerbe hX m f_u).discreteArrowCartTarget_arrowVertex
        (relativeBandOfGerbe hX m g_u).discreteArrowCartTarget_arrowVertex) =
      s.map (unbandedGerbesTarget X (m + 2)) := by
  let e := s.map (unbandedGerbesTarget X (m + 2))
  let w := (exists_edge_of_homMk_target (bandOverEdge hX m s)).choose
  exact bandEdge_target_eq_of_crossing (a := relativeBandOfGerbe hX m f_u)
    (b := relativeBandOfGerbe hX m g_u) e (relativeBandEdgeOfEdge hX m s) w
    (relativeBandEdgeOfEdge_crossing hX m s)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- A lift of the actual classifier edge gives the canonical factored band map. -/
private theorem factorOverEdge_of_relativeBandEdge_lift {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    let e := s.map (unbandedGerbesTarget X (m + 2))
    ∀ (P : SlicePullback (SSet.const _) (SSet.const _) (SSet.yonedaEquiv.symm e.edge))
      (w1 : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) (relativeBandOfGerbe hX m f).sliceVertex)
        ((ArrowsOver.ofTarget e).app (op ⦋0⦌) (relativeBandOfGerbe hX m g).sliceVertex)),
      (w1.map (ArrowsOver.toArrow e)).edge =
        ((relativeBandEdgeOfEdge hX m s).map (discreteArrowCartIncl X)).edge →
      P.factorOverEdge (homMk w1) = relativeBandSliceMap hX m s P := by
  intro e P w1 hw1
  change P.factorOverEdge (homMk w1) = P.factorOverEdge (bandOverEdge hX m s)
  apply P.eq_factorOverEdge
  have hw := (exists_edge_of_homMk_target (bandOverEdge hX m s)).choose_spec
  let w := (exists_edge_of_homMk_target (bandOverEdge hX m s)).choose
  have hEqW : w1 = w := crossingEdge_ext e (hw1.trans (relativeBandEdgeOfEdge_crossing hX m s))
  rw [hEqW]
  exact (congrArg (fun u ↦ homotopyCategoryMap (ArrowsOver.ofSource e) (P.factorOverEdge u) ≫
    homMk (P.overEdge (relativeBandOfGerbe hX m g).sliceVertex)) hw).trans
    (P.factorOverEdge_spec (bandOverEdge hX m s))

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transporting the target edge of the classifier to the original gerbe base
edge identifies its slice map with the factor through discrete truncation. -/
private theorem sliceMapOfEdge_relativeBandEdgeOfEdge
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    let e := s.map (unbandedGerbesTarget X (m + 2))
    ∀ (P : SlicePullback (SSet.const _) (SSet.const _) (SSet.yonedaEquiv.symm e.edge)),
      HEq (sliceMapOfEdge (relativeBandEdgeOfEdge hX m s)
        ((relativeBandEdgeOfEdge_target hX m s).symm ▸ P)) (relativeBandSliceMap hX m s P) := by
  intro e P
  let w := (exists_edge_of_homMk_target (bandOverEdge hX m s)).choose
  have hw : homMk w = bandOverEdge hX m s :=
    (exists_edge_of_homMk_target (bandOverEdge hX m s)).choose_spec
  refine (heq_sliceMapOfEdge_of_crossingEdge (relativeBandEdgeOfEdge hX m s) e
    (relativeBandEdgeOfEdge_target hX m s) P w (relativeBandEdgeOfEdge_crossing hX m s).symm).trans ?_
  exact heq_of_eq (congrArg (P.factorOverEdge (f := e)) hw)

set_option maxHeartbeats 800000 in
private theorem isGroupPullbackHom_relativeBandEdgeOfEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    IsGroupPullbackHom hX (relativeBandOfGerbe hX m f_u) (relativeBandOfGerbe hX m g_u)
      (homMk (relativeBandEdgeOfEdge hX m s)) := by
  let sCart := relativeBandEdgeOfEdge hX m s
  let e := s.map (unbandedGerbesTarget X (m + 2))
  let hTgt := relativeBandEdgeOfEdge_target hX m s
  let P := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration e).some
  let P' : SlicePullback
      (SSet.const (relativeBandOfGerbe hX m f_u).base)
      (SSet.const (relativeBandOfGerbe hX m g_u).base)
      (SSet.yonedaEquiv.symm ((sCart.map (discreteArrowCartTarget X)).ofEq
        (relativeBandOfGerbe hX m f_u).discreteArrowCartTarget_arrowVertex
        (relativeBandOfGerbe hX m g_u).discreteArrowCartTarget_arrowVertex).edge) :=
    hTgt.symm ▸ P
  refine ⟨sCart, rfl, P', ?_⟩
  have hKey : ∀ (e' : Edge (relativeBandOfGerbe hX m f_u).base (relativeBandOfGerbe hX m g_u).base)
      (he' : e' = e)
      (P0 : SlicePullback (SSet.const _) (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
      (hP0 : P0 = he'.symm ▸ P)
      (w1 : Edge ((ArrowsOver.ofSource e').app (op ⦋0⦌) (relativeBandOfGerbe hX m f_u).sliceVertex)
        ((ArrowsOver.ofTarget e').app (op ⦋0⦌) (relativeBandOfGerbe hX m g_u).sliceVertex))
      (hw1 : (w1.map (ArrowsOver.toArrow e')).edge = (sCart.map (discreteArrowCartIncl X)).edge),
      letI := sliceHomotopyCart hX (relativeBandOfGerbe hX m f_u).base
      letI := sliceHomotopyCart hX (relativeBandOfGerbe hX m g_u).base
      letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P0.functor) :=
        preservesFiniteProducts_slicePullbackFunctor hX P0
      letI : (SSet.mapHomotopyCategory P0.functor).Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts _
      letI := (relativeBandOfGerbe hX m f_u).sliceGrpObj
      letI := (relativeBandOfGerbe hX m g_u).sliceGrpObj
      letI : MonObj (HomotopyCategory.mk (P0.functor.app (op ⦋0⦌)
          (relativeBandOfGerbe hX m g_u).sliceVertex)) :=
        (SSet.mapHomotopyCategory P0.functor).monObjObj
          (HomotopyCategory.mk (relativeBandOfGerbe hX m g_u).sliceVertex)
      IsMonHom (P0.factorOverEdge (homMk w1)) := by
    intro e' he' P0 hP0 w1 hw1
    subst he'
    dsimp only at hP0 ⊢
    subst hP0
    let : CartesianMonoidalCategory (sliceAt X (relativeBandOfGerbe hX m f_u).base).HomotopyCategory :=
      sliceHomotopyCart hX (relativeBandOfGerbe hX m f_u).base
    let : CartesianMonoidalCategory (sliceAt X (relativeBandOfGerbe hX m g_u).base).HomotopyCategory :=
      sliceHomotopyCart hX (relativeBandOfGerbe hX m g_u).base
    let : CartesianMonoidalCategory
        (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).HomotopyCategory :=
      sliceHomotopyCart hX ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)
    let : CartesianMonoidalCategory
        (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u)).HomotopyCategory :=
      sliceHomotopyCart hX ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u)
    have : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX P
    let : (SSet.mapHomotopyCategory P.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    have hEq : P.factorOverEdge (homMk w1) = P.factorOverEdge (bandOverEdge hX m s) :=
      factorOverEdge_of_relativeBandEdge_lift hX m s P w1 hw1
    exact @isMonHom_of_eq _ _ (sliceHomotopyCart hX (relativeBandOfGerbe hX m f_u).base).toMonoidalCategory _ _
      (relativeBandOfGerbe hX m f_u).sliceGrpObj.toMonObj
      (@Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P.functor) _
        (HomotopyCategory.mk (relativeBandOfGerbe hX m g_u).sliceVertex)
        (relativeBandOfGerbe hX m g_u).sliceGrpObj.toMonObj)
      _ _ hEq.symm (isMonHom_bandOverEdge_factorOverEdge hX m s P)
  exact hKey _ hTgt P' rfl (liftEdgeToArrowsOver sCart) (liftEdgeToArrowsOver_map_toArrow sCart)

/-- Canonical morphism `relativeBandOfGerbe hX m f_u ⟶ relativeBandOfGerbe hX m g_u` in `Band(X)`
induced by an edge `s : Edge f_u g_u` of `Gerb_{m+2}(X)`. -/
def relativeBandMapOfEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    relativeBandOfGerbe hX m f_u ⟶ relativeBandOfGerbe hX m g_u :=
  ⟨homMk (relativeBandEdgeOfEdge hX m s), isGroupPullbackHom_relativeBandEdgeOfEdge hX m s⟩


/-- The base projection sends a relative band to its base vertex. -/
theorem relativeBandToBase_obj {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} (A : RelativeBand hX) :
    (relativeBandToBase hX).obj A = HomotopyCategory.mk A.base := by
  unfold relativeBandToBase
  rfl

/-- On each gerbe square the relative band map lies over the original base edge. -/
@[simp]
theorem relativeBandToBase_map_relativeBandMapOfEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    (relativeBandToBase hX).map (relativeBandMapOfEdge hX m s) =
      eqToHom (relativeBandToBase_obj (relativeBandOfGerbe hX m f)) ≫
        homMk (s.map (unbandedGerbesTarget X (m + 2))) ≫
        eqToHom (relativeBandToBase_obj (relativeBandOfGerbe hX m g)).symm := by
  change _ = (𝟙 _) ≫ homMk (s.map (unbandedGerbesTarget X (m + 2))) ≫ (𝟙 _)
  rw [Category.id_comp, Category.comp_id]
  calc
    _ = homMk (((relativeBandEdgeOfEdge hX m s).map (discreteArrowCartTarget X)).ofEq
        (relativeBandOfGerbe hX m f).discreteArrowCartTarget_arrowVertex
        (relativeBandOfGerbe hX m g).discreteArrowCartTarget_arrowVertex) := by
      change eqToHom (relativeBandOfGerbe hX m f).mapTarget_obj_arrowVertex.symm ≫
        homotopyCategoryMap (discreteArrowCartTarget X) (homMk (relativeBandEdgeOfEdge hX m s)) ≫
          eqToHom (relativeBandOfGerbe hX m g).mapTarget_obj_arrowVertex = _
      let t := discreteArrowCartTarget X
      let w := relativeBandEdgeOfEdge hX m s
      have hw : homotopyCategoryMap t (homMk w) = homMk (w.map t) :=
        homotopyCategoryMap_homMk t w
      exact (congrArg (fun u ↦ eqToHom (relativeBandOfGerbe hX m f).mapTarget_obj_arrowVertex.symm ≫
        u ≫ eqToHom (relativeBandOfGerbe hX m g).mapTarget_obj_arrowVertex) hw).trans
        (homMk_ofEq_aux (w.map t) _ _).symm
    _ = _ := congrArg homMk (relativeBandEdgeOfEdge_target hX m s)


theorem relativeBandMapOfEdge_id {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    relativeBandMapOfEdge hX m (Edge.id f_u) = 𝟙 (relativeBandOfGerbe hX m f_u) := by
  let : (discreteArrowCart X).Quasicategory := quasicategory_discreteArrowCart hX
  apply RelativeBand.Hom.ext
  change homMk (relativeBandEdgeOfEdge hX m (Edge.id f_u)) = 𝟙 _
  rw [← HomotopyCategory.homMk_id]
  apply homMk_eq_of_map_discreteArrowCartIncl_eq hX
  rw [relativeBandEdgeOfEdge_map_incl, arrowMap_bandOverEdge_id, Edge.map_id,
    HomotopyCategory.homMk_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem relativeBandMapOfEdge_comp {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f₀ f₁ f₂ : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    {s₁ : Edge f₀ f₁} {s₂ : Edge f₁ f₂} {s₁₂ : Edge f₀ f₂}
    (α : Edge.CompStruct s₁ s₂ s₁₂) :
    relativeBandMapOfEdge hX m s₁ ≫ relativeBandMapOfEdge hX m s₂ =
      relativeBandMapOfEdge hX m s₁₂ := by
  let : (discreteArrowCart X).Quasicategory := quasicategory_discreteArrowCart hX
  apply RelativeBand.Hom.ext
  change homMk (relativeBandEdgeOfEdge hX m s₁) ≫ homMk (relativeBandEdgeOfEdge hX m s₂) =
    homMk (relativeBandEdgeOfEdge hX m s₁₂)
  obtain ⟨sComp, hsComp⟩ := exists_edge_of_homMk_target
    (homMk (relativeBandEdgeOfEdge hX m s₁) ≫ homMk (relativeBandEdgeOfEdge hX m s₂))
  rw [← hsComp]
  apply homMk_eq_of_map_discreteArrowCartIncl_eq hX
  rw [← homotopyCategoryMap_homMk, hsComp, homotopyCategoryMap_comp,
    homotopyCategoryMap_homMk, homotopyCategoryMap_homMk,
    relativeBandEdgeOfEdge_map_incl, relativeBandEdgeOfEdge_map_incl,
    relativeBandEdgeOfEdge_map_incl]
  let αBase := α.map (unbandedGerbesTarget X (m + 2))
  have hlaw := congrArg (homotopyCategoryMap (ArrowsOverTriangle.toArrow αBase))
    (bandOverEdge_comp hX m α)
  rw [homotopyCategoryMap_comp] at hlaw
  rw [← ArrowsOverTriangle.toArrow_map₀₁ αBase, ← ArrowsOverTriangle.toArrow_map₁₂ αBase,
    ← ArrowsOverTriangle.toArrow_map₀₂ αBase]
  have hCast {a b c a' b' c' : ((ihom (Δ[1] : SSet.{u + 1})).obj X).HomotopyCategory}
      (ha : a = a') (hb : b = b') (hc : c = c')
      (f : a' ⟶ b') (g : b' ⟶ c') (h : a' ⟶ c') (hfg : f ≫ g = h) :
      (eqToHom ha ≫ f ≫ eqToHom hb.symm) ≫ (eqToHom hb ≫ g ≫ eqToHom hc.symm) =
        eqToHom ha ≫ h ≫ eqToHom hc.symm := by
    subst ha hb hc; simpa using hfg
  have hV₀ : (discreteArrowCartIncl X).app (op ⦋0⦌) (relativeBandOfGerbe hX m f₀).arrowVertex =
      (ArrowsOverTriangle.toArrow αBase).app (op ⦋0⦌)
        ((ArrowsOverTriangle.ofVertex₀ αBase).app (op ⦋0⦌) (gerbeBandDescentData hX m f₀).band.sliceVertex) :=
    (RelativeBand.discreteArrowCartIncl_arrowVertex _).trans
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofVertex₀_toArrow αBase) (op ⦋0⦌)) _).symm
  have hV₁ : (discreteArrowCartIncl X).app (op ⦋0⦌) (relativeBandOfGerbe hX m f₁).arrowVertex =
      (ArrowsOverTriangle.toArrow αBase).app (op ⦋0⦌)
        ((ArrowsOverTriangle.ofVertex₁ αBase).app (op ⦋0⦌) (gerbeBandDescentData hX m f₁).band.sliceVertex) :=
    (RelativeBand.discreteArrowCartIncl_arrowVertex _).trans
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofVertex₁_toArrow αBase) (op ⦋0⦌)) _).symm
  have hV₂ : (discreteArrowCartIncl X).app (op ⦋0⦌) (relativeBandOfGerbe hX m f₂).arrowVertex =
      (ArrowsOverTriangle.toArrow αBase).app (op ⦋0⦌)
        ((ArrowsOverTriangle.ofVertex₂ αBase).app (op ⦋0⦌) (gerbeBandDescentData hX m f₂).band.sliceVertex) :=
    (RelativeBand.discreteArrowCartIncl_arrowVertex _).trans
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofVertex₂_toArrow αBase) (op ⦋0⦌)) _).symm
  exact hCast (congrArg HomotopyCategory.mk hV₀) (congrArg HomotopyCategory.mk hV₁)
    (congrArg HomotopyCategory.mk hV₂) _ _ _ hlaw

/-- Canonical homotopy-category functor `h(Gerb_{m+2}(X)) ⥤ Band(X)` (HTT Notation 7.2.2.22). -/
@[expose] def relativeBandHomotopyFunctor {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) :
    (unbandedGerbes X (m + 2) : SSet.{u + 1}).HomotopyCategory ⥤ RelativeBand hX :=
  SSet.Truncated.HomotopyCategory.lift
    (V := (SSet.truncation 2).obj (unbandedGerbes X (m + 2) : SSet.{u + 1}))
    (relativeBandOfGerbe hX m)
    (fun e ↦ relativeBandMapOfEdge hX m (Edge.ofTruncated e))
    (fun f_u ↦ relativeBandMapOfEdge_id hX m f_u)
    (fun c ↦ relativeBandMapOfEdge_comp hX m (Edge.CompStruct.ofTruncated c))

@[simp]
theorem relativeBandHomotopyFunctor_obj {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f_u) =
      relativeBandOfGerbe hX m f_u := rfl

@[simp]
theorem relativeBandHomotopyFunctor_map {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    (relativeBandHomotopyFunctor hX m).map (homMk s) = relativeBandMapOfEdge hX m s := by
  dsimp only [relativeBandHomotopyFunctor]
  exact SSet.Truncated.HomotopyCategory.lift_map_homMk
    (V := (SSet.truncation 2).obj (unbandedGerbes X (m + 2) : SSet.{u + 1}))
    (relativeBandOfGerbe hX m)
    (fun e ↦ relativeBandMapOfEdge hX m (Edge.ofTruncated e))
    (fun f_u ↦ relativeBandMapOfEdge_id hX m f_u)
    (fun c ↦ relativeBandMapOfEdge_comp hX m (Edge.CompStruct.ofTruncated c))
    s.toTruncated

set_option backward.isDefEq.respectTransparency false in
/-- **Canonical relative band functor `χ : Gerb_{m+2}(X) ⟶ N(Band(X))`**
(HTT Notation 7.2.2.22 & Lemma 7.2.2.25), obtained by adjunction from `relativeBandHomotopyFunctor`. -/
def relativeBandFunctor {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) :
    (unbandedGerbes X (m + 2) : SSet.{u + 1}) ⟶ nerve (RelativeBand hX) :=
  ((SSet.coskAdj 2).homEquiv (unbandedGerbes X (m + 2) : SSet.{u + 1})
      ((SSet.truncation 2).obj (nerve (RelativeBand hX)))
      (SSet.Truncated.HomotopyCategory.functorEquiv (relativeBandHomotopyFunctor hX m))) ≫
    (Nerve.cosk₂Iso.app (Cat.of (RelativeBand hX))).inv

set_option backward.isDefEq.respectTransparency false in
/-- `functorOfMapToNerve` recovers `relativeBandHomotopyFunctor` strictly on the nose. -/
theorem functorOfMapToNerve_relativeBandFunctor {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) :
    functorOfMapToNerve (relativeBandFunctor hX m) = relativeBandHomotopyFunctor hX m := by
  dsimp only [functorOfMapToNerve, relativeBandFunctor]
  rw [(SSet.truncation 2).map_comp]
  have hCounit : (SSet.truncation 2).map (Nerve.cosk₂Iso.app (Cat.of (RelativeBand hX))).inv =
      (SSet.coskAdj 2).counit.app ((SSet.truncation 2).obj (nerve (RelativeBand hX))) := by
    have hTri := (SSet.coskAdj 2).left_triangle_components (nerve (RelativeBand hX))
    have hHom : (Nerve.cosk₂Iso.app (Cat.of (RelativeBand hX))).hom =
        (SSet.coskAdj 2).unit.app (nerve (RelativeBand hX)) := rfl
    rw [← hHom] at hTri
    have h1 := congrArg ((SSet.truncation 2).map
      (Nerve.cosk₂Iso.app (Cat.of (RelativeBand hX))).inv ≫ ·) hTri
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp] at h1
    exact (Category.comp_id _).symm.trans h1.symm
  rw [hCounit]
  have hAdj := ((SSet.coskAdj 2).homEquiv_counit
    (X := (unbandedGerbes X (m + 2) : SSet.{u + 1}))
    (Y := (SSet.truncation 2).obj (nerve (RelativeBand hX)))
    (g := ((SSet.coskAdj 2).homEquiv _ _
      (SSet.Truncated.HomotopyCategory.functorEquiv (relativeBandHomotopyFunctor hX m))))).symm
  rw [Equiv.symm_apply_apply] at hAdj
  rw [hAdj]
  exact SSet.Truncated.HomotopyCategory.functorEquiv.left_inv (relativeBandHomotopyFunctor hX m)

/-- **The simplicial set `Gerb^A_{m+2}(X)` of `A`-banded `(m + 2)`-gerbes**
(HTT Notation 7.2.2.22 & Lemma 7.2.2.25), defined as the literal pullback
`Gerb_{m+2}(X) ×_{N(Band(X))} N(Band_A(X))` along `χ = relativeBandFunctor hX m` and
`φ = fixedBandForget hX ht A`. -/
abbrev bandedGerbes {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X))
    (m : ℕ) : SSet.{u + 1} :=
  bandedGerbesPullback (m + 2) (relativeBandFunctor hX m) (fixedBandForget hX ht A)

/-- The canonical target projection `Gerb^A_{m+2}(X) ⟶ X` is a right fibration
(HTT Remark 7.2.2.23). -/
theorem isRightFibration_bandedGerbes {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X))
    (m : ℕ) :
    IsRightFibration
      (bandedGerbesTarget (m + 2) (relativeBandFunctor hX m) (fixedBandForget hX ht A)) :=
  isRightFibration_bandedGerbesTarget hX (m + 2) (relativeBandFunctor hX m)
    (fixedBandForget hX ht A) (fiberedInGroupoids_fixedBandForget hX ht A)

end

end HigherToposTheory.RelativeBandFunctor
