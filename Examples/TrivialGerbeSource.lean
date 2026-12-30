module

import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeMappingSpace
import HigherToposTheory.Chapter7.AbelianSheafCohomology
import all Examples.EilenbergMacLaneObjects
import all HigherToposTheory.Chapter6.DiscretePresheaves
import Mathlib.Data.ZMod.Defs
import all HigherToposTheory.Chapter7.BandedGerbeLemma72225

/-! Trivial gerbes in degrees one and two with canonical Eilenberg–Mac Lane factor over `B(ℤ/2)`. -/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.BandedGerbeBaseChange HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeLemma72225 HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.LowDegreeNonabelianCohomologyDim HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.BandedGerbeArrowInvariance HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.BandedGerbeLemma HigherToposTheory.UndercategoryMappingFiber
open HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.TrivialGerbeSource

noncomputable section

private instance : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
  isInfinityTopos_spaces.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

/-- Over the nonfinal space `B(ℤ/2)`, the canonical degree-two Eilenberg–Mac Lane factor has a
section and the specified product projection gives a vertex of the unbanded gerbe classifier. -/
theorem exists_trivialGerbe_over_B2
    (A : CommGrp (discreteObjectsCategory spaces.{0})) :
    ∃ (f : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌)
      (hS : (unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) f = xB2),
      Nonempty (Edge (overcategoryVertex (Edge.id xB2))
        (hS ▸ unbandedGerbeSliceVertex f : (sliceAt spaces.{0} xB2) _⦋0⦌)) ∧
      ¬ IsFinal spaces.{0} ((unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) f) := by
  let hX := isInfinityTopos_spaces.{0}
  let p := abelianEMObject hX 2 A
  let e := arrowVertexEdge p.val
  obtain ⟨ht, htr, hconn⟩ := (isEilenbergMacLaneObject_iff).1
    (isEilenbergMacLaneObject_abelianEMObject hX 2 A)
  obtain ⟨π, hπ, -⟩ := hX.exists_geometricMorphism_slice xB2
  obtain ⟨q, hq, hlim, p₁, p₂, h₁, h₂⟩ :=
    exists_binaryProductCone hX xB2 (abelianEMTarget hX 2 A)
  obtain ⟨s, _, f, hS, -, hs, -⟩ :=
    exists_trivialGerbeProductSource hX e ht ⟨htr, hconn⟩ π hπ hq hlim h₁ h₂
  exact ⟨f, hS, ⟨s.ofEq rfl hs.symm⟩, hS.symm ▸ not_isFinal_xB2⟩

private def twoCoefficients : CommGrp (discreteObjectsCategory spaces.{0}) :=
  letI : discreteSpacesπ₀.{0}.inv.Braided := .ofChosenFiniteProducts _
  discreteSpacesπ₀.{0}.inv.mapCommGrp.obj
    (CommGrpTypeEquivalenceCommGrp.inverse.obj (CommGrpCat.of (Multiplicative (ZMod 2))))

/-- The actual source for the discrete coefficient ℤ/2 over the nonfinal base `B(ℤ/2)`. -/
theorem exists_trivialTwoGerbe_over_B2 :
    ∃ (f : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌)
      (hS : (unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) f = xB2),
      Nonempty (Edge (overcategoryVertex (Edge.id xB2))
        (hS ▸ unbandedGerbeSliceVertex f : (sliceAt spaces.{0} xB2) _⦋0⦌)) ∧
      ¬ IsFinal spaces.{0} ((unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) f) := by
  let hX := isInfinityTopos_spaces.{0}
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory hX
  let p := abelianEMObject hX 2 twoCoefficients
  obtain ⟨piK⟩ := nonempty_sphereHomotopyGroupData hX 1 (abelianEMTarget hX 2 twoCoefficients)
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration (arrowVertexEdge p.val)
  let A := HomotopyCategory.objEquiv twoCoefficients.X
  obtain ⟨_, _⟩ := exists_pointedFibreIso_abelianEMObject hX 0 A twoCoefficients (Iso.refl _) piK P
  exact exists_trivialGerbe_over_B2 twoCoefficients

/-- The literal degree-two product over `B(ℤ/2)` has the pointed sphere fibre of the
transported discrete ℤ/2, including the group law. -/
theorem exists_trivialTwoGerbeProductBanding_over_B2 :
    let hX := isInfinityTopos_spaces.{0}
    letI : (sliceAt spaces.{0} xB2).Quasicategory := quasicategory_simplicialOvercategory _
    letI := sliceHomotopyCart hX xB2
    letI := discSliceCart hX xB2
    letI := discSliceBraided hX xB2
    ∃ (π : GeometricMorphism.{0, 1} (sliceAt spaces.{0} xB2) spaces.{0})
      (A_S : (truncatedObjects 0 (sliceAt spaces.{0} xB2) : SSet.{1}) _⦋0⦌)
      (eG : (commGrpInverseImage π twoCoefficients).X ≅ HomotopyCategory.mk A_S)
      (f : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌)
      (hS : (unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) f = xB2)
      (α : ArrowShape.{1} ⟶ sliceAt spaces.{0} xB2)
      (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id xB2))),
      (hS ▸ unbandedGerbeSliceVertex f : (sliceAt spaces.{0} xB2) _⦋0⦌) =
        SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ α) ∧
      Nonempty (PointedSphereFibre π.sourceTopos 1 (edgeOfArrowShape α)
        (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id xB2)
        (grpObjOfDiscreteIso π.sourceTopos A_S (commGrpInverseImage π twoCoefficients).toGrp eG)) := by
  intro hX
  let : (sliceAt spaces.{0} xB2).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX xB2
  let := discSliceCart hX xB2
  let := discSliceBraided hX xB2
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory hX
  let A := HomotopyCategory.objEquiv twoCoefficients.X
  let eA : twoCoefficients.X ≅ HomotopyCategory.mk A := Iso.refl _
  obtain ⟨π, adjπ, -⟩ := hX.exists_geometricMorphism_slice xB2
  obtain ⟨qS, hqS, hlimS, _, _, hS₁, hS₂⟩ := exists_binaryProductCone hX xB2 A.val
  let A_S := constantSliceTruncatedVertex π adjπ A hqS hlimS hS₁ hS₂
  have hAS := constantSliceTruncatedVertex_val π adjπ A hqS hlimS hS₁ hS₂
  obtain ⟨qK, hqK, hlimK, _, _, hK₁, hK₂⟩ :=
    exists_binaryProductCone hX xB2 (abelianEMTarget hX 2 twoCoefficients)
  obtain ⟨f, hS, α, hα₀, -, hf, -, D⟩ :=
    exists_trivialGerbeProductBanding hX 0 xB2 A twoCoefficients eA π adjπ hqS hlimS hS₁ hS₂ A_S hAS
      hqK hlimK hK₁ hK₂
  exact ⟨π, A_S, _, f, hS, α, hα₀, hf, D⟩

/-- The literal degree-one product over `B(ℤ/2)` has the pointed sphere fibre of the
transported discrete ℤ/2, including the group law. -/
theorem exists_trivialOneGerbeProductBanding_over_B2 :
    let hX := isInfinityTopos_spaces.{0}
    letI : (sliceAt spaces.{0} xB2).Quasicategory := quasicategory_simplicialOvercategory _
    letI := sliceHomotopyCart hX xB2
    letI := discSliceCart hX xB2
    letI := discSliceBraided hX xB2
    ∃ (π : GeometricMorphism.{0, 1} (sliceAt spaces.{0} xB2) spaces.{0})
      (A_S : (truncatedObjects 0 (sliceAt spaces.{0} xB2) : SSet.{1}) _⦋0⦌)
      (eG : (commGrpInverseImage π twoCoefficients).X ≅ HomotopyCategory.mk A_S)
      (f : (unbandedGerbes spaces.{0} 1 : SSet.{1}) _⦋0⦌)
      (hS : (unbandedGerbesTarget spaces.{0} 1).app (op ⦋0⦌) f = xB2)
      (α : ArrowShape.{1} ⟶ sliceAt spaces.{0} xB2)
      (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id xB2))),
      (hS ▸ unbandedGerbeSliceVertex f : (sliceAt spaces.{0} xB2) _⦋0⦌) =
        SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ α) ∧
      (unbandedGerbesIncl spaces.{0} 1).app (op ⦋0⦌) f =
        SSet.yonedaEquiv (targetPoint ≫ sectionArrow α) ∧
      Nonempty (PointedSphereFibre π.sourceTopos 0 (edgeOfArrowShape α)
        (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id xB2)
        (grpObjOfDiscreteIso π.sourceTopos A_S (commGrpInverseImage π twoCoefficients).toGrp eG)) := by
  intro hX
  let : (sliceAt spaces.{0} xB2).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX xB2
  let := discSliceCart hX xB2
  let := discSliceBraided hX xB2
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory hX
  let A := HomotopyCategory.objEquiv twoCoefficients.X
  let eA : twoCoefficients.X ≅ HomotopyCategory.mk A := Iso.refl _
  obtain ⟨π, adjπ, -⟩ := hX.exists_geometricMorphism_slice xB2
  obtain ⟨qS, hqS, hlimS, _, _, hS₁, hS₂⟩ := exists_binaryProductCone hX xB2 A.val
  let A_S := constantSliceTruncatedVertex π adjπ A hqS hlimS hS₁ hS₂
  have hAS := constantSliceTruncatedVertex_val π adjπ A hqS hlimS hS₁ hS₂
  obtain ⟨qK, hqK, hlimK, _, _, hK₁, hK₂⟩ :=
    exists_binaryProductCone hX xB2 (abelianEMTarget hX 1 twoCoefficients)
  obtain ⟨f, hS, α, hα₀, -, hf, ha, D, -⟩ :=
    exists_trivialGerbeProductBanding_succ hX 0 xB2 A twoCoefficients eA π adjπ hqS hlimS hS₁ hS₂ A_S hAS
      hqK hlimK hK₁ hK₂
  exact ⟨π, A_S, _, f, hS, α, hα₀, hf, ha, D⟩

section MarkedComparison

local instance : HasFiniteProducts spaces.{0}.HomotopyCategory :=
  ToposCohomologyGroups.hasFiniteProducts_homotopyCategory isInfinityTopos_spaces

-- Read back the target mark and both faces of the comparison homotopy over the moving base.
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
example (g₀ : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌) :
    let hX := isInfinityTopos_spaces.{0}
    let Y := (unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) g₀
    let g_slice := unbandedGerbeSliceVertex g₀
    letI := sliceHomotopyCart hX Y

    let A_comm := twoCoefficients
    let A := HomotopyCategory.objEquiv A_comm.X
    let U_A_iso : A_comm.X ≅ HomotopyCategory.mk A := Iso.refl _
    ∀
    {qY : simplicialJoin (Δ[0] : SSet.{1}) (twoPoints : SSet.{1}) ⟶ spaces.{0}}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ qY)
    (A_Y : (truncatedObjects 0 (sliceAt spaces.{0} Y) : SSet.{1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    {qgY : simplicialJoin (Δ[0] : SSet.{1}) (twoPoints : SSet.{1}) ⟶ sliceAt spaces.{0} Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg :
      letI : (sliceAt spaces.{0} Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) 1
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂),
    let χ := relativeBandFunctor hX 0
    let c₀ := finalBandObject hX isFinal_pt A_comm
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    ¬ IsFinal spaces.{0} xB2 ∧
    ∃ (α : ArrowShape.{1} ⟶ sliceAt spaces.{0} xB2)
      (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id xB2)))
      (f_A g_A : (bandedGerbesPullback 2 χ (Over.forget c₀)) _⦋0⦌)
      (hf_A : (bandedGerbesIncl 2 χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
        SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
      (hg_A : (bandedGerbesIncl 2 χ (Over.forget c₀)).app (op ⦋0⦌) g_A = g)
      (ν : (relativeBandHomotopyFunctor hX 0).obj (HomotopyCategory.mk g₀) ⟶ c₀)
      (Q : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
        HomotopyCategory.mk g) → Prop),
    letI : (sliceAt spaces.{0} Y).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
    let D_g := gerbeBandDescentData hX 0 g₀
    let β := (D_g.markingOfBanding hqgY hlimgY hgY₁ hgY₂ bandg).hom ≫ eqToHom (congrArg HomotopyCategory.mk hAY)
    let ν' := eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk g₀))
      (functorOfMapToNerve_relativeBandFunctor hX 0)) ≫ ν
    let q := arrowMappingAmbientToLeftMapping α g ≫ (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let P := fun c : π₀ (arrowMappingAmbient α g) ↦
      isBandedPullbackSquareComponent 2 χ (Over.forget c₀) f_A g_A (mapπ₀ q c)
    let comparison := bandedGerbesMappingSummandComparison hX 2 χ (Over.forget c₀) f_A g_A q
    let evaluation := (LeanFormalizations.Quasicategories.componentSubcomplex P).ι ≫
      arrowPrecompositionMap α g ≫ arrowMappingBaseToSourceMapping α hα₀ g
    (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A = g₀ ∧
    ((pullback.snd χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A).obj 0 = Over.mk ν' ∧
    (fixedBandMarkCoefficientMap hX isFinal_pt A_comm U_A_iso ν =
      homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const Y)) β ≫
        (eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πY₁)) ≫
          HomotopyCategory.homMk πY₂)) ∧
    (∀ c, (P c → compositionSummandOfHomPred (sectionArrow α) g Q c) ∧
      (compositionSummandOfHomPred (sectionArrow α) g Q c → P c)) ∧
    ∃ (e : leftMappingSpace f_A g_A ⟶ leftMappingSpace xB2 ((arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) g))
      (H : SSet.Homotopy (comparison ≫ e) evaluation),
      SSet.ι₀ ≫ H.h = comparison ≫ e ∧ SSet.ι₁ ≫ H.h = evaluation ∧ HasSimplicialHomotopyInverse e := by
  intro hX Y g_slice A_comm A U_A_iso qY hqY hlimY πY₁ πY₂ hY₁ hY₂ A_Y hAY qgY hqgY hlimgY
    πgY₁ πgY₂ hgY₁ hgY₂ bandg χ c₀ g
  obtain ⟨qK, hqK, hlimK, _, _, h₁, h₂⟩ :=
    exists_binaryProductCone hX xB2 (abelianEMTarget hX 2 A_comm)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, α, hα₀, _, _, _, _, _, _, _, _, _, _,
    f_A, g_A, hf_A, hg_A, ν, hFst, hMark, hν, hP, _, _, e, he, ⟨H⟩⟩ :=
    exists_relativeBandMappingSpaceComparison_trivialProduct_withMarking hX 0 isFinal_pt xB2 g₀ A A_comm
      U_A_iso hqY hlimY hY₁ hY₂ A_Y hAY hqK hlimK h₁ h₂ hqgY hlimgY hgY₁ hgY₂ bandg
  exact ⟨not_isFinal_xB2, α, hα₀, f_A, g_A, hf_A, hg_A, ν, _, hFst, hMark, hν,
    fun c ↦ ⟨(hP c).mp, (hP c).mpr⟩, e, H, H.h₀, H.h₁, he⟩

-- On the nonfinal base, read back the literal product projection, the specified circle
-- mark and the two faces of the section homotopy from the same comparison.
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem witness_trivialOneGerbeComparison_over_B2 (g₀ : (unbandedGerbes spaces.{0} 1 : SSet.{1}) _⦋0⦌) :
    let hX := isInfinityTopos_spaces.{0}
    let Y := (unbandedGerbesTarget spaces.{0} 1).app (op ⦋0⦌) g₀
    let g_slice := unbandedGerbeSliceVertex g₀
    letI := sliceHomotopyCart hX Y

    let A_comm := twoCoefficients
    let A := HomotopyCategory.objEquiv A_comm.X
    let U_A_iso : A_comm.X ≅ HomotopyCategory.mk A := Iso.refl _
    ∀
    {qY : simplicialJoin (Δ[0] : SSet.{1}) (twoPoints : SSet.{1}) ⟶ spaces.{0}}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ qY)
    (A_Y : (truncatedObjects 0 (sliceAt spaces.{0} Y) : SSet.{1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    {qgY : simplicialJoin (Δ[0] : SSet.{1}) (twoPoints : SSet.{1}) ⟶ sliceAt spaces.{0} Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg :
      letI : (sliceAt spaces.{0} Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) 0
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂),
    let χ := relativeCircleMarkingClassifier hX
    let c₀ := HomotopyCategory.mk A.val
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    ¬ IsFinal spaces.{0} xB2 ∧
    ∃ (qK : simplicialJoin (Δ[0] : SSet.{1}) twoPoints ⟶ spaces.{0})
      (p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qK)) xB2)
      (α : ArrowShape.{1} ⟶ sliceAt spaces.{0} xB2)
      (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id xB2)))
      (f_A g_A : (bandedGerbesPullback 1 χ (Over.forget c₀)) _⦋0⦌)
      (hf_A : (bandedGerbesIncl 1 χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
        SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
      (hg_A : (bandedGerbesIncl 1 χ (Over.forget c₀)).app (op ⦋0⦌) g_A = g)
      (hg₀ : (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A = g₀)
      (Q : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
        HomotopyCategory.mk g) → Prop),
    letI : (sliceAt spaces.{0} Y).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
    let proj := eqToHom (congrArg HomotopyCategory.mk (congrArg
      ((simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌)) hAY)) ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πY₁)) ≫
          HomotopyCategory.homMk πY₂
    let ν := circleMarkOfBanding hX g₀ A_Y hqgY hlimgY hgY₁ hgY₂ bandg proj
    let q := arrowMappingAmbientToLeftMapping α g ≫ (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let P := fun c : π₀ (arrowMappingAmbient α g) ↦
      isBandedPullbackSquareComponent 1 χ (Over.forget c₀) f_A g_A (mapπ₀ q c)
    let comparison := bandedGerbesMappingSummandComparison hX 1 χ (Over.forget c₀) f_A g_A q
    let evaluation := (LeanFormalizations.Quasicategories.componentSubcomplex P).ι ≫
      arrowPrecompositionMap α g ≫ arrowMappingBaseToSourceMapping α hα₀ g
    simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const xB2) (SSet.const (abelianEMTarget hX 1 A_comm)) ∧
    IsLimitDiagram qK ∧
    SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ qK ∧
    (bandedGerbesIncl 1 χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
      (overcategoryArrow (SSet.const xB2)).app (op ⦋0⦌) (overcategoryVertex p₁) ∧
    ((pullback.snd χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A).obj 0 =
      Over.mk (eqToHom (relativeCircleMarkingClassifier_obj hX g₀) ≫ ν) ∧
    eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) v)) hg₀.symm) ≫
      relativeCircleMarkOfVertex hX c₀ g_A = ν ∧
    (∀ c, (P c → compositionSummandOfHomPred (sectionArrow α) g Q c) ∧
      (compositionSummandOfHomPred (sectionArrow α) g Q c → P c)) ∧
    ∃ (e : leftMappingSpace f_A g_A ⟶ leftMappingSpace xB2 ((arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) g))
      (H : SSet.Homotopy (comparison ≫ e) evaluation),
      SSet.ι₀ ≫ H.h = comparison ≫ e ∧ SSet.ι₁ ≫ H.h = evaluation ∧ HasSimplicialHomotopyInverse e := by
  intro hX Y g_slice A_comm A U_A_iso qY hqY hlimY πY₁ πY₂ hY₁ hY₂ A_Y hAY qgY hqgY hlimgY
    πgY₁ πgY₂ hgY₁ hgY₂ bandg χ c₀ g
  obtain ⟨qK, hqK, hlimK, p₁, _, h₁, h₂⟩ :=
    exists_binaryProductCone hX xB2 (abelianEMTarget hX 1 A_comm)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, α, hα₀, hα₁, _, _, _, _, _, _, _, _, _, _,
    f_A, g_A, hf_A, hg_A, hFst, hMark, hν, hP, _, _, e, he, ⟨H⟩⟩ :=
    exists_relativeCircleMappingSpaceComparison_trivialProduct hX xB2 g₀ A A_comm
      U_A_iso hqY hlimY hY₁ hY₂ A_Y hAY hqK hlimK h₁ h₂ hqgY hlimgY hgY₁ hgY₂ bandg
  refine ⟨not_isFinal_xB2, qK, p₁, α, hα₀, f_A, g_A, hf_A, hg_A, hFst, _, hqK, hlimK, h₁,
    ?_, hMark, hν,
    fun c ↦ ⟨(hP c).mp, (hP c).mpr⟩, e, H, H.h₀, H.h₁, he⟩
  rw [hf_A, sectionArrow, ← Category.assoc, hα₁, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both ends can be built from the discrete group ℤ/2. The source base is nonfinal
and the target is the trivial gerbe over a point. -/
theorem witness_trivialOneGerbeComparison_to_point :
    let hX := isInfinityTopos_spaces.{0}
    let A := HomotopyCategory.objEquiv twoCoefficients.X
    let χ := relativeCircleMarkingClassifier hX
    let ι := bandedGerbesIncl 1 χ (Over.forget (HomotopyCategory.mk A.val))
    ∃ (a b : (relativeCircleMarks hX (HomotopyCategory.mk A.val)) _⦋0⦌),
      (arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) (ι.app (op ⦋0⦌) a) = xB2 ∧
      ¬ IsFinal spaces.{0} xB2 ∧
      IsFinal spaces.{0} ((arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) (ι.app (op ⦋0⦌) b)) ∧
      ∃ e : leftMappingSpace a b ⟶ leftMappingSpace xB2
          ((arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) (ι.app (op ⦋0⦌) b)),
        HasSimplicialHomotopyInverse e := by
  intro hX A χ ι
  obtain ⟨Y, hY⟩ : ∃ Y, IsFinal spaces.{0} Y := ⟨_, isFinal_pt⟩
  let := discSliceCart hX Y
  let := discSliceBraided hX Y
  let eA : twoCoefficients.X ≅ HomotopyCategory.mk A := Iso.refl _
  obtain ⟨π, adjπ, -⟩ := hX.exists_geometricMorphism_slice Y
  obtain ⟨qY, hqY, hlimY, πY₁, πY₂, hY₁, hY₂⟩ := exists_binaryProductCone hX Y A.val
  let A_Y := constantSliceTruncatedVertex π adjπ A hqY hlimY hY₁ hY₂
  have hAY := constantSliceTruncatedVertex_val π adjπ A hqY hlimY hY₁ hY₂
  obtain ⟨qK, hqK, hlimK, _, _, h₁, h₂⟩ :=
    exists_binaryProductCone hX Y (abelianEMTarget hX 1 twoCoefficients)
  obtain ⟨g₀, hbase, β, hβ₀, -, hu, -, ⟨D⟩, -⟩ :=
    exists_trivialGerbeProductBanding_succ hX 0 Y A twoCoefficients eA π adjπ
      hqY hlimY hY₁ hY₂ A_Y hAY hqK hlimK h₁ h₂
  subst Y
  let Y := (unbandedGerbesTarget spaces.{0} 1).app (op ⦋0⦌) g₀
  let : (sliceAt spaces.{0} Y).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX Y
  let := grpObjOfDiscreteIso hX A twoCoefficients.toGrp eA
  let : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
  change unbandedGerbeSliceVertex g₀ = SSet.yonedaEquiv (targetPoint ≫ β) at hu
  obtain ⟨q, hq, hl, p, r, hp, hr⟩ :=
    exists_binaryProductCone π.sourceTopos (SSet.yonedaEquiv (targetPoint ≫ β)) A_Y.val
  let band := gerbeBandingCastGrp π.sourceTopos
    (grpObjOfDiscreteIso_constantSlice_eq hX π adjπ A twoCoefficients eA hqY hlimY hY₁ hY₂ A_Y hAY)
    (canonicalGerbeBandingOfPointIso π.sourceTopos 0
      (by rw [hβ₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id Y)
      (hu ▸ isGerbe_unbandedGerbeSliceVertex hX g₀) A_Y (commGrpInverseImage π twoCoefficients)
      (constantSliceDiscreteIso π adjπ A twoCoefficients eA hqY hlimY hY₁ hY₂ A_Y hAY)
      hq hl hp hr (edgeOfArrowShape β) D.sphere D.pullback D.iso D.isMonHom)
  have hq' : simplicialJoinInr _ _ ≫ q =
      coprod.desc (SSet.const (unbandedGerbeSliceVertex g₀)) (SSet.const A_Y.val) := by
    rw [hu]; exact hq
  obtain ⟨hn, _, _, _, _, a, b, _, hb, _, _, _, _, _, ha, _, _, _, e, _, _, _, he⟩ :=
    witness_trivialOneGerbeComparison_over_B2 g₀ hqY hlimY hY₁ hY₂ A_Y hAY
      hq' hl (πgY₁ := p.ofEq rfl hu.symm) (by exact hp) hr (band.castBase hu.symm hq')
  refine ⟨a, b, ?_, hn, ?_, ?_⟩
  · rw [ha]
    exact overcategoryArrow_app_arrowEndpoint_one _ _
  · rw [hb, overcategoryArrow_app_arrowEndpoint_one]
    exact hY
  · rw [hb]
    exact ⟨e, he⟩

end MarkedComparison

end

end HigherToposTheory.Examples.TrivialGerbeSource
