module

import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ColimitAscent
import HigherToposTheory.Chapter6.PreservedPullbackSquares
import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIso
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore

section
open CategoryTheory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

set_option backward.isDefEq.respectTransparency false

/-- In the representable test for Remark 6.3.5.26, it suffices to check one
Cartesian lift of each base edge. The lift may have a different source arrow. -/
private theorem isPullbackSquare_inducedLTopSquare_of_chosenChart
    {P Q : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Q P)
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hChart :
      let : P.Quasicategory := f.targetTopos.quasicategory
      let : Q.Quasicategory := f.sourceTopos.quasicategory
      let ShP : SSet.{u + 2} := largeSheaves.{u} P
      let ShQ : SSet.{u + 2} := largeSheaves.{u} Q
      let A := (ihom (Δ[1] : SSet.{u + 2})).obj ShP
      let C := (ihom (Δ[1] : SSet.{u + 2})).obj ShQ
      let p := arrowEndpoint ShP 1
      let Φ := (ihom (Δ[1] : SSet.{u + 2})).map (largeGeometricMorphism.{u} f).inverseImage
      let αP := α ≫ lTopSheafRestriction.{u} f.targetTopos
      ∀ (V : P _⦋0⦌) (w : A _⦋0⦌), w = SSet.functionSpaceVertexEquiv _ _ αP →
        ∀ (x : ShP _⦋0⦌), x.1 = printedYonedaVertex V →
        ∀ (g : Edge x (p.app (op ⦋0⦌) w)) {c : C _⦋0⦌}
          (eRight : Edge (Φ.app (op ⦋0⦌) w) c),
          eRight.edge = SSet.yonedaEquiv (curry (inducedLTopSquare.{u} f α)) →
          ∃ (v : A _⦋0⦌) (γ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w)
            (h : x = p.app (op ⦋0⦌) v),
            eqToHom (congrArg HomotopyCategory.mk h) ≫ (mapHomotopyCategory p).map γ = homMk g ∧
            IsCartesianHom p γ ∧
            IsCartesianHom (arrowEndpoint ShQ 1) ((mapHomotopyCategory Φ).map γ ≫ homMk eRight)) :
    IsPullbackSquare (inducedLTopSquare.{u} f α) := by
  apply isPullbackSquare_inducedLTopSquare_of_representable_baseChange f α
  let : P.Quasicategory := f.targetTopos.quasicategory
  let : Q.Quasicategory := f.sourceTopos.quasicategory
  let ShP : SSet.{u + 2} := largeSheaves.{u} P
  let ShQ : SSet.{u + 2} := largeSheaves.{u} Q
  let A := (ihom (Δ[1] : SSet.{u + 2})).obj ShP
  let C := (ihom (Δ[1] : SSet.{u + 2})).obj ShQ
  let p := arrowEndpoint ShP 1
  let Φ := (ihom (Δ[1] : SSet.{u + 2})).map (largeGeometricMorphism.{u} f).inverseImage
  let : A.Quasicategory := functorSimplicialSet_quasicategory _ ShP
  let : C.Quasicategory := functorSimplicialSet_quasicategory _ ShQ
  have : InnerFibration p := arrowTarget_innerFibration
  have : InnerFibration (arrowEndpoint ShQ 1) := arrowTarget_innerFibration
  intro _ _ _ _ _ V eP hpb ht hs a b c eTop eRight eQ heTop heRight hFactor
  let E := Edge.mk' (SSet.yonedaEquiv eP)
  have hE : SSet.yonedaEquiv.symm E.edge = eP := Equiv.symm_apply_apply _ _
  have hcart : IsCartesianHom p (homMk E) := by
    rw [isCartesianHom_homMk_iff, hE, isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    exact hpb
  -- Identify the supplied top edge with the image of E, including both endpoints.
  have he : eTop.edge = (E.map Φ).edge := by
    rw [heTop, SSet.yonedaEquiv_comp]
    rfl
  have ha := eTop.src_eq.symm.trans ((congrArg (C.δ 1) he).trans (E.map Φ).src_eq)
  have hb := eTop.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans (E.map Φ).tgt_eq)
  subst a b
  obtain rfl := Edge.ext he
  rw [← hE, E.δ_zero_yonedaEquiv_symm] at ht
  rw [← hE, ← Category.assoc, E.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply] at hs
  obtain ⟨v, γ, h, hg, hγ, hpush⟩ :=
    hChart V _ (SSet.yonedaEquiv.symm.injective ht) _ hs (E.map p) eRight heRight
  -- The comparison lies over the identity of the representable vertex.
  obtain ⟨φ, hφ, hbase⟩ :=
    hγ.exists_factorization (homMk E) (eqToHom (congrArg HomotopyCategory.mk h)) hg
  have hφc : IsCartesianHom p φ := by
    rw [← hγ.comp_iff, hφ]
    exact hcart
  have : IsIso φ := hφc.isIso (by rw [hbase]; infer_instance)
  have hQ : IsCartesianHom (arrowEndpoint ShQ 1) (homMk eQ) := by
    rw [hFactor]
    change IsCartesianHom _ ((mapHomotopyCategory Φ).map (homMk E) ≫ homMk eRight)
    rw [← hφ, Functor.map_comp, Category.assoc]
    exact hpush.comp_iff.2 (isCartesianHom_of_isIso inferInstance)
  rwa [isCartesianHom_homMk_iff, isCartesianEdge_arrowTarget_iff_isPullbackSquare] at hQ

end HigherToposTheory.EtaleRepresentableUniversal

end

section
open CategoryTheory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

set_option backward.isDefEq.respectTransparency false

/-- One actual Cartesian chart and its pushed image for each representable test. -/
private def ChosenChart26
    {P Q : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Q P)
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) : Prop :=
      let : P.Quasicategory := f.targetTopos.quasicategory
      let : Q.Quasicategory := f.sourceTopos.quasicategory
      let ShP : SSet.{u + 2} := largeSheaves.{u} P
      let ShQ : SSet.{u + 2} := largeSheaves.{u} Q
      let A := (ihom (Δ[1] : SSet.{u + 2})).obj ShP
      let C := (ihom (Δ[1] : SSet.{u + 2})).obj ShQ
      let p := arrowEndpoint ShP 1
      let Φ := (ihom (Δ[1] : SSet.{u + 2})).map (largeGeometricMorphism.{u} f).inverseImage
      let αP := α ≫ lTopSheafRestriction.{u} f.targetTopos
      ∀ (V : P _⦋0⦌) (w : A _⦋0⦌), w = SSet.functionSpaceVertexEquiv _ _ αP →
        ∀ (x : ShP _⦋0⦌), x.1 = printedYonedaVertex V →
        ∀ (g : Edge x (p.app (op ⦋0⦌) w)) {c : C _⦋0⦌}
          (eRight : Edge (Φ.app (op ⦋0⦌) w) c),
          eRight.edge = SSet.yonedaEquiv (curry (inducedLTopSquare.{u} f α)) →
          ∃ (v : A _⦋0⦌) (γ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w)
            (h : x = p.app (op ⦋0⦌) v),
            eqToHom (congrArg HomotopyCategory.mk h) ≫ (mapHomotopyCategory p).map γ = homMk g ∧
            IsCartesianHom p γ ∧
            IsCartesianHom (arrowEndpoint ShQ 1) ((mapHomotopyCategory Φ).map γ ≫ homMk eRight)

/-- Use only ordinary slice projections, with their specified adjunctions. -/
private def SliceCharts26 : Prop :=
  ∀ (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
      (π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1)) X.val.1),
    IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1))
      π.inverseImage →
    ∀ (P Q : SSet.{u + 1}) (f : GeometricMorphism.{u, u + 1} Q P),
      ChosenChart26 f
        (lTopRepresentableEdge (X := X) (Y := LTopStrict.of π.sourceTopos)
          (.of_geometricMorphism π))

private theorem universalOfSliceCharts (charts : SliceCharts26.{u})
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    IsUniversalLTopSheafMorphism α :=
  isUniversalLTopSheafMorphism_of_isRepresentableByEtaleMorphism_of_slice
    (fun X U π hπ ↦ (isUniversalLTopSheafMorphism_iff _).2 fun P Q f ↦
      isPullbackSquare_inducedLTopSquare_of_chosenChart f _ (charts X U π hπ P Q f)) hα

private theorem bothOfSliceCharts (charts : SliceCharts26.{u})
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    IsUniversalLTopSheafMorphism α ∧
    ∀ (Z : LTopStrict.{u}) (y : (spaces.vertexEquiv _).obj _⦋0⦌),
      HasEssentiallySmallFiberAt
        (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv
          (α ≫ lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})))).hom y :=
  ⟨universalOfSliceCharts charts hα, hasEssentiallySmallFiberAt_of_isRepresentableByEtaleMorphism hα⟩

end HigherToposTheory.EtaleRepresentableUniversal

end

section
open CategoryTheory MonoidalCategory MonoidalClosed SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

variable {P Q : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Q P)
  (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))

set_option quotPrecheck false
local notation "Rₚ" => lTopSheafRestriction f.targetTopos
local notation "Rᵩ" => lTopSheafRestriction f.sourceTopos
local notation "F" => (largeGeometricMorphism f).inverseImage
local notation "C" => (ihom (Δ[1] : SSet)).obj (largeSheaves Q : SSet)

/-- The simplex supplied to the representable base-change test in ColimitAscent
determines both endpoints and the class of the comparison at α. -/
private theorem comparison_eRight {b c : C _⦋0⦌} (eRight : (C).Edge b c)
    (hRight : eRight.edge = SSet.yonedaEquiv (curry (inducedLTopSquare f α))) :
    ∃ (hb : functorHomotopyObj (α ≫ Rₚ ≫ F) = HomotopyCategory.mk b)
      (hc : HomotopyCategory.mk c = functorHomotopyObj (α ≫ Rᵩ)),
      eqToHom hb ≫ homMk eRight ≫ eqToHom hc =
        natTransWhiskerLeft α rfl rfl (natTransHom (lTopBaseChangeComparisonHomotopy f)) := by
  let H : SSet.Homotopy (α ≫ Rₚ ≫ F) (α ≫ Rᵩ) :=
    { h := inducedLTopSquare f α
      h₀ := inducedLTopSquare_top f α
      h₁ := inducedLTopSquare_bottom f α
      rel := ((SSet.Subcomplex.isInitialBot (X := (Δ[1] : SSet.{u + 2}))).isInitialObj
        (tensorRight (Δ[1] : SSet.{u + 2}))).hom_ext _ _ }
  rw [natTransWhiskerLeft_natTransHom α rfl rfl _ H rfl]
  have he : eRight.edge = (natTransEdge H).edge := hRight
  refine ⟨congrArg HomotopyCategory.mk ((natTransEdge H).src_eq.symm.trans
    ((congrArg ((C).δ 1) he.symm).trans eRight.src_eq)),
    congrArg HomotopyCategory.mk (eRight.tgt_eq.symm.trans
      ((congrArg ((C).δ 0) he).trans (natTransEdge H).tgt_eq)), ?_⟩
  exact eqToHom_homMk_eqToHom eRight (natTransEdge H) he _ _

local notation "ψ" => (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda)
variable (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P)
  (chart : functorHomotopyObj (d ≫ etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u}) ⟶ functorHomotopyObj α)

/-- Push a selected chart past the actual comparison edge of ColimitAscent.
The arrow d and the chart may both vary. -/
private theorem chart_exchange {b c : C _⦋0⦌} (eRight : (C).Edge b c)
    (hRight : eRight.edge = SSet.yonedaEquiv (curry (inducedLTopSquare f α))) :
    ∃ (hb : functorHomotopyObj (α ≫ Rₚ ≫ F) = HomotopyCategory.mk b)
      (hc : HomotopyCategory.mk c = functorHomotopyObj (α ≫ Rᵩ)),
      natTransWhiskerRight (Rₚ ≫ F) rfl rfl chart ≫
        eqToHom hb ≫ homMk eRight ≫ eqToHom hc =
      natTransWhiskerLeft (d ≫ ψ) rfl rfl (natTransHom (lTopBaseChangeComparisonHomotopy f)) ≫
        natTransWhiskerRight Rᵩ rfl rfl chart := by
  obtain ⟨hb, hc, h⟩ := comparison_eRight f α eRight hRight
  refine ⟨hb, hc, ?_⟩
  rw [h]
  exact natTransWhisker_exchange rfl rfl rfl rfl chart
    (natTransHom (lTopBaseChangeComparisonHomotopy f))

/-- Push the tautological paste at d through the comparison. The same counit
realizes the comparison and gives the invertible representable unit. -/
private theorem taut_chart_paste [P.Quasicategory] [Q.Quasicategory]
    {b c : C _⦋0⦌} (eRight : (C).Edge b c)
    (hRight : eRight.edge = SSet.yonedaEquiv (curry (inducedLTopSquare f α))) :
    ∃ (ε : SSet.Homotopy (largeDirectImage f ≫ F) (𝟙 (largeSheaves.{u} Q : SSet.{u + 2})))
      (hb : functorHomotopyObj (α ≫ Rₚ ≫ F) = HomotopyCategory.mk b)
      (hc : HomotopyCategory.mk c = functorHomotopyObj (α ≫ Rᵩ)),
      IsIso (representableUnitAdjunct f ε) ∧
      natTransWhiskerRight F rfl rfl
        (natTransWhiskerLeft d rfl rfl (tautSliceNatTrans f.targetTopos) ≫
          natTransWhiskerRight Rₚ rfl rfl chart) ≫
        eqToHom hb ≫ homMk eRight ≫ eqToHom hc =
      natTransWhiskerLeft d rfl rfl
        (representableUnitAdjunct f ε ≫
          natTransWhiskerLeft ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) rfl rfl
            (tautSliceNatTrans f.sourceTopos) ≫
          natTransHom (etaleSliceComparisonSheafHomotopy f)) ≫
        natTransWhiskerRight Rᵩ rfl rfl chart := by
  obtain ⟨ε, hε, _, hBij⟩ := lTopBaseChangeComparison_adjunct f
  obtain ⟨hb, hc, hex⟩ := chart_exchange f α d chart eRight hRight
  refine ⟨ε, hb, hc, isIso_representableUnitAdjunct f ε hBij, ?_⟩
  let τ := tautSliceNatTrans f.targetTopos
  let θ := natTransHom (lTopBaseChangeComparisonHomotopy f)
  have hpush := natTransWhiskerRight_comp F rfl rfl rfl
    (natTransWhiskerLeft d rfl rfl τ) (natTransWhiskerRight Rₚ rfl rfl chart)
  have hchart := natTransWhiskerRight_comp_functor Rₚ F rfl rfl rfl rfl rfl rfl chart
  have hτ := natTransWhiskerRight_natTransWhiskerLeft d F rfl rfl rfl rfl rfl rfl rfl rfl τ
  have hθ := natTransWhiskerLeft_comp_functor d ψ rfl rfl rfl rfl rfl rfl θ
  have hbase := natTransWhiskerLeft_comp d rfl rfl rfl
    (natTransWhiskerRight F rfl rfl τ) (natTransWhiskerLeft ψ rfl rfl θ)
  have hp := hpush.trans (congrArg₂ (· ≫ ·) hτ hchart.symm)
  have ht := (congrArg₂ (· ≫ ·) (Eq.refl (natTransWhiskerRight F rfl rfl τ))
    (Eq.refl (natTransWhiskerLeft ψ rfl rfl θ))).trans (tautSlice_baseChange_eq f ε hε)
  have hq := hbase.symm.trans (congrArg (natTransWhiskerLeft d rfl rfl) ht)
  have hx := hex.trans (congrArg (· ≫ natTransWhiskerRight Rᵩ rfl rfl chart) hθ)
  refine (congrArg (· ≫ eqToHom hb ≫ homMk eRight ≫ eqToHom hc) hp).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg
    (natTransWhiskerLeft d rfl rfl (natTransWhiskerRight F rfl rfl τ) ≫ ·) hx).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ natTransWhiskerRight Rᵩ rfl rfl chart) hq)))

end HigherToposTheory.EtaleRepresentableUniversal

end

section
open CategoryTheory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

set_option backward.isDefEq.respectTransparency false

/-- Remove the endpoint identifications of a pushed chart. The intermediate
identifications cancel because the comparison starts at the mapped vertex. -/
private theorem cartesian_of_paste26 {E S : SSet.{u}} [E.Quasicategory] [S.Quasicategory]
    {p : E ⟶ S} [InnerFibration p] {a a' b b' c c' : E _⦋0⦌}
    (γ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) (e : E.Edge b c)
    (ha : HomotopyCategory.mk a' = HomotopyCategory.mk a)
    (ht : HomotopyCategory.mk b = HomotopyCategory.mk b')
    (hb : HomotopyCategory.mk b' = HomotopyCategory.mk b)
    (hc : HomotopyCategory.mk c = HomotopyCategory.mk c')
    (h : IsCartesianHom p ((eqToHom ha ≫ γ ≫ eqToHom ht) ≫
      eqToHom hb ≫ homMk e ≫ eqToHom hc)) :
    IsCartesianHom p (γ ≫ homMk e) := by
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h
  have h' := (h.comp_iff (φ := eqToHom ha.symm)).2 (isCartesianHom_of_isIso inferInstance)
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc] at h'
  exact (isCartesianHom_of_isIso (p := p) (φ := eqToHom hc) inferInstance).comp_iff.mp h'

variable {P Q : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Q P)
  (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
  (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P)
  (chart : functorHomotopyObj (d ≫ etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u}) ⟶
    functorHomotopyObj α)

set_option quotPrecheck false
local notation "Rₚ" => lTopSheafRestriction f.targetTopos
local notation "Rᵩ" => lTopSheafRestriction f.sourceTopos
local notation "F" => (largeGeometricMorphism f).inverseImage
local notation "Φ" => (ihom (Δ[1] : SSet)).map F
local notation "C" => (ihom (Δ[1] : SSet)).obj (largeSheaves Q : SSet)
local notation "q" => arrowEndpoint (largeSheaves Q : SSet) 1

/-- Pushed Cartesianity in ChosenChart26 for the tautological chart at d.
Only the composite of the slice comparison and the restricted chart is needed. -/
private theorem pushedCart26 [P.Quasicategory] [Q.Quasicategory]
    (hchart : IsCartesianHom q
      (natTransWhiskerLeft d rfl rfl (natTransHom (etaleSliceComparisonSheafHomotopy f)) ≫
        natTransWhiskerRight Rᵩ rfl rfl chart))
    (htaut : IsCartesianHom q
      (natTransWhiskerLeft (d ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) rfl rfl (tautSliceNatTrans f.sourceTopos)))
    {c : C _⦋0⦌}
    (eRight : (C).Edge ((Φ).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ (α ≫ Rₚ))) c)
    (hRight : eRight.edge = SSet.yonedaEquiv (curry (inducedLTopSquare f α))) :
    IsCartesianHom q ((mapHomotopyCategory Φ).map
      (natTransWhiskerLeft d rfl rfl (tautSliceNatTrans f.targetTopos) ≫
        natTransWhiskerRight Rₚ rfl rfl chart) ≫ homMk eRight) := by
  let : (C).Quasicategory := functorSimplicialSet_quasicategory _ (largeSheaves Q : SSet)
  have : InnerFibration q := arrowTarget_innerFibration
  obtain ⟨ε, hb, hc, hi, hp⟩ := taut_chart_paste f α d chart eRight hRight
  have hu : IsIso (natTransWhiskerLeft d rfl rfl (representableUnitAdjunct f ε)) := by
    unfold natTransWhiskerLeft
    infer_instance
  rw [natTransWhiskerLeft_comp_functor d ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage)
    rfl rfl rfl rfl rfl rfl] at htaut
  rw [natTransWhiskerLeft_comp d rfl rfl rfl, natTransWhiskerLeft_comp d rfl rfl rfl,
    Category.assoc (natTransWhiskerLeft d _ _ _),
    Category.assoc (natTransWhiskerLeft d _ _ _)] at hp
  have h := (hchart.comp_iff.2 htaut).comp_iff.2 (isCartesianHom_of_isIso hu)
  rw [← hp] at h
  exact cartesian_of_paste26 _ eRight _ _ hb hc h

-- Check the last conjunct of ChosenChart26 before identifying its variable target.
example [P.Quasicategory] [Q.Quasicategory]
    (hchart : IsCartesianHom q
      (natTransWhiskerLeft d rfl rfl (natTransHom (etaleSliceComparisonSheafHomotopy f)) ≫
        natTransWhiskerRight Rᵩ rfl rfl chart))
    (htaut : IsCartesianHom q
      (natTransWhiskerLeft (d ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) rfl rfl (tautSliceNatTrans f.sourceTopos)))
    (w : ((ihom (Δ[1] : SSet)).obj (largeSheaves P : SSet)) _⦋0⦌)
    (hw : w = SSet.functionSpaceVertexEquiv _ _ (α ≫ Rₚ))
    {c : C _⦋0⦌} (eRight : (C).Edge ((Φ).app (op ⦋0⦌) w) c)
    (hRight : eRight.edge = SSet.yonedaEquiv (curry (inducedLTopSquare f α))) :
    let γ := (natTransWhiskerLeft d rfl rfl (tautSliceNatTrans f.targetTopos) ≫
      natTransWhiskerRight Rₚ rfl rfl chart) ≫ eqToHom (congrArg HomotopyCategory.mk hw.symm)
    IsCartesianHom q ((mapHomotopyCategory Φ).map γ ≫ homMk eRight) := by
  subst w
  dsimp only
  rw [eqToHom_refl, Category.comp_id]
  exact pushedCart26 f α d chart hchart htaut eRight hRight

end HigherToposTheory.EtaleRepresentableUniversal

end

section
open CategoryTheory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u v

namespace HigherToposTheory.EtaleRepresentableUniversal

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "t₁" => (stdSimplex.obj₀Equiv (n := 1)).symm 1

/-- Return from component evaluation to the actual target projection of an arrow. -/
private theorem targetLift26 {B : SSet.{v}} [B.Quasicategory] {a b : Δ[1] ⟶ B}
    (γ : functorHomotopyObj a ⟶ functorHomotopyObj b)
    {x : B _⦋0⦌} (hx : x = a.app (op ⦋0⦌) t₁)
    (g : B.Edge x ((arrowEndpoint B 1).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ b)))
    (hg : eqToHom (congrArg HomotopyCategory.mk hx) ≫ evalNatTrans γ t₁ =
      homMk g ≫ eqToHom (mapHo_eval_functorHomotopyObj b t₁)) :
    ∃ h : x = (arrowEndpoint B 1).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ a),
      eqToHom (congrArg HomotopyCategory.mk h) ≫
        (mapHomotopyCategory (arrowEndpoint B 1)).map γ = homMk g := by
  refine ⟨hx.trans (eval_functorHomotopyObj a t₁).symm, ?_⟩
  unfold evalNatTrans at hg
  rw [← Category.assoc, eqToHom_trans, ← Category.assoc, cancel_mono] at hg
  exact hg

variable {P Q : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Q P)
  (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))

local notation "Rₚ" => lTopSheafRestriction f.targetTopos
local notation "ψₚ" => (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda)

/-- Data for the representable test of Remark 6.3.5.26. The base equation only
uses the two components at the target of d. -/
private def ChartInputs26 : Prop :=
  let : P.Quasicategory := f.targetTopos.quasicategory
  let : Q.Quasicategory := f.sourceTopos.quasicategory
  let ShP : SSet.{u + 2} := largeSheaves.{u} P
  let ShQ : SSet.{u + 2} := largeSheaves.{u} Q
  let p := arrowEndpoint ShP 1
  let Φ := (ihom (Δ[1] : SSet.{u + 2})).map (largeGeometricMorphism f).inverseImage
  let w := functionSpaceVertexEquiv _ _ (α ≫ Rₚ)
  ∀ (V : P _⦋0⦌) (x : ShP _⦋0⦌) (hx : x.1 = printedYonedaVertex V)
    (g : ShP.Edge x (p.app (op ⦋0⦌) w)),
    ∃ (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P)
      (hd : d.app (op ⦋0⦌) t₁ = ULift.up V)
      (k : functorHomotopyObj (d ≫ ψₚ) ⟶ functorHomotopyObj α),
      let h : x = (smallToLargeSheaves P).app (op ⦋0⦌) (d.app (op ⦋0⦌) t₁) := by
        rw [hd]
        exact Subtype.ext (hx.trans (smallToLargeSheaves_app_val V).symm)
      let τ := natTransWhiskerLeft d rfl rfl (tautSliceNatTrans f.targetTopos)
      let ρ := natTransWhiskerRight Rₚ rfl rfl k
      (eqToHom (congrArg HomotopyCategory.mk h) ≫
        evalNatTrans (tautSliceNatTrans f.targetTopos) (d.app (op ⦋0⦌) t₁) ≫
          (mapHomotopyCategory Rₚ).map (evalNatTrans k t₁) =
        homMk g ≫ eqToHom (mapHo_eval_functorHomotopyObj (α ≫ Rₚ) t₁)) ∧
      IsCartesianHom p τ ∧ IsCartesianHom p ρ ∧
      ∀ {c} (eRight : Edge (Φ.app (op ⦋0⦌) w) c),
        eRight.edge = SSet.yonedaEquiv (curry (inducedLTopSquare f α)) →
        IsCartesianHom (arrowEndpoint ShQ 1)
          ((mapHomotopyCategory Φ).map (τ ≫ ρ) ≫ homMk eRight)

private theorem chosenChartOfInputs26 (inputs : ChartInputs26 f α) :
    ChosenChart26 f α := by
  let : P.Quasicategory := f.targetTopos.quasicategory
  let : Q.Quasicategory := f.sourceTopos.quasicategory
  intro V w hw x hx g c eRight hRight
  subst w
  obtain ⟨d, hd, k, hg, hτ, hρ, hpush⟩ := inputs V x hx g
  let τ := natTransWhiskerLeft d rfl rfl (tautSliceNatTrans f.targetTopos)
  let ρ := natTransWhiskerRight Rₚ rfl rfl k
  have h : x = (smallToLargeSheaves P).app (op ⦋0⦌) (d.app (op ⦋0⦌) t₁) := by
    rw [hd]
    exact Subtype.ext (hx.trans (smallToLargeSheaves_app_val V).symm)
  have : InnerFibration (arrowEndpoint (largeSheaves P : SSet) 1) := arrowTarget_innerFibration
  refine ⟨_, τ ≫ ρ, ?_⟩
  obtain ⟨h', he⟩ := targetLift26 (τ ≫ ρ) h g (by
    unfold τ ρ
    rw [evalNatTrans_comp, evalNatTrans_natTransWhiskerLeft, evalNatTrans_natTransWhiskerRight]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hg)
  exact ⟨h', he, hρ.comp_iff.2 hτ, hpush eRight hRight⟩

/-- Apply the lift to the slice test for both conclusions of the converse.
The test runs over all slice projections with the specified adjunction. -/
private theorem bothOfChartInputs26
    (inputs : ∀ (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
      (π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1)) X.val.1),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1))
        π.inverseImage →
      ∀ (P Q : SSet.{u + 1}) (f : GeometricMorphism.{u, u + 1} Q P),
        ChartInputs26 f (lTopRepresentableEdge (X := X) (Y := LTopStrict.of π.sourceTopos)
          (.of_geometricMorphism π)))
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    IsUniversalLTopSheafMorphism α ∧
    ∀ (Z : LTopStrict.{u}) (y : (spaces.vertexEquiv _).obj _⦋0⦌),
      HasEssentiallySmallFiberAt
        (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv
          (α ≫ lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})))).hom y :=
  bothOfSliceCharts (fun X U π hπ P Q f ↦
    chosenChartOfInputs26 f _ (inputs X U π hπ P Q f)) hα

end HigherToposTheory.EtaleRepresentableUniversal

end

section
open CategoryTheory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u v

namespace HigherToposTheory.EtaleRepresentableUniversal

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "t₁" => (stdSimplex.obj₀Equiv (n := 1)).symm 1

variable {P Q : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Q P)
  (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))

local notation "Rₚ" => lTopSheafRestriction f.targetTopos
local notation "ψₚ" => (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda)

/-- Data for the representable test of Remark 6.3.5.26. The base equation only
uses the two components at the target of d. -/
private def ChartSquares26 : Prop :=
  let : P.Quasicategory := f.targetTopos.quasicategory
  let : Q.Quasicategory := f.sourceTopos.quasicategory
  let ShP : SSet.{u + 2} := largeSheaves.{u} P
  let ShQ : SSet.{u + 2} := largeSheaves.{u} Q
  let p := arrowEndpoint ShP 1
  let w := functionSpaceVertexEquiv _ _ (α ≫ Rₚ)
  ∀ (V : P _⦋0⦌) (x : ShP _⦋0⦌) (hx : x.1 = printedYonedaVertex V)
    (g : ShP.Edge x (p.app (op ⦋0⦌) w)),
    ∃ (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P)
      (hd : d.app (op ⦋0⦌) t₁ = ULift.up V)
      (k : functorHomotopyObj (d ≫ ψₚ) ⟶ functorHomotopyObj α),
      let h : x = (smallToLargeSheaves P).app (op ⦋0⦌) (d.app (op ⦋0⦌) t₁) := by
        rw [hd]
        exact Subtype.ext (hx.trans (smallToLargeSheaves_app_val V).symm)
      let τ := natTransWhiskerLeft d rfl rfl (tautSliceNatTrans f.targetTopos)
      let ρ := natTransWhiskerRight Rₚ rfl rfl k
      (eqToHom (congrArg HomotopyCategory.mk h) ≫
        evalNatTrans (tautSliceNatTrans f.targetTopos) (d.app (op ⦋0⦌) t₁) ≫
          (mapHomotopyCategory Rₚ).map (evalNatTrans k t₁) =
        homMk g ≫ eqToHom (mapHo_eval_functorHomotopyObj (α ≫ Rₚ) t₁)) ∧
      IsCartesianHom p τ ∧ IsCartesianHom p ρ ∧
      IsCartesianHom (arrowEndpoint ShQ 1)
        (natTransWhiskerLeft d rfl rfl (natTransHom (etaleSliceComparisonSheafHomotopy f)) ≫
          natTransWhiskerRight (lTopSheafRestriction f.sourceTopos) rfl rfl k) ∧
      IsCartesianHom (arrowEndpoint ShQ 1)
        (natTransWhiskerLeft (d ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) rfl rfl (tautSliceNatTrans f.sourceTopos))

private theorem chartInputsOfSquares26 (squares : ChartSquares26 f α) : ChartInputs26 f α := by
  let : P.Quasicategory := f.targetTopos.quasicategory
  let : Q.Quasicategory := f.sourceTopos.quasicategory
  intro V x hx g
  obtain ⟨d,hd,k,hg,hτ,hρ,hk,hq⟩ := squares V x hx g
  exact ⟨d,hd,k,hg,hτ,hρ,fun eRight hRight ↦ pushedCart26 f α d k hk hq eRight hRight⟩

/-- Apply the lift to the slice test for both conclusions of the converse.
The test runs over all slice projections with the specified adjunction. -/
private theorem bothOfChartSquares26
    (inputs : ∀ (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
      (π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1)) X.val.1),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1))
        π.inverseImage →
      ∀ (P Q : SSet.{u + 1}) (f : GeometricMorphism.{u, u + 1} Q P),
        ChartSquares26 f (lTopRepresentableEdge (X := X) (Y := LTopStrict.of π.sourceTopos)
          (.of_geometricMorphism π)))
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    IsUniversalLTopSheafMorphism α ∧
    ∀ (Z : LTopStrict.{u}) (y : (spaces.vertexEquiv _).obj _⦋0⦌),
      HasEssentiallySmallFiberAt
        (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv
          (α ≫ lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})))).hom y :=
  bothOfChartInputs26 (fun X U π hπ P Q f ↦
    chartInputsOfSquares26 f _ (inputs X U π hπ P Q f)) hα

end HigherToposTheory.EtaleRepresentableUniversal

end
