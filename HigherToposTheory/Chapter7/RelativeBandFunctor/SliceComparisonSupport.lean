module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter7.RelativeBandFunctor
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
public import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.ArrowsOverEdge
public import HigherToposTheory.Chapter7.BandedGerbeCompatibility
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
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FixedArrowCones

/-! # Comparing the relative sphere map in a slice

After factoring through a base pullback, the coherent cotensor map is computed in a single slice.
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
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

private theorem whiskerLeft_intervalEdge_eval {Z : SSet.{u}} (x : ((ihom (Δ[1] : SSet.{u})).obj Z) _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ◁ IntervalCorrespondence.intervalEdge x) ≫
        lift (fst _ _) (lift (snd _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _) ≫ uncurry (𝟙 _)) =
    ((Δ[1] : SSet.{u}) ◁ (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
        uncurry (SSet.yonedaEquiv.symm x))) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
  · simp only [Category.assoc, lift_snd, whiskerLeft_snd]
    rw [← comp_lift]
    simp only [Category.assoc, whiskerLeft_snd_assoc]
    apply congrArg (snd _ _ ≫ ·)
    have hEval := uncurry_natural_left (SSet.yonedaEquiv.symm x) (𝟙 ((ihom (Δ[1] : SSet.{u})).obj Z))
    rw [Category.comp_id] at hEval
    rw [hEval]
    simp only [← Category.assoc]
    apply congrArg (· ≫ uncurry (𝟙 _))
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalEdge]
    · simp [IntervalCorrespondence.intervalEdge, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem homMk_eq_of_edge_eq_with_casts {A : SSet.{u + 1}} {a b c d : A _⦋0⦌} (p : Edge a b) (q : Edge c d)
    (h : p.edge = q.edge) :
    homMk p = eqToHom (congrArg HomotopyCategory.mk
      (p.src_eq.symm.trans ((congrArg (A.δ (1 : Fin 2)) h).trans q.src_eq))) ≫
      homMk q ≫ eqToHom (congrArg HomotopyCategory.mk
        (q.tgt_eq.symm.trans ((congrArg (A.δ (0 : Fin 2)) h.symm).trans p.tgt_eq))) := by
  have ha : a = c := p.src_eq.symm.trans ((congrArg (A.δ (1 : Fin 2)) h).trans q.src_eq)
  have hb : d = b := q.tgt_eq.symm.trans ((congrArg (A.δ (0 : Fin 2)) h.symm).trans p.tgt_eq)
  subst c d
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext h]

private theorem homMk_map_ofEq_eq_of_edge_eq {A B : SSet.{u + 1}}
    {a b a' b' : A _⦋0⦌} {c d : B _⦋0⦌} (F : A ⟶ B)
    (p : Edge a b) (q : Edge c d) (h : (p.map F).edge = q.edge)
    (ha : a = a') (hb : b = b') :
    let p' := (p.ofEq ha hb).map F
    have h' : p'.edge = q.edge := h
    homMk p' = eqToHom (congrArg HomotopyCategory.mk
      (p'.src_eq.symm.trans ((congrArg (B.δ (1 : Fin 2)) h').trans q.src_eq))) ≫
      homMk q ≫ eqToHom (congrArg HomotopyCategory.mk
        (q.tgt_eq.symm.trans ((congrArg (B.δ (0 : Fin 2)) h'.symm).trans p'.tgt_eq))) :=
  homMk_eq_of_edge_eq_with_casts ((p.ofEq ha hb).map F) q h

private theorem homotopyCategoryMap_comp_cast {A B D : SSet.{u + 1}} {K : A ⟶ B} {L : B ⟶ D} {M : A ⟶ D}
    (h : K ≫ L = M) {a b : A _⦋0⦌} (w : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    homotopyCategoryMap L (homotopyCategoryMap K w) =
      eqToHom (congrArg HomotopyCategory.mk ((ConcreteCategory.congr_hom
        (NatTrans.congr_app h (op ⦋0⦌)) a))) ≫
      homotopyCategoryMap M w ≫ eqToHom (congrArg HomotopyCategory.mk
        ((ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) b).symm)) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact homotopyCategoryMap_comp_law K L w

/-- Restrict cones over a right cone diagram to the slice at its distinguished point. -/
abbrev rightConePointRestriction {K X : SSet.{u + 1}} {Z : X _⦋0⦌}
    {d : simplicialRightCone K ⟶ X} (hd : d.app (op ⦋0⦌)
      ((simplicialRightConePoint.app K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = Z) :
    simplicialOvercategory d ⟶ sliceAt X Z :=
  simplicialOvercategoryRestrict _ (SSet.const_comp _ d |>.trans (congrArg SSet.const hd))

/-- The comparison from the apex of a limit cone in a slice to an ambient right-cone apex. -/
def rightConeComparisonFromSlice {X : SSet.{u + 1}} [X.Quasicategory]
    {m : ℕ} {Z : X _⦋0⦌} {v : (sliceAt X Z) _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const v) (hqLim : IsLimitDiagram q)
    {d : simplicialRightCone (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (hd : d.app (op ⦋0⦌)
      ((simplicialRightConePoint.app _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = Z)
    (hdEq : d = overcategoryJoinDiagram (SSet.const Z) (SSet.const v))
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) (simplicialRightCone (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1})) ⟶ X}
    (hr : simplicialJoinInr _ _ ≫ r = d) (hrLim : IsLimitDiagram r)
    {a : (sliceAt X Z) _⦋0⦌} (ha : limitConeApex q = a) :
    HomotopyCategory.mk a ≅ HomotopyCategory.mk
      ((rightConePointRestriction hd).app
        (op ⦋0⦌) (coneSliceVertex r hr)) :=
  have h := show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) q = d by
    rw [hdEq, simplicialJoinInr_overcategoryAmbientCone, hq]
  have hv : rightConeSliceVertex hd h = a :=
    (rightConeSliceVertex_eq hdEq hd _ h _ rfl).trans
      ((rightConeSliceVertex_overcategoryAmbientCone (m := m) q hq).trans ha)
  eqToIso (congrArg HomotopyCategory.mk hv.symm) ≪≫ rightConeSliceIso hd h
    ((isLimitDiagram_overcategory_iff (SSet.const Z) q).1 hqLim) hr hrLim

attribute [local instance] quasicategory_simplicialOvercategory

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Comparison of two slice limit cones expressed on their ambient right cones. -/
theorem limitConeApexIso_eq_rightConeSliceIso {X : SSet.{u + 1}} [X.Quasicategory]
    {m : ℕ} {Z : X _⦋0⦌} {v : (sliceAt X Z) _⦋0⦌}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const v) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const v) (hlim₂ : IsLimitDiagram q₂)
    {d : simplicialRightCone (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (hd : d.app (op ⦋0⦌)
      ((simplicialRightConePoint.app _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = Z)
    (hEnd : d = overcategoryJoinDiagram (SSet.const Z) (SSet.const v))
    (hr₁ : simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) q₁ = d)
    (hr₂ : simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) q₂ = d)
    (hv₁ : (rightConePointRestriction hd).app
      (op ⦋0⦌) (coneSliceVertex _ hr₁) = limitConeApex q₁)
    (hv₂ : (rightConePointRestriction hd).app
      (op ⦋0⦌) (coneSliceVertex _ hr₂) = limitConeApex q₂) :
    (limitConeApexIso (C := sliceAt X Z) hq₁ hlim₁ hq₂ hlim₂).hom =
      eqToHom (congrArg HomotopyCategory.mk hv₁.symm) ≫
        ((SSet.mapHomotopyCategory (rightConePointRestriction hd)).mapIso
          (limitConeIso hr₁ ((isLimitDiagram_overcategory_iff (SSet.const Z) q₁).1 hlim₁)
            hr₂ ((isLimitDiagram_overcategory_iff (SSet.const Z) q₂).1 hlim₂))).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hv₂) := by
  let I := (iteratedOvercategoryJoinIso (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ X)
    (SSet.const v : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)).hom
  let dAmb := overcategoryJoinDiagram (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ X)
    (SSet.const v : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)
  have : (simplicialOvercategory (SSet.const v : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (simplicialOvercategory dAmb).Quasicategory := quasicategory_simplicialOvercategory _
  have hdAmb : dAmb.app (op ⦋0⦌) (sphereRightConeVertex m) = Z := by
    dsimp only [dAmb]; rw [← hEnd]; exact hd
  let restZ : simplicialOvercategory dAmb ⟶ sliceAt X Z :=
    simplicialOvercategoryRestrict (SSet.const (sphereRightConeVertex m))
      (by rw [SSet.const_comp, hdAmb])
  have hI_rest : I ≫ restZ = simplicialOvercategoryProjection (SSet.const v) := by
    have hRest (a : (Δ[0] : SSet.{u + 1}) ⟶ sphereRightCone.{u} m)
        (ha : a ≫ dAmb = SSet.const Z)
        (h : a = simplicialJoinInr _ _) :
        simplicialOvercategoryRestrict a ha =
          simplicialOvercategoryRestrict (simplicialJoinInr _ _)
            (simplicialJoinInr_overcategoryJoinDiagram (SSet.const Z) (SSet.const v)) := by
      subst a
      rfl
    dsimp only [restZ, I]
    rw [hRest _ _ (const_sphereRightConeVertex m)]
    exact iteratedOvercategoryJoinIso_comp_restrictInr (SSet.const Z) (SSet.const v)
  obtain ⟨em, hem⟩ := exists_edge_of_homMk_target (limitConeIso hq₁ hlim₁ hq₂ hlim₂).hom
  have hIV (q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)
      (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const v) :
      I.app (op ⦋0⦌) (coneSliceVertex q' hq') =
        coneSliceVertex (overcategoryAmbientCone (SSet.const Z) q')
          (by rw [simplicialJoinInr_overcategoryAmbientCone, hq']) :=
    iteratedOvercategoryJoinIso_app_coneSliceVertex (SSet.const Z) q' hq'
  have hTermAmb :
      homMk ((em.map I).ofEq (hIV q₁ hq₁) (hIV q₂ hq₂)) =
      (limitConeIso (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) q₁ = dAmb by
          rw [simplicialJoinInr_overcategoryAmbientCone, hq₁])
        ((isLimitDiagram_overcategory_iff (SSet.const Z) q₁).1 hlim₁)
        (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) q₂ = dAmb by
          rw [simplicialJoinInr_overcategoryAmbientCone, hq₂])
        ((isLimitDiagram_overcategory_iff (SSet.const Z) q₂).1 hlim₂)).hom := by
    have tA := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2
        (isFinal_coneSliceVertex ((isLimitDiagram_overcategory_iff (SSet.const Z) q₂).1 hlim₂)
          (by rw [simplicialJoinInr_overcategoryAmbientCone, hq₂])))).isTerminal_homotopyCategory.some
    exact tA.hom_ext _ _
  have hPush := congrArg (homotopyCategoryMap restZ) hTermAmb
  have hPushL : homotopyCategoryMap restZ (homMk ((em.map I).ofEq (hIV q₁ hq₁) (hIV q₂ hq₂))) =
      eqToHom (congrArg HomotopyCategory.mk (rightConeSliceVertex_overcategoryAmbientCone (m := m) q₁ hq₁)) ≫
      (limitConeApexIso hq₁ hlim₁ hq₂ hlim₂).hom ≫
      eqToHom (congrArg HomotopyCategory.mk (rightConeSliceVertex_overcategoryAmbientCone (m := m) q₂ hq₂).symm) := by
    rw [homotopyCategoryMap_homMk]
    have hApexEm : (limitConeApexIso hq₁ hlim₁ hq₂ hlim₂).hom =
        homMk ((em.map (simplicialOvercategoryProjection _)).ofEq
          (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex q₁ hq₁)
          (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex q₂ hq₂)) := by
      dsimp only [BandedGerbeCompatibility.limitConeApexIso,
        BandedGerbeCompatibility.homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
      rw [← hem, homotopyCategoryMap_homMk, homMk_ofEq_aux]
    rw [hApexEm]
    have hEdge : (((em.map I).ofEq (hIV q₁ hq₁) (hIV q₂ hq₂)).map restZ).edge =
        ((em.map (simplicialOvercategoryProjection _)).ofEq
          (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex q₁ hq₁)
          (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex q₂ hq₂)).edge := by
      change ((I ≫ restZ).app (op ⦋1⦌)) em.edge =
        ((simplicialOvercategoryProjection _).app (op ⦋1⦌)) em.edge
      rw [hI_rest]
    have hEqKey : ∀ {a₁ a₂ b₁ b₂ : (sliceAt X Z) _⦋0⦌}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (f₁ : Edge a₁ b₁) (f₂ : Edge a₂ b₂),
        f₁.edge = f₂.edge →
        homMk f₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk f₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
      intro a₁ a₂ b₁ b₂ ha hb f₁ f₂ hf; subst ha hb
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext hf]
    exact hEqKey (rightConeSliceVertex_overcategoryAmbientCone (m := m) q₁ hq₁)
      (rightConeSliceVertex_overcategoryAmbientCone (m := m) q₂ hq₂) _ _ hEdge
  rw [hPushL] at hPush
  subst hEnd
  have hPushR : homotopyCategoryMap restZ
      (limitConeIso (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) q₁ = dAmb by
          rw [simplicialJoinInr_overcategoryAmbientCone, hq₁])
        ((isLimitDiagram_overcategory_iff (SSet.const Z) q₁).1 hlim₁)
        (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) q₂ = dAmb by
          rw [simplicialJoinInr_overcategoryAmbientCone, hq₂])
        ((isLimitDiagram_overcategory_iff (SSet.const Z) q₂).1 hlim₂)).hom =
      (rightConeSliceIso hd hr₁ ((isLimitDiagram_overcategory_iff (SSet.const Z) q₁).1 hlim₁)
        hr₂ ((isLimitDiagram_overcategory_iff (SSet.const Z) q₂).1 hlim₂)).hom := rfl
  rw [hPushR] at hPush
  have h2 := congrArg (fun φ ↦ eqToHom (congrArg HomotopyCategory.mk hv₁.symm) ≫ φ ≫
    eqToHom (congrArg HomotopyCategory.mk hv₂)) hPush
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using! h2

/-- Composing consecutive maps computed on chosen cone apices, using the triangle and the
comparisons from those apices to the original objects. -/
theorem comp_of_face_comparisons {C : Type u} [Category.{v} C]
    {a b c d₀ d₁ d₂ d₃ d₄ d₅ : C} (f : a ⟶ b) (g : b ⟶ c)
    (i₀ : a ⟶ d₀) (i₁ : b ≅ d₁) (i₂ : b ⟶ d₂) (i₃ : c ≅ d₃)
    (j₀ : a ⟶ d₄) (j₁ : d₅ ⟶ c)
    (u₀ : d₂ ⟶ d₃) (u₁ : d₄ ⟶ d₅) (u₂ : d₀ ⟶ d₁)
    (k₀ : d₀ ⟶ d₄) (k₁ : d₁ ⟶ d₂) (k₂ : d₅ ⟶ d₃)
    (hf : f ≫ i₁.hom = i₀ ≫ u₂)
    (hg : g ≫ i₃.hom = i₂ ≫ u₀)
    (h₀ : i₀ ≫ k₀ = j₀) (h₁ : i₁.inv ≫ i₂ = k₁) (h₂ : k₂ ≫ i₃.inv = j₁)
    (hTri : u₂ ≫ k₁ ≫ u₀ = k₀ ≫ u₁ ≫ k₂) :
    f ≫ g = j₀ ≫ u₁ ≫ j₁ := by
  have hm : f ≫ i₂ = i₀ ≫ u₂ ≫ k₁ := by
    calc
      _ = (f ≫ i₁.hom) ≫ (i₁.inv ≫ i₂) := by simp
      _ = _ := by rw [hf, h₁, Category.assoc]
  calc
    _ = f ≫ (g ≫ i₃.hom) ≫ i₃.inv := by simp
    _ = (f ≫ i₂) ≫ u₀ ≫ i₃.inv := by rw [hg]; simp only [Category.assoc]
    _ = i₀ ≫ (u₂ ≫ k₁ ≫ u₀) ≫ i₃.inv := by rw [hm]; simp only [Category.assoc]
    _ = _ := by
      rw [hTri]
      simp only [Category.assoc]
      rw [h₂, ← Category.assoc i₀ k₀, h₀]

/-- Transport a face comparison along the two boundary maps under a functor. -/
theorem map_comp_face_comparison {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) {x y z t x' t' : C}
    (a : x ⟶ y) (w : y ⟶ z) (b : z ⟶ t)
    (j₀ : y ⟶ x') (j₁ : z ⟶ t') (i₀ : x ⟶ x') (i₁ : t ⟶ t')
    (u₂ : F.obj x' ⟶ F.obj t')
    (ha : a ≫ j₀ = i₀) (hb : b ≫ i₁ = j₁)
    (hw : F.map w ≫ F.map j₁ = F.map j₀ ≫ u₂) :
    F.map (a ≫ w ≫ b) ≫ F.map i₁ = F.map i₀ ≫ u₂ := by
  calc
    _ = F.map (a ≫ w ≫ (b ≫ i₁)) := by simp only [F.map_comp, Category.assoc]
    _ = F.map a ≫ (F.map w ≫ F.map j₁) := by rw [hb, F.map_comp, F.map_comp]
    _ = _ := by rw [hw, ← Category.assoc, ← F.map_comp, ha]


end

end HigherToposTheory.RelativeBandFunctor
