module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.Classifier
import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandSource
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalBandCoefficient
public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
public import HigherToposTheory.Chapter6.CechTruncation
import all HigherToposTheory.Chapter6.MonomorphismImages
import HigherToposTheory.Chapter6.TruncationConnectivityDescent
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations

/-! # Detecting a gerbe marking on a cover (HTT 7.2.2.26) -/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory.GerbeCohomologyClassification
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

variable {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}

set_option backward.isDefEq.respectTransparency false in
/-- A marking with values in a band over a final object is detected on an effective cover. -/
theorem marking_eq_of_effectiveEpi {a b c : RelativeBand hX} (hc : IsFinal X c.base)
    (f : a ⟶ b) {e : Edge a.base b.base} (he : IsEffectiveEpimorphism e)
    (hf : (relativeBandToBase hX).map f =
      eqToHom (relativeBandToBase_obj a) ≫ homMk e ≫ eqToHom (relativeBandToBase_obj b).symm)
    {α β : b ⟶ c} (h : f ≫ α = f ≫ β) : α = β := by
  obtain ⟨s, hs, P, _⟩ := f.isGroupHom
  let d := (s.map (discreteArrowCartTarget X)).ofEq
    a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex
  have hd : homMk d = homMk e := by
    change (relativeBandToBase hX).map f = homMk e at hf
    rw [← hf]
    dsimp only [d, relativeBandToBase]
    rw [homMk_ofEq_aux, ← hs]
    rfl
  have hp := P.isEffectiveEpimorphism_edge hX.connectivityAmbient.hasUniversalColimitsOfShape
    hX.connectivityAmbient.exists_isInfinityColimit
    ((isEffectiveEpimorphism_iff_of_homMk_eq hd).2 he) b.sliceVertex
  let : (sliceAt X c.base).Quasicategory := quasicategory_simplicialOvercategory _
  have ht := (isTruncatedObject_iff_of_categoricalEquivalence
    (finalProjection_categorical hc) c.sliceVertex).2 c.isTruncatedObject_sliceVertex
  let K := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const a.base : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let := isIso_sliceMapOfEdge s P
  apply bandToSource_map_injective_of_final hc
  apply (cancel_mono (eqToHom (bandToSource_obj c))).1
  apply (cancel_epi (eqToHom (bandToSource_obj b).symm)).1
  apply hp.injective_homMk_comp ht
  apply (cancel_epi (K.map (sliceMapOfEdge s P))).1
  dsimp only
  have hJ := bandToSource_map_eq_sliceMapOfEdge f s hs P
  change _ = K.map (sliceMapOfEdge s P) ≫ homMk (P.edge b.sliceVertex) at hJ
  rw [← Category.assoc (K.map _) (homMk _), ← Category.assoc (K.map _) (homMk _), ← hJ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc ((bandToSource hX).map f) ((bandToSource hX).map α),
    ← Category.assoc ((bandToSource hX).map f) ((bandToSource hX).map β),
    ← Functor.map_comp, ← Functor.map_comp, h]

set_option backward.isDefEq.respectTransparency false in
/-- In the locality step of HTT 7.2.2.26, a map out of the augmentation preserves
the fixed marking if its restriction to the degree-zero cone leg does. Only the
projected Čech resolution is needed. -/
theorem gerbeMarking_of_cechDegreeZero
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X))
    {m : ℕ} (W : AugmentedSimplicialObjectIn (unbandedGerbes X (m + 2) : SSet.{u + 1}))
    {x y : X _⦋0⦌} {e : Edge x y}
    (hW : IsCechNerveOf (W ≫ unbandedGerbesTarget X (m + 2)) e)
    (hr : IsSimplicialResolution (W ≫ unbandedGerbesTarget X (m + 2)))
    {g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} :
    let q := augmentedSimplicialObjectConeEquiv _ W
    let b := colimitConeLeg q (CechTruncation.degreeVertex 0)
    let F := relativeBandHomotopyFunctor hX m
    let c := finalBandObject hX ht A
    ∀ (r : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk g)
      (μ : F.obj (HomotopyCategory.mk (colimitConeApex q)) ⟶ c)
      (ν : F.obj (HomotopyCategory.mk g) ⟶ c),
      F.map (homMk b ≫ r) ≫ ν = relativeBandMapOfEdge hX m b ≫ μ →
      F.map r ≫ ν = μ := by
  intro q b F c r μ ν h
  let p := unbandedGerbesTarget X (m + 2)
  have hb : IsEffectiveEpimorphism (b.map p) := by
    refine ⟨W ≫ p, ⟨hW.1, hW.2.trans ?_⟩, hr⟩
    rw [← colimitConeLeg_degreeVertex_zero hW, Edge.map_edge]
    dsimp only [b, q, p]
    rw [colimitConeLeg_edge, colimitConeLeg_edge, ← SSet.yonedaEquiv_comp]
    simp only [augmentedSimplicialObjectConeEquiv_apply, Category.assoc]
  apply marking_eq_of_effectiveEpi (c := c) ht (relativeBandMapOfEdge hX m b) hb
    (relativeBandToBase_map_relativeBandMapOfEdge hX m b)
  rw [Functor.map_comp, Category.assoc] at h
  rwa [show F.map (homMk b) = relativeBandMapOfEdge hX m b from
    relativeBandHomotopyFunctor_map hX m b] at h

end HigherToposTheory.RelativeBandFunctor
