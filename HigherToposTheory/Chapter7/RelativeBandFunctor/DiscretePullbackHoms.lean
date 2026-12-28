module

public import HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor

/-! # Discrete morphism descent along a connective gerbe

The full faithfulness clause of HTT Lemma 7.2.1.13 descends morphisms between
discrete objects already known to be pullbacks. One-connectivity suffices for
this clause, which is the one used for a supplied fixed abelian band in degree
one.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory.ConnectiveSliceTruncatedDescent
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option backward.isDefEq.respectTransparency false in
private theorem bijective_map_discrete_sliceRightAdjoint_of_fullyFaithful
    {XS : SSet.{u + 1}} [XS.Quasicategory] {y : XS _⦋0⦌}
    (r : XS ⟶ sliceAt XS y)
    (hrAdj : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ XS)) r)
    (hFF : letI : (sliceAt XS y).Quasicategory := quasicategory_simplicialOvercategory _
      SimplicialMap.IsFullyFaithful (truncatedObjectsMap r 0
        (isTruncatedObject_sliceRightAdjoint r hrAdj 0)))
    {A B : XS _⦋0⦌} (hA : IsTruncatedObject 0 A) (hB : IsTruncatedObject 0 B) :
    Function.Bijective (fun u : HomotopyCategory.mk A ⟶ HomotopyCategory.mk B ↦
      (SSet.mapHomotopyCategory r).map u) := by
  let XSf := sliceAt XS y
  let : XSf.Quasicategory := quasicategory_simplicialOvercategory _
  let r0 := truncatedObjectsMap r 0 (isTruncatedObject_sliceRightAdjoint r hrAdj 0)
  let R := SSet.mapHomotopyCategory r0
  let aDisc : (truncatedObjects 0 XS : SSet.{u + 1}) _⦋0⦌ :=
    ⟨A, (mem_fullSubcategory_obj_zero _ _).2 hA⟩
  let bDisc : (truncatedObjects 0 XS : SSet.{u + 1}) _⦋0⦌ :=
    ⟨B, (mem_fullSubcategory_obj_zero _ _).2 hB⟩
  have hCommR : r0 ≫ (truncatedObjects 0 XSf).ι = (truncatedObjects 0 XS).ι ≫ r :=
    truncatedObjectsMap_ι r 0 (isTruncatedObject_sliceRightAdjoint r hrAdj 0)
  have h1 : Function.Bijective
      (fun w : (HomotopyCategory.mk aDisc : discreteObjectsCategory XS) ⟶ HomotopyCategory.mk bDisc ↦
        (discreteObjectsInclusion XS).map w) := bijective_discreteHomVal
  have h2 : Function.Bijective
      (fun w : (HomotopyCategory.mk aDisc : discreteObjectsCategory XS) ⟶ HomotopyCategory.mk bDisc ↦
        R.map w) := hFF.ordinary.some.homEquiv.bijective
  have h3 : Function.Bijective
      (fun w : R.obj (HomotopyCategory.mk aDisc) ⟶ R.obj (HomotopyCategory.mk bDisc) ↦
        (discreteObjectsInclusion XSf).map w) := bijective_discreteHomVal
  have hObjEq (z : (truncatedObjects 0 XS : SSet.{u + 1}) _⦋0⦌) :
      ((discreteObjectsInclusion XSf).obj (R.obj (HomotopyCategory.mk z))) =
        (SSet.mapHomotopyCategory r).obj ((discreteObjectsInclusion XS).obj (HomotopyCategory.mk z)) := by
    change HomotopyCategory.mk ((r0 ≫ (truncatedObjects 0 XSf).ι).app (op ⦋0⦌) z) =
      HomotopyCategory.mk (((truncatedObjects 0 XS).ι ≫ r).app (op ⦋0⦌) z)
    rw [hCommR]
  have hNat (w : (HomotopyCategory.mk aDisc : discreteObjectsCategory XS) ⟶ HomotopyCategory.mk bDisc) :
      (SSet.mapHomotopyCategory r).map ((discreteObjectsInclusion XS).map w) =
        eqToHom (hObjEq aDisc).symm ≫ (discreteObjectsInclusion XSf).map (R.map w) ≫
          eqToHom (hObjEq bDisc) := by
    obtain ⟨ew, rfl⟩ := exists_edge_of_homotopyCategory_hom w
    have hEdge : (((ew.map r0).map (truncatedObjects 0 XSf).ι)).edge =
        ((ew.map (truncatedObjects 0 XS).ι).map r).edge := by
      change ((r0 ≫ (truncatedObjects 0 XSf).ι).app (op ⦋1⦌)) ew.edge =
        (((truncatedObjects 0 XS).ι ≫ r).app (op ⦋1⦌)) ew.edge
      rw [hCommR]
    have hKey {x₁ x₂ y₁ y₂ : XSf _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂) (he : e₁.edge = e₂.edge) :
        homMk e₂ = eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e₁ ≫
          eqToHom (congrArg HomotopyCategory.mk hy) := by
      subst hx hy
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
    exact hKey
      (show ((r0 ≫ (truncatedObjects 0 XSf).ι).app (op ⦋0⦌) aDisc) =
        ((truncatedObjects 0 XS).ι ≫ r).app (op ⦋0⦌) aDisc by rw [hCommR])
      (show ((r0 ≫ (truncatedObjects 0 XSf).ι).app (op ⦋0⦌) bDisc) =
        ((truncatedObjects 0 XS).ι ≫ r).app (op ⦋0⦌) bDisc by rw [hCommR])
      ((ew.map r0).map (truncatedObjects 0 XSf).ι)
      ((ew.map (truncatedObjects 0 XS).ι).map r) hEdge
  constructor
  · intro u v h
    obtain ⟨u', rfl⟩ := h1.2 u
    obtain ⟨v', rfl⟩ := h1.2 v
    congr 1
    apply h2.1; apply h3.1
    exact (cancel_mono (eqToHom (hObjEq bDisc))).1
      ((cancel_epi (eqToHom (hObjEq aDisc).symm)).1 ((hNat u').symm.trans (h.trans (hNat v'))))
  · intro w
    obtain ⟨w', hw'⟩ := h3.2 (eqToHom (hObjEq aDisc) ≫ w ≫ eqToHom (hObjEq bDisc).symm)
    obtain ⟨v, hv⟩ := h2.2 w'
    refine ⟨(discreteObjectsInclusion XS).map v, ?_⟩
    change (SSet.mapHomotopyCategory r).map ((discreteObjectsInclusion XS).map v) = w
    change R.map v = w' at hv
    change (discreteObjectsInclusion XSf).map w' = _ at hw'
    rw [hNat, hv, hw']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Morphisms between the pullbacks of two discrete objects descend across a
one-connective object. In particular, this applies to fixed coefficients of a
degree-one gerbe. -/
public theorem bijective_map_discrete_sliceRightAdjoint_of_oneConnective
    {XS : SSet.{u + 1}} [XS.Quasicategory] (hXS : IsInfinityTopos.{u, u + 1} XS)
    {y : XS _⦋0⦌}
    (hy : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) y)
    (r : XS ⟶ sliceAt XS y)
    (hrAdj : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ XS)) r)
    {A B : XS _⦋0⦌} (hA : IsTruncatedObject 0 A) (hB : IsTruncatedObject 0 B) :
    Function.Bijective (fun u : HomotopyCategory.mk A ⟶ HomotopyCategory.mk B ↦
      (SSet.mapHomotopyCategory r).map u) :=
  bijective_map_discrete_sliceRightAdjoint_of_fullyFaithful r hrAdj
    ((lemma_7_2_1_13 hXS 0 hy r hrAdj).1) hA hB

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint transpose of a relative discrete localization is a discrete
localization whenever its target is the pullback of a discrete coefficient.
This uses full faithfulness across a one-connective object. -/
public theorem isLocalizationMorphism_adjointTranspose_of_oneConnective
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsInfinityTopos.{u, u + 1} C)
    {y : C _⦋0⦌}
    (hy : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) y)
    (r : C ⟶ sliceAt C y)
    (hrAdj : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C)) r)
    (adj : SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C)) ⊣
      SSet.mapHomotopyCategory r)
    {p t : (sliceAt C y) _⦋0⦌} (τ : Edge p t)
    (hτ : letI : (sliceAt C y).Quasicategory := quasicategory_simplicialOvercategory _
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge))
    {A : C _⦋0⦌} (hA : IsTruncatedObject 0 A)
    (β : HomotopyCategory.mk t ≅ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A))
    (ρ : Edge ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) p) A)
    (hρ : homMk ρ = (adj.homEquiv (HomotopyCategory.mk p) (HomotopyCategory.mk A)).symm
      (homMk τ ≫ β.hom)) :
    IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm ρ.edge) := by
  let : (sliceAt C y).Quasicategory := quasicategory_simplicialOvercategory _
  rw [isLocalizationMorphism_zero_iff_bijective]
  refine ⟨hA, fun B hB ↦ ?_⟩
  let R := SSet.mapHomotopyCategory r
  have hr := bijective_map_discrete_sliceRightAdjoint_of_oneConnective hC hy r hrAdj hA hB
  have hrB := isTruncatedObject_sliceRightAdjoint r hrAdj 0 B hB
  have hτB := ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).2 _ hrB
  have hβ : Function.Bijective (fun v : R.obj (HomotopyCategory.mk A) ⟶ R.obj (HomotopyCategory.mk B) ↦
      β.hom ≫ v) := β.symm.homFromEquiv.bijective
  have hFactor : (fun v : HomotopyCategory.mk A ⟶ HomotopyCategory.mk B ↦ homMk ρ ≫ v) =
      (adj.homEquiv (HomotopyCategory.mk p) (HomotopyCategory.mk B)).symm ∘
      (fun w ↦ homMk τ ≫ w) ∘ (fun w ↦ β.hom ≫ w) ∘ R.map := by
    funext v
    rw [hρ]
    dsimp only [Function.comp_apply]
    exact (Adjunction.homEquiv_naturality_right_symm adj (homMk τ ≫ β.hom) v).symm.trans
      (congrArg (adj.homEquiv (HomotopyCategory.mk p) (HomotopyCategory.mk B)).symm
        (Category.assoc _ _ _))
  rw [hFactor]
  exact (adj.homEquiv _ _).symm.bijective.comp (hτB.comp (hβ.comp hr))

end HigherToposTheory.RelativeBandFunctor
