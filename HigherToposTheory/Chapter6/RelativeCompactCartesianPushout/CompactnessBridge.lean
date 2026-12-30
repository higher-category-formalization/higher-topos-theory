module

import all HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherToposTheory.Chapter5.CompactColimits
import HigherToposTheory.Chapter5.CompactPresheaves
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.KappaSmallColimits
import HigherToposTheory.Chapter5.PresheafAmbient

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.RelativeCompactCartesianPushout

private theorem compactTestCone_iff_corepresenting
    {K X : SSet.{u}} [K.Quasicategory] [X.Quasicategory]
    (x : X _⦋0⦌) (c : simplicialRightCone K ⟶ X) :
    IsColimitDiagram (compactTestCone x c) ↔
      IsColimitDiagram (liftCorepresentingCone c ≫ corepresentingSpaces (SSet.const x)) :=
  (compactTestCone_iff_geometric x c).trans (isColimitDiagram_corepresentingSpaces_iff (SSet.const x) c).symm

/-- The two compactness tests use the same original geometric map. -/
private theorem compactObject_iff_smallKappaCompact
    {X : SSet.{u}} [X.Quasicategory] {τ : Cardinal.{v}} (x : X _⦋0⦌) :
    IsKappaCompactObject.{u,v,w} τ x ↔
      HasSmallKappaFilteredColimits.{u,v,w} X τ ∧ IsSmallKappaCompact.{u,v,w} (SSet.const x) τ := by
  constructor
  · intro h
    refine ⟨h.1, fun hK c hc ↦ ?_⟩
    let : _ := hK.1
    exact (compactTestCone_iff_corepresenting x c).1 (h.2 hK c hc)
  · intro ⟨hex, h⟩
    refine ⟨hex, fun hK c hc ↦ ?_⟩
    let : _ := hK.1
    exact (compactTestCone_iff_corepresenting x c).2 (h hK c hc)

/-- The exact 5.3.4.15 provider supplies the fixed-rank closure used by
the original Cartesian pushout reduction. -/
private theorem compactSmallColimitsClosed_of_admitsSmallColimits
    {X : SSet.{u}} [X.Quasicategory] {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (hX : PresheafAmbient.AdmitsSmallColimits.{w,u} X)
    {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
    (hK : LeanFormalizations.Quasicategories.IsKappaSmall K τ)
    (c : simplicialRightCone K ⟶ X) (hc : IsColimitDiagram c)
    (hV : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u,v,w} τ
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) :
    IsKappaCompactObject.{u,v,w} τ (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) := by
  have hex : HasSmallKappaFilteredColimits.{u,v,w} X τ :=
    ⟨inferInstance, hτ, fun _ f ↦ hX f⟩
  refine (compactObject_iff_smallKappaCompact _).2 ⟨hex, ?_⟩
  have ha : SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) =
      simplicialRightConePoint.app K ≫ c := by
    apply SSet.yonedaEquiv.injective
    exact SSet.yonedaEquiv_const _
  rw [ha]
  have hex' : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u,v,w} X τ := by
    intro L hL hf f
    exact @hex.exists_colimit L hL hf f
  refine @isSmallKappaCompact_colimitConePoint.{u,v,w} K X inferInstance τ hτ @hex' hK c hc (fun k ↦ ?_)
  rw [SSet.const_comp]
  exact ((compactObject_iff_smallKappaCompact _).1 (hV k)).2

/-- Smaller-rank compact generators are compact at the prescribed larger
regular rank, as long as the required small colimits exist. -/
private theorem compactObject_of_smallerRank
    {X : SSet.{u}} [X.Quasicategory] {κ τ : Cardinal.{v}} (hκτ : κ ≤ τ) (hτ : τ.IsRegular)
    (hX : PresheafAmbient.AdmitsSmallColimits.{w,u} X) {x : X _⦋0⦌}
    (hx : IsKappaCompactObject.{u,v,w} κ x) : IsKappaCompactObject.{u,v,w} τ x := by
  refine ⟨⟨inferInstance, hτ, fun _ f ↦ hX f⟩, fun hK c hc ↦ ?_⟩
  exact hx.2 (HigherToposTheory.IsKappaFiltered.of_le hK hx.1.isRegular hκτ) c hc

private theorem compactObject_of_homotopyIso
    {X : SSet.{u}} [X.Quasicategory] {τ : Cardinal.{v}} {x y : X _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hx : IsKappaCompactObject.{u,v,w} τ x) : IsKappaCompactObject.{u,v,w} τ y := by
  have ha := (compactObject_iff_smallKappaCompact x).1 hx
  exact (compactObject_iff_smallKappaCompact y).2 ⟨ha.1, isSmallKappaCompact_of_retract
    (show Retract (HomotopyCategory.mk y) (HomotopyCategory.mk x) from
      ⟨e.inv, e.hom, e.inv_hom_id⟩) ha.2⟩

private theorem compactObject_of_initial
    {X : SSet.{u}} [X.Quasicategory] {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (hX : PresheafAmbient.AdmitsSmallColimits.{w,u} X) {x : X _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsInitial X x) :
    IsKappaCompactObject.{u,v,w} τ x := by
  let J := nerve (Discrete PEmpty.{u+1})
  let e := isInitialNerveDiscretePEmpty.{u}
  let c := (simplicialJoinLeftUnitIso e (Δ[0] : SSet.{u})).inv ≫ SSet.const x
  have hTip : simplicialJoinInr J Δ[0] ≫ c = SSet.const x := by
    dsimp only [c]
    rw [← simplicialJoinLeftUnitIso_hom e, Iso.hom_inv_id_assoc]
  have hc : IsColimitDiagram c := by
    apply (isColimitDiagram_iff_isInitial_of_isInitial e _).2
    rw [hTip, SSet.yonedaEquiv_const]
    exact hx
  have empty (d : SimplexCategoryᵒᵖ) : IsEmpty (J.obj d) :=
    ⟨fun z ↦ (z.obj 0).as.elim⟩
  let : FunctorToTypes.Small.{w} J := fun d ↦ by
    let : IsEmpty (J.obj d) := empty d
    exact small_of_injective (f := fun _ : J.obj d ↦ PUnit.unit) (fun a b _ ↦ isEmptyElim a)
  let : IsEmpty J.N := ⟨fun z ↦ (empty _).false z.simplex⟩
  have hJ : LeanFormalizations.Quasicategories.IsKappaSmall J τ :=
    HasCardinalLT.of_le ((isKappaSmall_aleph0_iff J).2 ⟨inferInstance⟩) hτ.aleph0_le
  have h := compactSmallColimitsClosed_of_admitsSmallColimits hτ hX hJ c hc
    (fun j ↦ False.elim ((empty _).false j))
  change IsKappaCompactObject.{u,v,w} τ (SSet.yonedaEquiv (simplicialJoinInr J Δ[0] ≫ c)) at h
  rw [hTip, SSet.yonedaEquiv_const] at h
  exact h

end HigherToposTheory.RelativeCompactCartesianPushout
