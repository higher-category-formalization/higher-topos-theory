module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
public import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
public import LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all HigherToposTheory.Chapter2.OppositeColimitDiagrams
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse

/-!
# Changing the universe of limit and colimit diagrams

Lifting a simplicial set to a larger universe, `SSet.uliftFunctor`, is fully
faithful and commutes with joins and with the overcategories and
undercategories of HTT 1.2.9. This file shows that it preserves and reflects
final and initial vertices, and therefore preserves and reflects limit and
colimit diagrams (HTT Definition 1.2.13.4).

* `isFinal_ulift_iff`, `isInitial_ulift_iff`
* `isLimitDiagram_ulift_iff`, `isColimitDiagram_ulift_iff`
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal IsInitial boundaryLastVertex
  fullyFaithfulSSetULift uliftStdIso uliftJoinStdIso uliftJoinStdIso_inl
  uliftJoinExtensionsIso uliftLeftJoinExtensionsIso joinExtensions leftJoinExtensions)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- The boundary of a standard simplex lifts to the boundary of the standard
simplex in the larger universe. -/
def uliftBoundaryIso (n : ℕ) :
    (SSet.uliftFunctor.{v, u}).obj (∂Δ[n] : SSet.{u}) ≅ (∂Δ[n] : SSet.{max u v}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private theorem isFinal_iso_iff {X Y : SSet.{u}} (e : X ≅ Y) (x : X _⦋0⦌) :
    IsFinal Y (e.hom.app (op ⦋0⦌) x) ↔ IsFinal X x := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsFinal.map_iso h e⟩
  have h' := IsFinal.map_iso h e.symm
  rwa [Iso.symm_hom, Iso.hom_inv_id_app_apply] at h'

set_option backward.isDefEq.respectTransparency false in
/-- A vertex is final exactly when its lift to a larger universe is final. -/
theorem isFinal_ulift_iff {X : SSet.{u}} {x : X _⦋0⦌} :
    IsFinal ((SSet.uliftFunctor.{v, u}).obj X) (ULift.up x) ↔ IsFinal X x := by
  let LL := SSet.uliftFunctor.{v, u}
  let ff := fullyFaithfulSSetULift.{u, v}
  constructor
  · intro h n f hf
    let b := uliftBoundaryIso.{u, v} (n + 1)
    let d := uliftStdIso.{u, v} ⦋n + 1⦌
    let f' := b.inv ≫ LL.map f
    have hv : f'.app (op ⦋0⦌) (boundaryLastVertex.{max u v} n) = ULift.up x := by
      change ULift.up (f.app (op ⦋0⦌) (boundaryLastVertex.{u} n)) = ULift.up x
      rw [hf]
    obtain ⟨g', hg'⟩ := h n f' hv
    refine ⟨ff.preimage (d.hom ≫ g'), ff.map_injective ?_⟩
    rw [Functor.map_comp, ff.map_preimage]
    have hi : LL.map (boundary (n + 1)).ι ≫ d.hom = b.hom ≫ (boundary (n + 1)).ι := rfl
    rw [← Category.assoc, hi, Category.assoc, hg', Iso.hom_inv_id_assoc]
  · intro h n f hf
    let b := uliftBoundaryIso.{u, v} (n + 1)
    let d := uliftStdIso.{u, v} ⦋n + 1⦌
    let f' := ff.preimage (b.hom ≫ f)
    have hv := congrArg (fun m : LL.obj (∂Δ[n + 1] : SSet.{u}) ⟶ LL.obj X ↦
      m.app (op ⦋0⦌) (ULift.up (boundaryLastVertex.{u} n))) (ff.map_preimage (b.hom ≫ f))
    change ULift.up (f'.app (op ⦋0⦌) (boundaryLastVertex n)) =
      f.app (op ⦋0⦌) (boundaryLastVertex n) at hv
    rw [hf] at hv
    obtain ⟨g, hg⟩ := h n f' (ULift.up.inj hv)
    refine ⟨d.inv ≫ LL.map g, ?_⟩
    apply (cancel_epi b.hom).1
    have hi : b.hom ≫ (boundary (n + 1)).ι = LL.map (boundary (n + 1)).ι ≫ d.hom := rfl
    rw [← Category.assoc, hi, Category.assoc, d.hom_inv_id_assoc, ← Functor.map_comp, hg]
    exact ff.map_preimage _

/-- Lifting the universe commutes with the simplicial opposite. -/
def uliftOpIso (X : SSet.{u}) :
    ((SSet.uliftFunctor.{v, u}).obj X).op ≅ (SSet.uliftFunctor.{v, u}).obj X.op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

/-- A vertex is initial exactly when its lift to a larger universe is initial. -/
theorem isInitial_ulift_iff {X : SSet.{u}} {x : X _⦋0⦌} :
    IsInitial ((SSet.uliftFunctor.{v, u}).obj X) (ULift.up x) ↔ IsInitial X x := by
  change IsFinal _ _ ↔ IsFinal _ _
  rw [← isFinal_iso_iff (uliftOpIso.{u, v} X)]
  exact isFinal_ulift_iff.{u, v} (x := SSet.opObjEquiv.symm x)

/-- The lift of a left cone is the left cone on the lifted simplicial set. -/
def uliftLeftConeIso (K : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).obj (simplicialLeftCone K) ≅
      simplicialLeftCone ((SSet.uliftFunctor.{v, u}).obj K) :=
  LeanFormalizations.Quasicategories.uliftStdJoinIso.{u, v} ⦋0⦌ K

/-- The left-cone comparison uses the join isomorphism with the actual lifted apex. -/
theorem uliftLeftConeIso_eq (K : SSet.{u}) :
    uliftLeftConeIso.{u, v} K =
      LeanFormalizations.Quasicategories.uliftJoinIso.{u, v} (Δ[0] : SSet.{u}) K ≪≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
          ((uliftStdIso.{u, v} ⦋0⦌).prod
            (Iso.refl ((SSet.uliftFunctor.{v, u}).obj K))) := by
  apply Iso.ext
  rfl

theorem uliftLeftConeIso_diagram (K : SSet.{u}) :
    simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{v, u}).obj K) ≫
        (uliftLeftConeIso.{u, v} K).inv =
      (SSet.uliftFunctor.{v, u}).map (simplicialLeftConeDiagram.app K) := by
  apply (Iso.comp_inv_eq _).2
  exact (LeanFormalizations.Quasicategories.uliftStdJoinIso_inr.{u, v} ⦋0⦌ K).symm

/-- The cone comparison takes the lifted apex inclusion to the actual apex. -/
theorem uliftLeftConeIso_point (K : SSet.{u}) :
    simplicialLeftConePoint.app ((SSet.uliftFunctor.{v, u}).obj K) ≫
        (uliftLeftConeIso.{u, v} K).inv =
      (LeanFormalizations.Quasicategories.uliftStdIso.{u, v} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{v, u}).map (simplicialLeftConePoint.app K) := by
  apply (Iso.comp_inv_eq _).2
  rw [Category.assoc]
  change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0]
      ((SSet.uliftFunctor.{v, u}).obj K) = _
  rw [show (SSet.uliftFunctor.{v, u}).map (simplicialLeftConePoint.app K) ≫
        (uliftLeftConeIso.{u, v} K).hom =
      (LeanFormalizations.Quasicategories.uliftStdIso.{u, v} ⦋0⦌).hom ≫
        simplicialLeftConePoint.app ((SSet.uliftFunctor.{v, u}).obj K) from
      LeanFormalizations.Quasicategories.uliftStdJoinIso_inl.{u, v} ⦋0⦌ K,
    Iso.inv_hom_id_assoc]
  rfl

/-- The lift of a right cone is the right cone on the lifted simplicial set. -/
def uliftRightConeIso (K : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).obj (simplicialRightCone K) ≅
      simplicialRightCone ((SSet.uliftFunctor.{v, u}).obj K) :=
  uliftJoinStdIso.{u, v} K ⦋0⦌

theorem uliftRightConeIso_diagram (K : SSet.{u}) :
    simplicialRightConeDiagram.app ((SSet.uliftFunctor.{v, u}).obj K) ≫
        (uliftRightConeIso.{u, v} K).inv =
      (SSet.uliftFunctor.{v, u}).map (simplicialRightConeDiagram.app K) := by
  apply (Iso.comp_inv_eq _).2
  exact (uliftJoinStdIso_inl.{u, v} K ⦋0⦌).symm

private theorem sharedOverConeVertex {K A : SSet.{u}} (p : K ⟶ A)
    (q : simplicialLeftCone K ⟶ A) (hq : simplicialLeftConeDiagram.app K ≫ q = p) :
    (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌)
      ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩) = Under.homMk q hq := by
  apply Under.UnderMorphism.ext
  rw [sharedOvercategoryVertex_right, Equiv.apply_symm_apply]
  rfl

private theorem sharedUnderConeVertex {K A : SSet.{u}} (p : K ⟶ A)
    (q : simplicialRightCone K ⟶ A) (hq : simplicialRightConeDiagram.app K ≫ q = p) :
    (simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌)
      ((simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩) = Under.homMk q hq := by
  apply Under.UnderMorphism.ext
  rw [sharedUndercategoryVertex_right, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A cone is a limit diagram exactly when its lift to a larger universe is a
limit diagram. -/
theorem isLimitDiagram_ulift_iff {K X : SSet.{u}} (q : simplicialLeftCone K ⟶ X) :
    IsLimitDiagram ((uliftLeftConeIso.{u, v} K).inv ≫ (SSet.uliftFunctor.{v, u}).map q) ↔
      IsLimitDiagram q := by
  let LL := SSet.uliftFunctor.{v, u}
  let p := simplicialLeftConeDiagram.app K ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let x := (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c
  let q' := (uliftLeftConeIso.{u, v} K).inv ≫ LL.map q
  have hq' : simplicialLeftConeDiagram.app (LL.obj K) ≫ q' = LL.map p := by
    rw [← Category.assoc, uliftLeftConeIso_diagram, ← Functor.map_comp]
  let e := uliftLeftJoinExtensionsIso.{u, v} p
  have he : e.hom.app (op ⦋0⦌) (ULift.up x) =
      (Under.homMk q' hq' : (leftJoinExtensions (LL.map p)) _⦋0⦌) := by
    apply Under.UnderMorphism.ext
    rw [show x = Under.homMk q rfl from sharedOverConeVertex _ _ _]
    simp only [e, uliftLeftJoinExtensionsIso, NatIso.ofComponents_hom_app]
    change (q' ≫ 𝟙 _ : _ ⟶ _) = q'
    exact Category.comp_id _
  let c' := (simplicialOvercategoryVertexEquiv (LL.map p)).symm ⟨q', hq'⟩
  have hv := sharedOverConeVertex (LL.map p) q' hq'
  have h1 : IsLimitDiagram q ↔ IsFinal (leftJoinExtensions p) x :=
    (isFinal_iso_iff (simplicialOvercategoryIsoShared p) c).symm
  have h2 : IsLimitDiagram q' ↔ IsFinal (simplicialOvercategory (LL.map p)) c' := by
    have h := isInfinityLimit_iff_isLimitDiagram (LL.map p) c'
    rw [show ((simplicialOvercategoryVertexEquiv (LL.map p)) c').val = q' by
      simp only [c', Equiv.apply_symm_apply]] at h
    exact h.symm
  rw [h1, h2, ← isFinal_iso_iff (simplicialOvercategoryIsoShared (LL.map p)) c', hv, ← he,
    isFinal_iso_iff e, isFinal_ulift_iff]

set_option backward.isDefEq.respectTransparency false in
/-- A cocone is a colimit diagram exactly when its lift to a larger universe is
a colimit diagram. -/
theorem isColimitDiagram_ulift_iff {K X : SSet.{u}} (q : simplicialRightCone K ⟶ X) :
    IsColimitDiagram ((uliftRightConeIso.{u, v} K).inv ≫ (SSet.uliftFunctor.{v, u}).map q) ↔
      IsColimitDiagram q := by
  let LL := SSet.uliftFunctor.{v, u}
  let p := simplicialRightConeDiagram.app K ≫ q
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let x := (simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) c
  let q' := (uliftRightConeIso.{u, v} K).inv ≫ LL.map q
  have hq' : simplicialRightConeDiagram.app (LL.obj K) ≫ q' = LL.map p := by
    rw [← Category.assoc, uliftRightConeIso_diagram, ← Functor.map_comp]
  let e := uliftJoinExtensionsIso.{u, v} p
  have he : e.hom.app (op ⦋0⦌) (ULift.up x) =
      (Under.homMk q' hq' : (joinExtensions (LL.map p)) _⦋0⦌) := by
    apply Under.UnderMorphism.ext
    rw [show x = Under.homMk q rfl from sharedUnderConeVertex _ _ _]
    simp only [e, uliftJoinExtensionsIso, NatIso.ofComponents_hom_app]
    change (q' ≫ 𝟙 _ : _ ⟶ _) = q'
    exact Category.comp_id _
  let c' := (simplicialUndercategoryVertexEquiv (LL.map p)).symm ⟨q', hq'⟩
  have hv := sharedUnderConeVertex (LL.map p) q' hq'
  have hinit {Y Z : SSet.{max u v}} (f : Y ≅ Z) (y : Y _⦋0⦌) :
      IsInitial Z (f.hom.app (op ⦋0⦌) y) ↔ IsInitial Y y :=
    isFinal_iso_iff (SSet.opFunctor.mapIso f) _
  have hinit' {Y Z : SSet.{u}} (f : Y ≅ Z) (y : Y _⦋0⦌) :
      IsInitial Z (f.hom.app (op ⦋0⦌) y) ↔ IsInitial Y y :=
    isFinal_iso_iff (SSet.opFunctor.mapIso f) _
  have h1 : IsColimitDiagram q ↔ IsInitial (joinExtensions p) x :=
    (hinit' (simplicialUndercategoryIsoShared p) c).symm
  have h2 : IsColimitDiagram q' ↔ IsInitial (simplicialUndercategory (LL.map p)) c' := by
    have h := isInfinityColimit_iff_isColimitDiagram (LL.map p) c'
    rw [show ((simplicialUndercategoryVertexEquiv (LL.map p)) c').val = q' by
      simp only [c', Equiv.apply_symm_apply]] at h
    exact h.symm
  rw [h1, h2, ← hinit (simplicialUndercategoryIsoShared (LL.map p)) c', hv, ← he,
    hinit e, isInitial_ulift_iff]

end

end HigherToposTheory
