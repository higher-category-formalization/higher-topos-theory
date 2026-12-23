module

public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeComposition
public import HigherToposTheory.Chapter3.MarkedPresheafRestrictionComposition
public import HigherToposTheory.Chapter3.MarkedRestrictionNaturalComposition
import all HigherToposTheory.Chapter3.MarkedRefinedComponentCoherence
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeComposition
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeMap
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictionComposition
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem iso_inv_eqToHom_of_hom_eqToHom {C : Type*} [Category C]
    {X Y : C} (e : X ≅ Y) (h : X = Y) (he : e.hom = eqToHom h) :
    e.inv = eqToHom h.symm := by
  cases h
  rw [eqToHom_refl] at he ⊢
  exact (Category.comp_id e.inv).symm.trans ((congrArg (e.inv ≫ ·) he).symm.trans e.inv_hom_id)

private theorem restrictionCompositionIso_inv_component
    {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
    (F : MarkedSimplicialPresheafDiagram D) (x : A) :
    component ((markedRestrictionCompositionIso i j).inv.app F) x = 𝟙 (F.value (i.obj (j.obj x))) := by
  let e := (markedRestrictionCompositionIso i j).app F
  let h := (restrict_obj_comp_eq j i F).symm
  have he : e.hom = eqToHom h := markedRestrictionCompositionIso_hom_eqToHom j i F
  have hi : e.inv = eqToHom h.symm := iso_inv_eqToHom_of_hom_eqToHom e h he
  have hh : component (eqToHom h.symm) x = eqToHom
      (congrArg (fun (K : MarkedSimplicialPresheafDiagram A) ↦ K.value x) h.symm) :=
    component_eqToHom h.symm x
  let h' : F.value (i.obj (j.obj x)) = F.value (i.obj (j.obj x)) :=
    congrArg (fun (K : MarkedSimplicialPresheafDiagram A) ↦ K.value x) h.symm
  have h₀ : eqToHom h' = 𝟙 _ := by
    have hr : h' = rfl := Subsingleton.elim _ _
    rw [hr, eqToHom_refl]
  exact (congrArg (fun f ↦ component f x) hi).trans (hh.trans h₀)

variable {T S U : SSet.{u}} {B D E : SmallSimplicialCategory.{u}}
  (p : T ⟶ S) (i : B ⟶ D) (φ : coherentRealization.obj T ⟶ B)
  (ψ : coherentRealization.obj S ⟶ D) (h : coherentRealization.map p ≫ ψ = φ ≫ i)
  (q : S ⟶ U) (j : D ⟶ E) (θ : coherentRealization.obj U ⟶ E)
  (g : coherentRealization.map q ≫ θ = ψ ≫ j)

/-- The actual base-change units paste through the original left
straightening, with the exact pushforward and label comparisons. -/
private theorem markedBaseChangeUnit_paste (X : MarkedSSetOver T) :
    markedBaseChangeUnit p i φ ψ h X ≫
      (restrict i).map (markedBaseChangeUnit q j ψ θ g ((markedPush p).obj X)) ≫
      (markedRestrictionCompositionIso j i).inv.app
        ((coherentMarkedStraighteningFunctor θ).obj ((markedPush q).obj ((markedPush p).obj X))) ≫
      (restrict (i ≫ j)).map (markedStraighteningPushforwardLegCompare p q θ X) =
    markedBaseChangeUnit (p ≫ q) (i ≫ j) φ θ
      (originalBaseChangeConeMap_comp_label p i φ ψ h q j θ g) X := by
  apply marked_component_ext
  intro x
  let T := evaluate x
  change T.map (_ ≫ _ ≫ _ ≫ _) = T.map _
  rw [T.map_comp, T.map_comp, T.map_comp]
  change component (markedBaseChangeUnit p i φ ψ h X) x ≫
      component ((restrict i).map (markedBaseChangeUnit q j ψ θ g ((markedPush p).obj X))) x ≫
      component ((markedRestrictionCompositionIso j i).inv.app _) x ≫
      component ((restrict (i ≫ j)).map (markedStraighteningPushforwardLegCompare p q θ X)) x =
    component (markedBaseChangeUnit (p ≫ q) (i ≫ j) φ θ
      (originalBaseChangeConeMap_comp_label p i φ ψ h q j θ g) X) x
  rw [markedRestrict_component, restrictionCompositionIso_inv_component, markedRestrict_component]
  let d := component (markedBaseChangeUnit p i φ ψ h X) x
  let e := component (markedBaseChangeUnit q j ψ θ g ((markedPush p).obj X)) (i.obj x)
  let f := component (markedStraighteningPushforwardLegCompare p q θ X) (j.obj (i.obj x))
  calc
    _ = d ≫ e ≫ f := congrArg (fun t ↦ d ≫ e ≫ t) (Category.id_comp f)
    _ = _ := by
      apply MarkedSSet.hom_ext
      simp only [d, e, f, MarkedSSet.comp_hom]
      exact originalBaseChangeComponent_comp p i φ ψ h q j θ g X x

end
end HigherToposTheory
