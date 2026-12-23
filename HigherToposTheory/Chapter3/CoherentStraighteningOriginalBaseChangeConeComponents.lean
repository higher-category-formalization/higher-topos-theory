module

public import HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeMap
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeMap
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalTargetUnitCoherence
import all HigherToposTheory.Chapter2.CoherentStraighteningSourceChange
import all LeanFormalizations.Quasicategories.RightMappingComparison

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X T S : SSet.{u}} {D : SmallSimplicialCategory.{u}}

private theorem coherentRelativeConeSourceChange_inv_old (r : X ⟶ T) (p : T ⟶ S)
    (ψ : coherentRealization.obj S ⟶ D) (x : D) :
    (coherentRelativeConeSourceChange p ψ r).inv.obj
        ((coherentRelativeConeBase r (coherentRealization.map p ≫ ψ)).obj x) =
      (coherentRelativeConeBase (r ≫ p) ψ).obj x :=
  congrArg (fun f ↦ f.obj x) (coherentRelativeConeSourceChange_inv_base r p ψ)

private theorem coherentRelativeConeSourceChange_inv_apex (r : X ⟶ T) (p : T ⟶ S)
    (ψ : coherentRealization.obj S ⟶ D) :
    (coherentRelativeConeSourceChange p ψ r).inv.obj
        (coherentRelativeConeApex r (coherentRealization.map p ≫ ψ)) =
      coherentRelativeConeApex (r ≫ p) ψ :=
  congrArg (fun f ↦ f.obj (coherentConeVertex X)) (coherentRelativeConeSourceChange_inv_inl r p ψ)

private theorem coherentStraighteningSourceChange_inv_component_unmarked (r : X ⟶ T) (p : T ⟶ S)
    (ψ : coherentRealization.obj S ⟶ D) (x : D) :
    SimplicialPresheafDiagram.component ((coherentStraighteningSourceChange p ψ).inv.app (Over.mk r)) x =
    homMap (coherentRelativeConeSourceChange p ψ r).inv
      (coherentRelativeConeSourceChange_inv_old r p ψ x)
      (coherentRelativeConeSourceChange_inv_apex r p ψ) := by
  let e := coherentStraighteningSourceChange p ψ
  let d := e.app (Over.mk r)
  let c := coherentRelativeConeSourceChange p ψ r
  let l := SimplicialPresheafDiagram.component d.hom x
  let r' := SimplicialPresheafDiagram.component d.inv x
  let k := homMap c.inv (coherentRelativeConeSourceChange_inv_old r p ψ x)
    (coherentRelativeConeSourceChange_inv_apex r p ψ)
  have hr : l ≫ r' = 𝟙 _ := by
    rw [← SimplicialPresheafDiagram.component_comp, d.hom_inv_id, SimplicialPresheafDiagram.component_id]
  have hk : l ≫ k = 𝟙 _ := by
    change SimplicialPresheafDiagram.component (e.hom.app (Over.mk r)) x ≫ k = _
    rw [coherentStraighteningSourceChange_hom_component]
    exact (homMap_comp c.hom_inv_id _ _ (coherentRelativeConeSourceChange_inv_old r p ψ x)
      (coherentRelativeConeSourceChange_inv_apex r p ψ) rfl rfl).trans (homMap_id rfl rfl rfl)
  have hl : r' ≫ l = 𝟙 _ := by
    rw [← SimplicialPresheafDiagram.component_comp, d.inv_hom_id, SimplicialPresheafDiagram.component_id]
  calc
    r' = (r' ≫ l) ≫ r' := by rw [hl, Category.id_comp]
    _ = (r' ≫ l) ≫ k :=
      (Category.assoc _ _ _).trans ((congrArg (r' ≫ ·) (hr.trans hk.symm)).trans
        (Category.assoc _ _ _).symm)
    _ = k := by rw [hl, Category.id_comp]

end
end HigherToposTheory
