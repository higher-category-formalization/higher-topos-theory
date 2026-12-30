module

public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
public import HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeComponents
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeComponents
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeMap
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalTargetUnitCoherence
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalTargetUnitCoherence
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {X T S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
  (p : T ⟶ S) (i : B ⟶ D) (φ : coherentRealization.obj T ⟶ B)
  (ψ : coherentRealization.obj S ⟶ D) (h : coherentRealization.map p ≫ ψ = φ ≫ i)

private theorem homMap_originalBaseChangeConeMap (r : X ⟶ T) (x : B) :
    homMap (coneTargetMap φ i r) (coneTargetMap_old φ i r x) (coneTargetMap_vertex φ i r) ≫
      homMap (transportConeLabel r h.symm)
        (transportConeLabel_base r h.symm (i.obj x)) (transportConeLabel_apex r h.symm) ≫
      homMap (coherentRelativeConeSourceChange p ψ r).inv
        (coherentRelativeConeSourceChange_inv_old r p ψ (i.obj x))
        (coherentRelativeConeSourceChange_inv_apex r p ψ) =
    homMap (originalBaseChangeConeMap r p i φ ψ h) (originalBaseChangeConeMap_old r p i φ ψ h x)
      (originalBaseChangeConeMap_apex r p i φ ψ h) := by
  let f := coneTargetMap φ i r
  let g := transportConeLabel r h.symm
  let a := (coherentRelativeConeSourceChange p ψ r).inv
  let w := originalBaseChangeConeMap r p i φ ψ h
  let k₀ := coneTargetMap_old φ i r x
  let k₁ := coneTargetMap_vertex φ i r
  let g₀ := transportConeLabel_base r h.symm (i.obj x)
  let g₁ := transportConeLabel_apex r h.symm
  let a₀ := coherentRelativeConeSourceChange_inv_old r p ψ (i.obj x)
  let a₁ := coherentRelativeConeSourceChange_inv_apex r p ψ
  let y := f ≫ g
  let y₀ := (congrArg g.obj k₀).trans g₀
  let y₁ := (congrArg g.obj k₁).trans g₁
  have hy := homMap_comp (H := y) rfl k₀ k₁ g₀ g₁ y₀ y₁
  have hw : y ≫ a = w := Category.assoc _ _ _
  have h' := homMap_comp hw y₀ y₁ a₀ a₁ (originalBaseChangeConeMap_old r p i φ ψ h x)
    (originalBaseChangeConeMap_apex r p i φ ψ h)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ homMap a a₀ a₁) hy).trans h')

private theorem forget_markedSourceChangeUnit (X : MarkedSSetOver T) :
    (forget (B := D)).map (markedSourceChangeUnit p i φ ψ h X) =
      eqToHom (congrArg (fun v ↦ (coherentStraighteningFunctor v).obj (Over.mk X.hom.hom)) h.symm) ≫
      (coherentStraighteningSourceChange p ψ).inv.app (Over.mk X.hom.hom) := by
  unfold markedSourceChangeUnit
  rw [Functor.map_comp, eqToHom_map]
  rfl

/-- The unit of the original marked base-change comparison is induced
on each original label by the actual map of relative cones. -/
private theorem markedBaseChangeUnit_component (X : MarkedSSetOver T) (x : B) :
    (component (markedBaseChangeUnit p i φ ψ h X) x).hom =
      homMap (originalBaseChangeConeMap X.hom.hom p i φ ψ h)
        (originalBaseChangeConeMap_old X.hom.hom p i φ ψ h x)
        (originalBaseChangeConeMap_apex X.hom.hom p i φ ψ h) := by
  let V := forget (B := B)
  let R := SimplicialPresheafDiagram.restrict i
  let u := originalMarkedTargetUnit φ i X
  let v := markedSourceChangeUnit p i φ ψ h X
  let r := X.hom.hom
  rw [markedBaseChangeUnit_source_target, component_hom]
  change SimplicialPresheafDiagram.component (V.map (u ≫ (restrict i).map v)) x = _
  rw [V.map_comp, forget_restrict_map, forget_originalMarkedTargetUnit, forget_markedSourceChangeUnit,
    SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.restrict_component,
    SimplicialPresheafDiagram.component_comp, targetUnit_component,
    coherentStraighteningSourceChange_inv_component_unmarked]
  have ht := transportStraighteningLabel_component r h.symm (i.obj x)
  rw [ht]
  exact homMap_originalBaseChangeConeMap p i φ ψ h r x

end
end HigherToposTheory
