module

public import HigherToposTheory.Chapter3.CoherentStraighteningOriginalConeCoherence
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalConeCoherence
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningSourceChange
import all Mathlib.CategoryTheory.Limits.HasLimits

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {X T S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}

private def transportConeLabel (r : X ⟶ T) {φ ψ : coherentRealization.obj T ⟶ B}
    (h : φ = ψ) : coherentRelativeCone r φ ⟶ coherentRelativeCone r ψ :=
  eqToHom (congrArg (coherentRelativeCone r) h)

private theorem transportConeLabel_base (r : X ⟶ T) {φ ψ : coherentRealization.obj T ⟶ B}
    (h : φ = ψ) (x : B) :
    (transportConeLabel r h).obj ((coherentRelativeConeBase r φ).obj x) =
      (coherentRelativeConeBase r ψ).obj x := by
  subst ψ
  rfl

private theorem transportConeLabel_apex (r : X ⟶ T) {φ ψ : coherentRealization.obj T ⟶ B}
    (h : φ = ψ) :
    (transportConeLabel r h).obj (coherentRelativeConeApex r φ) = coherentRelativeConeApex r ψ := by
  subst ψ
  rfl

private theorem transportStraighteningLabel_component (r : X ⟶ T)
    {φ ψ : coherentRealization.obj T ⟶ B} (h : φ = ψ) (x : B) :
    SimplicialPresheafDiagram.component
      (eqToHom (congrArg (fun g ↦ (coherentStraighteningFunctor g).obj (Over.mk r)) h)) x =
    homMap (transportConeLabel r h) (transportConeLabel_base r h x) (transportConeLabel_apex r h) := by
  subst ψ
  rw [eqToHom_refl, SimplicialPresheafDiagram.component_id]
  rfl

private theorem relativeConeSourceChange_old (r : X ⟶ T) (p : T ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (x : B) :
    ((coherentRelativeConeSourceChange p φ r).hom).obj ((coherentRelativeConeBase (r ≫ p) φ).obj x) =
      (coherentRelativeConeBase r (coherentRealization.map p ≫ φ)).obj x :=
  congrArg (fun f ↦ f.obj x) (coherentRelativeConeSourceChange_base p φ r)

private theorem homMap_mixedConeCoherence (r : X ⟶ T) (p : T ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (x : B) :
    homMap (coneTargetMap φ i (r ≫ p)) (coneTargetMap_old φ i (r ≫ p) x)
        (coneTargetMap_vertex φ i (r ≫ p)) ≫
      homMap (coherentRelativeConeSourceChange p (φ ≫ i) r).hom
        (relativeConeSourceChange_old r p (φ ≫ i) (i.obj x)) (coherentRelativeConeSourceChange_apex p (φ ≫ i) r) =
    homMap (coherentRelativeConeSourceChange p φ r).hom
        (relativeConeSourceChange_old r p φ x) (coherentRelativeConeSourceChange_apex p φ r) ≫
      homMap (coneTargetMap (coherentRealization.map p ≫ φ) i r)
        (coneTargetMap_old (coherentRealization.map p ≫ φ) i r x)
        (coneTargetMap_vertex (coherentRealization.map p ≫ φ) i r) ≫
      homMap (transportConeLabel r (Category.assoc (coherentRealization.map p) φ i))
        (transportConeLabel_base r (Category.assoc (coherentRealization.map p) φ i) (i.obj x))
        (transportConeLabel_apex r (Category.assoc (coherentRealization.map p) φ i)) := by
  let w := coneTargetMap φ i (r ≫ p) ≫ (coherentRelativeConeSourceChange p (φ ≫ i) r).hom
  let y := (coherentRelativeConeSourceChange p φ r).hom ≫ coneTargetMap (coherentRealization.map p ≫ φ) i r
  let t := transportConeLabel r (Category.assoc (coherentRealization.map p) φ i)
  have hw : y ≫ t = w := (Category.assoc _ _ _).trans
    (coherentRelativeConeSourceTargetChange r p φ i).symm
  let w₀ := (congrArg (coherentRelativeConeSourceChange p (φ ≫ i) r).hom.obj
    (coneTargetMap_old φ i (r ≫ p) x)).trans (relativeConeSourceChange_old r p (φ ≫ i) (i.obj x))
  let w₁ := (congrArg (coherentRelativeConeSourceChange p (φ ≫ i) r).hom.obj
    (coneTargetMap_vertex φ i (r ≫ p))).trans (coherentRelativeConeSourceChange_apex p (φ ≫ i) r)
  let y₀ := (congrArg (coneTargetMap (coherentRealization.map p ≫ φ) i r).obj
    (relativeConeSourceChange_old r p φ x)).trans (coneTargetMap_old (coherentRealization.map p ≫ φ) i r x)
  let y₁ := (congrArg (coneTargetMap (coherentRealization.map p ≫ φ) i r).obj
    (coherentRelativeConeSourceChange_apex p φ r)).trans (coneTargetMap_vertex (coherentRealization.map p ≫ φ) i r)
  let s₀ := relativeConeSourceChange_old r p φ x
  let s₁ := coherentRelativeConeSourceChange_apex p φ r
  let u₀ := coneTargetMap_old (coherentRealization.map p ≫ φ) i r x
  let u₁ := coneTargetMap_vertex (coherentRealization.map p ≫ φ) i r
  let t₀ := transportConeLabel_base r (Category.assoc (coherentRealization.map p) φ i) (i.obj x)
  let t₁ := transportConeLabel_apex r (Category.assoc (coherentRealization.map p) φ i)
  let z := homMap t t₀ t₁
  have hLeft := homMap_comp (H := w) rfl (coneTargetMap_old φ i (r ≫ p) x)
    (coneTargetMap_vertex φ i (r ≫ p)) (relativeConeSourceChange_old r p (φ ≫ i) (i.obj x))
    (coherentRelativeConeSourceChange_apex p (φ ≫ i) r) w₀ w₁
  have hRight := homMap_comp hw y₀ y₁ t₀ t₁ w₀ w₁
  have hY := homMap_comp (H := y) rfl s₀ s₁ u₀ u₁ y₀ y₁
  exact hLeft.trans (hRight.symm.trans
    ((congrArg (· ≫ z) hY.symm).trans (Category.assoc _ _ _)))

/-- The exact unmarked target-change units commute with source change,
with the original restrictions and apex transports. -/
private theorem coherentStraighteningSourceTargetUnit (r : X ⟶ T) (p : T ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) :
    targetUnit φ i (Over.mk (r ≫ p)) ≫
        (SimplicialPresheafDiagram.restrict i).map ((coherentStraighteningSourceChange p (φ ≫ i)).hom.app (Over.mk r)) =
    (coherentStraighteningSourceChange p φ).hom.app (Over.mk r) ≫
      targetUnit (coherentRealization.map p ≫ φ) i (Over.mk r) ≫
      (SimplicialPresheafDiagram.restrict i).map (eqToHom (congrArg
        (fun g ↦ (coherentStraighteningFunctor g).obj (Over.mk r))
        (Category.assoc (coherentRealization.map p) φ i))) := by
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  simp only [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.restrict_component,
    targetUnit_component, coherentStraighteningSourceChange_hom_component]
  let e := Category.assoc (coherentRealization.map p) φ i
  have hz := transportStraighteningLabel_component r e (i.obj x)
  rw [hz]
  exact homMap_mixedConeCoherence r p φ i x

end
end HigherToposTheory
