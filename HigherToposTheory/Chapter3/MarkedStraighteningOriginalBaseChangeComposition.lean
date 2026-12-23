module

public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeComponent
public import HigherToposTheory.Chapter3.MarkedPresheafRestrictionComposition
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeComponent
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeMap
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictionComposition
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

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

variable {X U T S : SSet.{u}} {B D E : SmallSimplicialCategory.{u}}

private def transportConeSourceLeg {a b : X ⟶ U} (θ : coherentRealization.obj U ⟶ E)
    (e : a = b) : coherentRelativeCone a θ ⟶ coherentRelativeCone b θ :=
  eqToHom (congrArg (fun f ↦ coherentRelativeCone f θ) e)

private theorem transportConeSourceLeg_old {a b : X ⟶ U} (θ : coherentRealization.obj U ⟶ E)
    (e : a = b) (x : E) :
    (transportConeSourceLeg θ e).obj ((coherentRelativeConeBase a θ).obj x) =
      (coherentRelativeConeBase b θ).obj x := by
  subst b
  rfl

private theorem transportConeSourceLeg_apex {a b : X ⟶ U} (θ : coherentRealization.obj U ⟶ E)
    (e : a = b) :
    (transportConeSourceLeg θ e).obj (coherentRelativeConeApex a θ) =
      coherentRelativeConeApex b θ := by
  subst b
  rfl

private def transportMarkedStraighteningLeg (M : MarkedSSet.{u})
    {a b : M.obj ⟶ U} (θ : coherentRealization.obj U ⟶ E) (e : a = b) :
    coherentMarkedStraightening M a θ ⟶ coherentMarkedStraightening M b θ :=
  eqToHom (congrArg (fun f ↦ coherentMarkedStraightening M f θ) e)

private theorem transportMarkedStraighteningLeg_component (M : MarkedSSet.{u})
    {a b : M.obj ⟶ U} (θ : coherentRealization.obj U ⟶ E) (e : a = b) (x : E) :
    (component (transportMarkedStraighteningLeg M θ e) x).hom =
    homMap (transportConeSourceLeg θ e) (transportConeSourceLeg_old θ e x)
      (transportConeSourceLeg_apex θ e) := by
  subst b
  change SimplicialPresheafDiagram.component (𝟙 _) x = _
  rw [SimplicialPresheafDiagram.component_id]
  rfl

variable (r : X ⟶ T) (p : T ⟶ S) (i : B ⟶ D)
  (φ : coherentRealization.obj T ⟶ B) (ψ : coherentRealization.obj S ⟶ D)
  (h : coherentRealization.map p ≫ ψ = φ ≫ i)
  (q : S ⟶ U) (j : D ⟶ E) (θ : coherentRealization.obj U ⟶ E)
  (g : coherentRealization.map q ≫ θ = ψ ≫ j)

private theorem originalBaseChangeConeMap_comp_enriched (x : B) :
    homMap (originalBaseChangeConeMap r p i φ ψ h) (originalBaseChangeConeMap_old r p i φ ψ h x)
        (originalBaseChangeConeMap_apex r p i φ ψ h) ≫
      homMap (originalBaseChangeConeMap (r ≫ p) q j ψ θ g)
        (originalBaseChangeConeMap_old (r ≫ p) q j ψ θ g (i.obj x))
        (originalBaseChangeConeMap_apex (r ≫ p) q j ψ θ g) ≫
      homMap (transportConeSourceLeg θ (Category.assoc r p q))
        (transportConeSourceLeg_old θ (Category.assoc r p q) (j.obj (i.obj x)))
        (transportConeSourceLeg_apex θ (Category.assoc r p q)) =
    homMap (originalBaseChangeConeMap r (p ≫ q) (i ≫ j) φ θ
        (originalBaseChangeConeMap_comp_label p i φ ψ h q j θ g))
      (originalBaseChangeConeMap_old r (p ≫ q) (i ≫ j) φ θ _ x)
      (originalBaseChangeConeMap_apex r (p ≫ q) (i ≫ j) φ θ _) := by
  let f := originalBaseChangeConeMap r p i φ ψ h
  let k := originalBaseChangeConeMap (r ≫ p) q j ψ θ g
  let e := Category.assoc r p q
  let s := transportConeSourceLeg θ e
  let w := originalBaseChangeConeMap r (p ≫ q) (i ≫ j) φ θ
    (originalBaseChangeConeMap_comp_label p i φ ψ h q j θ g)
  let a := f ≫ k
  let f₀ := originalBaseChangeConeMap_old r p i φ ψ h x
  let f₁ := originalBaseChangeConeMap_apex r p i φ ψ h
  let k₀ := originalBaseChangeConeMap_old (r ≫ p) q j ψ θ g (i.obj x)
  let k₁ := originalBaseChangeConeMap_apex (r ≫ p) q j ψ θ g
  let a₀ := (congrArg k.obj f₀).trans k₀
  let a₁ := (congrArg k.obj f₁).trans k₁
  let s₀ := transportConeSourceLeg_old θ e (j.obj (i.obj x))
  let s₁ := transportConeSourceLeg_apex θ e
  let z := homMap s s₀ s₁
  have ha := homMap_comp (H := a) rfl f₀ f₁ k₀ k₁ a₀ a₁
  have hw : a ≫ s = w := (Category.assoc _ _ _).trans (originalBaseChangeConeMap_comp r p i φ ψ h q j θ g)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z) ha).trans (homMap_comp hw a₀ a₁ s₀ s₁ _ _))

private abbrev markedPush (p : T ⟶ S) := Over.map (sharp.map p)

private def markedStraighteningPushforwardLegCompare (X : MarkedSSetOver T) :
    (coherentMarkedStraighteningFunctor θ).obj ((markedPush q).obj ((markedPush p).obj X)) ⟶
      (coherentMarkedStraighteningFunctor θ).obj ((markedPush (p ≫ q)).obj X) :=
  transportMarkedStraighteningLeg X.left θ (Category.assoc X.hom.hom p q)

private theorem originalBaseChangeComponent_comp (X : MarkedSSetOver T) (x : B) :
    (component (markedBaseChangeUnit p i φ ψ h X) x).hom ≫
      (component (markedBaseChangeUnit q j ψ θ g ((markedPush p).obj X)) (i.obj x)).hom ≫
      (component (markedStraighteningPushforwardLegCompare p q θ X) (j.obj (i.obj x))).hom =
    (component (markedBaseChangeUnit (p ≫ q) (i ≫ j) φ θ
      (originalBaseChangeConeMap_comp_label p i φ ψ h q j θ g) X) x).hom := by
  rw [markedBaseChangeUnit_component, markedBaseChangeUnit_component, markedBaseChangeUnit_component]
  have ht : (component (markedStraighteningPushforwardLegCompare p q θ X) (j.obj (i.obj x))).hom =
      homMap (transportConeSourceLeg θ (Category.assoc X.hom.hom p q))
        (transportConeSourceLeg_old θ (Category.assoc X.hom.hom p q) (j.obj (i.obj x)))
        (transportConeSourceLeg_apex θ (Category.assoc X.hom.hom p q)) :=
    transportMarkedStraighteningLeg_component X.left θ _ _
  rw [ht]
  exact originalBaseChangeConeMap_comp_enriched X.hom.hom p i φ ψ h q j θ g x

end
end HigherToposTheory
