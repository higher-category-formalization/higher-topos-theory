module

public import HigherToposTheory.Chapter7.WielandProfiniteSite
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.Algebra.Group.Action.TypeTags

/-!
# Wieland's continuous actions as Mathlib discrete continuous actions

The continuous sets in HTT Warning 7.2.2.31 (April 2017, printed p. 736, PDF p. 754)
are equivalent to Mathlib's category `DiscreteContAction TopCat (Multiplicative ℤ_[p])`.
The comparison uses the multiplicative notation for the additive group of p-adic integers
and equips each carrier with the discrete topology. No sheaf-topos existence or
cohomological dimension assertion is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace HigherToposTheory.WielandProfiniteSite

/-- Mathlib's continuous-action construction requires an explicit factorization of the
forgetful functor through `TopCat`, even for `TopCat` itself. -/
scoped instance topCatHasForget₂Self : HasForget₂ TopCat.{u} TopCat.{u} where
  forget₂ := 𝟭 _
  forget_comp := rfl

variable {p : ℕ} [Fact p.Prime]

/-- A continuous set, regarded as an action on its discrete topological space. -/
abbrev toTopAction (X : ContinuousZpSet.{u} p) : Action TopCat.{u} (Multiplicative ℤ_[p]) :=
  (TopCat.discrete.mapAction (Multiplicative ℤ_[p])).obj
    (Action.ofMulAction (Multiplicative ℤ_[p]) X.carrier)

/-- The Mathlib discrete continuous action associated to a continuous set. -/
abbrev toDiscreteActionObj (X : ContinuousZpSet.{u} p) :
    DiscreteContAction TopCat.{u} (Multiplicative ℤ_[p]) :=
  ⟨⟨toTopAction X, by
      change (toTopAction X).IsContinuous
      rw [Action.isContinuous_def]
      exact X.continuous_vadd⟩,
    by change DiscreteTopology (TopCat.discrete.obj X.carrier); infer_instance⟩

/-- The comparison on objects and equivariant maps. -/
def toDiscreteAction :
    ContinuousZpSet.{u} p ⥤ DiscreteContAction TopCat.{u} (Multiplicative ℤ_[p]) where
  obj := toDiscreteActionObj
  map f := ⟨⟨{ hom := TopCat.discrete.map (↾f.toFun)
               comm := fun g ↦ by
                 ext x
                 exact f.map_vadd' g.toAdd x }⟩⟩
  map_id X := rfl
  map_comp f g := rfl

/-- Forget the discrete topology and regard the action as an additive action. -/
abbrev fromDiscreteActionObj (X : DiscreteContAction TopCat.{u} (Multiplicative ℤ_[p])) :
    ContinuousZpSet.{u} p where
  carrier := X.obj.obj.V
  action := Additive.addAction (α := Multiplicative ℤ_[p])
  isOpen_stabilizer := by
    intro x
    let : ContinuousSMul (Multiplicative ℤ_[p]) X.obj.obj.V := X.obj.property
    let : DiscreteTopology X.obj.obj.V := X.property
    exact stabilizer_isOpen (Multiplicative ℤ_[p]) x

/-- The inverse comparison on objects and equivariant maps. -/
def fromDiscreteAction :
    DiscreteContAction TopCat.{u} (Multiplicative ℤ_[p]) ⥤ ContinuousZpSet.{u} p where
  obj := fromDiscreteActionObj
  map {X Y} f :=
    { toFun := f.hom.hom.hom
      map_vadd' := fun g x ↦ by
        exact congrArg (fun k : X.obj.obj.V ⟶ Y.obj.obj.V ↦ k x)
          (f.hom.hom.comm (Multiplicative.ofAdd g)) }
  map_id X := ContinuousZpSet.Hom.ext fun _ ↦ rfl
  map_comp f g := ContinuousZpSet.Hom.ext fun _ ↦ rfl

/-- The original action and its round trip have identical underlying carriers and action. -/
def discreteActionUnit (X : ContinuousZpSet.{u} p) :
    X ≅ fromDiscreteActionObj (toDiscreteActionObj X) where
  hom := ⟨id, fun _ _ ↦ rfl⟩
  inv := ⟨id, fun _ _ ↦ rfl⟩
  hom_inv_id := ContinuousZpSet.Hom.ext fun _ ↦ rfl
  inv_hom_id := ContinuousZpSet.Hom.ext fun _ ↦ rfl

/-- Equipping the underlying carrier of a discrete action with the discrete topology recovers
that action via the identity homeomorphism. -/
def discreteActionCounit (X : DiscreteContAction TopCat.{u} (Multiplicative ℤ_[p])) :
    toDiscreteActionObj (fromDiscreteActionObj X) ≅ X := by
  letI : DiscreteTopology X.obj.obj.V := X.property
  letI : DiscreteTopology (toDiscreteActionObj (fromDiscreteActionObj X)).obj.obj.V :=
    (toDiscreteActionObj (fromDiscreteActionObj X)).property
  refine ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (Action.mkIso
    (TopCat.isoOfHomeo {
      toEquiv := Equiv.refl _
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }) ?_))
  intro g
  ext x
  rfl

/-- The actual equivalence with Mathlib's discrete continuous actions. -/
def continuousZpSetEquivDiscreteAction :
    ContinuousZpSet.{u} p ≌ DiscreteContAction TopCat.{u} (Multiplicative ℤ_[p]) where
  functor := toDiscreteAction
  inverse := fromDiscreteAction
  unitIso := NatIso.ofComponents (fun X ↦ discreteActionUnit X) (fun f ↦ by
    apply ContinuousZpSet.Hom.ext
    intro x
    rfl)
  counitIso := NatIso.ofComponents (fun X ↦ discreteActionCounit X) (fun f ↦ by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    ext x
    rfl)
  functor_unitIso_comp X := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    ext x
    rfl

/-- The comparison sends an additive translation to the same action on the discrete space. -/
@[simp]
theorem toDiscreteAction_smul (X : ContinuousZpSet.{u} p) (g : ℤ_[p]) (x : X.carrier) :
    ((toDiscreteAction.obj X).obj.obj.ρ (Multiplicative.ofAdd g)).asHom x = g +ᵥ x := rfl

/-- The comparison preserves the underlying equivariant function. -/
@[simp]
theorem toDiscreteAction_map_apply {X Y : ContinuousZpSet.{u} p} (f : X ⟶ Y) (x : X.carrier) :
    (toDiscreteAction.map f).hom.hom.hom x = f.toFun x := rfl

/-- The inverse comparison preserves the underlying equivariant function. -/
@[simp]
theorem fromDiscreteAction_map_apply
    {X Y : DiscreteContAction TopCat.{u} (Multiplicative ℤ_[p])} (f : X ⟶ Y) (x : X.obj.obj.V) :
    (fromDiscreteAction.map f).toFun x = f.hom.hom.hom x := rfl

/-- Ordinary sheaves on Wieland's site are equivalent to Mathlib discrete continuous actions. -/
def wielandSheafEquivDiscreteAction (p : ℕ) [Fact p.Prime] :
    Sheaf (wielandTopology p) (Type u) ≌ DiscreteContAction TopCat.{u} (Multiplicative ℤ_[p]) :=
  (wielandSheafEquivContinuousZpSet p).trans continuousZpSetEquivDiscreteAction

end HigherToposTheory.WielandProfiniteSite
