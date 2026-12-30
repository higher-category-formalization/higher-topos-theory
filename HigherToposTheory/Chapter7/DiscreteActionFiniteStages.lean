module

public import HigherToposTheory.Chapter7.FiniteInvariantStages
public import HigherToposTheory.Chapter7.WielandContinuousActions
public import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Comparing ordinary discrete actions and finite invariant stages

HTT Remark 7.1.6.14 (April 2017, printed p. 716 / PDF p. 734) uses continuous
sets with an action of a profinite group. We identify Mathlib's discrete continuous
actions with the full subcategory of group functors having continuous orbit maps,
then transport the finite invariant stage presentation to the Mathlib category.
The specialization to ordinary sheaves on Wieland's site concerns Warning 7.2.2.31.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped HigherToposTheory.WielandProfiniteSite

universe u

namespace HigherToposTheory.FiniteInvariantStages

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Regard an action functor as an action on its discrete topological carrier. -/
abbrev mathlibTopAction (X : (discreteContinuous G).FullSubcategory) :
    Action TopCat.{u} G :=
  (TopCat.discrete.mapAction G).obj ((Action.functorCategoryEquivalence (Type u) G).inverse.obj X.obj)

/-- Continuous orbit maps give a continuous action on a discrete carrier. -/
abbrev mathlibActionObj (X : (discreteContinuous G).FullSubcategory) :
    DiscreteContAction TopCat.{u} G :=
  ⟨⟨mathlibTopAction X, by
      change (mathlibTopAction X).IsContinuous
      let : DiscreteTopology ((forget₂ (Action TopCat G) TopCat).obj (mathlibTopAction X)) := by
        change DiscreteTopology (TopCat.discrete.obj (Carrier X.obj))
        infer_instance
      rw [Action.isContinuous_def, continuous_prod_of_discrete_right]
      exact X.property⟩,
    by change DiscreteTopology (TopCat.discrete.obj (Carrier X.obj)); infer_instance⟩

/-- The existing categorical-action equivalence, followed by the discrete topology functor. -/
def mathlibAction : (discreteContinuous G).FullSubcategory ⥤ DiscreteContAction TopCat.{u} G where
  obj := mathlibActionObj
  map f := ⟨⟨(TopCat.discrete.mapAction G).map
    ((Action.functorCategoryEquivalence (Type u) G).inverse.map f.hom)⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The action functor on the actual underlying set of a Mathlib discrete action. -/
abbrev mathlibActionFunctor (X : DiscreteContAction TopCat.{u} G) : SingleObj G ⥤ Type u :=
  (Action.functorCategoryEquivalence (Type u) G).functor.obj
    (((forget TopCat).mapAction G).obj X.obj.obj)

/-- A continuous group action on a discrete topological space has continuous orbit maps
into its underlying set endowed with the discrete topology. -/
abbrev fromMathlibActionObj (X : DiscreteContAction TopCat.{u} G) :
    (discreteContinuous G).FullSubcategory :=
  ⟨mathlibActionFunctor X, by
    intro x
    have hc := (Action.isContinuous_def X.obj.obj).mp X.obj.property
    change @Continuous G X.obj.obj.V _ ⊥ (fun g ↦ (X.obj.obj.ρ g).asHom x)
    rw [← X.property.eq_bot]
    exact hc.comp (continuous_id.prodMk continuous_const)⟩

/-- Forget the discrete topology and use the existing functor-category equivalence. -/
def fromMathlibAction : DiscreteContAction TopCat.{u} G ⥤ (discreteContinuous G).FullSubcategory where
  obj := fromMathlibActionObj
  map f := ⟨(Action.functorCategoryEquivalence (Type u) G).functor.map
    (((forget TopCat).mapAction G).map f.hom.hom)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The round trip on the group functor is the identity on each carrier. -/
def mathlibActionUnit (X : (discreteContinuous G).FullSubcategory) :
    X ≅ fromMathlibActionObj (mathlibActionObj X) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))

/-- The round trip on a discrete action is identified with the action by the identity
homeomorphism of its underlying discrete carrier. -/
def mathlibActionCounit (X : DiscreteContAction TopCat.{u} G) :
    mathlibActionObj (fromMathlibActionObj X) ≅ X := by
  letI : DiscreteTopology X.obj.obj.V := X.property
  letI : DiscreteTopology (mathlibActionObj (fromMathlibActionObj X)).obj.obj.V :=
    (mathlibActionObj (fromMathlibActionObj X)).property
  refine ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (Action.mkIso
    (TopCat.isoOfHomeo {
      toEquiv := Equiv.refl _
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }) ?_))
  intro g
  ext x
  rfl

/-- An equivalence of the two actual ordinary continuous-action categories. -/
def equivMathlibAction : (discreteContinuous G).FullSubcategory ≌ DiscreteContAction TopCat.{u} G where
  functor := mathlibAction
  inverse := fromMathlibAction
  unitIso := NatIso.ofComponents mathlibActionUnit (fun f ↦ by
    apply ObjectProperty.hom_ext
    ext i x
    rfl)
  counitIso := NatIso.ofComponents mathlibActionCounit (fun f ↦ by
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

/-- The categorical comparison preserves the actual action on each point. -/
@[simp]
theorem mathlibAction_apply (X : (discreteContinuous G).FullSubcategory)
    (g : G) (x : Carrier X.obj) :
    ((mathlibAction.obj X).obj.obj.ρ g).asHom x = act X.obj g x := rfl

/-- The inverse comparison recovers the actual Mathlib action on each point. -/
@[simp]
theorem fromMathlibAction_apply (X : DiscreteContAction TopCat.{u} G)
    (g : G) (x : X.obj.obj.V) :
    act (fromMathlibAction.obj X).obj g x = (X.obj.obj.ρ g).asHom x := rfl

/-- The categorical comparison preserves each equivariant function. -/
@[simp]
theorem mathlibAction_map_apply {X Y : (discreteContinuous G).FullSubcategory}
    (f : X ⟶ Y) (x : Carrier X.obj) :
    (mathlibAction.map f).hom.hom.hom x = f.hom.app (SingleObj.star G) x := rfl

/-- The inverse comparison also preserves each equivariant function. -/
@[simp]
theorem fromMathlibAction_map_apply {X Y : DiscreteContAction TopCat.{u} G}
    (f : X ⟶ Y) (x : X.obj.obj.V) :
    (fromMathlibAction.map f).hom.app (SingleObj.star G) x = f.hom.hom.hom x := rfl

/-- The existing directed diagram of finite invariant subactions, transported to Mathlib. -/
abbrev mathlibFiniteStages (X : DiscreteContAction TopCat.{u} G) :=
  continuousStages (fromMathlibAction.obj X) ⋙ mathlibAction

/-- The transported cocone has apex the original Mathlib discrete action. -/
def mathlibFiniteCocone (X : DiscreteContAction TopCat.{u} G) : Cocone (mathlibFiniteStages X) where
  pt := X
  ι := (mathlibAction.mapCocone (continuousCocone (fromMathlibAction.obj X))).ι ≫
    (Functor.const _).map (mathlibActionCounit X).hom

/-- The transported cocone uses the actual inclusion of each finite invariant subset. -/
@[simp]
theorem mathlibFiniteCocone_ι_apply (X : DiscreteContAction TopCat.{u} G)
    (s : Stage (fromMathlibAction.obj X).obj) (x : s.val) :
    ((mathlibFiniteCocone X).ι.app s).hom.hom.hom x = x.val := rfl

/-- Every stage has a finite actual carrier. -/
theorem finite_mathlibFiniteStages (X : DiscreteContAction TopCat.{u} G)
    (s : Stage (fromMathlibAction.obj X).obj) :
    Finite ((mathlibFiniteStages X).obj s).obj.obj.V := s.2.1.to_subtype

/-- For compact G, the transported stage cocone is colimiting in the actual Mathlib category. -/
def isColimit_mathlibFiniteCocone [CompactSpace G] (X : DiscreteContAction TopCat.{u} G) :
    IsColimit (mathlibFiniteCocone X) := by
  let E : (discreteContinuous G).FullSubcategory ≌ DiscreteContAction TopCat.{u} G := equivMathlibAction
  letI : (mathlibAction (G := G)).IsEquivalence := E.isEquivalence_functor
  exact IsColimit.ofIsoColimit
    (isColimitOfPreserves mathlibAction (isColimit_continuous (fromMathlibAction.obj X)))
    (Cocone.ext (mathlibActionCounit X) (fun _ ↦ rfl))

end HigherToposTheory.FiniteInvariantStages

namespace HigherToposTheory.WielandProfiniteSite

/-- The ordinary Wieland sheaf category in the group-functor model used for finite stages. -/
def wielandSheafEquivFiniteStageAction (p : ℕ) [Fact p.Prime] :
    Sheaf (wielandTopology p) (Type 0) ≌
      (FiniteInvariantStages.discreteContinuous (Multiplicative ℤ_[p])).FullSubcategory :=
  (wielandSheafEquivDiscreteAction p).trans FiniteInvariantStages.equivMathlibAction.symm

end HigherToposTheory.WielandProfiniteSite
