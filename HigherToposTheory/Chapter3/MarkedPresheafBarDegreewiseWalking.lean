module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseMono
public import HigherToposTheory.Chapter3.OrdinaryWalkingAttachmentLift
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarFamilyRelative
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all Mathlib.CategoryTheory.Enriched.EnrichedCat
import all Mathlib.CategoryTheory.Category.Cat
import all LeanFormalizations.Quasicategories.SimplicialWalkingArrow
import all HigherToposTheory.Chapter2.JoyalBergnerComparison

section

open CategoryTheory LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialWalkingArrow

private theorem walkingEnrichment_obj_surjective {U V : SSet.{u}} (i : U ⟶ V) :
    Function.Surjective (walkingSimplicialArrow.map i).obj := by
  intro a
  cases a
  · let z : (walkingSimplicialArrow.obj U : Type u) := by
      change SimplicialWalkingArrow U
      exact SimplicialWalkingArrow.source
    exact ⟨z, rfl⟩
  · let z : (walkingSimplicialArrow.obj U : Type u) := by
      change SimplicialWalkingArrow U
      exact SimplicialWalkingArrow.target
    exact ⟨z, rfl⟩

end

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialWalkingArrow
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {D : SmallSimplicialCategory.{u}} {F : MarkedSimplicialPresheafDiagram D}
  {x : D} {d : SimplexCategoryᵒᵖ} {v : (F.diagram.presheaf.value x).obj d}
  {K L : Type u} [SmallCategory K] [SmallCategory L]

private theorem degreeFactorization_arrow_eqToHom_of_label
    (J : L ⥤ degreeCat D d) {a b : DegreeFactorization J F x v} (g : a ⟶ b)
    (e : a.label = b.label)
    (h : (show DegreeFactorization.Hom a b from g).val = eqToHom e) :
    ∃ e' : a = b, g = eqToHom e' := by
  rcases a with ⟨a, α⟩
  rcases b with ⟨b, β⟩
  cases e
  change (show DegreeFactorization.Hom _ _ from g).val = 𝟙 a at h
  have w := (show DegreeFactorization.Hom _ _ from g).property
  rw [h, J.map_id] at w
  have w' : α = β := Decoration.ext
    ((Category.comp_id _).symm.trans w.1)
    (w.2.symm.trans (MarkedBarEvaluationFiber.barAct_id _ _))
  cases w'
  exact ⟨rfl, Subtype.ext h⟩

/-- No pair of nonidentity arrows becomes composable when decorating the
original label category, since arrows over identities are identities. -/
theorem degreeFactorization_no_composable_arrows (J : L ⥤ degreeCat D d)
    (hL : ∀ {a b c : L} (g : a ⟶ b) (h : b ⟶ c),
      (∃ e : a = b, g = eqToHom e) ∨ (∃ e : b = c, h = eqToHom e))
    {a b c : DegreeFactorization J F x v} (g : a ⟶ b) (h : b ⟶ c) :
    (∃ e : a = b, g = eqToHom e) ∨ (∃ e : b = c, h = eqToHom e) := by
  rcases hL (show DegreeFactorization.Hom a b from g).val
      (show DegreeFactorization.Hom b c from h).val with ⟨e, w⟩ | ⟨e, w⟩
  · exact Or.inl (degreeFactorization_arrow_eqToHom_of_label J g e w)
  · exact Or.inr (degreeFactorization_arrow_eqToHom_of_label J h e w)

/-- Each decoration over a label transfers uniquely to the corresponding
label of a functor which is bijective on objects. -/
theorem degreeFactorizationPrecompose_obj_bijective (J : L ⥤ degreeCat D d) (I : K ⥤ L)
    (hI : Function.Bijective I.obj) :
    Function.Bijective (DegreeFactorization.precompose (F := F) (x := x) (v := v) J I).obj := by
  refine ⟨degreeFactorizationPrecompose_obj_injective J I hI.1, ?_⟩
  rintro ⟨b, β⟩
  obtain ⟨a, ha⟩ := hI.2 b
  subst b
  exact ⟨⟨a, β⟩, rfl⟩

/-- The original decorated map over a faithful label inclusion with
bijective objects and no composable nonidentity arrows is a Bergner
cofibration after discrete enrichment. -/
theorem weakSaturation_bergnerGenerators_degreeFactorizationPrecompose
    (J : L ⥤ degreeCat D d) (I : K ⥤ L) [I.Faithful] (hI : Function.Bijective I.obj)
    (hL : ∀ {a b c : L} (g : a ⟶ b) (h : b ⟶ c),
      (∃ e : a = b, g = eqToHom e) ∨ (∃ e : b = c, h = eqToHom e)) :
    weakSaturation.{u} JoyalBergner.bergnerGenerators
      (discreteSimplicialMap (DegreeFactorization.precompose (F := F) (x := x) (v := v) J I).toCatHom) := by
  let T := DegreeFactorization.precompose (F := F) (x := x) (v := v) J I
  let : T.toCatHom.toFunctor.Faithful := degreeFactorizationPrecompose_faithful J I
  exact weakSaturation_bergnerGenerators_discrete_of_no_composable_arrows T.toCatHom
    (degreeFactorizationPrecompose_obj_bijective J I hI)
    (degreeFactorization_no_composable_arrows J hL)

private theorem walkingDegree_no_composable_arrows (V : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    {a b c : degreeCat (asSCat V) d} (g : a ⟶ b) (h : b ⟶ c) :
    (∃ e : a = b, g = eqToHom e) ∨ (∃ e : b = c, h = eqToHom e) := by
  cases a <;> cases b <;> cases c
  all_goals first
    | exact Or.inl ⟨rfl, Subsingleton.elim (α := PUnit) g _⟩
    | exact Or.inr ⟨rfl, Subsingleton.elim (α := PUnit) h _⟩
    | exact (show False from (show (⊥ : (𝟙_ SSet.{u}).Subcomplex).obj d from g).property).elim
    | exact (show False from (show (⊥ : (𝟙_ SSet.{u}).Subcomplex).obj d from h).property).elim

private theorem walkingDegree_obj_bijective {U V : SSet.{u}} (i : U ⟶ V) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (degreeFunctor (walkingSimplicialArrow.map i) d).obj := by
  constructor
  · intro a b h
    cases a <;> cases b <;> first | rfl | cases h
  · exact walkingEnrichment_obj_surjective i

private instance walkingDegreeMap_faithful {U V : SSet.{u}} (i : U ⟶ V) [Mono i]
    (d : SimplexCategoryᵒᵖ) : (degreeFunctor (walkingSimplicialArrow.map i) d).Faithful where
  map_injective {a b} g h e := by
    cases a <;> cases b
    · exact Subsingleton.elim (α := PUnit) g h
    · let : Mono (i.app d) := (NatTrans.mono_iff_mono_app i).1 inferInstance d
      change i.app d g = i.app d h at e
      exact (CategoryTheory.mono_iff_injective _).1 inferInstance e
    · exact (show False from (show (⊥ : (𝟙_ SSet.{u}).Subcomplex).obj d from g).property).elim
    · exact Subsingleton.elim (α := PUnit) g h

/-- The actual degreewise factorization of a walking simplicial Hom
attachment is a Bergner cofibration on discrete enrichment, with the
original connector and coefficient on the relabeling. -/
theorem weakSaturation_bergnerGenerators_degreeFactorization_walkingMap
    {U V : SSet.{u}} (i : U ⟶ V) [Mono i] (J : degreeCat (asSCat V) d ⥤ degreeCat D d) :
    weakSaturation.{u} JoyalBergner.bergnerGenerators
      (discreteSimplicialMap (DegreeFactorization.precompose (F := F) (x := x) (v := v) J
        (degreeFunctor (walkingSimplicialArrow.map i) d)).toCatHom) := by
  let : (degreeFunctor (walkingSimplicialArrow.map i) d).Faithful := walkingDegreeMap_faithful i d
  exact weakSaturation_bergnerGenerators_degreeFactorizationPrecompose J _ (walkingDegree_obj_bijective i d)
    (walkingDegree_no_composable_arrows V d)

/-- The same original walking Hom attachment gives a monomorphism of the
original decorated factorization nerves. -/
theorem mono_nerve_degreeFactorization_walkingMap {U V : SSet.{u}} (i : U ⟶ V) [Mono i]
    (J : degreeCat (asSCat V) d ⥤ degreeCat D d) :
    Mono (nerveFunctor.{u, u}.map (DegreeFactorization.precompose (F := F) (x := x) (v := v) J
      (degreeFunctor (walkingSimplicialArrow.map i) d)).toCatHom) := by
  let : (degreeFunctor (walkingSimplicialArrow.map i) d).Faithful := walkingDegreeMap_faithful i d
  exact mono_nerve_degreeFactorizationPrecompose J _ (walkingDegree_obj_bijective i d).1

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
