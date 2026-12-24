module

public import HigherToposTheory.Chapter5.EquationalTheories
public import HigherToposTheory.Chapter5.GroupIndCompletion
public import HigherToposTheory.Chapter5.IndOrdinaryCategories
public import HigherToposTheory.Chapter5.OrdinaryIndCompletion
import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction

/-!
# Ind-categories of finitely presented algebraic structures

[HTT Example 5.3.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=398), April 9, 2017,
printed p. 380. The category of groups is the Ind-category of the category of finitely presented
groups, and "group" may be replaced by any structure given by algebraic operations which satisfy
equational axioms. The case of groups is `groupsEquivIndFinitelyPresented`. This file treats an
arbitrary finitary equational theory `T` with a set of sorts, and relates both to the Ind-categories
of HTT Definition 5.3.5.1.

* `EquationalTheory.modelsEquivIndFinitelyPresented`: the category of models of `T` is equivalent
  to `Ind` of its finitely presented models, by restricted Yoneda, and this equivalence extends the
  Yoneda embedding.
* `IsOrdinaryIndCompletion.exists_isCategoricalEquivalence_indObjects_nerve`: if a small category
  `C` satisfies the recognition criterion in `D`, then the quasicategory `Ind(N(C))` is equivalent
  to `N(D)`.
* `EquationalTheory.exists_isCategoricalEquivalence_indObjects_nerve_models` and
  `exists_isCategoricalEquivalence_indObjects_nerve_groups`: this applies to small models of the
  categories of finitely presented models of `T` and of finitely presented groups.

A theory has a set of sorts, for example one sort for groups and two sorts for a ring together with
a module. Each operation has finitely many arguments. We read this as part of the meaning of
"algebraic operation" in the example: it makes filtered colimits of models agree with those of the
underlying sets.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The nerve of a recognized Ind-category -/

/-- The nerve of an equivalence of categories is a categorical equivalence. -/
private theorem isCategoricalEquivalence_nerveMap_equivalence {A B : Type u} [SmallCategory A]
    [SmallCategory B] (F : A ⥤ B) [F.IsEquivalence] :
    SimplicialMap.IsCategoricalEquivalence (nerveMap F) := by
  refine (SimplicialMap.isGeometricEquivalence_iff _).2
    ⟨isFullyFaithful_nerveMap (.ofFullyFaithful F), ⟨fun Y ↦ ?_⟩⟩
  let eA := Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of A)))
  let eB := Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of B)))
  have h : eA.functor ⋙ F = SSet.mapHomotopyCategory (nerveMap F) ⋙ eB.functor :=
    congrArg Cat.Hom.toFunctor (nerveAdjunction.counit.naturality F.toCatHom).symm
  let x := eA.inverse.obj (F.objPreimage (eB.functor.obj Y))
  exact ⟨x, ⟨eB.functor.preimageIso (eqToIso (congrArg (·.obj x) h).symm ≪≫
    F.mapIso (eA.counitIso.app _) ≪≫ F.objObjPreimageIso (eB.functor.obj Y))⟩⟩

/-- Raising the universe of the morphisms does not change the nerve of a large category. -/
private def nerveAsSmallIso (D : Type (u + 1)) [Category.{u} D] :
    nerve (AsSmall.{u + 1, u, u + 1} D) ≅ (nerve D : SSet.{u + 1}) where
  hom := { app := fun _ ↦ ↾fun x ↦ (x ⋙ AsSmall.down : ComposableArrows _ _) }
  inv := { app := fun _ ↦ ↾fun x ↦ (x ⋙ AsSmall.up : ComposableArrows _ _) }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- If a small category `C` satisfies the recognition criterion for ordinary Ind-categories in `D`,
then the quasicategory `Ind(N(C))` is equivalent to the nerve of `D`. On objects the equivalence
extends the given functor from `C` to `D`. -/
theorem IsOrdinaryIndCompletion.exists_isCategoricalEquivalence_indObjects_nerve
    {C : Type u} [SmallCategory C] {D : Type (u + 1)} [Category.{u} D]
    [HasFilteredColimitsOfSize.{u, u} D] {i : C ⥤ D} (h : IsOrdinaryIndCompletion i) :
    ∃ f : (indObjects (nerve C) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) ⟶ nerve D,
      SimplicialMap.IsCategoricalEquivalence f ∧
      ∀ X : C, Nonempty (nerveEquiv (f.app (op ⦋0⦌) (indObjectsNerveYoneda X)) ≅ i.obj X) := by
  let E := (homotopyCategoryIndObjectsNerveEquivalence C).trans h.equivalence.symm
  let E' : _ ≌ AsSmall.{u + 1, u, u + 1} D := E.trans AsSmall.equiv
  refine ⟨nerveAdjunction.unit.app _ ≫ nerveMap E'.functor ≫ (nerveAsSmallIso D).hom, ?_,
    fun X ↦ ?_⟩
  · exact (isCategoricalEquivalence_nerveUnit_indObjects_nerve C).comp
      ((isCategoricalEquivalence_nerveMap_equivalence E'.functor).comp (.of_isIso _))
  · obtain ⟨e⟩ := nonempty_homotopyCategoryIndObjectsNerveEquivalence_yoneda_iso X
    have e' : E.functor.obj (.mk (indObjectsNerveYoneda X)) ≅ i.obj X :=
      h.equivalence.inverse.mapIso (e ≪≫ (h.compEquivalence.app X).symm) ≪≫
        (h.equivalence.unitIso.app _).symm
    exact ⟨eqToIso (congrArg E.functor.obj (nerveAdjunction_unit_vertex _)) ≪≫ e'⟩

/-! ### Models of an equational theory -/

namespace EquationalTheory

variable (T : EquationalTheory.{u})

/-- The full subcategory of the finitely presented models. -/
abbrev FinitelyPresentedModels :=
  ObjectProperty.FullSubcategory (IsFinitelyPresented (T := T))

/-- The inclusion of the finitely presented models in all models. -/
abbrev finitelyPresentedModelsInclusion : FinitelyPresentedModels T ⥤ T.Model :=
  ObjectProperty.ι _

/-- Finitely presented models are finitely presentable objects, and every model is a small filtered
colimit of finitely presented ones. -/
theorem isOrdinaryIndCompletion_finitelyPresentedModelsInclusion :
    IsOrdinaryIndCompletion (finitelyPresentedModelsInclusion T) where
  full := inferInstance
  faithful := inferInstance
  isFinitelyPresentable_obj M := (isFinitelyPresentable_iff M.obj).2 M.property
  exists_isColimit M := by
    obtain ⟨J, _, _, F, α, hF, hα⟩ := exists_isColimit_finitelyPresented M
    exact ⟨J, inferInstance, inferInstance, ObjectProperty.lift _ F hF, α, hα⟩

/-- **HTT Example 5.3.0.1**, the general form. For structures with a set of sorts, given by
finitary operations which satisfy equations, the category of all structures is the
Ind-category of the category of finitely presented structures. The functor is restricted Yoneda. -/
def modelsEquivIndFinitelyPresented : T.Model ≌ Ind (FinitelyPresentedModels T) :=
  (isOrdinaryIndCompletion_finitelyPresentedModelsInclusion T).equivalence

/-- The presheaf of a model `M` is `N ↦ Hom(N, M)`, for `N` finitely presented. -/
def modelsEquivIndFinitelyPresentedInclusion :
    (modelsEquivIndFinitelyPresented T).functor ⋙ Ind.inclusion _ ≅
      Presheaf.restrictedYoneda (finitelyPresentedModelsInclusion T) :=
  (isOrdinaryIndCompletion_finitelyPresentedModelsInclusion T).equivalenceCompInclusion

/-- On finitely presented models the equivalence is the Yoneda embedding in the Ind-category. -/
def finitelyPresentedModelsInclusionCompEquivInd :
    finitelyPresentedModelsInclusion T ⋙ (modelsEquivIndFinitelyPresented T).functor ≅
      Ind.yoneda :=
  (isOrdinaryIndCompletion_finitelyPresentedModelsInclusion T).compEquivalence

/-- For a small model `C` of the category of finitely presented models of `T`, the quasicategory
`Ind(N(C))` is equivalent to the nerve of the category of all models. -/
theorem exists_isCategoricalEquivalence_indObjects_nerve_models :
    ∃ f : (indObjects (nerve (SmallModel.{u} (FinitelyPresentedModels T)))
        Cardinal.aleph0.{u + 1} : SSet.{u + 1}) ⟶ nerve T.Model,
      SimplicialMap.IsCategoricalEquivalence f ∧
      ∀ X, Nonempty (nerveEquiv (f.app (op ⦋0⦌) (indObjectsNerveYoneda X)) ≅
        ((equivSmallModel.{u} (FinitelyPresentedModels T)).inverse.obj X).obj) :=
  ((isOrdinaryIndCompletion_finitelyPresentedModelsInclusion T).precomp
    (equivSmallModel.{u} _).inverse).exists_isCategoricalEquivalence_indObjects_nerve

end EquationalTheory

/-! ### Groups -/

private theorem hasFilteredColimitsOfSize_grpCat :
    HasFilteredColimitsOfSize.{u, u} GrpCat.{u} where
  HasColimitsOfShape _ _ _ := ⟨fun F ↦ ⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit F⟩⟩

/-- The category of groups is the Ind-category of any category equivalent to that of finitely
presented groups, in particular of a small one. -/
def indSmallModelFinitelyPresentedGroupsEquiv :
    Ind (SmallModel.{u} FinitelyPresentedGroups.{u}) ≌ GrpCat.{u} :=
  have := hasFilteredColimitsOfSize_grpCat.{u}
  (isOrdinaryIndCompletion_finitelyPresentedGroupsInclusion.precomp
    (equivSmallModel.{u} FinitelyPresentedGroups.{u}).inverse).equivalence.symm

/-- For a small model `C` of the category of finitely presented groups, the quasicategory
`Ind(N(C))` is equivalent to the nerve of the category of groups. -/
theorem exists_isCategoricalEquivalence_indObjects_nerve_groups :
    ∃ f : (indObjects (nerve (SmallModel.{u} FinitelyPresentedGroups.{u}))
        Cardinal.aleph0.{u + 1} : SSet.{u + 1}) ⟶ nerve GrpCat.{u},
      SimplicialMap.IsCategoricalEquivalence f ∧
      ∀ X, Nonempty (nerveEquiv (f.app (op ⦋0⦌) (indObjectsNerveYoneda X)) ≅
        ((equivSmallModel.{u} FinitelyPresentedGroups.{u}).inverse.obj X).obj) :=
  have := hasFilteredColimitsOfSize_grpCat.{u}
  (isOrdinaryIndCompletion_finitelyPresentedGroupsInclusion.precomp
    (equivSmallModel.{u} _).inverse).exists_isCategoricalEquivalence_indObjects_nerve

end

end HigherToposTheory
