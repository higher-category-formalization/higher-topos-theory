module

public import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import all HigherToposTheory.Chapter1.DiscreteSimplicialCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Adjunction.Basic

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Discretely enrich ordinary categories and their actual functors. -/
@[expose] def discreteSimplicialEnrichment : Cat.{u, u} ⥤ SmallSimplicialCategory.{u} where
  obj := discreteSimplicialCategory
  map := discreteSimplicialMap
  map_id _ := by rfl
  map_comp _ _ := by rfl

private abbrev discreteDegrees (C : Cat.{u, u}) :
    degreewiseCategories.obj (discreteSimplicialEnrichment.obj C) ≅
      (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj C :=
  degreewiseCategoryOfFixedObjectsIso (discreteSimplicialCategoryFixedObjects C)

private def discreteEnrichmentDegreesIso :
    discreteSimplicialEnrichment.{u} ⋙ degreewiseCategories ≅
      CategoryTheory.Functor.const SimplexCategoryᵒᵖ :=
  NatIso.ofComponents discreteDegrees (by
    intro C D F
    apply NatTrans.ext
    funext d
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b f ↦ ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact discreteSimplicialMap_app F d f)

/-- Discrete simplicial enrichment preserves ordinary colimits. The
degreewise images are constant diagrams and jointly retain morphisms. -/
instance discreteSimplicialEnrichment_preservesColimitsOfSize :
    PreservesColimitsOfSize.{u, u} discreteSimplicialEnrichment.{u} := by
  let e := discreteEnrichmentDegreesIso.{u}
  let inst : PreservesColimitsOfSize.{u, u}
      (discreteSimplicialEnrichment.{u} ⋙ degreewiseCategories) :=
    preservesColimits_of_natIso e.symm
  let := degreewiseCategoriesFullyFaithful.{u}.full
  let := degreewiseCategoriesFullyFaithful.{u}.faithful
  exact preservesColimits_of_reflects_of_preserves discreteSimplicialEnrichment degreewiseCategories

/-- A literal pushout of ordinary labels stays a literal pushout on
discretely enriching the original four functors. -/
theorem discreteSimplicialMap_isPushout {A B C P : Cat.{u, u}}
    {f : A ⟶ B} {g : A ⟶ C} {r : B ⟶ P} {s : C ⟶ P} (h : IsPushout f g r s) :
    IsPushout (discreteSimplicialMap f) (discreteSimplicialMap g)
      (discreteSimplicialMap r) (discreteSimplicialMap s) :=
  IsPushout.map discreteSimplicialEnrichment.{u} h

/-- Keep the original objects and only the zero-simplices of the homs. -/
abbrev simplicialEnrichmentVertices : SmallSimplicialCategory.{u} ⥤ Cat.{u, u} :=
  degreewiseCategories ⋙ (CategoryTheory.evaluation _ _).obj (op ⦋0⦌)

private def constDegreeZeroHomEquiv (A : Cat.{u, u}) (B : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) :
    ((CategoryTheory.Functor.const _).obj A ⟶ B) ≃ (A ⟶ B.obj (op ⦋0⦌)) where
  toFun η := η.app (op ⦋0⦌)
  invFun f := { app := fun d ↦ f ≫ B.map (SimplexCategory.isTerminalZero.op.to d)
                naturality := fun d e k ↦ by
                  change 𝟙 A ≫ f ≫ B.map _ = (f ≫ B.map _) ≫ B.map k
                  rw [Category.id_comp, Category.assoc, ← B.map_comp]
                  exact congrArg (fun m ↦ f ≫ B.map m) (Subsingleton.elim _ _) }
  left_inv η := by
    apply NatTrans.ext
    funext d
    have h := η.naturality (SimplexCategory.isTerminalZero.op.to d)
    exact (Category.id_comp _).symm.trans h |>.symm
  right_inv f := by
    change f ≫ B.map (SimplexCategory.isTerminalZero.op.to _) = f
    rw [show SimplexCategory.isTerminalZero.op.to (op ⦋0⦌) = 𝟙 _ from Subsingleton.elim _ _, B.map_id,
      Category.comp_id]

private def discreteSimplicialEnrichmentHomEquiv (A : Cat.{u, u}) (B : SmallSimplicialCategory.{u}) :
    (discreteSimplicialEnrichment.obj A ⟶ B) ≃ (A ⟶ simplicialEnrichmentVertices.obj B) :=
  degreewiseCategoriesFullyFaithful.homEquiv.trans
    ((Iso.homCongr (discreteDegrees A) (Iso.refl _)).trans (constDegreeZeroHomEquiv A _))

private theorem discreteSimplicialEnrichmentHomEquiv_apply (A : Cat.{u, u})
    (B : SmallSimplicialCategory.{u}) (f : discreteSimplicialEnrichment.obj A ⟶ B) :
    discreteSimplicialEnrichmentHomEquiv A B f =
      (discreteDegrees A).inv.app (op ⦋0⦌) ≫ (degreewiseCategories.map f).app (op ⦋0⦌) ≫ 𝟙 _ :=
  rfl

/-- Discrete simplicial enrichment is left adjoint to taking the
ordinary category in degree zero. -/
def discreteSimplicialEnrichmentAdjunction :
    discreteSimplicialEnrichment.{u} ⊣ simplicialEnrichmentVertices.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := discreteSimplicialEnrichmentHomEquiv
      homEquiv_naturality_left_symm f g := by
        apply (discreteSimplicialEnrichmentHomEquiv _ _).injective
        rw [Equiv.apply_symm_apply, discreteSimplicialEnrichmentHomEquiv_apply]
        rw [Functor.map_comp, NatTrans.comp_app, ← Category.assoc]
        have h := (discreteEnrichmentDegreesIso.inv.naturality f)
        have h' := congrArg (fun z : (Functor.const SimplexCategoryᵒᵖ).obj _ ⟶
          degreewiseCategories.obj _ ↦ z.app (op ⦋0⦌)) h
        rw [NatTrans.comp_app, NatTrans.comp_app] at h'
        change f ≫ (discreteDegrees _).inv.app (op ⦋0⦌) =
          (discreteDegrees _).inv.app (op ⦋0⦌) ≫
            (degreewiseCategories.map (discreteSimplicialEnrichment.map f)).app (op ⦋0⦌) at h'
        rw [Category.comp_id, ← Category.assoc, ← h', Category.assoc]
        apply congrArg (f ≫ ·)
        have w := (discreteSimplicialEnrichmentHomEquiv _ _).apply_symm_apply g
        rw [discreteSimplicialEnrichmentHomEquiv_apply, Category.comp_id] at w
        exact w.symm
      homEquiv_naturality_right f g := by
        rw [discreteSimplicialEnrichmentHomEquiv_apply, discreteSimplicialEnrichmentHomEquiv_apply,
          Functor.map_comp, NatTrans.comp_app, Category.comp_id, Category.comp_id, Category.assoc]
        rfl }

end

end HigherToposTheory
