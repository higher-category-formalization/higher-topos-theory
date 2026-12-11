module

public import HigherToposTheory.Chapter1.SimplicialCategoryDegreewise
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Coherent realization

The category of small simplicial categories has small colimits. Take the
ordinary categorical colimit in each simplicial degree. Its objects are
the colimit of the original object types since `Cat.objects` is left adjoint
to the codiscrete category functor. The degreewise comparison reconstructs
this diagram as a simplicial enrichment and reflects the colimit property.

The ordinal thickening extends along the standard simplices by the
pointwise left Kan extension. Its right adjoint is the actual simplicial
nerve. This formalizes the unnumbered construction before HTT Example 1.1.5.9.
-/

public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory

noncomputable section

private abbrev codiscreteSmall : Type u ⥤ Cat.{u, u} where
  obj A := Cat.of (ULiftHom.{u} (Codiscrete A))
  map f := (show ULiftHom.{u} (Codiscrete _) ⥤ ULiftHom.{u} (Codiscrete _) from
    { obj := fun X ↦ ULiftHom.objUp.{u, u} (Codiscrete.mk (f (ULiftHom.objDown.{u, u} X).as))
      map := fun _ ↦ ⟨()⟩ }).toCatHom
  map_id A := rfl
  map_comp f g := rfl

private def objectsCodiscreteAdj : (Cat.objects : Cat.{u, u} ⥤ Type u) ⊣ codiscreteSmall :=
  Adjunction.mkOfHomEquiv {
    homEquiv C A := {
      toFun f := (show C ⥤ ULiftHom.{u} (Codiscrete A) from
        { obj := fun x ↦ ULiftHom.objUp.{u, u} (Codiscrete.mk (f x))
          map := fun _ ↦ ⟨()⟩ }).toCatHom
      invFun F := ↾fun x ↦ (ULiftHom.objDown.{u, u} (F.toFunctor.obj x)).as
      left_inv f := rfl
      right_inv F := by
        apply Cat.Hom.ext
        refine CategoryTheory.Functor.ext (fun x ↦ ?_) ?_
        · change ULiftHom.objUp.{u, u} (Codiscrete.mk (ULiftHom.objDown.{u, u} (F.toFunctor.obj x)).as) =
            F.toFunctor.obj x
          exact congrArg (fun y : Codiscrete A ↦ (ULiftHom.objUp.{u, u} y : ULiftHom.{u} (Codiscrete A)))
            (Codiscrete.mk_as (ULiftHom.objDown.{u, u} (F.toFunctor.obj x)))
        · intros
          change @Eq (ULift.{u} Unit) _ _
          exact Subsingleton.elim _ _ }
    homEquiv_naturality_left_symm f g := rfl
    homEquiv_naturality_right f g := rfl }

private theorem catObjectsPreservesColimits :
    PreservesColimits (Cat.objects : Cat.{u, u} ⥤ Type u) :=
  objectsCodiscreteAdj.leftAdjoint_preservesColimits

open Opposite

section

variable {J : Type u} [Category.{u} J] (D : J ⥤ SmallSimplicialCategory.{u})

private abbrev degreewiseColimit := colimit (D ⋙ degreewiseCategories)

private abbrev evalObjects (n : SimplexCategoryᵒᵖ) :
    (SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) ⥤ Type u :=
  (evaluation SimplexCategoryᵒᵖ Cat.{u, u}).obj n ⋙ Cat.objects

private def objectDiagramIso (n : SimplexCategoryᵒᵖ) :
    (D ⋙ degreewiseCategories) ⋙ evalObjects n ≅ D ⋙ simplicialCategoryObjects :=
  NatIso.ofComponents
    (fun j ↦ (degreewiseCategoriesObjectsIso.app (D.obj j)).app n)
    (fun f ↦ NatTrans.congr_app (degreewiseCategoriesObjectsIso.hom.naturality (D.map f)) n)

private def objectCocone (n : SimplexCategoryᵒᵖ) : Cocone (D ⋙ simplicialCategoryObjects) :=
  (Cocone.precompose (objectDiagramIso D n).inv).obj
    ((evalObjects n).mapCocone (colimit.cocone (D ⋙ degreewiseCategories)))

private def objectCoconeIsColimit (n : SimplexCategoryᵒᵖ) : IsColimit (objectCocone D n) := by
  letI := catObjectsPreservesColimits.{u}
  exact (IsColimit.precomposeInvEquiv (objectDiagramIso D n) _).symm
    (isColimitOfPreserves (evalObjects n) (colimit.isColimit (D ⋙ degreewiseCategories)))

private def colimitObjectIso (n : SimplexCategoryᵒᵖ) :
    colimit (D ⋙ simplicialCategoryObjects) ≅ (evalObjects n).obj (degreewiseColimit D) :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (objectCoconeIsColimit D n)

private theorem colimitObjectIso_hom_ι (n : SimplexCategoryᵒᵖ) (j : J) :
    colimit.ι (D ⋙ simplicialCategoryObjects) j ≫ (colimitObjectIso D n).hom =
      (objectDiagramIso D n).inv.app j ≫
        Cat.objects.map ((colimit.ι (D ⋙ degreewiseCategories) j).app n) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ j

private theorem colimitObjectIso_naturality {m n : SimplexCategoryᵒᵖ} (α : m ⟶ n) :
    (colimitObjectIso D m).hom ≫ Cat.objects.map ((degreewiseColimit D).map α) =
      (colimitObjectIso D n).hom := by
  apply colimit.hom_ext
  intro j
  rw [← Category.assoc, colimitObjectIso_hom_ι, colimitObjectIso_hom_ι, Category.assoc,
    ← Cat.objects.map_comp, ← (colimit.ι (D ⋙ degreewiseCategories) j).naturality α,
    Cat.objects.map_comp, ← Category.assoc]
  exact congrArg (fun f ↦ f ≫ Cat.objects.map ((colimit.ι (D ⋙ degreewiseCategories) j).app n))
    (((degreewiseCategoriesObjectsIso.inv.app (D.obj j)).naturality α).symm)

private def colimitFixedObjects : FixedObjects (degreewiseColimit D) where
  Obj := colimit (D ⋙ simplicialCategoryObjects)
  objEquiv n := (colimitObjectIso D n).toEquiv
  naturality α x := ConcreteCategory.congr_hom (colimitObjectIso_naturality D α) x

private abbrev assembledColimit : SmallSimplicialCategory.{u} :=
  simplicialCategoryOfFixedObjects (colimitFixedObjects D)

private def colimitComparison : degreewiseCategories.obj (assembledColimit D) ≅
    degreewiseColimit D :=
  degreewiseCategoryOfFixedObjectsIso _

private def simplicialCategoryColimitCocone : Cocone D where
  pt := assembledColimit D
  ι :=
    { app j := degreewiseCategoriesFullyFaithful.preimage
        (colimit.ι (D ⋙ degreewiseCategories) j ≫ (colimitComparison D).inv)
      naturality j k f := by
        apply degreewiseCategoriesFullyFaithful.map_injective
        simp only [CategoryTheory.Functor.const_obj_obj, CategoryTheory.Functor.const_obj_map,
          Category.comp_id, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.FullyFaithful.map_preimage, ← Category.assoc]
        exact congrArg (fun p ↦ p ≫ (colimitComparison D).inv)
          ((colimit.cocone (D ⋙ degreewiseCategories)).ι.naturality f) }

private def degreewiseCoconeIsColimit :
    IsColimit (degreewiseCategories.mapCocone (simplicialCategoryColimitCocone D)) := by
  refine IsColimit.ofIsoColimit (colimit.isColimit _)
    (Cocone.ext (colimitComparison D).symm ?_)
  intro j
  exact (degreewiseCategoriesFullyFaithful.map_preimage _).symm

private def simplicialCategoryColimitCoconeIsColimit :
    IsColimit (simplicialCategoryColimitCocone D) := by
  letI := degreewiseCategoriesFullyFaithful.full
  letI := degreewiseCategoriesFullyFaithful.faithful
  exact isColimitOfReflects degreewiseCategories (degreewiseCoconeIsColimit D)

end

/-- Small colimits of small simplicial categories are formed degreewise. -/
instance : HasColimits SmallSimplicialCategory.{u} where
  has_colimits_of_shape _ := ⟨fun D ↦
    ⟨⟨simplicialCategoryColimitCocone D, simplicialCategoryColimitCoconeIsColimit D⟩⟩⟩

/-- Passing to the categories in each degree preserves the small colimits. -/
instance : PreservesColimits degreewiseCategories.{u} where
  preservesColimitsOfShape :=
    ⟨fun {D} ↦ preservesColimit_of_preserves_colimit_cocone
      (simplicialCategoryColimitCoconeIsColimit D) (degreewiseCoconeIsColimit D)⟩

/-- The pointwise Kan extension exists at each simplicial set. The indexing category
fits the chosen small universe after lifting its hom types. -/
instance : (uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u}).HasPointwiseLeftKanExtension
    cosimplicialThickening.{u} := by
  intro X
  let K := CostructuredArrow (uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u}) X
  let e : K ≌ ULiftHom.{u} K := ULiftHom.equiv
  change HasColimit (CostructuredArrow.proj
    (uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u}) X ⋙ cosimplicialThickening.{u})
  exact hasColimit_of_equivalence_comp e.symm

/-- Coherent realization is the extension of the ordinal thickening along the
standard-simplex functor. -/
@[expose]
def coherentRealization : SSet.{u} ⥤ SmallSimplicialCategory.{u} :=
  (uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u}).leftKanExtension cosimplicialThickening.{u}

private def restrictedNerveIso :
    Presheaf.restrictedULiftYoneda.{0} cosimplicialThickening.{u} ≅
      simplicialNerveFunctor.{u} :=
  CategoryTheory.Functor.isoWhiskerRight
    (uliftYonedaIsoYoneda (C := SmallSimplicialCategory.{u})) _

/-- Coherent realization is left adjoint to the actual simplicial nerve. -/
def coherentRealizationAdjunction :
    coherentRealization.{u} ⊣ simplicialNerveFunctor.{u} :=
  (Presheaf.restrictedULiftYonedaAdjunction.{0}
    (uliftYoneda.{u}.leftKanExtensionUnit cosimplicialThickening.{u})).ofNatIsoRight restrictedNerveIso

/-- On standard simplices, coherent realization agrees naturally with the ordinal
thickening. -/
def coherentRealizationStdSimplexIso :
    SSet.stdSimplex.{u} ⋙ coherentRealization.{u} ≅ cosimplicialThickening.{u} :=
  (asIso (uliftYoneda.{u}.leftKanExtensionUnit cosimplicialThickening.{u})).symm

/-- The coherent realization preserves small colimits. -/
instance : PreservesColimits coherentRealization.{u} :=
  coherentRealizationAdjunction.leftAdjoint_preservesColimits

end
end HigherToposTheory
