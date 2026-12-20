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
The restricted Yoneda comparison identifies the singular functor for the
coherent-simplex weights in
[HTT Example 2.2.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=93)
(April 2017, printed p. 75).

The natural object comparison for the realization extends the identification of
ordinal labels with the vertices of standard simplices. This supplies the object
labels used in HTT Definition 1.1.5.14.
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
open scoped Simplicial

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

/-- The singular functor for the coherent-simplex weights is the simplicial nerve
(HTT Example 2.2.2.5). -/
def coherentSimplexSingularIso :
    Presheaf.restrictedULiftYoneda.{0} cosimplicialThickening.{u} ≅
      simplicialNerveFunctor.{u} :=
  CategoryTheory.Functor.isoWhiskerRight
    (uliftYonedaIsoYoneda (C := SmallSimplicialCategory.{u})) _

/-- In each degree the comparison removes the universe lift on the enriched functor. -/
theorem coherentSimplexSingularIso_hom_app (C : SmallSimplicialCategory.{u})
    (n : SimplexCategory) (f : cosimplicialThickening.obj n ⟶ C) :
    (coherentSimplexSingularIso.hom.app C).app (op n) (ULift.up f) = f := by
  unfold coherentSimplexSingularIso
  rfl

/-- Coherent realization is left adjoint to the actual simplicial nerve. -/
def coherentRealizationAdjunction :
    coherentRealization.{u} ⊣ simplicialNerveFunctor.{u} :=
  (Presheaf.restrictedULiftYonedaAdjunction.{0}
    (uliftYoneda.{u}.leftKanExtensionUnit cosimplicialThickening.{u})).ofNatIsoRight
    coherentSimplexSingularIso

/-- On standard simplices, coherent realization agrees naturally with the ordinal
thickening. -/
def coherentRealizationStdSimplexIso :
    SSet.stdSimplex.{u} ⋙ coherentRealization.{u} ≅ cosimplicialThickening.{u} :=
  (asIso (uliftYoneda.{u}.leftKanExtensionUnit cosimplicialThickening.{u})).symm

/-- The inverse comparison on standard simplices is the chosen left Kan extension unit. -/
theorem coherentRealizationStdSimplexIso_inv :
    coherentRealizationStdSimplexIso.{u}.inv =
      (uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u}).leftKanExtensionUnit
        cosimplicialThickening.{u} := by
  unfold coherentRealizationStdSimplexIso
  rfl

/-- The realization adjunction transposes a simplex by composing the left Kan
extension unit, the realization of the simplex map, and the enriched functor. -/
theorem coherentRealizationAdjunction_generator {X : SSet.{u}} {C : SmallSimplicialCategory.{u}}
    (F : coherentRealization.obj X ⟶ C) {d : SimplexCategory} (a : SSet.stdSimplex.obj d ⟶ X) :
    (coherentRealizationAdjunction.homEquiv X C F).app (op d) (SSet.yonedaEquiv a) =
      (coherentRealizationStdSimplexIso.app d).inv ≫ coherentRealization.map a ≫ F := by
  let adj := Presheaf.restrictedULiftYonedaAdjunction.{0}
    (uliftYoneda.{u}.leftKanExtensionUnit cosimplicialThickening.{u})
  have he := congrArg (fun g : X ⟶ simplicialNerveFunctor.obj C ↦ g.app (op d) (SSet.yonedaEquiv a))
    (Adjunction.homEquiv_ofNatIsoRight_apply adj coherentSimplexSingularIso F)
  change (coherentRealizationAdjunction.homEquiv X C F).app (op d) (SSet.yonedaEquiv a) =
    ((adj.homEquiv X C F).app (op d) (SSet.yonedaEquiv a)).down at he
  let L := uliftYoneda.{u}.leftKanExtension cosimplicialThickening.{u}
  let F' : L.obj X ⟶ C := F
  have h := Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{0}
    (uliftYoneda.{u}.leftKanExtensionUnit cosimplicialThickening.{u}) F' (SSet.yonedaEquiv a)
  have hh := congrArg ULift.down h
  change _ = (coherentRealizationStdSimplexIso.app d).inv ≫
    L.map (uliftYonedaEquiv.symm (SSet.yonedaEquiv a)) ≫ F' at hh
  rw [show uliftYonedaEquiv.symm (SSet.yonedaEquiv a) = a from SSet.yonedaEquiv.symm_apply_apply a] at hh
  exact he.trans hh

/-- The coherent realization preserves small colimits. -/
instance : PreservesColimits coherentRealization.{u} :=
  coherentRealizationAdjunction.leftAdjoint_preservesColimits

private abbrev std : SimplexCategory ⥤ SSet.{u} := uliftYoneda.{u}
private abbrev vertices : SSet.{u} ⥤ Type u := (evaluation _ _).obj (op ⦋0⦌)
private abbrev realizedObjects : SSet.{u} ⥤ Type u := coherentRealization ⋙ simplicialCategoryObjects

private def degreewiseEvalObjectsIso (n : SimplexCategoryᵒᵖ) :
    degreewiseCategories.{u} ⋙ evalObjects n ≅ simplicialCategoryObjects :=
  NatIso.ofComponents (fun C ↦ (degreewiseCategoriesObjectsIso.app C).app n)
    (fun f ↦ NatTrans.congr_app (degreewiseCategoriesObjectsIso.hom.naturality f) n)

private theorem simplicialCategoryObjects_preservesColimits :
    PreservesColimits simplicialCategoryObjects.{u} := by
  let := catObjectsPreservesColimits.{u}
  exact preservesColimits_of_natIso (degreewiseEvalObjectsIso.{u} (op ⦋0⦌))

private theorem preservesColimitsOfSize_zeroHom {C : Type*} {D : Type*} [Category C] [Category D]
    (F : C ⥤ D) [PreservesColimitsOfSize.{u, u} F] : PreservesColimitsOfSize.{0, u} F where
  preservesColimitsOfShape {J} _ :=
    preservesColimitsOfShape_of_equiv
      (show J ≌ ULiftHom.{u} J from ULiftHom.equiv).symm F

private def stdVerticesEquiv (n : SimplexCategory) :
    simplicialCategoryObjects.obj (cosimplicialThickening.obj n) ≃
      vertices.obj (SSet.stdSimplex.{u}.obj n) where
  toFun x := SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.const ⦋0⦌ n x.as.down)
  invFun y := ⟨⟨(SSet.stdSimplex.objEquiv.{u} y).toOrderHom 0⟩⟩
  left_inv x := rfl
  right_inv y := by
    apply SSet.stdSimplex.objEquiv.{u}.injective
    rw [Equiv.apply_symm_apply]
    ext i
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst i
    rfl

private def stdVerticesIso :
    cosimplicialThickening.{u} ⋙ simplicialCategoryObjects ≅ SSet.stdSimplex ⋙ vertices :=
  NatIso.ofComponents (fun n ↦ (stdVerticesEquiv n).toIso) (by
    intro m n f
    ext x
    apply SSet.stdSimplex.objEquiv.{u}.injective
    change SSet.stdSimplex.objEquiv.{u}
        (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.const ⦋0⦌ n (f.toOrderHom x.as.down))) =
      SSet.stdSimplex.objEquiv.{u}
        ((SSet.stdSimplex.map f).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.const ⦋0⦌ m x.as.down)))
    rw [← SSet.stdSimplex.objEquiv_symm_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    ext i
    rfl)

private def realizedStandardObjectsIso : std ⋙ realizedObjects ≅ std ⋙ vertices :=
  (CategoryTheory.Functor.associator _ _ _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight coherentRealizationStdSimplexIso simplicialCategoryObjects ≪≫
    stdVerticesIso

private theorem realizedObjectsIsLeftKanExtension :
    realizedObjects.{u}.IsLeftKanExtension realizedStandardObjectsIso.{u}.inv := by
  let := simplicialCategoryObjects_preservesColimits.{u}
  let : PreservesColimitsOfSize.{0, u} realizedObjects.{u} := preservesColimitsOfSize_zeroHom realizedObjects
  exact Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits
    realizedStandardObjectsIso.{u}

private theorem verticesIsLeftKanExtension :
    vertices.{u}.IsLeftKanExtension (𝟙 (std.{u} ⋙ vertices.{u})) := by
  let : PreservesColimitsOfSize.{0, u} vertices.{u} := by
    change PreservesColimitsOfSize.{0, u} ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
    apply preservesColimitsOfSize_zeroHom
  exact Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits
    (Iso.refl (std.{u} ⋙ vertices.{u}))

/-- The objects of the coherent realization are naturally the vertices of the
original simplicial set. -/
def coherentRealizationObjectsIso :
    coherentRealization.{u} ⋙ simplicialCategoryObjects ≅
      ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)) := by
  letI := realizedObjectsIsLeftKanExtension.{u}
  letI := verticesIsLeftKanExtension.{u}
  exact CategoryTheory.Functor.leftKanExtensionUnique realizedObjects.{u}
    realizedStandardObjectsIso.{u}.inv vertices.{u} (𝟙 (std.{u} ⋙ vertices.{u}))

/-- On a standard simplex the object comparison reads off the ordinal label
under the canonical thickening isomorphism. -/
theorem coherentRealizationObjectsIso_stdSimplex (n : SimplexCategory)
    (x : coherentRealization.{u}.obj (SSet.stdSimplex.obj n)) :
    coherentRealizationObjectsIso.{u}.hom.app (SSet.stdSimplex.obj n) x =
      SSet.stdSimplex.objEquiv.{u}.symm
        (SimplexCategory.const ⦋0⦌ n ((coherentRealizationStdSimplexIso.{u}.hom.app n).obj x).as.down) := by
  let := realizedObjectsIsLeftKanExtension.{u}
  have h := realizedObjects.{u}.descOfIsLeftKanExtension_fac
    realizedStandardObjectsIso.{u}.inv vertices.{u} (𝟙 (std.{u} ⋙ vertices.{u}))
  change realizedStandardObjectsIso.{u}.inv ≫
    CategoryTheory.Functor.whiskerLeft std.{u} coherentRealizationObjectsIso.{u}.hom = _ at h
  have e := congrArg (realizedStandardObjectsIso.{u}.hom ≫ ·) h
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id] at e
  exact congrArg (fun t : std.{u} ⋙ realizedObjects.{u} ⟶ std.{u} ⋙ vertices.{u} ↦ t.app n x) e

end
end HigherToposTheory
