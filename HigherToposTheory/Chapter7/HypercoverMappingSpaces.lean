module

public import HigherToposTheory.Chapter7.DerivedHypercoverColimit
public import HigherToposTheory.Chapter1.EnrichedRightKanHomTest
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import Mathlib.CategoryTheory.Enriched.Opposite
import all HigherToposTheory.Chapter1.CWSpacesModelEquivalence
import all HigherToposTheory.Chapter7.DerivedHypercoverColimit
public import HigherToposTheory.Chapter7.RelativeNerveMappingSections
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment

/-!
# Completed mapping spaces on the coherent hypercover index

A strict coefficient presheaf gives a contravariant enriched mapping family
on the actual augmentation fibers. Completing it gives a space-valued
diagram on the opposite of the same coherent hypercover nerve.
-/

@[expose] public section

open CategoryTheory BraidedCategory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisLocalizedComparison

open DerivedHypercoverColimit HypercoverExInfinity CoherentHypercoverIndex HypercoverIndex

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {A : ObjectClass J X}

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment
local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

/-- The opposite of the original projection of each refinement fiber. -/
def projectionOp : EnrichedFunctor SSet.{u} (Index A)ᵒᵖ (Cᵒᵖ ⥤ SSet.{u})ᵒᵖ where
  obj a := op a.unop.obj.left
  map a b := inclusion b.unop a.unop
  map_id a := id_inclusion a.unop
  map_comp a b c := by
    rw [eComp_op_eq SSet.{u} c b a, Category.assoc, comp_inclusion,
      eComp_op_eq SSet.{u} (op c.unop.obj.left) (op b.unop.obj.left) (op a.unop.obj.left)]
    exact (braiding_naturality_assoc (inclusion b.unop a.unop) (inclusion c.unop b.unop) _).symm

/-- With the opposite enrichment, the represented covariant Hom is the original
contravariant mapping family. -/
def strictMappingDiagram (P : Cᵒᵖ ⥤ SSet.{u}) :
    EnrichedFunctor SSet.{u} (Index A)ᵒᵖ SSet.{u} :=
  projectionOp.comp _
    (EnrichedFunctorCategory.representedHomEnriched (V := SSet.{u}) (op P))

/-- The canonical switch between completing opposite homs and opposing completed homs. -/
def oppositeCompletion :
    EnrichedFunctor SSet.{u} (KanIndex A)ᵒᵖ (Completed.{u} ((Index A)ᵒᵖ)) where
  obj a := op (show Index A from a.unop)
  map a b := 𝟙 _
  map_id a := Category.comp_id _
  map_comp a b c := by
    simp only [tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp]
    let a₀ : Index A := a.unop
    let b₀ : Index A := b.unop
    let c₀ : Index A := c.unop
    change (β_ _ _).hom ≫ (Functor.LaxMonoidal.μ exInfinity _ _ ≫
      exInfinity.map (eComp SSet.{u} c₀ b₀ a₀)) =
      Functor.LaxMonoidal.μ exInfinity _ _ ≫
        exInfinity.map ((β_ _ _).hom ≫ eComp SSet.{u} c₀ b₀ a₀)
    let : exInfinity.{u}.Braided := Functor.Braided.ofChosenFiniteProducts _
    rw [Functor.map_comp, Functor.LaxBraided.braided_assoc]

/-- Ex∞ of the strict mapping family, with its action on all completed simplices. -/
def mappingDiagram (P : Cᵒᵖ ⥤ SSet.{u}) :
    EnrichedFunctor SSet.{u} (KanIndex A)ᵒᵖ KanCat.{u} :=
  oppositeCompletion.comp _ ((enrichedFunctorTransport exInfinity (strictMappingDiagram P)).comp _
    kanCompletion)

/-- The action before completion uses composition with the literal refinement family. -/
theorem strictMappingDiagram_action (P : Cᵒᵖ ⥤ SSet.{u}) (a b : Index A) :
    uncurry ((strictMappingDiagram (A := A) P).map (op b) (op a)) =
      (_ ◁ inclusion a b) ≫ (β_ _ _).hom ≫ eComp SSet.{u} a.obj.left b.obj.left P := by
  change uncurry (inclusion a b ≫ curry
    (eComp SSet.{u} (op P) (op b.obj.left) (op a.obj.left))) = _
  rw [uncurry_natural_left, uncurry_curry, eComp_op_eq]
  rfl

theorem mappingDiagram_obj (P : Cᵒᵖ ⥤ SSet.{u}) (a : Index A) :
    ((mappingDiagram (A := A) P).obj (op (complete a))).obj =
      exInfinity.obj (simplicialPresheafMappingSpace a.obj.left P) :=
  rfl

/-- On every completed family the action is Ex∞ of the original enriched action. -/
theorem mappingDiagram_action (P : Cᵒᵖ ⥤ SSet.{u}) (a b : Index A) :
    uncurry ((mappingDiagram (A := A) P).map (op (complete b)) (op (complete a))) =
      Functor.LaxMonoidal.μ exInfinity (simplicialPresheafMappingSpace b.obj.left P)
        (a ⟶[SSet.{u}] b) ≫ exInfinity.map
          ((_ ◁ inclusion a b) ≫ (β_ _ _).hom ≫ eComp SSet.{u} a.obj.left b.obj.left P) := by
  change uncurry (𝟙 _ ≫ (exInfinity.map ((strictMappingDiagram (A := A) P).map (op b) (op a)) ≫
    enrichedExpComparison exInfinity _ _)) = _
  rw [Category.id_comp, uncurry_map_enrichedExpComparison, strictMappingDiagram_action]
  rfl

/-- The coefficient family in the Book's quasicategory of spaces. -/
def mappingSpaces (P : Cᵒᵖ ⥤ SSet.{u}) : (IndexNerve A).op ⟶ spaces.{u} :=
  (simplicialNerveOppositeIso (KanIndex A)).hom ≫ SimplicialNerve.map (mappingDiagram P)

end

end HigherToposTheory.HoyoisLocalizedComparison
