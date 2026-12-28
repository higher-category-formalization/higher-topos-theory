module

public import HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter1.SimplicialGeometricComponents

/-! The ordinary comparison index remembers the literal original refinement
classes, even after the homwise Kan completion and the coherent nerve. -/

open CategoryTheory MonoidalCategory BraidedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

namespace HigherToposTheory.HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex CoherentHypercoverIndex HypercoverExInfinity

universe u

set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private abbrev originalOpIndex := ComponentCategory.{u} ((Index (ObjectClass.split J X))ᵒᵖ)

private abbrev completedOpIndex := ComponentCategory.{u} ((KanIndex (ObjectClass.split J X))ᵒᵖ)

private abbrev oppositeUnit :
    EnrichedFunctor SSet.{u} ((Index (ObjectClass.split J X))ᵒᵖ) ((KanIndex (ObjectClass.split J X))ᵒᵖ) :=
  enrichedOppositeFunctor (unit (D := Index (ObjectClass.split J X)))

/-- Completing the original opposite index induces an equivalence on
its literal component category. -/
def completedOpComponentsEquivalence :
    originalOpIndex (J := J) (X := X) ≌ completedOpIndex (J := J) (X := X) := by
  let F := oppositeUnit (J := J) (X := X)
  let : (componentFunctor F).IsEquivalence := (isEquivalence_iff F).2 ⟨by
    intro a b
    exact (isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components _
      (unit_weakEquivalence b.unop a.unop)), by
    constructor
    intro a
    exact ⟨of (show (Index (ObjectClass.split J X))ᵒᵖ from a), ⟨Iso.refl _⟩⟩⟩
  exact (componentFunctor F).asEquivalence

theorem completedOpComponentsEquivalence_refinement {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    (completedOpComponentsEquivalence (J := J) (X := X)).functor.map
      (homMk (x := op b) (y := op a) (vertexEquiv a b r)) =
      homMk (x := op (complete b)) (y := op (complete a)) (completedVertex a b r) :=
  rfl

private def oppositeComponentFunctor :
    originalOpIndex (J := J) (X := X) ⥤ (ComponentCategory.{u} (Index (ObjectClass.split J X)))ᵒᵖ where
  obj a := op (of (show (Index (ObjectClass.split J X))ᵒᵖ from a).unop)
  map f := Quiver.Hom.op f
  map_id _ := rfl
  map_comp {a b c} f g := by
    obtain ⟨f, rfl⟩ := homMk_surjective (show (Index (ObjectClass.split J X))ᵒᵖ from a) b f
    obtain ⟨g, rfl⟩ := homMk_surjective (show (Index (ObjectClass.split J X))ᵒᵖ from b) c g
    rw [homMk_comp]
    apply Quiver.Hom.unop_inj
    change (SimplicialComponents.homMk (x := (show Index (ObjectClass.split J X) from c.unop)) (y := a.unop)
      ((eComp SSet.{u} (show (Index (ObjectClass.split J X))ᵒᵖ from a) b c).app (op ⦋0⦌) (f, g))) =
      (SimplicialComponents.homMk (x := (show Index (ObjectClass.split J X) from c.unop)) (y := b.unop) g) ≫
        (SimplicialComponents.homMk (x := (show Index (ObjectClass.split J X) from b.unop)) (y := a.unop) f)
    rw [homMk_comp]
    rfl

private def oppositeComponentInverse :
    (ComponentCategory.{u} (Index (ObjectClass.split J X)))ᵒᵖ ⥤ originalOpIndex (J := J) (X := X) where
  obj a := of (op (show Index (ObjectClass.split J X) from a.unop))
  map f := f.unop
  map_id _ := rfl
  map_comp {a b c} f g := by
    let F := oppositeComponentFunctor (J := J) (X := X)
    change Quiver.Hom.unop (f ≫ g) = _
    apply Quiver.Hom.op_inj
    exact (F.map_comp f.unop g.unop).symm

private def oppositeComponentEquiv :
    originalOpIndex (J := J) (X := X) ≌ (ComponentCategory.{u} (Index (ObjectClass.split J X)))ᵒᵖ where
  functor := oppositeComponentFunctor
  inverse := oppositeComponentInverse
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    simp only [Functor.id_map, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    simp only [Functor.id_map, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl)

public section

/-- The ordinary index of the actual completed opposite nerve is equivalent
to the opposite of the literal original hypercover component category. -/
def completedOrdinaryIndexEquivalence :
    (comparisonIndex J X).HomotopyCategory ≌ (ComponentCategory.{u} (Index (ObjectClass.split J X)))ᵒᵖ :=
  (Cat.equivOfIso (SSet.hoFunctor.mapIso (simplicialNerveOppositeIso (KanIndex (ObjectClass.split J X))))).trans <|
    (nerveHomotopyCategoryToComponents ((KanIndex (ObjectClass.split J X))ᵒᵖ)).asEquivalence.trans <|
      (completedOpComponentsEquivalence (J := J) (X := X)).symm.trans oppositeComponentEquiv

end

end

end HigherToposTheory.HoyoisDegreeZero
