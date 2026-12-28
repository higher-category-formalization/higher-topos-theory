module

import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter7.HypercoverMappingSpaces
import all HigherToposTheory.Chapter7.HypercoverIndex
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import all HigherToposTheory.Chapter7.HypercoverExInfinity
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import all HigherToposTheory.Chapter1.CWSpacesModelEquivalence
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCocone

/-! The original strict refinement and the completed Kan action commute
already on the mapping simplicial sets, hence also on their components. -/

open CategoryTheory BraidedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisDegreeZero

open DerivedHypercoverColimit HoyoisLocalizedComparison CoherentHypercoverIndex HypercoverIndex
open HypercoverExInfinity CWSpacesModelEquivalence LocalModelStructure

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] diagramSimplicialEnrichment
local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

/-- Evaluating the completed strict mapping diagram at the original refinement
gives Ex∞ of the actual simplicial presheaf precomposition. -/
theorem completedStrictMapping_refinement (P : Cᵒᵖ ⥤ SSet.{u})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    ((underlyingFunctor (mappingDiagram (A := ObjectClass.split J X) P)).map
      (show op (complete b) ⟶ op (complete a) from Quiver.Hom.op r)).hom =
      exInfinity.map (simplicialPresheafMappingPrecomp P r.hom.left) := by
  let f : op (complete b) ⟶ op (complete a) := Quiver.Hom.op r
  let p := (underlyingFunctor (mappingDiagram (A := ObjectClass.split J X) P)).map f
  have h := (eHomEquiv_underlyingFunctor_map (mappingDiagram (A := ObjectClass.split J X) P) f).symm
  change eHomEquiv SSet.{u} f ≫ (mappingDiagram P).map (op (complete b)) (op (complete a)) =
    eHomEquiv SSet.{u} p at h
  have hp : eHomEquiv SSet.{u} p = curry' p.hom := by
    apply uncurry_injective
    rw [curry', uncurry_curry]
    ext n v
    rfl
  rw [hp] at h
  let A := simplicialPresheafMappingSpace b.obj.left P
  let R := (a ⟶[SSet.{u}] b)
  let rr : (𝟙_ SSet.{u}) ⟶ R := eHomEquiv SSet.{u} r
  have hf : eHomEquiv SSet.{u} f = Functor.LaxMonoidal.ε exInfinity ≫ exInfinity.map rr := by
    change eHomEquiv SSet.{u} (C := KanIndex (ObjectClass.split J X)) (X := complete a) (Y := complete b) r =
      Functor.LaxMonoidal.ε exInfinity ≫ exInfinity.map rr
    rw [completedPoint, ← unitAtTerminal]
    exact exInfinityUnit.naturality rr
  have hc := congrArg (fun k => uncurry' k) h
  rw [uncurry'_curry', uncurry', uncurry_natural_left, mappingDiagram_action, hf] at hc
  let p₀ := simplicialPresheafMappingPrecomp P r.hom.left
  have ha : (ρ_ (exInfinity.obj A)).inv ≫
      exInfinity.obj A ◁ (Functor.LaxMonoidal.ε exInfinity ≫ exInfinity.map rr) ≫
      Functor.LaxMonoidal.μ exInfinity A R =
      exInfinity.map ((ρ_ A).inv ≫ A ◁ rr) := by
    rw [whiskerLeft_comp, Category.assoc, Functor.LaxMonoidal.μ_natural_right,
      Functor.LaxMonoidal.right_unitality_inv_assoc, ← Functor.map_comp]
  have hraw : (ρ_ A).inv ≫ A ◁ rr ≫
      (A ◁ inclusion a b) ≫ (β_ _ _).hom ≫ eComp SSet.{u} a.obj.left b.obj.left P = p₀ := by
    have hpoint : rr ≫ inclusion a b = eHomEquiv SSet.{u} r.hom.left := by
      apply (pointEquiv _).injective
      rw [pointEquiv_comp]
      exact vertexEquiv_inclusion r
    rw [← whiskerLeft_comp_assoc, hpoint, BraidedCategory.braiding_naturality_right_assoc,
      ← Category.assoc (ρ_ A).inv, rightUnitor_inv_braiding]
    exact whiskerRight_eq_precomp r.hom.left
  change (ρ_ (exInfinity.obj A)).inv ≫
    exInfinity.obj A ◁ (Functor.LaxMonoidal.ε exInfinity ≫ exInfinity.map rr) ≫
    Functor.LaxMonoidal.μ exInfinity A R ≫
    exInfinity.map ((A ◁ inclusion a b) ≫ (β_ _ _).hom ≫ eComp SSet.{u} a.obj.left b.obj.left P) =
      p.hom at hc
  rw [reassoc_of% ha, ← Functor.map_comp, Category.assoc, hraw] at hc
  exact hc.symm

/-- The component map of the strict refinement commutes with the two original
Ex∞ units. -/
theorem completedStrictMapping_refinement_components (P : Cᵒᵖ ⥤ SSet.{u})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (c : π₀ (simplicialPresheafMappingSpace b.obj.left P)) :
    mapπ₀ (((underlyingFunctor (mappingDiagram (A := ObjectClass.split J X) P)).map
        (show op (complete b) ⟶ op (complete a) from Quiver.Hom.op r)).hom)
      (mapπ₀ (exInfinityUnit.app _) c) =
      mapπ₀ (exInfinityUnit.app _) (mapπ₀ (simplicialPresheafMappingPrecomp P r.hom.left) c) := by
  rw [completedStrictMapping_refinement, ← mapπ₀_comp_apply, ← mapπ₀_comp_apply]
  exact congrArg (fun f => mapπ₀ f c)
    (exInfinityUnit.naturality (simplicialPresheafMappingPrecomp P r.hom.left)).symm

/-- The strict refinement is read in the selected opposite coherent nerve. -/
def completedRefinementSimplex {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    (comparisonIndex J X) _⦋1⦌ :=
  (simplicialNerveOppositeIso (KanIndex (ObjectClass.split J X))).inv.app (op ⦋1⦌)
    (simplicialNerveEdge (show op (complete b) ⟶ op (complete a) from Quiver.Hom.op r)).edge

/-- The actual image edge is the edge of the literal completed precomposition. -/
theorem mappingSpaces_completedRefinement (P : Cᵒᵖ ⥤ SSet.{u})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    (mappingSpaces P).app (op ⦋1⦌) (completedRefinementSimplex r) =
      (spacesEdgeOfHom (X := (mappingDiagram P).obj (op (complete b)))
        (Y := (mappingDiagram P).obj (op (complete a)))
        (ObjectProperty.homMk (exInfinity.map (simplicialPresheafMappingPrecomp P r.hom.left)))).edge := by
  let f : op (complete b) ⟶ op (complete a) := Quiver.Hom.op r
  let G := mappingDiagram (A := ObjectClass.split J X) P
  let e := simplicialNerveOppositeIso (KanIndex (ObjectClass.split J X))
  let s := (simplicialNerveEdge f).edge
  change (SimplicialNerve.map G).app (op ⦋1⦌) (e.hom.app _ (e.inv.app _ s)) = _
  rw [Iso.inv_hom_id_app_apply]
  have h := congrArg (fun k => k.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (ordinaryToSimplicialNerve_comp_map G)
  change (SimplicialNerve.map G).app _ s =
    (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
      ((nerveMap (underlyingFunctor G)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) at h
  rw [nerveMap_app_mk₁] at h
  refine h.trans (congrArg (fun g => (spacesEdgeOfHom g).edge) ?_)
  apply ObjectProperty.hom_ext
  exact completedStrictMapping_refinement P r

end

end HigherToposTheory.HoyoisDegreeZero
