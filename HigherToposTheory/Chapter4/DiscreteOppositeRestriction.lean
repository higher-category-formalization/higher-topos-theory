module

public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
public import HigherToposTheory.Chapter1.EnrichedDiagramQuillenRestriction
public import HigherToposTheory.Chapter4.DiscretePresheafLimit
public import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCone
import all HigherToposTheory.Chapter4.DiscretePresheafLimit
import all HigherToposTheory.Chapter1.EnrichedNaturalTransformations
import all HigherToposTheory.Chapter1.EnrichedDiagramLimits
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite

/-!
# Restriction from the opposite of the discrete simplicial index

The presheaves in the mapping tests for HTT 4.2.4.1 use the enriched
opposite. To apply ordinary diagram restriction in Corollary 4.2.4.8 we
first change the index, on all simplices, to the discrete enrichment of
the ordinary opposite. For limits the native presheaf is already on the
opposite cone, so its domain is the double enriched opposite.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.DiscreteIndex

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

variable (I : Type u) [SmallCategory I]

local notation "D" => discreteSimplicialCategory (Cat.of I)
local notation "Dop" => discreteSimplicialCategory (Cat.of Iᵒᵖ)

/-- An arrow in the ordinary opposite acts by its unop in the native presheaf. -/
@[expose] def toEnrichedOpposite : EnrichedFunctor SSet.{u} Dop Dᵒᵖ where
  obj x := op (show Iᵒᵖ from x).unop
  map x y :=
    { app := fun _ ↦ ↾fun f ↦ (show (show Iᵒᵖ from x) ⟶ (show Iᵒᵖ from y) from f).unop
      naturality := fun _ _ a ↦ ConcreteCategory.hom_ext _ _ fun f ↦
        (congrArg Quiver.Hom.unop (restrict (I := Iᵒᵖ) (x := x) (y := y) a f)).trans
          (restrict (I := I) (x := (show Iᵒᵖ from y).unop) (y := (show Iᵒᵖ from x).unop) a _).symm }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The inverse comparison retains each arrow, now written in the ordinary opposite. -/
@[expose] def fromEnrichedOpposite : EnrichedFunctor SSet.{u} Dᵒᵖ Dop where
  obj x := op (show I from x.unop)
  map x y :=
    { app := fun _ ↦ ↾fun f ↦ (show (show I from y.unop) ⟶ (show I from x.unop) from f).op
      naturality := fun _ _ a ↦ ConcreteCategory.hom_ext _ _ fun f ↦
        (congrArg Quiver.Hom.op (restrict (I := I) (x := y.unop) (y := x.unop) a f)).trans
          (restrict (I := Iᵒᵖ) (x := op (show I from x.unop)) (y := op (show I from y.unop)) a _).symm }
  map_id _ := rfl
  map_comp _ _ _ := rfl

theorem to_fromEnrichedOpposite :
    (toEnrichedOpposite I).comp SSet.{u} (fromEnrichedOpposite I) =
      EnrichedFunctor.id SSet.{u} Dop := rfl

theorem from_toEnrichedOpposite :
    (fromEnrichedOpposite I).comp SSet.{u} (toEnrichedOpposite I) =
      EnrichedFunctor.id SSet.{u} Dᵒᵖ := rfl

/-- The double enriched opposite has the original simplicial Homs. -/
@[expose] def toDoubleOpposite : EnrichedFunctor SSet.{u} D Dᵒᵖᵒᵖ where
  obj x := op (op x)
  map _ _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ _ := rfl

open EnrichedFunctorCategory StrictEnrichedCocone

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

/-- Restriction on native presheaves and their actual transformations. -/
@[expose] def restrictOpposite : Presheaves D ⥤ (Iᵒᵖ ⥤ SSet.{u}) :=
  restriction SSet.{u} (toEnrichedOpposite I) ⋙ restrictDiagrams

/-- Restriction for presheaves on the opposite index of the dual cone. -/
@[expose] def restrictDoubleOpposite : Presheaves (EnrichedCat.of SSet.{u} Dᵒᵖ) ⥤ (I ⥤ SSet.{u}) :=
  restriction SSet.{u} (toDoubleOpposite I) ⋙ restrictDiagrams

theorem restrictOpposite_obj (P : SimplicialPresheaf D) :
    (restrictOpposite I).obj (EnrichedFunctorCategory.of P) = restrictPresheaf P := rfl


theorem restrictOpposite_map_app {P Q : SimplicialPresheaf D} (r : P.Transformation Q) (i : Iᵒᵖ) :
    ((restrictOpposite I).map (X := EnrichedFunctorCategory.of P)
      (Y := EnrichedFunctorCategory.of Q) ((homEquivBraidedUnit _ _).symm r)).app i = r.mapValue i.unop := by
  unfold restrictOpposite
  rw [Functor.comp_map, restrictDiagrams_map_app, restriction_map_component]
  unfold homEquivBraidedUnit
  rfl

theorem restrictDoubleOpposite_map_app {P Q : SimplicialPresheaf (EnrichedCat.of SSet.{u} Dᵒᵖ)}
    (r : P.Transformation Q) (i : I) :
    ((restrictDoubleOpposite I).map (X := EnrichedFunctorCategory.of P)
      (Y := EnrichedFunctorCategory.of Q) ((homEquivBraidedUnit _ _).symm r)).app i =
        r.mapValue (op (show D from i)) := by
  unfold restrictDoubleOpposite
  rw [Functor.comp_map, restrictDiagrams_map_app, restriction_map_component]
  unfold homEquivBraidedUnit
  rfl

variable {I} {C : Type u} [SmallCategory C] [SimplicialCategory C] (F : I ⥤ C) (W : C)

/-- The native target of the cocone test restricts to ordinary precomposition. -/
theorem restrictOpposite_homConeTarget :
    (restrictOpposite I).obj (EnrichedFunctorCategory.of
      (homConeTarget (F := discreteIndexEnriched F) W)) =
        F.op ⋙ (eHomFunctor SSet.{u} C).flip.obj W := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro v
  change ((homConeTarget (F := discreteIndexEnriched F) W).action y.unop x.unop).app d
    (f.unop, v) = _
  unfold homConeTarget
  rw [enrichedHomPresheaf_action]
  rfl

/-- The native target of the dual cone test restricts to ordinary postcomposition. -/
theorem restrictDoubleOpposite_homConeTarget :
    (restrictDoubleOpposite I).obj (EnrichedFunctorCategory.of
      (homConeTarget (F := StrictEnrichedCone.oppositeDiagram (discreteIndexEnriched F)) (op W))) =
        F ⋙ enrichedHomFunctor SSet.{u} C W := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro v
  change ((homConeTarget (F := StrictEnrichedCone.oppositeDiagram (discreteIndexEnriched F))
    (op W)).action (op (show DiscreteSimplicialIndex I from y))
      (op (show DiscreteSimplicialIndex I from x))).app d (f, v) = _
  unfold homConeTarget
  rw [enrichedHomPresheaf_action]
  rfl


variable {F}

/-- The restricted right-cocone test uses the actual precomposition legs. -/
theorem restrictOpposite_homCone (c : Cocone F) (i : Iᵒᵖ) :
    ((restrictOpposite I).map ((homEquivBraidedUnit
      (EnrichedFunctorCategory.of ((ordinaryStrictCocone c).homConeSource W))
      (EnrichedFunctorCategory.of (homConeTarget (F := discreteIndexEnriched F) W))).symm
        ((ordinaryStrictCocone c).homCone W))).app i =
      (((eHomFunctor SSet.{u} C).flip.obj W).mapCone c.op).π.app i := by
  rw [restrictOpposite_map_app, homCone_value, ordinaryStrictCocone_leg]
  change eHomWhiskerRight SSet.{u} ((eHomEquiv SSet.{u}).symm
    (eHomEquiv SSet.{u} (c.ι.app i.unop))) W = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The restricted left-cone test uses the actual postcomposition legs. -/
theorem restrictDoubleOpposite_homCone (c : Cone F) (i : I) :
    ((restrictDoubleOpposite I).map ((homEquivBraidedUnit
      (EnrichedFunctorCategory.of ((ordinaryStrictCone c).opposite.homConeSource (op W)))
      (EnrichedFunctorCategory.of (homConeTarget
        (F := StrictEnrichedCone.oppositeDiagram (discreteIndexEnriched F)) (op W)))).symm
        ((ordinaryStrictCone c).opposite.homCone (op W)))).app i =
      ((enrichedHomFunctor SSet.{u} C W).mapCone c).π.app i := by
  rw [restrictDoubleOpposite_map_app, homCone_value]
  change eHomWhiskerRight SSet.{u} ((eHomEquiv SSet.{u}).symm
    (eHomEquiv SSet.{u} (c.π.app i).op)) (op W) = _
  rw [Equiv.symm_apply_apply]
  rfl

end

end HigherToposTheory.DiscreteIndex
