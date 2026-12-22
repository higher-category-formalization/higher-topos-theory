module

public import HigherToposTheory.Chapter4.StrictEnrichedCoconeHomPresheaf
public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
public import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import all HigherToposTheory.Chapter3.PointedSpacesClassifier

/-!
# Duality for strict enriched cones

The limit variance of HTT 4.2.4.8 uses the opposite of the actual enriched
cone. The native strict limit test is the homotopy colimit test on its actual
opposite cocone.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (toUnit)
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

universe u

variable {I C : Type u} [SmallCategory I] [SmallCategory C] [SimplicialCategory I]
  [SimplicialCategory C]

/-- A strict enriched cone on the supplied simplicial functor. -/
structure StrictEnrichedCone (F : EnrichedFunctor SSet.{u} I C) where
  pt : C
  leg (x : I) : 𝟙_ SSet.{u} ⟶ (pt ⟶[SSet.{u}] F.obj x)
  compatibility (x y : I) :
    (leg x ⊗ₘ F.map x y) ≫ eComp SSet.{u} pt (F.obj x) (F.obj y) = toUnit _ ≫ leg y

namespace StrictEnrichedCone

variable {F : EnrichedFunctor SSet.{u} I C} (c : StrictEnrichedCone F)

/-- The actual opposite simplicial functor. -/
@[expose] def oppositeDiagram (F : EnrichedFunctor SSet.{u} I C) :
    EnrichedFunctor SSet.{u} Iᵒᵖ Cᵒᵖ :=
  NativeCoherentOpposite.opHom (C := EnrichedCat.of SSet.{u} I) (D := EnrichedCat.of SSet.{u} C) F

set_option backward.isDefEq.respectTransparency false in
/-- The strict cone in the opposite enrichment has the original cone legs. -/
@[expose] def opposite : StrictEnrichedCocone (oppositeDiagram F) where
  pt := op c.pt
  leg x := c.leg x.unop
  compatibility x y := by
    change (F.map y.unop x.unop ⊗ₘ c.leg y.unop) ≫
      eComp SSet.{u} (op (F.obj x.unop)) (op (F.obj y.unop)) (op c.pt) = toUnit _ ≫ c.leg x.unop
    have he := tensorHom_eComp_op_eq SSet.{u} (C := C) (x := op c.pt)
      (y := op (F.obj y.unop)) (z := op (F.obj x.unop)) (F.map y.unop x.unop) (c.leg y.unop)
    refine he.trans ?_
    rw [c.compatibility, CartesianMonoidalCategory.comp_toUnit_assoc]

/-- Its native model-category limit test is the original homotopy-colimit test
in the opposite enriched category. -/
def ExhibitsHomotopyLimit
    [HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{u} Iᵒᵖ))] : Prop :=
  c.opposite.ExhibitsHomotopyColimit

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeNerve_naturality (F : EnrichedFunctor SSet.{u} I C) :
    SSet.opFunctor.map (SimplicialNerve.map F) ≫ (simplicialNerveOppositeIso C).hom =
      (simplicialNerveOppositeIso I).hom ≫ SimplicialNerve.map (oppositeDiagram F) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro f
  rfl

private def nerveDoubleOppositeIso (B : Type u) [SmallCategory B] [SimplicialCategory B] :
    (SimplicialNerve Bᵒᵖ).op ≅ SimplicialNerve B :=
  (SSet.opFunctor.mapIso (simplicialNerveOppositeIso B)).symm ≪≫ (SSet.opFunctorCompOpFunctorIso.app (SimplicialNerve B))

set_option backward.isDefEq.respectTransparency false in
private theorem nerveDoubleOpposite_naturality (F : EnrichedFunctor SSet.{u} I C) :
    SSet.opFunctor.map (SimplicialNerve.map (oppositeDiagram F)) ≫ (nerveDoubleOppositeIso C).hom =
      (nerveDoubleOppositeIso I).hom ≫ SimplicialNerve.map F := by
  let eI := SSet.opFunctor.mapIso (simplicialNerveOppositeIso I)
  let eC := SSet.opFunctor.mapIso (simplicialNerveOppositeIso C)
  let f := SimplicialNerve.map F
  let g := SSet.opFunctor.map (SimplicialNerve.map (oppositeDiagram F))
  let ff := (SSet.opFunctor ⋙ SSet.opFunctor).map f
  have he : ff ≫ eC.hom = eI.hom ≫ g := by
    have h := congrArg SSet.opFunctor.map (oppositeNerve_naturality F)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
    exact h
  have hmove : g ≫ eC.inv = eI.inv ≫ ff := by
    apply (cancel_epi eI.hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let opOp := SSet.opFunctorCompOpFunctorIso
  change g ≫ eC.inv ≫ opOp.hom.app (SimplicialNerve C) =
    (eI.inv ≫ opOp.hom.app (SimplicialNerve I)) ≫ f
  rw [← Category.assoc g, hmove, Category.assoc, opOp.hom.naturality, ← Category.assoc]
  rfl

/-- The left nerve cone uses the actual opposite of the strict right nerve cone. -/
def nerve : simplicialLeftCone (SimplicialNerve I) ⟶ SimplicialNerve C :=
  simplicialLeftConeFunctor.map (nerveDoubleOppositeIso I).inv ≫
    oppositeCoconeDiagram c.opposite.nerve ≫ (nerveDoubleOppositeIso C).hom

set_option backward.isDefEq.respectTransparency false in
/-- The left nerve cone restricts exactly to the nerve of the original diagram. -/
@[reassoc]
theorem nerve_base : simplicialLeftConeDiagram.app (SimplicialNerve I) ≫ c.nerve =
    SimplicialNerve.map F := by
  let eI := nerveDoubleOppositeIso I
  let eC := nerveDoubleOppositeIso C
  let q := c.opposite.nerve
  have hb : simplicialLeftConeDiagram.app (SimplicialNerve I) ≫ simplicialLeftConeFunctor.map eI.inv =
      eI.inv ≫ simplicialLeftConeDiagram.app (SimplicialNerve Iᵒᵖ).op :=
    (simplicialLeftConeDiagram.naturality eI.inv).symm
  have hr : simplicialLeftConeDiagram.app (SimplicialNerve Iᵒᵖ).op ≫ oppositeCoconeDiagram q =
      SSet.opFunctor.map (simplicialRightConeDiagram.app (SimplicialNerve Iᵒᵖ) ≫ q) :=
    oppositeCoconeDiagram_restrict q
  change simplicialLeftConeDiagram.app (SimplicialNerve I) ≫
      (simplicialLeftConeFunctor.map eI.inv ≫ oppositeCoconeDiagram q ≫ eC.hom) = _
  rw [← Category.assoc, hb, Category.assoc, ← Category.assoc
      (simplicialLeftConeDiagram.app (SimplicialNerve Iᵒᵖ).op), hr]
  change eI.inv ≫ SSet.opFunctor.map
    (simplicialRightConeDiagram.app (SimplicialNerve Iᵒᵖ) ≫ c.opposite.nerve) ≫ eC.hom = _
  rw [c.opposite.nerve_base, nerveDoubleOpposite_naturality, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The cone point in the left nerve cone is the supplied original apex. -/
@[reassoc]
theorem nerve_apex : simplicialLeftConePoint.app (SimplicialNerve I) ≫ c.nerve =
    SSet.yonedaEquiv.symm ((simplicialNerveVertexEquiv C).symm c.pt) := by
  let eI := nerveDoubleOppositeIso I
  let eC := nerveDoubleOppositeIso C
  let q := c.opposite.nerve
  have hb : simplicialLeftConePoint.app (SimplicialNerve I) ≫ simplicialLeftConeFunctor.map eI.inv =
      simplicialLeftConePoint.app (SimplicialNerve Iᵒᵖ).op := by
    rw [← simplicialLeftConePoint.naturality]
    exact Category.id_comp _
  let e := LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso (SimplicialNerve Iᵒᵖ) ⦋0⦌
  have ha : simplicialLeftConePoint.app (SimplicialNerve Iᵒᵖ).op ≫ e.inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map
        (simplicialRightConePoint.app (SimplicialNerve Iᵒᵖ)) := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    have hp := LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_free
      (SimplicialNerve Iᵒᵖ) ⦋0⦌
    change SSet.opFunctor.map (simplicialRightConePoint.app (SimplicialNerve Iᵒᵖ)) ≫ e.hom =
      (stdSimplex.opIso ⦋0⦌).hom ≫ simplicialLeftConePoint.app (SimplicialNerve Iᵒᵖ).op at hp
    rw [hp, Iso.inv_hom_id_assoc]
  change simplicialLeftConePoint.app (SimplicialNerve I) ≫
      (simplicialLeftConeFunctor.map eI.inv ≫ (e.inv ≫ SSet.opFunctor.map q) ≫ eC.hom) = _
  rw [← Category.assoc, hb, ← Category.assoc, ← Category.assoc, ha,
    Category.assoc (stdSimplex.opIso ⦋0⦌).inv, ← CategoryTheory.Functor.map_comp,
    Category.assoc (stdSimplex.opIso ⦋0⦌).inv]
  change (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map
    (simplicialRightConePoint.app (SimplicialNerve Iᵒᵖ) ≫ c.opposite.nerve) ≫ eC.hom = _
  rw [c.opposite.nerve_apex]
  apply SSet.yonedaEquiv.injective
  apply (simplicialNerveVertexEquiv C).injective
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Equality of the left nerve cones forces equality of the actual opposite
right nerve cones, since each of the change-of-shape maps is invertible. -/
theorem opposite_nerve_eq_of_nerve_eq {c d : StrictEnrichedCone F} (h : c.nerve = d.nerve) :
    c.opposite.nerve = d.opposite.nerve := by
  let eI := simplicialLeftConeFunctor.map (nerveDoubleOppositeIso I).inv
  let eC := (nerveDoubleOppositeIso C).hom
  let e := LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso
    (SimplicialNerve Iᵒᵖ) ⦋0⦌
  let : IsIso eI := inferInstance
  change eI ≫ (e.inv ≫ SSet.opFunctor.map c.opposite.nerve) ≫ eC =
      eI ≫ (e.inv ≫ SSet.opFunctor.map d.opposite.nerve) ≫ eC at h
  exact SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    ((cancel_epi e.inv).1 ((cancel_mono eC).1 ((cancel_epi eI).1 h)))

/-- The left nerve cone detects the original enriched legs. -/
theorem leg_heq_of_nerve_eq {c d : StrictEnrichedCone F} (h : c.nerve = d.nerve) (x : I) :
    HEq (c.leg x) (d.leg x) :=
  StrictEnrichedCocone.leg_heq_of_nerve_eq (opposite_nerve_eq_of_nerve_eq h) (op x)

end StrictEnrichedCone

end

end HigherToposTheory
