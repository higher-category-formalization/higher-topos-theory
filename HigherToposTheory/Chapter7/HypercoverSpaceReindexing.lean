module

public import HigherToposTheory.Chapter7.HypercoverSpaceDiagram
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import HigherToposTheory.Chapter4.EnrichedRepresentability
public import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter4.SpacesLimitExistence
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter1.CWSpacesModelEquivalence

/-!
# Restricting cones on the full DHI space diagram

The inverse cone and the covariant cocone on maps into a fixed Kan
coefficient use the original bounded inclusion and keep the original cone
point. The latter uses the opposite of the bounded inclusion.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.DerivedHypercoverColimit

open LeanFormalizations.Quasicategories
open HypercoverIndex CoherentHypercoverIndex HypercoverInitiality

universe u

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

/-- The Book's enriched representable Hom into a Kan coefficient, valued in Kan complexes. -/
def coefficientLabel (T : KanCat.{u}) : EnrichedFunctor SSet.{u} KanCat.{u}ᵒᵖ KanCat.{u} where
  obj A := ⟨A.unop ⟶[SSet.{u}] T, inferInstance⟩
  map := (enrichedHomInto (V := SSet.{u}) T).map
  map_id A := by
    exact ((enrichedHomInto (V := SSet.{u}) T).map_id A).trans
      (CWSpacesModelEquivalence.eId_sSet_eq_monoidalClosed_id _).symm
  map_comp A B D := by
    exact ((enrichedHomInto (V := SSet.{u}) T).map_comp A B D).trans
      (congrArg (_ ≫ ·) (CWSpacesModelEquivalence.eComp_sSet_eq_monoidalClosed_comp _ _ _).symm)

theorem coefficientLabel_map (T : KanCat.{u}) (A B : KanCat.{u}) :
    (coefficientLabel T).map (op A) (op B) =
      curry ((BraidedCategory.braiding _ _).hom ≫ eComp SSet.{u} B A T) :=
  rfl

/-- The coherent space of maps into a fixed Kan coefficient. -/
def mapInto (T : KanCat.{u}) : spaces.{u}.op ⟶ spaces.{u} :=
  (simplicialNerveOppositeIso KanCat.{u}).hom ≫ SimplicialNerve.map (coefficientLabel T)

theorem mapInto_vertex (T A : KanCat.{u}) :
    (mapInto T).app (op ⦋0⦌) (opObjEquiv.symm (spaces.ofKan A)) =
      spaces.ofKan ((coefficientLabel T).obj (op A)) := by
  apply spaces.vertexEquiv.injective
  rfl

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

local notation "H" => ObjectClass.all J X
local notation "Hₛ" => ObjectClass.split J X

/-- The actual contravariant coefficient diagram of the full hypercover diagram. -/
def coefficientDiagram (T : KanCat.{u}) : (IndexNerve H).op ⟶ spaces.{u} :=
  SSet.opFunctor.map (toSpaces (A := H)) ≫ mapInto T

theorem coefficientDiagram_vertex (T : KanCat.{u}) (a : Index H) :
    (coefficientDiagram J X T).app (op ⦋0⦌)
        (opObjEquiv.symm (simplicialNerveVertex (complete a))) =
      spaces.ofKan ⟨toKan.obj (complete a) ⟶[SSet.{u}] T,
        inferInstance⟩ := by
  change (mapInto T).app (op ⦋0⦌) (opObjEquiv.symm
    (toSpaces.app (op ⦋0⦌) (simplicialNerveVertex (complete a)))) = _
  rw [toSpaces_vertex]
  exact mapInto_vertex T _

/-- The lift and simplicial opposite commute on the actual bounded nerve. -/
def smallOppositeIso : (SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex H).op ≅
    ((SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex H)).op :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

/-- The lifted opposite of the same-universe bounded nerve has the original cofinal map. -/
abbrev smallOppositeInclusion :
    (SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex H).op ⟶ (IndexNerve H).op :=
  (smallOppositeIso J X).hom ≫ SSet.opFunctor.map (smallInclusion H)

theorem coefficientDiagram_restrict_small (T : KanCat.{u}) :
    smallOppositeInclusion J X ≫ coefficientDiagram J X T =
      (smallOppositeIso J X).hom ≫ SSet.opFunctor.map (smallToSplit J X) ≫
        SSet.opFunctor.map (toSpaces (A := Hₛ)) ≫ mapInto T := by
  unfold smallOppositeInclusion coefficientDiagram
  rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map (smallInclusion H)),
    ← Functor.map_comp, toSpaces_restrict_small, Functor.map_comp, Category.assoc]

/-- The actual bounded restriction keeps the apex of an inverse cone and detects its
limit property. The equation on the base uses the literal split diagram. -/
theorem inverse_limit_reindex (q : simplicialLeftCone (IndexNerve H) ⟶ spaces.{u})
    (hq : simplicialLeftConeDiagram.app _ ≫ q = toSpaces) :
    let r := simplicialLeftConeFunctor.map (smallInclusion H) ≫ q
    (simplicialLeftConeDiagram.app _ ≫ r =
      smallToSplit J X ≫ (toSpaces (A := Hₛ))) ∧
    (simplicialLeftConePoint.app _ ≫ r = simplicialLeftConePoint.app _ ≫ q) ∧
    (IsLimitDiagram q ↔ IsLimitDiagram r) := by
  dsimp only
  refine ⟨?_, ?_, inverse_limit_restrict_iff H q⟩
  · rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality, Category.assoc, hq]
    exact toSpaces_restrict_small J X
  · rw [← Category.assoc, ← simplicialLeftConePoint.naturality]
    exact Category.id_comp (simplicialLeftConePoint.app (IndexNerve H) ≫ q)

/-- The actual bounded restriction of a coefficient cocone keeps its apex and detects its
colimit property, using the opposite of the same bounded inclusion. -/
theorem coefficient_colimit_reindex (T : KanCat.{u})
    (q : simplicialRightCone (IndexNerve H).op ⟶ spaces.{u})
    (hq : simplicialRightConeDiagram.app _ ≫ q = coefficientDiagram J X T) :
    let r := simplicialRightConeFunctor.map (smallOppositeInclusion J X) ≫ q
    (simplicialRightConeDiagram.app _ ≫ r =
      (smallOppositeIso J X).hom ≫ SSet.opFunctor.map (smallToSplit J X) ≫
        SSet.opFunctor.map (toSpaces (A := Hₛ)) ≫ mapInto T) ∧
    (simplicialRightConePoint.app _ ≫ r = simplicialRightConePoint.app _ ≫ q) ∧
    (IsColimitDiagram q ↔ IsColimitDiagram r) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hq]
    exact coefficientDiagram_restrict_small J X T
  · rw [← Category.assoc, ← simplicialRightConePoint.naturality]
    exact Category.id_comp (simplicialRightConePoint.app (IndexNerve H).op ≫ q)
  · unfold smallOppositeInclusion
    rw [Functor.map_comp, Category.assoc]
    exact (mapping_colimit_restrict_iff H q).trans
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso (smallOppositeIso J X).hom) _)

/-- A limit on the actual small bounded index gives a limit of the full inverse diagram. -/
theorem exists_inverse_limit :
    ∃ q : simplicialLeftCone (IndexNerve H) ⟶ spaces.{u},
      simplicialLeftConeDiagram.app _ ≫ q = toSpaces ∧ IsLimitDiagram q := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex H)
  let : FunctorToTypes.Small.{u} K := by
    intro n
    change Small.{u} (ULift.{u + 1} ((SmallBoundedIndex H).obj n))
    infer_instance
  obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces (smallInclusion H ≫ toSpaces)
  exact exists_limitDiagram_of_op_cofinal_restriction (coherent_small_op_cofinal H) _ hq hlim

/-- The filtered colimit on the lifted same-universe opposite index gives a colimit of the
literal full coefficient diagram. -/
theorem exists_coefficient_colimit (T : KanCat.{u}) :
    ∃ q : simplicialRightCone (IndexNerve H).op ⟶ spaces.{u},
      simplicialRightConeDiagram.app _ ≫ q = coefficientDiagram J X T ∧ IsColimitDiagram q := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex H).op
  let : FunctorToTypes.Small.{u} K := by
    intro n
    change Small.{u} (ULift.{u + 1} (((SmallBoundedIndex H).op).obj n))
    infer_instance
  have ht : IsCofinal (smallOppositeInclusion J X) :=
    HigherToposTheory.IsCofinal.comp
      (isCofinal_of_isIso (smallOppositeIso J X).hom) (coherent_small_op_cofinal H)
  obtain ⟨q, hq, hcol⟩ :=
    exists_colimitDiagram_spaces (smallOppositeInclusion J X ≫ coefficientDiagram J X T)
  exact exists_colimitDiagram_of_cofinal_restriction ht _ hq hcol

end

end HigherToposTheory.DerivedHypercoverColimit
