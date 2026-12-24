module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarCotensorEvaluation
public import Mathlib.CategoryTheory.Adjunction.Parametrized
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCotensorEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension

public section

open CategoryTheory CategoryTheory.Functor Opposite

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}

local notation "D" => MarkedSimplicialPresheafDiagram B

private theorem markedScalarParameter_id (W : MarkedSSet.{u}) :
    markedScalarParameter (B := B) (𝟙 W) = 𝟙 _ := by
  apply NatTrans.ext
  funext X
  exact markedScalarDiagramMapParameter_id X W

private theorem markedScalarParameter_comp {U V W : MarkedSSet.{u}} (i : U ⟶ V) (j : V ⟶ W) :
    markedScalarParameter (B := B) (i ≫ j) = markedScalarParameter i ≫ markedScalarParameter j := by
  apply NatTrans.ext
  funext X
  exact markedScalarDiagramMapParameter_comp X i j

/-- The actual marked scalar tensor on the original enriched diagram
category, functorial in the marked parameter. -/
def markedScalarBifunctor : MarkedSSet.{u} ⥤ D ⥤ D where
  obj W := markedScalarFunctor W
  map := markedScalarParameter
  map_id := markedScalarParameter_id
  map_comp := markedScalarParameter_comp

/-- The actual cotensor, contravariantly functorial in the marked parameter. -/
def markedScalarCotensorBifunctor : MarkedSSet.{u}ᵒᵖ ⥤ D ⥤ D where
  obj W := markedScalarCotensorFunctor W.unop
  map i := markedScalarCotensorParameter i.unop
  map_id W := by
    change conjugateEquiv _ _ (markedScalarParameter (𝟙 W.unop)) = 𝟙 _
    rw [markedScalarParameter_id, conjugateEquiv_id]
  map_comp {U V W} i j := by
    change conjugateEquiv (markedScalarCotensorAdjunction U.unop) (markedScalarCotensorAdjunction W.unop)
        (markedScalarParameter (j.unop ≫ i.unop)) =
      conjugateEquiv (markedScalarCotensorAdjunction U.unop) (markedScalarCotensorAdjunction V.unop)
        (markedScalarParameter i.unop) ≫
      conjugateEquiv (markedScalarCotensorAdjunction V.unop) (markedScalarCotensorAdjunction W.unop)
        (markedScalarParameter j.unop)
    rw [conjugateEquiv_comp, markedScalarParameter_comp]

/-- The actual diagram tensor and cotensor form an adjunction with a
marked parameter. Its parameter naturality is the original mate. -/
def markedScalarParametrizedAdjunction :
    markedScalarBifunctor (B := B) ⊣₂ markedScalarCotensorBifunctor := by
  refine ParametrizedAdjunction.mk' (F := markedScalarBifunctor)
    (G := markedScalarCotensorBifunctor) (fun W ↦ markedScalarCotensorAdjunction W) ?_
  intro U V i X Y g
  change (markedScalarFunctor V (C := B)).obj X ⟶ Y at g
  let a := markedScalarCotensorAdjunction U (B := B)
  let b := markedScalarCotensorAdjunction V (B := B)
  let t := markedScalarParameter i (B := B)
  let r := markedScalarCotensorParameter i (B := B)
  change a.homEquiv X Y (t.app X ≫ g) = b.homEquiv X Y g ≫ r.app Y
  have h : b.unit.app X ≫ r.app ((markedScalarFunctor V).obj X) =
      a.unit.app X ≫ (markedScalarCotensorFunctor U).map (t.app X) :=
    unit_conjugateEquiv b a t X
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (a.unit.app X), ← h, Category.assoc, r.naturality]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
