module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndParameter
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies
import all HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCellRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndExtension
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndParameter
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all Mathlib.CategoryTheory.Limits.HasLimits

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {S : SSet.{u}}

local notation "D" => MarkedSimplicialPresheafDiagram (coherentRealization.obj S)

local instance : HasLimitsOfShape (Discrete WalkingPair) D := hasLimitsOfShape_of_markedValues

private def constantParameterIso (A : MarkedSSet.{u}) :
    (constant A : D) ≅ markedConstantParameter S A := by
  let f := markedConstantRestriction (collapse S) A
  have h (x : coherentRealization.obj S) : IsIso (component f x) :=
    (markedConstantRestriction_component (collapse S) A x).symm ▸
      inferInstanceAs (IsIso (𝟙 A))
  let : IsIso f := isIso_of_markedComponents f h
  exact asIso f

private theorem constantParameterIso_natural {A B : MarkedSSet.{u}} (f : A ⟶ B) :
    constantMarkedDiagramMap f ≫ (constantParameterIso (S := S) B).hom =
      (constantParameterIso (S := S) A).hom ≫ (constantParameterFunctor S).map f :=
  markedConstantRestriction_natural (collapse S) f

private def scalarConstantProductIso (A : MarkedSSet.{u}) (F : D) :
    markedScalarDiagram A F ≅ (constant A : D) ⨯ F := by
  let h := markedScalarDiagramBinaryFanIsLimit F A
  let f := markedScalarDiagramFst F A
  let g := markedScalarDiagramProjection A F
  let i : markedScalarDiagram A F ⟶ (constant A : D) ⨯ F := Limits.prod.lift f g
  let j : (constant A : D) ⨯ F ⟶ markedScalarDiagram A F :=
    BinaryFan.IsLimit.lift h Limits.prod.fst Limits.prod.snd
  have jf : j ≫ f = Limits.prod.fst := BinaryFan.IsLimit.lift_fst h _ _
  have jg : j ≫ g = Limits.prod.snd := BinaryFan.IsLimit.lift_snd h _ _
  have if' : i ≫ Limits.prod.fst = f := Limits.prod.lift_fst _ _
  have ig : i ≫ Limits.prod.snd = g := Limits.prod.lift_snd _ _
  refine ⟨i, j, ?_, ?_⟩
  · apply BinaryFan.IsLimit.hom_ext h
    · change (i ≫ j) ≫ f = 𝟙 _ ≫ f
      rw [Category.assoc, jf, if', Category.id_comp]
    · change (i ≫ j) ≫ g = 𝟙 _ ≫ g
      rw [Category.assoc, jg, ig, Category.id_comp]
  · apply Limits.prod.hom_ext
    · rw [Category.assoc, if', jf, Category.id_comp]
    · rw [Category.assoc, ig, jg, Category.id_comp]

private theorem scalarConstantProductIso_fst (A : MarkedSSet.{u}) (F : D) :
    (scalarConstantProductIso A F).hom ≫ Limits.prod.fst = markedScalarDiagramFst F A :=
  Limits.prod.lift_fst _ _

private theorem scalarConstantProductIso_snd (A : MarkedSSet.{u}) (F : D) :
    (scalarConstantProductIso A F).hom ≫ Limits.prod.snd = markedScalarDiagramProjection A F :=
  Limits.prod.lift_snd _ _

private theorem scalarParameter_fst (F : D) {A B : MarkedSSet.{u}} (p : A ⟶ B) :
    markedScalarDiagramMapParameter F p ≫ markedScalarDiagramFst F B =
      markedScalarDiagramFst F A ≫ constantMarkedDiagramMap p := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map (_ ≫ _)
  rw [E.map_comp, E.map_comp]
  change component (markedScalarDiagramMapParameter F p) x ≫ component (markedScalarDiagramFst F B) x =
    component (markedScalarDiagramFst F A) x ≫ component (constantMarkedDiagramMap p) x
  rw [markedScalarDiagramMapParameter_component, markedScalarDiagramFst_component,
    markedScalarDiagramFst_component, component_constantMarkedDiagramMap]
  exact whiskerRight_fst p (F.value x)

private theorem scalarParameter_snd (F : D) {A B : MarkedSSet.{u}} (p : A ⟶ B) :
    markedScalarDiagramMapParameter F p ≫ markedScalarDiagramProjection B F =
      markedScalarDiagramProjection A F := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map _
  rw [E.map_comp]
  change component (markedScalarDiagramMapParameter F p) x ≫ component (markedScalarDiagramProjection B F) x =
    component (markedScalarDiagramProjection A F) x
  rw [markedScalarDiagramMapParameter_component, markedScalarDiagramProjection_component,
    markedScalarDiagramProjection_component, whiskerRight_snd]

private theorem scalarConstantProductIso_natural (F : D) {A B : MarkedSSet.{u}} (p : A ⟶ B) :
    markedScalarDiagramMapParameter F p ≫ (scalarConstantProductIso B F).hom =
      (scalarConstantProductIso A F).hom ≫ Limits.prod.map (constantMarkedDiagramMap p) (𝟙 F) := by
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, scalarConstantProductIso_fst, Limits.prod.map_fst]
    rw [← Category.assoc, scalarConstantProductIso_fst]
    exact scalarParameter_fst F p
  · simp only [Category.assoc, scalarConstantProductIso_snd, Limits.prod.map_snd, Category.comp_id]
    exact scalarParameter_snd F p

/-- The two marked scalar products used by the original straightening
comparison and the actual enriched sharp end agree via their projections. -/
def markedOriginalSharpScalarIso (A : MarkedSSet.{u}) (F : D) :
    markedScalarDiagram A F ≅ markedConstantParameter S A ⨯ F :=
  scalarConstantProductIso A F ≪≫ Limits.prod.mapIso (constantParameterIso A) (Iso.refl F)

private theorem markedOriginalSharpScalarIso_natural (F : D) {A B : MarkedSSet.{u}} (p : A ⟶ B) :
    markedScalarDiagramMapParameter F p ≫ (markedOriginalSharpScalarIso B F).hom =
      (markedOriginalSharpScalarIso A F).hom ≫ Limits.prod.map ((constantParameterFunctor S).map p) (𝟙 F) := by
  let e (K : MarkedSSet.{u}) := (scalarConstantProductIso K F).hom
  let v (K : MarkedSSet.{u}) := (constantParameterIso (S := S) K).hom
  let t := (constantParameterFunctor S).map p
  have h : Limits.prod.map (constantMarkedDiagramMap p) (𝟙 F) ≫ Limits.prod.map (v B) (𝟙 F) =
      Limits.prod.map (v A) (𝟙 F) ≫ Limits.prod.map t (𝟙 F) := by
    rw [Limits.prod.map_map, Limits.prod.map_map, constantParameterIso_natural]
  change markedScalarDiagramMapParameter F p ≫ e B ≫ Limits.prod.map (v B) (𝟙 F) =
      (e A ≫ Limits.prod.map (v A) (𝟙 F)) ≫ Limits.prod.map t (𝟙 F)
  rw [← Category.assoc, scalarConstantProductIso_natural, Category.assoc, h, Category.assoc]

end

end HigherToposTheory
