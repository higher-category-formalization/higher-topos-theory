module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarCellRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCellRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafPresentability
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (A : MarkedSSet.{u}) (F : MarkedSimplicialPresheafDiagram D)

private def restrictedScalarLimit :
    IsLimit (BinaryFan.mk ((restrict i).map (markedScalarDiagramFst F A))
      ((restrict i).map (markedScalarDiagramProjection A F))) := by
  letI : (restrict i).IsRightAdjoint := (extendAdjunction i).isRightAdjoint
  exact mapIsLimitOfPreservesOfIsLimit (restrict i) _ _ (markedScalarDiagramBinaryFanIsLimit F A)

private def markedScalarRestrictHom :
    markedScalarDiagram A ((restrict i).obj F) ⟶ (restrict i).obj (markedScalarDiagram A F) :=
  BinaryFan.IsLimit.lift (restrictedScalarLimit i A F)
    (markedScalarDiagramFst ((restrict i).obj F) A ≫ markedConstantRestriction i A)
    (markedScalarDiagramProjection A ((restrict i).obj F))

private theorem markedScalarRestrictHom_component (x : B) :
    component (markedScalarRestrictHom i A F) x = 𝟙 (A ⊗ F.value (i.obj x)) := by
  let r := restrictedScalarLimit i A F
  let h := markedScalarRestrictHom i A F
  let R := restrict i
  let E := evaluate x
  let V := A ⊗ F.value (i.obj x)
  have ha : h ≫ R.map (markedScalarDiagramFst F A) =
      markedScalarDiagramFst (R.obj F) A ≫ markedConstantRestriction i A :=
    BinaryFan.IsLimit.lift_fst r _ _
  have hb : h ≫ R.map (markedScalarDiagramProjection A F) =
      markedScalarDiagramProjection A (R.obj F) :=
    BinaryFan.IsLimit.lift_snd r _ _
  have h₀ := congrArg E.map ha
  have h₁ := congrArg E.map hb
  rw [E.map_comp, E.map_comp] at h₀
  rw [E.map_comp] at h₁
  change component h x ≫ component (R.map (markedScalarDiagramFst F A)) x =
    component (markedScalarDiagramFst (R.obj F) A) x ≫ component (markedConstantRestriction i A) x at h₀
  change component h x ≫ component (R.map (markedScalarDiagramProjection A F)) x =
    component (markedScalarDiagramProjection A (R.obj F)) x at h₁
  rw [markedRestrict_component, markedScalarDiagramFst_component, markedScalarDiagramFst_component,
    markedConstantRestriction_component] at h₀
  rw [markedRestrict_component, markedScalarDiagramProjection_component, markedScalarDiagramProjection_component] at h₁
  change (component h x : V ⟶ V) ≫ fst A (F.value (i.obj x)) = fst A (F.value (i.obj x)) ≫ 𝟙 A at h₀
  change (component h x : V ⟶ V) ≫ snd A (F.value (i.obj x)) = snd A (F.value (i.obj x)) at h₁
  change (component h x : V ⟶ V) = 𝟙 V
  apply CartesianMonoidalCategory.hom_ext
  · exact h₀.trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact h₁.trans (Category.id_comp _).symm

/-- The sharply parametrized original marked action commutes with
restriction on the original indexing labels. -/
def markedScalarRestrictIso :
    markedScalarDiagram A ((restrict i).obj F) ≅ (restrict i).obj (markedScalarDiagram A F) := by
  let f := markedScalarRestrictHom i A F
  have hf : IsIso f := isIso_of_markedComponents f (fun x ↦
    (markedScalarRestrictHom_component i A F x).symm ▸ inferInstanceAs (IsIso (𝟙 (A ⊗ F.value (i.obj x)))))
  exact asIso f

private theorem markedScalarRestrictIso_hom_component (x : B) :
    component (markedScalarRestrictIso i A F).hom x = 𝟙 (A ⊗ F.value (i.obj x)) :=
  markedScalarRestrictHom_component i A F x

private theorem markedScalarRestrictIso_hom_natural {G : MarkedSimplicialPresheafDiagram D} (f : F ⟶ G) :
    markedScalarMap A ((restrict i).map f) ≫ (markedScalarRestrictIso i A G).hom =
      (markedScalarRestrictIso i A F).hom ≫ (restrict i).map (markedScalarMap A f) := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map (_ ≫ _)
  rw [E.map_comp, E.map_comp]
  change component (markedScalarMap A ((restrict i).map f)) x ≫ component (markedScalarRestrictIso i A G).hom x =
    component (markedScalarRestrictIso i A F).hom x ≫ component ((restrict i).map (markedScalarMap A f)) x
  rw [markedScalarRestrictIso_hom_component, markedScalarRestrictIso_hom_component,
    markedRestrict_component, markedScalarMap_component, markedScalarMap_component,
    markedRestrict_component]
  change (A ◁ component f (i.obj x)) ≫ 𝟙 (A ⊗ G.value (i.obj x)) =
    𝟙 (A ⊗ F.value (i.obj x)) ≫ (A ◁ component f (i.obj x))
  rw [Category.comp_id, Category.id_comp]

private theorem markedScalarRestrictIso_hom_parameter {A' : MarkedSSet.{u}} (j : A ⟶ A') :
    markedScalarDiagramMapParameter ((restrict i).obj F) j ≫ (markedScalarRestrictIso i A' F).hom =
      (markedScalarRestrictIso i A F).hom ≫ (restrict i).map (markedScalarDiagramMapParameter F j) := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map (_ ≫ _)
  rw [E.map_comp, E.map_comp]
  change component (markedScalarDiagramMapParameter ((restrict i).obj F) j) x ≫
    component (markedScalarRestrictIso i A' F).hom x =
    component (markedScalarRestrictIso i A F).hom x ≫ component ((restrict i).map (markedScalarDiagramMapParameter F j)) x
  rw [markedScalarRestrictIso_hom_component, markedScalarRestrictIso_hom_component,
    markedRestrict_component, markedScalarDiagramMapParameter_component,
    markedScalarDiagramMapParameter_component]
  change (j ▷ F.value (i.obj x)) ≫ 𝟙 (A' ⊗ F.value (i.obj x)) =
    𝟙 (A ⊗ F.value (i.obj x)) ≫ (j ▷ F.value (i.obj x))
  rw [Category.comp_id, Category.id_comp]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
