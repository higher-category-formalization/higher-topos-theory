module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafPointwiseLimits
import all HigherToposTheory.Chapter3.MarkedPresheafPresentability
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidalCategory

universe u v w

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}

local notation "D" => MarkedSimplicialPresheafDiagram B

/-- Evaluations jointly detect colimits of actual marked diagrams. -/
def isColimit_of_markedEvaluation {J : Type v} [Category.{w} J] [HasColimitsOfShape J MarkedSSet.{u}]
    {F : J ⥤ D} (c : Cocone F) (h : ∀ x : B, IsColimit ((evaluate x).mapCocone c)) :
    IsColimit c := by
  let c₀ := colimDiagramCocone F
  let h₀ := colimDiagramIsColimit F
  let t := h₀.desc c
  have ht (j : J) : c₀.ι.app j ≫ t = c.ι.app j := h₀.fac c j
  have hIso (x : B) : IsIso (component t x) := by
    let E := evaluate x
    let : E.IsLeftAdjoint := (cofreeMarkedEvaluationAdjunction x).isLeftAdjoint
    let hx := isColimitOfPreserves E h₀
    let e := hx.coconePointUniqueUpToIso (h x)
    have hEq : E.map t = e.hom := by
      apply hx.hom_ext
      intro j
      change E.map (c₀.ι.app j) ≫ E.map t = _
      rw [← E.map_comp, ht]
      exact (IsColimit.comp_coconePointUniqueUpToIso_hom hx (h x) j).symm
    change IsIso (E.map t)
    rw [hEq]
    infer_instance
  letI := isIso_of_markedComponents t hIso
  exact h₀.ofIsoColimit (Cocone.ext (asIso t) ht)

private def markedScalarEvaluationIso (W : MarkedSSet.{u}) (x : B) :
    markedScalarFunctor W ⋙ evaluate x ≅ evaluate x ⋙ tensorLeft W :=
  NatIso.ofComponents (fun F ↦ Iso.refl (W ⊗ F.value x)) (fun {F G} f ↦ by
    change component (markedScalarMap W f) x ≫ 𝟙 _ = 𝟙 _ ≫ W ◁ component f x
    rw [Category.comp_id, Category.id_comp, markedScalarMap_component])

/-- The actual marked scalar functor preserves colimits in the diagram
variable. This applies to the original marked weights. -/
def isColimit_markedScalarFunctor {J : Type v} [Category.{w} J] [HasColimitsOfShape J MarkedSSet.{u}]
    {F : J ⥤ D} (W : MarkedSSet.{u}) {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((markedScalarFunctor W).mapCocone c) := by
  apply isColimit_of_markedEvaluation
  intro x
  let E := evaluate x
  let S := markedScalarFunctor (C := B) W
  let T := E ⋙ tensorLeft W
  letI : E.IsLeftAdjoint := (cofreeMarkedEvaluationAdjunction x).isLeftAdjoint
  let α := Functor.isoWhiskerLeft F (markedScalarEvaluationIso W x)
  let d := T.mapCocone c
  let e : E.mapCocone (S.mapCocone c) ≅ (Cocone.precompose α.hom).obj d :=
    Cocone.ext (Iso.refl _) (fun j ↦ by
      change component (markedScalarMap W (c.ι.app j)) x ≫ 𝟙 _ =
        𝟙 _ ≫ W ◁ component (c.ι.app j) x
      rw [Category.comp_id, Category.id_comp, markedScalarMap_component])
  exact (IsColimit.equivIsoColimit e).symm
    ((IsColimit.precomposeHomEquiv α d).symm (isColimitOfPreserves T hc))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
