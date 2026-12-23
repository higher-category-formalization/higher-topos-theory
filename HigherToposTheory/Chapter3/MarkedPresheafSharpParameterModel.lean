module

public import HigherToposTheory.Chapter3.MarkedSharpCylinderProjection
public import HigherToposTheory.Chapter3.MarkedPresheafScalarColimits
public import HigherToposTheory.Chapter3.MarkedPresheafScalarRelativeLifting
import all HigherToposTheory.Chapter3.MarkedSharpCylinderProjection
import all HigherToposTheory.Chapter3.MarkedPresheafScalarColimits
import all HigherToposTheory.Chapter3.MarkedPresheafScalarParametrizedAdjunction
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCotensorAdjunction
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningParameterSimplex
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {D : SmallSimplicialCategory.{u}}

private abbrev diagramMarkedParameter (F : MarkedSimplicialPresheafDiagram D) :=
  (markedScalarBifunctor (B := D)).flip.obj F

private abbrev diagramSharpParameter (F : MarkedSimplicialPresheafDiagram D) :=
  sharp ⋙ diagramMarkedParameter F

private def diagramMarkedParameterEvaluationIso (F : MarkedSimplicialPresheafDiagram D) (x : D) :
    diagramMarkedParameter F ⋙ evaluate x ≅ tensorRight (F.value x) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    change component (markedScalarDiagramMapParameter F f) x ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ F.value x
    rw [Category.comp_id, Category.id_comp, markedScalarDiagramMapParameter_component])

private theorem diagramMarkedParameter_preservesColimitsOfShape {J : Type*} [Category* J]
    [HasColimitsOfShape J MarkedSSet.{u}] (F : MarkedSimplicialPresheafDiagram D) :
    PreservesColimitsOfShape J (diagramMarkedParameter F) where
  preservesColimit {K} := ⟨fun {c} hc ↦ ⟨by
    apply isColimit_of_markedEvaluation
    intro x
    let E := evaluate x
    let P := diagramMarkedParameter F
    let R := tensorRight (F.value x)
    let η := Functor.isoWhiskerLeft K (diagramMarkedParameterEvaluationIso F x)
    let d := R.mapCocone c
    let e : E.mapCocone (P.mapCocone c) ≅ (Cocone.precompose η.hom).obj d :=
      Cocone.ext (Iso.refl _) (fun j ↦ by
        change component (markedScalarDiagramMapParameter F (c.ι.app j)) x ≫ 𝟙 _ =
          𝟙 _ ≫ (c.ι.app j) ▷ F.value x
        rw [Category.comp_id, Category.id_comp, markedScalarDiagramMapParameter_component])
    exact (IsColimit.equivIsoColimit e).symm
      ((IsColimit.precomposeHomEquiv η d).symm (isColimitOfPreserves R hc))⟩⟩

private theorem diagramSharpParameter_preservesBinaryCoproducts (F : MarkedSimplicialPresheafDiagram D) :
    PreservesColimitsOfShape (Discrete WalkingPair) (diagramSharpParameter F) := by
  let : PreservesColimitsOfShape (Discrete WalkingPair) (diagramMarkedParameter F) :=
    diagramMarkedParameter_preservesColimitsOfShape F
  let : PreservesColimitsOfShape (Discrete WalkingPair) sharp.{u} := sharp_preservesColimitsOfShape
  infer_instance

private theorem projectiveCofibrations_diagramMarkedParameter_map
    [HasInitial (MarkedSimplicialPresheafDiagram D)] (F : MarkedSimplicialPresheafDiagram D)
    (hF : projectiveCofibrations D (initial.to F)) {A B : MarkedSSet.{u}} (f : A ⟶ B)
    (hf : MarkedSSet.cofibrations f) :
    projectiveCofibrations D ((diagramMarkedParameter F).map f) := by
  let L := markedScalarBifunctor (B := D)
  let : (L.obj A).IsLeftAdjoint := (markedScalarCotensorAdjunction A).isLeftAdjoint
  let : (L.obj B).IsLeftAdjoint := (markedScalarCotensorAdjunction B).isLeftAdjoint
  let P := Functor.PushoutObjObj.ofIsInitialRight L f (initial.to F) initialIsInitial
  exact projectiveCofibrations_markedScalarPushoutProduct f hf _ hF P

private theorem diagramSharpParameter_cofibrant
    [ModelCategory (MarkedSimplicialPresheafDiagram D)]
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram D) = projectiveCofibrations D)
    (F : MarkedSimplicialPresheafDiagram D) [IsCofibrant F] (K : SSet.{u}) :
    IsCofibrant ((diagramSharpParameter F).obj K) := by
  let T := diagramSharpParameter F
  let f := initial.to K
  let : PreservesColimitsOfShape (Discrete PEmpty.{1}) (diagramMarkedParameter F) :=
    diagramMarkedParameter_preservesColimitsOfShape F
  let : PreservesColimitsOfShape (Discrete PEmpty.{1}) sharp.{u} := sharp_preservesColimitsOfShape
  have hf : MarkedSSet.cofibrations (sharp.map f) :=
    (MarkedSSet.cofibrations_iff _).2 (initialIsInitial.mono_from _)
  have hF : projectiveCofibrations D (initial.to F) := hPC ▸ mem_cofibrations _
  have h : projectiveCofibrations D (T.map f) :=
    projectiveCofibrations_diagramMarkedParameter_map F hF (sharp.map f) hf
  exact (isCofibrant_iff_of_isInitial (T.map f) (initialIsInitial.isInitialObj T)).2 ((cofibration_iff _).2 (hPC.symm ▸ h))

private theorem absoluteCartesianEquivalences_sharpParameterProjection (K : SSet.{u}) :
    absoluteCartesianEquivalences (sharp.map (fst K Δ[1])) := by
  let T := sharp ⋙ overPointFunctor
  let i := (ι₁ : K ⟶ K ⊗ Δ[1])
  let q := fst K Δ[1]
  have hi : IsCartesianEquivalence (T.map i) := isCartesianEquivalence_of_markedAnodyne _ (markedAnodyne_sharpParameterEndpoint K)
  have hq : T.map i ≫ T.map q = 𝟙 _ := (T.map_comp _ _).symm.trans ((T.congr_map (ι₁_fst K)).trans (T.map_id K))
  exact (cartesianEquivalences _).of_precomp _ _ hi (hq.symm ▸ (cartesianEquivalences _).id_mem _)

private theorem projectiveWeakEquivalences_diagramSharpParameterProjection
    (F : MarkedSimplicialPresheafDiagram D) (K : SSet.{u}) :
    projectiveWeakEquivalences D ((diagramSharpParameter F).map (fst K Δ[1])) := by
  intro x
  change absoluteCartesianEquivalences (component
    (markedScalarDiagramMapParameter F (sharp.map (fst K Δ[1]))) x)
  rw [markedScalarDiagramMapParameter_component]
  exact absolute_whiskerRight_parameter _ (absoluteCartesianEquivalences_sharpParameterProjection K) _

end
end HigherToposTheory
