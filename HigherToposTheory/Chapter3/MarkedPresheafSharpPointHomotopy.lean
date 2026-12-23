module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpParameterModel
public import HigherToposTheory.Chapter3.MarkedSharpParameterCylinder
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.MarkedPresheafSharpParameterModel
import all HigherToposTheory.Chapter3.MarkedSharpParameterCylinder
import all HigherToposTheory.Chapter3.MarkedSharpParametrizedHomotopyCriterion
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtensionProjections
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {D : SmallSimplicialCategory.{u}}
local notation "C" => MarkedSimplicialPresheafDiagram D

private def scalarSharpPointIso (F : C) : markedScalarDiagram (sharp.obj (Δ[0] : SSet.{u})) F ≅ F := by
  let A := sharp.obj (Δ[0] : SSet.{u})
  let f := markedScalarDiagramProjection A F
  have h (x : D) : IsIso (component f x) := by
    change IsIso (snd A (F.value x))
    let v := lift (isTerminalSharpPoint.from (F.value x)) (𝟙 (F.value x))
    refine ⟨⟨v, ?_, lift_snd _ _⟩⟩
    apply CartesianMonoidalCategory.hom_ext
    · exact isTerminalSharpPoint.hom_ext _ _
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  let : IsIso f := isIso_of_markedComponents f h
  exact asIso f

private theorem scalarSharpPointIso_inv_natural {F G : C} (f : F ⟶ G) :
    (scalarSharpPointIso F).inv ≫ markedScalarMap (sharp.obj (Δ[0] : SSet.{u})) f =
      f ≫ (scalarSharpPointIso G).inv := by
  let A := sharp.obj (Δ[0] : SSet.{u})
  let e := scalarSharpPointIso F
  let d := scalarSharpPointIso G
  have h : markedScalarMap A f ≫ d.hom = e.hom ≫ f :=
    originalScalarMap_projection A f
  apply (cancel_mono d.hom).1
  rw [Category.assoc, Category.assoc, h, e.inv_hom_id_assoc, d.inv_hom_id, Category.comp_id]

private def markedSharpVertexFamily (F G : C) :
    ((Δ[0] : SSet.{u}) ⟶ markedSharpDiagramEnd F G) ≃ (F ⟶ G) where
  toFun f := (scalarSharpPointIso F).inv ≫ markedSharpEndFamilies F G _ f
  invFun a := (markedSharpEndFamilies F G _).symm ((scalarSharpPointIso F).hom ≫ a)
  left_inv f := by
    change (markedSharpEndFamilies F G _).symm ((scalarSharpPointIso F).hom ≫
      (scalarSharpPointIso F).inv ≫ markedSharpEndFamilies F G _ f) = f
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Equiv.symm_apply_apply]
  right_inv a := by
    change (scalarSharpPointIso F).inv ≫ markedSharpEndFamilies F G _
      ((markedSharpEndFamilies F G _).symm ((scalarSharpPointIso F).hom ≫ a)) = a
    rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]

private theorem markedSharpVertexFamily_precomp {F F' G : C} (f : F' ⟶ F)
    (a : (Δ[0] : SSet.{u}) ⟶ markedSharpDiagramEnd F G) :
    markedSharpVertexFamily F' G (a ≫ markedSharpEndPrecomp f G) =
      f ≫ markedSharpVertexFamily F G a := by
  let A := sharp.obj (Δ[0] : SSet.{u})
  let v := (scalarSharpPointIso F').inv
  let w := (scalarSharpPointIso F).inv
  let q := markedSharpEndFamilies F G _ a
  change v ≫ markedSharpEndFamilies F' G _ (a ≫ markedSharpEndPrecomp f G) = f ≫ w ≫ q
  rw [markedSharpEndFamilies_precomp, ← Category.assoc v, scalarSharpPointIso_inv_natural, Category.assoc]

private theorem markedSharpFamily_homotopy_iff
    [ModelCategory (MarkedSimplicialPresheafDiagram D)]
    (hPC : cofibrations C = projectiveCofibrations D)
    (hPW : weakEquivalences C = projectiveWeakEquivalences D)
    (F G : C) [IsCofibrant F] [IsFibrant G]
    (K : SSet.{u}) (a b : K ⟶ markedSharpDiagramEnd F G) :
    Nonempty (SSet.Homotopy a b) ↔ LeftHomotopyRel (markedSharpEndFamilies F G K a) (markedSharpEndFamilies F G K b) := by
  let T := diagramSharpParameter F
  let E := markedSharpEndFamilies F G
  let : PreservesColimitsOfShape (Discrete WalkingPair) T := diagramSharpParameter_preservesBinaryCoproducts F
  have hC {M N : SSet.{u}} (f : M ⟶ N) (hf : Mono f) : cofibrations C (T.map f) :=
    hPC.symm ▸ projectiveCofibrations_diagramMarkedParameter_map F (hPC ▸ mem_cofibrations _)
      (sharp.map f) ((MarkedSSet.cofibrations_iff _).2 hf)
  have hW : WeakEquivalence (T.map (fst K Δ[1])) :=
    (weakEquivalence_iff _).2 (hPW.symm ▸ projectiveWeakEquivalences_diagramSharpParameterProjection F K)
  let : IsCofibrant (T.obj K) := diagramSharpParameter_cofibrant hPC F K
  let : (parameterCylinder T K hW).IsGood := parameterCylinder_isGood T hC K hW
  exact parameterHomotopy_iff_leftHomotopy T E (fun f q ↦ markedSharpEndFamilies_parameter F G f q) K hW a b

private theorem markedSharpVertexFamily_homotopy_iff
    [ModelCategory (MarkedSimplicialPresheafDiagram D)]
    (hPC : cofibrations C = projectiveCofibrations D)
    (hPW : weakEquivalences C = projectiveWeakEquivalences D)
    (F G : C) [IsCofibrant F] [IsFibrant G]
    (a b : (Δ[0] : SSet.{u}) ⟶ markedSharpDiagramEnd F G) :
    Nonempty (SSet.Homotopy a b) ↔ LeftHomotopyRel (markedSharpVertexFamily F G a) (markedSharpVertexFamily F G b) := by
  let K := (Δ[0] : SSet.{u})
  let T := diagramSharpParameter F
  let e := scalarSharpPointIso F
  let : IsCofibrant (markedScalarDiagram (sharp.obj K) F) := diagramSharpParameter_cofibrant hPC F K
  let : WeakEquivalence e.inv := inferInstance
  exact (markedSharpFamily_homotopy_iff hPC hPW F G K a b).trans
    (LeftHomotopyRel.precomp_weakEquivalence_iff e.inv _ _).symm

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
