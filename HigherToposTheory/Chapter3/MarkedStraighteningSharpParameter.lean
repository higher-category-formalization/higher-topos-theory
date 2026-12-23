module

public import HigherToposTheory.Chapter3.MarkedStraighteningParameterSimplex
public import HigherToposTheory.Chapter3.MarkedMapSimplexCriterion
import all HigherToposTheory.Chapter3.MarkedStraighteningParameterSimplex
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningFibers
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.CartesianPushoutProducts

public section

open CategoryTheory CartesianMonoidalCategory Limits MorphismProperty MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S : SSet.{u}}

private def markedAttachmentProductByParameter (X : MarkedSSetOver S) :
    MarkedSSet.{u} ⥤ MarkedSSetOver S where
  obj A := (markedAttachmentProduct A).obj X
  map f := markedAttachmentProductMapParameter f X
  map_id A := Over.OverMorphism.ext (id_whiskerRight A X.left)
  map_comp f g := Over.OverMorphism.ext (comp_whiskerRight f g X.left)

private theorem markedAttachmentProductByParameter_preservesColimits (X : MarkedSSetOver S) :
    PreservesColimits (markedAttachmentProductByParameter X) := by
  have h : markedAttachmentProductByParameter X ⋙ Over.forget _ = tensorRight X.left := rfl
  have : PreservesColimits (markedAttachmentProductByParameter X ⋙ Over.forget _) :=
    h.symm ▸ inferInstanceAs (PreservesColimits (tensorRight X.left))
  exact ⟨fun {_} _ ↦ preservesColimitsOfShape_of_reflects_of_preserves _ (Over.forget _)⟩

private abbrev markedParameterTarget (b : coherentRealization.obj S) :
    MarkedSSet.{u} ⥤ MarkedSSet.{u} :=
  pointProbe ⋙ st basePoint ⋙ restrict (collapse S) ⋙ evaluate b

private theorem markedParameterTarget_preservesColimits (b : coherentRealization.obj S) :
    PreservesColimits (markedParameterTarget b) := by
  let : pointProbe.{u}.IsEquivalence := pointProbeEquivalence.isEquivalence_functor
  let : PreservesColimits (st basePoint.{u}) :=
    (coherentMarkedStraighteningAdjunction straighteningPointIdentity).leftAdjoint_preservesColimits
  let : PreservesColimits (evaluate ((collapse S).obj b)) :=
    (cofreeMarkedEvaluationAdjunction ((collapse S).obj b)).leftAdjoint_preservesColimits
  let r := restrictionEvaluationIso (collapse S) b
  have h : markedParameterTarget b ≅ pointProbe ⋙ st basePoint ⋙ evaluate ((collapse S).obj b) :=
    Functor.isoWhiskerLeft pointProbe (Functor.isoWhiskerLeft (st basePoint) r)
  exact preservesColimits_of_natIso h.symm

private def markedParameterProductNat (X : MarkedSSetOver S) (b : coherentRealization.obj S) :
    markedAttachmentProductByParameter X ⋙ st S ⋙ evaluate b ⟶
      markedParameterTarget b ⋙ tensorRight (((st S).obj X).value b) where
  app A := markedStraighteningAttachmentProductComparison A X b
  naturality _ _ f := markedAttachmentProductComparison_naturality_parameter f X b

private theorem markedParameter_map_cofibrations
    {A B : MarkedSSet.{u}} (f : A ⟶ B) (hf : cofibrations f) (b : coherentRealization.obj S) :
    cofibrations ((markedParameterTarget b).map f) := by
  let E := evaluate ((collapse S).obj b)
  let G := (st basePoint).map (pointProbe.map f)
  let r := restrictionEvaluationIso (collapse S) b
  have h₁ : cofibrationsOver basePoint (pointProbe.map f) := hf
  have h₂ := cofibrations_evaluate ((collapse S).obj b) G
    (coherentMarkedStraightening_map_projectiveCofibration _ _ h₁)
  have eq := r.hom.naturality G
  change (markedParameterTarget b).map f ≫ r.hom.app _ = r.hom.app _ ≫ E.map G at eq
  let a := r.app ((st basePoint).obj (pointProbe.obj A))
  let d := r.app ((st basePoint).obj (pointProbe.obj B))
  let k := (markedParameterTarget b).map f
  have h : k = (a.hom ≫ E.map G) ≫ d.inv := by
    calc
      k = (k ≫ d.hom) ≫ d.inv := by simp
      _ = (a.hom ≫ E.map G) ≫ d.inv :=
        congrArg (fun z ↦ z ≫ d.inv) eq
  change cofibrations k
  rw [h]
  exact cofibrations.comp_mem _ _
    (cofibrations.comp_mem _ _ (cofibrations.of_isIso a.hom) h₂) (cofibrations.of_isIso d.inv)

private theorem whiskerRight_cofibrations {A B : MarkedSSet.{u}} (f : A ⟶ B) (hf : cofibrations f)
    (X : MarkedSSet.{u}) : cofibrations (f ▷ X) := by
  apply (cofibrations_iff _).2
  rw [whiskerRight_hom, ← tensorHom_id]
  let : Mono f.hom := (cofibrations_iff _).1 hf
  exact MarkedSSet.mono_tensorHom _ _

/-- The original exterior product comparison with an arbitrary sharply marked
simplicial parameter is an absolute Cartesian equivalence on every label. -/
theorem absoluteCartesianEquivalences_markedStraighteningSharpParameter
    (K : SSet.{u}) (X : MarkedSSetOver S) (b : coherentRealization.obj S) :
    absoluteCartesianEquivalences (markedStraighteningAttachmentProductComparison (sharp.obj K) X b) := by
  let L := markedAttachmentProductByParameter X ⋙ st S ⋙ evaluate b
  let R := markedParameterTarget b ⋙ tensorRight (((st S).obj X).value b)
  let t := markedParameterProductNat X b
  let P := overPointFunctor.{u}
  let : P.IsEquivalence := (show (Over.equivalenceOfIsTerminal isTerminalSharpPoint).inverse.IsEquivalence
    from inferInstance)
  let : PreservesColimits (markedAttachmentProductByParameter X) :=
    markedAttachmentProductByParameter_preservesColimits X
  let : PreservesColimits (st S) :=
    (coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj S))).leftAdjoint_preservesColimits
  let : PreservesColimits (evaluate b) :=
    (cofreeMarkedEvaluationAdjunction b).leftAdjoint_preservesColimits
  let : PreservesColimits (markedParameterTarget b) := markedParameterTarget_preservesColimits b
  let : PreservesColimits L := inferInstanceAs
    (PreservesColimits (markedAttachmentProductByParameter X ⋙ st S ⋙ evaluate b))
  let : PreservesColimits R := inferInstanceAs
    (PreservesColimits (markedParameterTarget b ⋙ tensorRight (((st S).obj X).value b)))
  let : PreservesColimitsOfSize.{u, u} sharp.{u} :=
    ⟨fun {_} _ ↦ sharp_preservesColimitsOfShape⟩
  let a : sharp ⋙ (L ⋙ P) ⟶ sharp ⋙ (R ⋙ P) :=
    Functor.whiskerLeft sharp (Functor.whiskerRight t P)
  have hl {A B : SSet.{u}} (f : A ⟶ B) (hf : Mono f) :
      cofibrationsOver _ ((sharp ⋙ (L ⋙ P)).map f) := by
    let g := sharp.map f
    let h := markedAttachmentProductMapParameter g X
    have hc : cofibrationsOver _ h := whiskerRight_cofibrations g ((cofibrations_iff _).2 hf) X.left
    exact cofibrations_evaluate b _ (coherentMarkedStraightening_map_projectiveCofibration _ h hc)
  have hr {A B : SSet.{u}} (f : A ⟶ B) (hf : Mono f) :
      cofibrationsOver _ ((sharp ⋙ (R ⋙ P)).map f) :=
    whiskerRight_cofibrations _ (markedParameter_map_cofibrations (sharp.map f) ((cofibrations_iff _).2 hf) b) _
  exact isCartesianEquivalence_natTrans_of_stdSimplex a hl hr
    (fun n ↦ absoluteCartesianEquivalences_markedStraighteningAttachmentParameterSimplex n X b) K

end

end HigherToposTheory
