module

public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpScalarComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpScalarComparison
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies
import all HigherToposTheory.Chapter3.MarkedStraighteningParameterSimplex
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndParameter
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction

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
private abbrev markedSt := coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj S))
private abbrev markedUn := coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj S))
private abbrev markedAdj := coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj S))

local instance : HasLimitsOfShape (Discrete WalkingPair) D := hasLimitsOfShape_of_markedValues

private def originalAdjunctionFamily {K : SSet.{u}} (X : MarkedSSetOver S) (G : D)
    (a : markedScalarDiagram (sharp.obj K) ((markedSt (S := S)).obj X) ⟶ G) :
    (markedAttachmentProduct (sharp.obj K)).obj X ⟶ (markedUn (S := S)).obj G :=
  (markedAdj (S := S)).homEquiv _ _
    (markedStraighteningTensorComparison (sharp.obj K) X ≫
      (markedOriginalSharpScalarIso (sharp.obj K) ((markedSt (S := S)).obj X)).inv ≫ a)

private theorem originalAdjunctionFamily_parameter {K L : SSet.{u}} (X : MarkedSSetOver S) (G : D)
    (f : K ⟶ L) (a : markedScalarDiagram (sharp.obj L) ((markedSt (S := S)).obj X) ⟶ G) :
    originalAdjunctionFamily X G (markedScalarDiagramMapParameter ((markedSt (S := S)).obj X) (sharp.map f) ≫ a) =
      markedAttachmentProductMapParameter (sharp.map f) X ≫ originalAdjunctionFamily X G a := by
  let W := sharp.obj K
  let V := sharp.obj L
  let m := sharp.map f
  let Y := (markedSt (S := S)).obj X
  let l := markedAttachmentProductMapParameter m X
  let E := markedAdj (S := S)
  let c := markedStraighteningTensorComparison W X
  let d := markedStraighteningTensorComparison V X
  let α := markedOriginalSharpScalarIso W Y
  let β := markedOriginalSharpScalarIso V Y
  let t := Limits.prod.map ((constantParameterFunctor S).map m) (𝟙 Y)
  let u := markedScalarDiagramMapParameter Y m
  have hn : u ≫ β.hom = α.hom ≫ t := markedOriginalSharpScalarIso_natural Y m
  have h : α.inv ≫ u = t ≫ β.inv := by
    apply (cancel_mono β.hom).1
    rw [Category.assoc, hn, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hc : (markedSt (S := S)).map l ≫ d = c ≫ t :=
    markedStraighteningTensorComparison_parameter_natural m X
  change E.homEquiv _ _ (c ≫ α.inv ≫ u ≫ a) =
    l ≫ E.homEquiv _ _ (d ≫ β.inv ≫ a)
  rw [← E.homEquiv_naturality_left]
  have eq : c ≫ α.inv ≫ u ≫ a = (markedSt (S := S)).map l ≫ d ≫ β.inv ≫ a := by
    rw [← Category.assoc α.inv, h, Category.assoc, ← Category.assoc c, ← hc, Category.assoc]
  exact congrArg (E.homEquiv ((markedAttachmentProduct W).obj X) G) eq

private def originalSharpAdjunctionParameter {K : SSet.{u}} (X : MarkedSSetOver S) (G : D)
    (t : K ⟶ markedSharpDiagramEnd ((markedSt (S := S)).obj X) G) :
    K ⟶ (sharpMapOver X ((markedUn (S := S)).obj G) : SSet.{u}) :=
  let a := originalAdjunctionFamily X G (markedSharpEndFamilies _ G K t)
  (sharpMapOverEquiv K X ((markedUn (S := S)).obj G)).symm ⟨a.left, Over.w a⟩

private theorem originalSharpAdjunctionParameter_underlying {K : SSet.{u}}
    (X : MarkedSSetOver S) (G : D) (t : K ⟶ markedSharpDiagramEnd ((markedSt (S := S)).obj X) G) :
    (sharpMapOverEquiv K X ((markedUn (S := S)).obj G) (originalSharpAdjunctionParameter X G t)).val =
      (originalAdjunctionFamily X G (markedSharpEndFamilies _ G K t)).left := by
  let E := sharpMapOverEquiv K X ((markedUn (S := S)).obj G)
  let a := originalAdjunctionFamily X G (markedSharpEndFamilies _ G K t)
  exact congrArg Subtype.val (E.apply_symm_apply ⟨a.left, Over.w a⟩)

private theorem originalSharpAdjunctionParameter_naturality
    {K L : SSet.{u}} (X : MarkedSSetOver S) (G : D) (f : K ⟶ L)
    (t : L ⟶ markedSharpDiagramEnd ((markedSt (S := S)).obj X) G) :
    originalSharpAdjunctionParameter X G (f ≫ t) =
      f ≫ originalSharpAdjunctionParameter X G t := by
  let U := (markedUn (S := S)).obj G
  let Y := (markedSt (S := S)).obj X
  apply (sharpMapOverEquiv K X U).injective
  apply Subtype.ext
  rw [sharpMapOverEquiv_comp, originalSharpAdjunctionParameter_underlying,
    originalSharpAdjunctionParameter_underlying, markedSharpEndFamilies_parameter]
  exact congrArg Over.Hom.left
    (originalAdjunctionFamily_parameter X G f (markedSharpEndFamilies Y G L t))

/-- The actual marked straightening adjunction gives a comparison
from its original projective sharp end to its original slice sharp Hom. -/
def markedOriginalSharpAdjunctionMap (X : MarkedSSetOver S) (G : D) :
    markedSharpDiagramEnd
        ((coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj S))).obj X) G ⟶
      (sharpMapOver X
        ((coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj S))).obj G) : SSet.{u}) := by
  exact originalSharpAdjunctionParameter X G (𝟙 _)

private theorem markedOriginalSharpAdjunctionMap_parameter {K : SSet.{u}}
    (X : MarkedSSetOver S) (G : D) (t : K ⟶ markedSharpDiagramEnd ((markedSt (S := S)).obj X) G) :
    t ≫ markedOriginalSharpAdjunctionMap X G = originalSharpAdjunctionParameter X G t := by
  change t ≫ originalSharpAdjunctionParameter X G (𝟙 _) = originalSharpAdjunctionParameter X G t
  rw [← originalSharpAdjunctionParameter_naturality, Category.comp_id]

end
end HigherToposTheory
