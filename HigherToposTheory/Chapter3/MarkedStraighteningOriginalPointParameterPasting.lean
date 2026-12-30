module

public import HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeFirst
public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeFirst
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningRestriction
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedAttachmentProductBaseChange

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {T S : SSet.{u}} (p : T ⟶ S)

private theorem straighteningToPoint_comp :
    p ≫ straighteningToPoint S = straighteningToPoint T :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem realizedCollapse_comp :
    coherentRealization.map p ≫ collapse S = collapse T := by
  change coherentRealization.map p ≫ coherentRealization.map (straighteningToPoint S) ≫ 𝟙 _ =
    coherentRealization.map (straighteningToPoint T) ≫ 𝟙 _
  rw [← Category.assoc, ← coherentRealization.map_comp, straighteningToPoint_comp]

private def collapsePushforwardIso :
    Over.map (sharp.map (straighteningToPoint T)) ≅
      Over.map (sharp.map p) ⋙ Over.map (sharp.map (straighteningToPoint S)) :=
  NatIso.ofComponents (fun _ ↦ Over.isoMk (Iso.refl _)
    (isTerminalSharpPoint.hom_ext _ _)) (fun _ ↦ Over.OverMorphism.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm))

private theorem collapseFirst_pushforward (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    (collapsePushforwardIso p).hom.app ((markedAttachmentProduct A).obj X) ≫
      (Over.map (sharp.map (straighteningToPoint S))).map
        ((markedAttachmentProductPushforwardIso p A).hom.app X) ≫
      collapseFirst A ((Over.map (sharp.map p)).obj X) = collapseFirst A X := by
  apply Over.OverMorphism.ext
  change 𝟙 (A ⊗ X.left) ≫ 𝟙 (A ⊗ X.left) ≫ fst A X.left = fst A X.left
  rw [Category.id_comp, Category.id_comp]

private def baseChangeUnitToPoint (Y : MarkedSSetOver S) :=
  markedBaseChangeUnit (straighteningToPoint S) (collapse S) (𝟙 _) (𝟙 _)
    (Category.id_comp (collapse S)).symm Y

/-- The actual first projection is obtained by taking the base-change
unit over the collapsed point and the original parameter projection. -/
private theorem first_parameterComparison_through_point
    (A : MarkedSSet.{u}) (X : MarkedSSetOver S) :
    first A X ≫ parameterComparison A =
      baseChangeUnitToPoint ((markedAttachmentProduct A).obj X) ≫
        (restrict (collapse S)).map ((stId basePoint).map (collapseFirst A X) ≫ pointParameterComparison A) := by
  let R := restrict (collapse S)
  let E := extendAdjunction (collapse S)
  let u := (coherentMarkedStraighteningRestriction (straighteningToPoint S) (𝟙 _)).inv.app
    ((markedAttachmentProduct A).obj X)
  let f := (stId basePoint).map (collapseFirst A X)
  let g := pointParameterComparison A
  change E.homEquiv _ _ (u ≫ f) ≫ R.map g = E.homEquiv _ _ u ≫ R.map (f ≫ g)
  rw [E.homEquiv_naturality_right, R.map_comp, Category.assoc]

end
end HigherToposTheory
