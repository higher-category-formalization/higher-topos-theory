module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEnd
public import HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEnd
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndFaces
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F G : MarkedSimplicialPresheafDiagram B)
  {K L : SSet.{u}}

/-- The actual sharply parametrized natural transformations are
represented by the sharp end naturally in the parameter. -/
theorem markedSharpEndFamilies_parameter (f : K ⟶ L) (p : L ⟶ markedSharpDiagramEnd F G) :
    markedSharpEndFamilies F G K (f ≫ p) =
      markedScalarDiagramMapParameter F (MarkedSSet.sharp.map f) ≫ markedSharpEndFamilies F G L p := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  let ι := equalizer.ι (markedSharpEndSourceFace F G) (markedSharpEndTargetFace F G)
  change component (markedSharpEndToFamily F G K (f ≫ p)) x = E.map (_ ≫ _)
  rw [E.map_comp]
  change component (markedSharpEndToFamily F G K (f ≫ p)) x =
    component (markedScalarDiagramMapParameter F (MarkedSSet.sharp.map f)) x ≫
      component (markedSharpEndToFamily F G L p) x
  rw [markedScalarDiagramMapParameter_component, markedSharpEndToFamily, markedSharpEndToFamily,
    component_ofMarkedComponents, component_ofMarkedComponents]
  change zeroFamily F G K ((f ≫ p) ≫ ι) x =
    (MarkedSSet.sharp.map f ▷ F.value x) ≫ zeroFamily F G L (p ≫ ι) x
  rw [Category.assoc]
  exact zeroFamily_parameter F G f (p ≫ ι) x

/-- Inverse transposition has the same strict parameter naturality. -/
theorem markedSharpEndFamilies_symm_parameter (f : K ⟶ L)
    (p : markedScalarDiagram (MarkedSSet.sharp.obj L) F ⟶ G) :
    f ≫ (markedSharpEndFamilies F G L).symm p =
      (markedSharpEndFamilies F G K).symm
        (markedScalarDiagramMapParameter F (MarkedSSet.sharp.map f) ≫ p) := by
  apply (markedSharpEndFamilies F G K).injective
  rw [markedSharpEndFamilies_parameter, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
