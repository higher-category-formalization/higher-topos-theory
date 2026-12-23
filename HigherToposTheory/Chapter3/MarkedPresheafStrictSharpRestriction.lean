module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndParameter
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndRestriction
public import HigherToposTheory.Chapter3.MarkedPresheafScalarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEnd
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafScalarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafBarEndRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafComponents
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (F G : MarkedSimplicialPresheafDiagram D)

/-- The previously defined restriction of the strict sharp end acts
by precisely restricting every sharply parametrized marked family. -/
theorem markedStrictSharpRestriction_family {K : SSet.{u}} (t : K ⟶ markedSharpDiagramEnd F G) :
    markedSharpEndFamilies ((restrict i).obj F) ((restrict i).obj G) K
      (t ≫ markedSharpDiagramEndRestriction i F G) =
    (markedScalarRestrictIso i (sharp.obj K) F).hom ≫ (restrict i).map (markedSharpEndFamilies F G K t) := by
  let R := restrict i
  let U := R.obj F
  let V := R.obj G
  let r := markedSharpDiagramEndRestriction i F G
  let e := (markedScalarRestrictIso i (sharp.obj K) F).hom
  let a := markedSharpEndToFamily F G K t
  let b := markedSharpEndToFamily U V K (t ≫ r)
  let ι := equalizer.ι (markedSharpEndSourceFace F G) (markedSharpEndTargetFace F G)
  let κ := equalizer.ι (markedSharpEndSourceFace U V) (markedSharpEndTargetFace U V)
  let d := markedBarEndRestriction i F G 0
  have h : r ≫ κ = ι ≫ d := equalizer.lift_ι _ _
  have ht : (t ≫ r) ≫ κ = (t ≫ ι) ≫ d :=
    (Category.assoc t r κ).trans ((congrArg (t ≫ ·) h).trans (Category.assoc t ι d).symm)
  change b = e ≫ R.map a
  apply marked_component_ext
  intro x
  let E := evaluate x
  change component b x = E.map (e ≫ R.map a)
  rw [E.map_comp]
  change component b x = component e x ≫ component (R.map a) x
  rw [markedScalarRestrictIso_hom_component, markedRestrict_component]
  let z := zeroFamily F G K (t ≫ ι) (i.obj x)
  change zeroFamily U V K ((t ≫ r) ≫ κ) x = 𝟙 _ ≫ z
  exact (congrArg (fun q ↦ zeroFamily U V K q x) ht).trans
    ((zeroFamily_restrict i F G (t ≫ ι) x).trans (Category.id_comp z).symm)

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
