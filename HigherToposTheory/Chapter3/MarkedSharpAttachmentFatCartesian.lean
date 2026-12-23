module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedSquare
public import HigherToposTheory.Chapter3.MarkedPresheafDerivedSharpRealizedExcision
public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalMatchingLimit
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLeftSquare
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedSquare
import all HigherToposTheory.Chapter3.MarkedPresheafHomotopyCartesianIso
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedFatSharpEnd

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram
open MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {A T B S : SSet.{u}} {i : A ⟶ T} {j : A ⟶ B} {l : T ⟶ S} {r : B ⟶ S}
  [ModelCategory MarkedSSet.{u}] [ModelCategory (SmallSimplicialCategory.{u})]
  [ModelCategory (Rdg S)]

omit [ModelCategory (SmallSimplicialCategory.{u})] in
private theorem kanComplex_markedRestrictedFatSharpEnd {D E : SmallSimplicialCategory.{u}}
    [ModelCategory (MarkedSimplicialPresheafDiagram D)]
    (F G : MarkedSimplicialPresheafDiagram D) [IsFibrant G] (a : E ⟶ D)
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram D) = projectiveCofibrations D)
    (hPF : fibrations (MarkedSimplicialPresheafDiagram D) = projectiveFibrations D) :
    (markedRestrictedFatSharpEnd a F G).KanComplex := by
  let : HasInitial (MarkedSimplicialPresheafDiagram E) := hasColimitsOfShape_of_markedValues
  let X := relativeExtendedFatBar a F
  let : IsCofibrant X := isCofibrant_relativeExtendedFatBar a F hPC
  let : (markedSharpDiagramEnd X G).KanComplex := markedSharpDiagramEnd_kan_of_model hPC hPF G X
  exact kanComplex_of_iso_for_square (markedRestrictedFatSharpEndIso a F G)

private theorem originalSharpAttachmentFat_cartesian (s : IsPushout i j l r) [Mono i]
    (F G : Rdg S) [IsFibrant G]
    (hMC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hMW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (hBC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (hPC : cofibrations (Rdg S) = projectiveCofibrations (coherentRealization.obj S))
    (hPW : weakEquivalences (Rdg S) = projectiveWeakEquivalences (coherentRealization.obj S))
    (hPF : fibrations (Rdg S) = projectiveFibrations (coherentRealization.obj S)) :
    SharpFatCartesian (coherentRealization.map (i ≫ l)) (leftRealizedBoundary (i := i) (l := l))
      (rightRealizedBoundary s) F G := by
  let X := coherentRealization.obj S
  let a := coherentRealization.map (i ≫ l)
  let b := coherentRealization.map l
  let c := coherentRealization.map r
  let k := coherentRealization.map i
  let t := leftOverlapLeg a (leftRealizedBoundary (i := i) (l := l))
  let q := rightOverlapLeg a (rightRealizedBoundary s)
  let u := leftOverLeg (l := b)
  let v := rightOverLeg (r := c)
  let : coherentRealization.{u}.IsLeftAdjoint := coherentRealizationAdjunction.isLeftAdjoint
  have sq : IsPushout t q u v :=
    sharpOriginalOverPushout a (leftRealizedBoundary (i := i) (l := l)) (rightRealizedBoundary s)
      (s.map coherentRealization)
  have hk : weakSaturation.{u} JoyalBergner.bergnerGenerators k := by
    rw [← hBC, ← trivialFibrations_llp, JoyalBergner.trivialFibrations_eq_generating_rlp hBC]
    exact JoyalBergner.realization_llp_of_mono i
  have hr := isHomotopyCartesian_markedRestrictedFatSharpEnd F G hMC hMW hPC hPW hPF sq.flip hk
  let : (markedRestrictedFatSharpEnd (𝟙 X) F G).KanComplex := kanComplex_markedRestrictedFatSharpEnd F G _ hPC hPF
  let : (markedRestrictedFatSharpEnd a F G).KanComplex := kanComplex_markedRestrictedFatSharpEnd F G _ hPC hPF
  let : (markedRestrictedFatSharpEnd b F G).KanComplex := kanComplex_markedRestrictedFatSharpEnd F G _ hPC hPF
  let : (markedRestrictedFatSharpEnd c F G).KanComplex := kanComplex_markedRestrictedFatSharpEnd F G _ hPC hPF
  exact hr.flip

end
end HigherToposTheory
