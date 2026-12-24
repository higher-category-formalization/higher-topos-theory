module

public import HigherToposTheory.Chapter3.CoherentStraighteningOriginalPointConePasting
public import HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangePointParameters
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalPointConePasting
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangePointParameters
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalPointParameterPasting
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeComponent
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeMap
import all HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeMateTerms
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {T S : SSet.{u}} (p : T ⟶ S)

private abbrev pointCategory := coherentRealization.obj (basePoint : SSet.{u})

private abbrev pointStraightening := stId (basePoint : SSet.{u})

private abbrev pointProbeCompare (X : MarkedSSetOver T) :=
  (pointStraightening.map ((collapsePushforwardIso p).inv.app X))

variable (X : MarkedSSetOver T)

private abbrev pointConeCompareProof :
    𝟙 X.left.obj ≫ collapseLeg X.hom.hom = iteratedCollapseLeg X.hom.hom p :=
  (Category.id_comp _).trans (collapseLeg_eq X.hom.hom p)

private abbrev pointConeCompare :=
  coherentRelativeConeMap (𝟙 X.left.obj) (pointConeCompareProof p X) pointLabel

private theorem pointProbeCompare_component (z : pointCategory.{u}) :
    (component (pointProbeCompare p X) z).hom =
      homMap (pointConeCompare p X)
        (coneMap_old_obj pointLabel _ (pointConeCompareProof p X) z)
        (coherentRelativeConeMap_apex pointLabel _ (pointConeCompareProof p X)) := by
  change SimplicialPresheaf.Transformation.mapValue
    (coherentStraighteningMap pointLabel (𝟙 X.left.obj) (pointConeCompareProof p X)) z = _
  exact straighteningMap_value pointLabel _ (pointConeCompareProof p X) z

private theorem homMap_postcompose_at_equal_index {A B : SmallSimplicialCategory.{u}}
    {K : SSet.{u}}
    (F : EnrichedFunctor SSet.{u} A B) {a a' : A} {b : B} (t : F.obj a' = b) {I : Type u}
    (d : I → B) (v : (j : I) → (d j ⟶[SSet.{u}] b) ⟶ K) {i j : I} (e : i = j)
    (h₀ : F.obj a = d i) (h₁ : F.obj a = d j) :
    homMap (a := a) (b := a') (c := d i) (d := b) F h₀ t ≫ v i =
      homMap (a := a) (b := a') (c := d j) (d := b) F h₁ t ≫ v j := by
  subst j
  rfl

end
end HigherToposTheory
