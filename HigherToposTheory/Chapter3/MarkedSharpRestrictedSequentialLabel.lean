module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRestrictedContinuousSharp
import all HigherToposTheory.Chapter3.MarkedPresheafBarRestrictedContinuousSharp
import all HigherToposTheory.Chapter3.MarkedPresheafBarRealizedFatContinuity
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedDerivedSharpExcision
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatFunctor

public import HigherToposTheory.Chapter3.MarkedSharpRestrictedLabel
import all HigherToposTheory.Chapter3.MarkedSharpRestrictedLabel

section

open CategoryTheory Limits Opposite SSet

universe u

namespace HigherToposTheory

open MarkedSimplicialPresheafDiagram MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {S : SSet.{u}}
  (F₀ G₀ : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))

private abbrev restrictedRealizedLabelSharp :=
  (Over.post (X := S) coherentRealization).op ⋙ restrictedLabelSharp F₀ G₀

private abbrev realizedOverArrow {X Y : Over S} (p : X ⟶ Y) :
    Over.mk (coherentRealization.map X.hom) ⟶ Over.mk (coherentRealization.map Y.hom) :=
  Over.homMk (coherentRealization.map p.left)
    ((coherentRealization.map_comp p.left Y.hom).symm.trans (congrArg coherentRealization.map (Over.w p)))

private theorem restrictedRealizedLabelSharp_map {X Y : Over S} (p : X ⟶ Y) :
    (restrictedRealizedLabelSharp F₀ G₀).map p.op =
      markedRestrictedFatSharpEndLabelMap F₀ G₀ (realizedOverArrow p) := by
  exact composedRestrictedLabelSharp_map F₀ G₀ (Over.post (X := S) coherentRealization)
    p (realizedOverArrow p) (Over.OverMorphism.ext rfl)

private def transportOppositeComposite {A B C E : Type*} [Category* A] [Category* B]
    [Category* C] [Category* E] (L : A ⥤ B) (R : B ⥤ C) (T : Cᵒᵖ ⥤ E)
    {P : Bᵒᵖ ⥤ E} (e : R.op ⋙ T ≅ P) :
    (L ⋙ R).op ⋙ T ≅ L.op ⋙ P :=
  Functor.associator L.op R.op T ≪≫ Functor.isoWhiskerLeft L.op e

/-- The extension--restriction comparison is natural on the exact
enriched labels of the realized base. -/
private def originalExtendedToRestrictedRealizedLabelIso :
    originalExtendedSharp F₀ G₀ ≅ restrictedRealizedLabelSharp F₀ G₀ :=
  transportOppositeComposite (Over.post (X := S) coherentRealization)
    (relativeExtendedFatLabelDiagram F₀) (markedSharpEndSourceFunctor G₀)
    (extendedLabelToRestrictedSharpIso F₀ G₀)

end
end HigherToposTheory
