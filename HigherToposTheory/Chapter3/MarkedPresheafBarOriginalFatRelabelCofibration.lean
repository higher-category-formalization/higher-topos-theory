module

public import HigherToposTheory.Chapter3.MarkedPresheafBarOriginalWeightedRealization
public import HigherToposTheory.Chapter3.MarkedPresheafSharpWeightedCofibrations
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedRelabelCofibrations
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatFunctor
import all HigherToposTheory.Chapter3.MarkedPresheafBarOriginalWeightedRealization
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatFunctor
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatSquare

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {A B D : SmallSimplicialCategory.{u}}
  (i : B ⟶ D) (j : A ⟶ B) (F : MarkedSimplicialPresheafDiagram D)

/-- The original left-adjoint relabel of the full marked fat bar is a
projective cofibration for an enriched embedding of labels. -/
theorem projectiveCofibrations_relativeExtendedFatBarRelabel
    (hobj : Function.Injective j.obj) (hhom : ∀ a b, Mono (j.map a b)) :
    projectiveCofibrations D (relativeExtendedFatBarRelabel i j F) := by
  let U := relativeOriginalWeightedRealization (j ≫ i) F
  let V := relativeOriginalWeightedRealization i F
  let r := relativeOriginalWeightedRelabel i F j
  let p := sharpRelativeBarDegreesRelabel i F j
  have h (q : SemiSimplexCategory) : projectiveCofibrations D (p.app (op q)) :=
    projectiveCofibrations_markedExtendedBarDegreeRelabel i j F hobj hhom q.len
  exact projectiveCofibrations_sharpWeightedRealization p U V r
    (relativeOriginalWeightedRealization_relabel i F j) h

namespace MarkedBarFamily

/-- The original relative fat label functor sends a realized simplicial
monomorphism to a projective cofibration. -/
theorem projectiveCofibrations_relativeExtendedFatLabelDiagram_realization {X Y : SSet.{u}}
    (k : X ⟶ Y) [Mono k] (i : coherentRealization.obj Y ⟶ D) (a : coherentRealization.obj X ⟶ D)
    (w : coherentRealization.map k ≫ i = a) :
    projectiveCofibrations D ((relativeExtendedFatLabelDiagram F).map
      (Over.homMk (coherentRealization.map k) w : Over.mk a ⟶ Over.mk i)) := by
  subst a
  let j := coherentRealization.map k
  let f : Over.mk (j ≫ i) ⟶ Over.mk i := Over.homMk j rfl
  change projectiveCofibrations D (relativeExtendedFatLabelMap F f)
  have w : relativeExtendedFatLabelMap F f = 𝟙 _ ≫ relativeExtendedFatBarRelabel i j F := rfl
  rw [w, Category.id_comp]
  exact projectiveCofibrations_relativeExtendedFatBarRelabel i j F
    (coherentRealization_obj_injective_of_mono k) (coherentRealization_hom_mono_of_mono k)

end MarkedBarFamily
end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
