module

public import HigherToposTheory.Chapter3.MarkedDiagramHomLiftingObject
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEnrichedAction

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

variable {B : SmallSimplicialCategory.{u}} (G : MarkedSimplicialPresheafDiagram B)
  (P : B → MarkedSSet.{u}) (p : ∀ x, P x ⟶ G.value x)

/-- The original Hom of labels together with a compatible marked action
on the chosen lifts of the two corresponding values. -/
def markedRelativeLabelHom (x y : B) : SSet.{u} :=
  pullback (sharpMarkedArrowHomCodomain (p y) (p x)) (toSharpEnrichedAction G x y)

/-- Forget the lifted action and retain the actual Hom simplex of the label category. -/
def markedRelativeLabelHomProjection (x y : B) :
    markedRelativeLabelHom G P p x y ⟶ (x ⟶[SSet.{u}] y) :=
  pullback.snd (sharpMarkedArrowHomCodomain (p y) (p x)) (toSharpEnrichedAction G x y)

/-- The actual relative Hom over each pair of original labels projects by
a trivial Kan fibration when the marked value maps are trivial fibrations. -/
theorem rlp_markedRelativeLabelHomProjection (hp : ∀ x, MarkedSSet.cofibrations.rlp (p x)) (x y : B) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (markedRelativeLabelHomProjection G P p x y) :=
  (MorphismProperty.monomorphisms SSet.{u}).rlp.pullback_snd _ _
    (rlp_sharpMarkedArrowHomCodomain (p y) (p x) (hp x))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
