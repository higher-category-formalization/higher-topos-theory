module

public import HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory SSet
open scoped MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {T S : SSet.{u}} (p : T ⟶ S) (A : MarkedSSet.{u})

/-- The original marked parameter attachment commutes with change of the
slice structure map, with the identity on the actual total marked set. -/
def markedAttachmentProductPushforwardIso :
    markedAttachmentProduct (S := T) A ⋙ Over.map (MarkedSSet.sharp.map p) ≅
      Over.map (MarkedSSet.sharp.map p) ⋙ markedAttachmentProduct (S := S) A :=
  NatIso.ofComponents (fun X ↦ Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ snd A X.left ≫ X.hom ≫ MarkedSSet.sharp.map p =
      (snd A X.left ≫ X.hom) ≫ MarkedSSet.sharp.map p
    rw [Category.id_comp, Category.assoc]))
    (fun f ↦ Over.OverMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm))

private theorem markedAttachmentProductPushforwardIso_hom_left (X : MarkedSSetOver T) :
    ((markedAttachmentProductPushforwardIso p A).hom.app X).left = 𝟙 (A ⊗ X.left) := rfl

/-- The base-change isomorphism preserves the original projection to
the slice object. -/
private theorem markedAttachmentProductPushforwardIso_second (X : MarkedSSetOver T) :
    (markedAttachmentProductPushforwardIso p A).hom.app X ≫
        second A ((Over.map (MarkedSSet.sharp.map p)).obj X) =
      (Over.map (MarkedSSet.sharp.map p)).map (second A X) := by
  apply Over.OverMorphism.ext
  change ((markedAttachmentProductPushforwardIso p A).hom.app X).left ≫ snd A X.left = snd A X.left
  rw [markedAttachmentProductPushforwardIso_hom_left]
  exact Category.id_comp (snd A X.left)

end
end HigherToposTheory
