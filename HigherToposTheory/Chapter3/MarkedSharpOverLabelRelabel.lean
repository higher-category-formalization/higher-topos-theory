module

public import HigherToposTheory.Chapter3.MarkedPresheafRestrictedDerivedSharpExcision
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedFatSharpEnd

public section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A B D : SmallSimplicialCategory.{u}} (F G : MarkedSimplicialPresheafDiagram D)

/-- An over-label map with an arbitrary commuting equation induces the
original concrete sharp relabel, followed by transport through that
exact equation. -/
theorem markedRestrictedFatSharpEndLabelMap_transport
    (j : A ⟶ B) (i : B ⟶ D) (a : A ⟶ D) (h : j ≫ i = a) :
    markedRestrictedFatSharpEndLabelMap F G (Over.homMk j h : Over.mk a ⟶ Over.mk i) =
      markedRestrictedFatSharpEndRelabel i j F G ≫
        eqToHom (congrArg (fun k ↦ markedRestrictedFatSharpEnd k F G) h) := by
  subst a
  rw [eqToHom_refl, Category.comp_id]
  exact markedRestrictedFatSharpEndLabelMap_homMk F G i j

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
