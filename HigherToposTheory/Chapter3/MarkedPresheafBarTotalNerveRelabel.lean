module

public import HigherToposTheory.Chapter3.MarkedPresheafBarTotalNerveHomotopy
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalNerveHomotopy
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseRelative
import all HigherToposTheory.Chapter3.MarkedPresheafBarFactorizationColimits
import all HigherToposTheory.Chapter3.OrdinaryCategoryCoproductComparison

public section

open CategoryTheory Limits Opposite SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D) (x : D) (d : SimplexCategoryᵒᵖ)

/-- The exact total-degree isomorphism intertwines the original smaller
label relabeling in each fixed degree, including its identity on the
connector, coefficient, and original evaluated value. -/
theorem totalDegreeFactorizationIso_relabel :
    (totalDegreeFactorizationIso F x d (j ≫ i)).hom ≫
        totalDegreeFactorizationMap F x d
          (Over.homMk j rfl : Over.mk (j ≫ i) ⟶ Over.mk i) =
      (markedBarRelativeRelabel i F x j d).toCatHom ≫ (totalDegreeFactorizationIso F x d i).hom := by
  apply Cat.ext
  refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun a b f ↦ ?_)
  · rcases a with ⟨v, a⟩
    rfl
  · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change Sigma.SigmaHom a b at f
    cases f
    rfl

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
