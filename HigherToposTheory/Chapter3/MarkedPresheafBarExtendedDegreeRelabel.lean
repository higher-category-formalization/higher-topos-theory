module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedBisimplicial
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalRelabel

public section

open CategoryTheory Opposite

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D)

private def markedExtendedBarDegreeRelabelMate :
    markedBarSimplicialDiagram ((restrict (j ≫ i)).obj F) ⟶
      markedBarSimplicialDiagram ((restrict i).obj F) ⋙ extend i ⋙ restrict (j ≫ i) := by
  let t := markedBarSimplicialDiagram ((restrict i).obj F)
  let c := markedRestrictionCompositionIso i j
  let a := extendAdjunction i
  exact markedBarSimplicialTransport (c.hom.app F) ≫
    markedBarSimplicialRelabel j ((restrict i).obj F) ≫
    Functor.whiskerRight (Functor.whiskerLeft t a.unit) (restrict j) ≫
    Functor.whiskerLeft (t ⋙ extend i) c.inv

/-- The actual horizontal degree relabeling after the marked left
extension, before identifying the original relative nerve charts. -/
def markedExtendedBarDegreeRelabel :
    markedBarSimplicialDiagram ((restrict (j ≫ i)).obj F) ⋙ extend (j ≫ i) ⟶
      markedBarSimplicialDiagram ((restrict i).obj F) ⋙ extend i where
  app q := ((extendAdjunction (j ≫ i)).homEquiv _ _).symm ((markedExtendedBarDegreeRelabelMate i j F).app q)
  naturality q r k := by
    let d := extendAdjunction (j ≫ i)
    let T := markedExtendedBarDegreeRelabelMate i j F
    apply (d.homEquiv _ _).injective
    change d.homEquiv _ _
      ((extend (j ≫ i)).map ((markedBarSimplicialDiagram ((restrict (j ≫ i)).obj F)).map k) ≫
        (d.homEquiv _ _).symm (T.app r)) =
      d.homEquiv _ _ ((d.homEquiv _ _).symm (T.app q) ≫
        (extend i).map ((markedBarSimplicialDiagram ((restrict i).obj F)).map k))
    rw [d.homEquiv_naturality_left, d.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact T.naturality k

/-- The degree relabeling is literally transposed along the original
extension adjunction, using the original restriction comparison. -/
theorem markedExtendedBarDegreeRelabel_mate (q : SimplexCategoryᵒᵖ) :
    (extendAdjunction (j ≫ i)).homEquiv _ _ ((markedExtendedBarDegreeRelabel i j F).app q) =
      (markedBarSimplicialTransport ((markedRestrictionCompositionIso i j).hom.app F)).app q ≫
      (markedBarSimplicialRelabel j ((restrict i).obj F)).app q ≫
      (restrict j).map ((extendAdjunction i).unit.app
        ((markedBarSimplicialDiagram ((restrict i).obj F)).obj q)) ≫
      (markedRestrictionCompositionIso i j).inv.app
        ((extend i).obj ((markedBarSimplicialDiagram ((restrict i).obj F)).obj q)) := by
  exact Equiv.apply_symm_apply _ _

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
