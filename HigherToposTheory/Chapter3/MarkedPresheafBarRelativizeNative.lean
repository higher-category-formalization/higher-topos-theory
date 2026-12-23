module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeHorizontal
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeHorizontal
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarNativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D)
  {x : D} {y : B} {d : SimplexCategoryᵒᵖ} {n m : ℕ}

/-- Insert the original connector at the input to a native smaller-label
chain, retaining its labels and its coefficient from the original diagram. -/
def relativizeNativeChain (g : (x ⟶[SSet.{u}] i.obj y).obj d)
    (a : MarkedBarNativeChain ((restrict i).obj F) y d n) :
    MarkedBarRelativeChain i F x d n := by
  exact ⟨a.1, barLabelComp g ((degreeFunctor i d).map a.2.1), a.2.2⟩

/-- The exact horizontal operator on a native marked bar chain. -/
def restrictNativeChain (a : MarkedBarNativeChain ((restrict i).obj F) y d n)
    (k : ⦋m⦌ ⟶ ⦋n⦌) :
    MarkedBarNativeChain ((restrict i).obj F) y d m :=
  markedBarNativeChainOfEvaluation ((SimplexCategory.toCat.map k).toFunctor ⋙ a.toEvaluation)

/-- Inserting the full label connector commutes with the original simplex
operator, by composition on the prefix and the original suffix action. -/
theorem relativizeNativeChain_restrict (g : (x ⟶[SSet.{u}] i.obj y).obj d)
    (a : MarkedBarNativeChain ((restrict i).obj F) y d n) (k : ⦋m⦌ ⟶ ⦋n⦌) :
    relativizeNativeChain i F g (restrictNativeChain i F a k) =
      (relativizeNativeChain i F g a).restrictHorizontal k := by
  let G := (restrict i).obj F
  let t := (SimplexCategory.toCat.map k).toFunctor
  let b := relativizeNativeChain i F g a
  let c := restrictNativeChain i F a k
  let o := k.toOrderHom 0
  let l := k.toOrderHom (Fin.last m)
  let h : c.1 = t ⋙ a.1 := congrArg (t ⋙ ·) a.toEvaluation_labels
  have hr : (b.restrictHorizontal k).1 = t ⋙ a.1 := b.restrictHorizontal_labels k
  refine Sigma.ext (h.trans hr.symm) (heq_of_eq (Prod.ext ?_ ?_))
  · let E := degreeFunctor i d
    let p := a.mapLE 0 o (Fin.zero_le o)
    change barLabelComp g (E.map (barLabelComp a.2.1 p)) =
      barLabelComp (barLabelComp g (E.map a.2.1)) (E.map p)
    let := homCategoryAtDegree B d
    let := homCategoryAtDegree D d
    have w := E.map_comp a.2.1 p
    change E.map (barLabelComp a.2.1 p) = barLabelComp (E.map a.2.1) (E.map p) at w
    exact (congrArg (barLabelComp g) w).trans
      (@Category.assoc D (homCategoryAtDegree D d) x (i.obj y) (i.obj (a.1.obj 0))
        (i.obj (a.1.obj o)) g (E.map a.2.1) (E.map p)).symm
  · exact SimplicialPresheafDiagram.restrict_act i F.diagram (a.mapLE l (Fin.last n) (Fin.le_last l)) a.2.2

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
