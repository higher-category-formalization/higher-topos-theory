module

import HigherToposTheory.Chapter4.CoherentFilteredRightCones
import all Examples.StrictFilteredRightCones
import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace CoherentFilteredRightConeExamples

noncomputable section

private abbrev Index := SingleObj (ZMod 2)
private abbrev Obj := SingleObj.star (ZMod 2)
private abbrev Target := Discrete PUnit

private def forgetArrows : Index ⥤ Target := (Functor.const Index).obj (Discrete.mk PUnit.unit)

private def pointDiagram : Target ⥤ SSet.{0} :=
  (Functor.const Target).obj ((SimplicialObject.const Type).obj PUnit)

-- Distinct endomorphisms of the original index have the same image.
example : ¬ forgetArrows.Faithful := by
  intro h
  let := h
  let zeroArrow : Obj ⟶ Obj := (0 : ZMod 2)
  let oneArrow : Obj ⟶ Obj := (1 : ZMod 2)
  have he : zeroArrow = oneArrow := forgetArrows.map_injective (Subsingleton.elim _ _)
  exact zero_ne_one (show (0 : ZMod 2) = 1 from he)

example :
    IsPullback (ordinaryOppositeUnstraighteningReindex forgetArrows pointDiagram)
      (ordinaryOppositeUnstraightening (forgetArrows ⋙ pointDiagram)).hom
      (ordinaryOppositeUnstraightening pointDiagram).hom (opFunctor.map (nerveMap forgetArrows)) :=
  isPullback_ordinaryOppositeUnstraighteningReindex forgetArrows pointDiagram

open StrictFilteredRightConeExamples

-- On the nonconstant filtered example, the actual cone projection is a left
-- fibration and its literal base pullback inclusion is a weak equivalence.
example : leftFibrations (coherentUnstraighteningRightConeProjection (colimit.cocone stages)) :=
  leftFibrations_coherentUnstraighteningRightConeProjection _ stages_kan
    (kanComplex_colimit_of_filtered stages stages_kan)

example :
    simplicialGeometricWeakEquivalences (pullback.fst
      (coherentUnstraighteningRightConeProjection (colimit.cocone stages)) (simplicialRightConeDiagram.app (nerve ℕ))) :=
  simplicialGeometricWeakEquivalences_coherentUnstraighteningRightConeBase_colimit stages stages_kan

end

end CoherentFilteredRightConeExamples
