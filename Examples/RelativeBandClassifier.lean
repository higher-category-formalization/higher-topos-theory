module

import HigherToposTheory.Chapter7.RelativeBandFunctor.Classifier
import all Examples.RelativeBandDescent
import all Examples.ConnectiveMorphisms
import all Examples.EilenbergMacLaneObjects
import all Examples.SpacesEffectiveEpimorphisms

/-!
# The relative band classifier on a moving gerbe square

The pullback of the trivial 2-gerbe over a point along `B(ℤ/2) ⟶ 1` is classified by a
relative band map over that same base edge. The associated slice map is an isomorphism.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.RelativeBandDescent
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.RelativeBandClassifier
attribute [local instance] B2_kanComplex

/-- The canonical classifier of the moving gerbe square projects to the original
base edge and identifies its source band with the pullback of its target band. -/
theorem exists_relativeBandMap_over_B2_to_point :
    let p := unbandedGerbesTarget spaces.{0} 2
    let hX := isInfinityTopos_spaces.{0}
    ∃ (f g : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌) (s : Edge f g)
      (hf : p.app (op ⦋0⦌) f = xB2) (hg : p.app (op ⦋0⦌) g = pointVertex),
      (relativeBandHomotopyFunctor hX 0 ⋙ relativeBandToBase hX).map (homMk s) =
        eqToHom (relativeBandToBase_obj (relativeBandOfGerbe hX 0 f)) ≫
          homMk ((spacesEdge (toPt B2)).ofEq hf.symm hg.symm) ≫
          eqToHom (relativeBandToBase_obj (relativeBandOfGerbe hX 0 g)).symm ∧
      ∀ P : SlicePullback (SSet.const (relativeBandOfGerbe hX 0 f).base)
          (SSet.const (relativeBandOfGerbe hX 0 g).base) (SSet.yonedaEquiv.symm (s.map p).edge),
        IsIso (relativeBandSliceMap hX 0 s P) := by
  intro p hX
  obtain ⟨f, s, hf, hs⟩ := exists_movingSquare
  refine ⟨f, pointGerbe, s, hf, pointGerbe_base, ?_, fun P ↦ isIso_relativeBandSliceMap hX 0 s P⟩
  rw [Functor.comp_map]
  refine (congrArg ((relativeBandToBase hX).map)
    (relativeBandHomotopyFunctor_map hX 0 s)).trans
      ((relativeBandToBase_map_relativeBandMapOfEdge hX 0 s).trans ?_)
  exact congrArg (fun e : Edge _ _ ↦
    eqToHom (relativeBandToBase_obj (relativeBandOfGerbe hX 0 f)) ≫ homMk e ≫
      eqToHom (relativeBandToBase_obj (relativeBandOfGerbe hX 0 pointGerbe)).symm)
    (Edge.ext hs)

end HigherToposTheory.Examples.RelativeBandClassifier
