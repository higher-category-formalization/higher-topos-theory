module

import HigherToposTheory.Chapter7.ClassicalEtaleOrdinaryComparison
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter7.ShapeMappingTests
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-! Use only ordinary imports to evaluate the comparison on Boolean negation over Spec ℤ. -/

open AlgebraicGeometry CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.ClassicalEtaleOrdinaryComparison

open SmallEtaleLimitSite SmallEtaleLimitSite.ClassicalEtaleRestriction

noncomputable section

private abbrev flip : discreteKan Bool ⟶ discreteKan Bool :=
  discreteKanFunctor.map (TypeCat.ofHom Bool.not)

private theorem movingOrdinaryComparison :
    let X := Spec (.of ℤ)
    let Y := discreteKan Bool
    let a := toKanHomotopyCategory.map flip.hom
    let F := (ordinarySections X).inverseImage ≫ (ordinarySections X).pushforward
    a ≠ 𝟙 _ ∧
      ∃ e : (classicalProEvaluation X).obj (toKanHomotopyCategory.obj Y.obj) ≅
          ULift.{1} (spacesπ₀.obj (.mk (F.app (op ⦋0⦌) (spaces.ofKan Y)))),
        (classicalProEvaluation X).map a ≫ e.hom =
          e.hom ≫ CategoryTheory.uliftFunctor.{1, 0}.map
            (spacesπ₀.map (homMk ((spacesEdgeOfHom flip).map F))) := by
  intro X Y a F
  constructor
  · intro he
    have : Y.obj.KanComplex := Y.property
    have h : toKanHomotopyCategory.map flip.hom = toKanHomotopyCategory.map (𝟙 Y.obj) :=
      he.trans (toKanHomotopyCategory.map_id Y.obj).symm
    obtain ⟨H⟩ := (toKanHomotopyCategory_map_eq_iff_homotopy (Y := Y.obj) _ _).1 h
    have hp := ShapeMappingTests.mapπ₀_eq_of_homotopy H
    exact Bool.noConfusion (show true = false from congrArg (π₀DiscreteKanEquiv Bool)
      (congrFun hp (π₀.mk (X := Y.obj) false)))
  · obtain ⟨e, natural⟩ := exists_classicalProEvaluation_iso_ordinarySections X
    have hY : TruncatedTest Y := ⟨0, isTruncatedObject_ofKan_discreteKan Bool⟩
    exact ⟨e Y hY, (natural Y Y hY hY a).2 flip rfl⟩


end

end HigherToposTheory.Examples.ClassicalEtaleOrdinaryComparison
