module

public import HigherToposTheory.Chapter7.DisjointEtaleClassicalIndex
public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiteralComponentStageFunctor
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiteralComponentStageFunctor

/-! Transport the classical scheme-component diagram to the homotopy category
of the actual completed opposite hypercover nerve. -/

public noncomputable section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open HigherToposTheory.HoyoisDegreeZero HigherToposTheory.HoyoisLocalizedComparison
open HigherToposTheory.VerdierClasses

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

private abbrev stage :=
  literalComponentStageFunctor (J := smallAffineTopology K) (X := smallAffineTerminal K)

/-- The opposite classical diagram read on the ordinary index of the completed nerve. -/
def completedClassicalSchemeComponentDiagram :
    (comparisonIndex (smallAffineTopology K) (smallAffineTerminal K)).HomotopyCategory ⥤
      KanHomotopyCategory.{u}ᵒᵖ :=
  (stage K).asEquivalence.inverse ⋙ (classicalSchemeComponentDiagram K).op

/-- Pulling back along the exact stage functor recovers the opposite classical diagram. -/
def completedClassicalSchemeComponentIso :
    literalComponentStageFunctor ⋙ completedClassicalSchemeComponentDiagram K ≅
      (classicalSchemeComponentDiagram K).op :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (stage K).asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _

/-- The transported arrow on each original refinement class reads back its
actual scheme-component map. The first equation names the completed nerve edge
before its vertices are identified with the original stage functor. -/
theorem completedClassicalSchemeComponent_refinement {a b : OriginalHypercover K} (r : a ⟶ b) :
    let q := Quiver.Hom.op (componentMap r)
    HEq
      ((literalComponentStageFunctor ⋙ completedClassicalSchemeComponentDiagram K).map q)
      ((completedClassicalSchemeComponentDiagram K).map (HomotopyCategory.homMk (literalRefinementEdge r))) ∧
      (literalComponentStageFunctor ⋙ completedClassicalSchemeComponentDiagram K).map q ≫
          (completedClassicalSchemeComponentIso K).hom.app (op (of.{u} a)) =
        (completedClassicalSchemeComponentIso K).hom.app (op (of.{u} b)) ≫
          Quiver.Hom.op (toKanHomotopyCategory.map ((originalSchemeComponents K).map r)) := by
  dsimp only
  constructor
  · rw [Functor.comp_map, literalComponentStageFunctor_refinement]
    exact HEq.rfl
  · have h := (completedClassicalSchemeComponentIso K).hom.naturality (Quiver.Hom.op (componentMap r))
    rw [Functor.op_map, Quiver.Hom.unop_op, classicalSchemeComponentDiagram_refinement] at h
    exact h

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
