module

public import HigherToposTheory.Chapter6.SimplicialCoskeleton
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter4.DiagramSectionTransport
public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion

import all HigherToposTheory.Chapter4.DiagramSectionTransport
import all HigherToposTheory.Chapter6.SimplicialCoskeleton

/-!
# Hypercovers and their original matching maps

[HTT Definition 6.5.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=693).
The degree-`n` matching map is the evaluation at `[n]` of the unit for
restriction to the degrees strictly below `n`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open SimplicialCoskeleton

noncomputable section

/-- The cutoff of the original matching object in degree `n`. -/
@[expose] def matchingCutoff (n : ℕ) : WithBot ℕ := Nat.casesOn n ⊥ (fun m => (m : WithBot ℕ))

/-- The vertex `[n]` of the original opposite simplex nerve. -/
abbrev simplexDegreeVertex (n : ℕ) : (simplexCategoryNerve.{u}).op _⦋0⦌ :=
  SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋n⦌))

/-- A chosen original right adjoint and its actual unit transformation. -/
structure MatchingAdjunction (k : WithBot ℕ) (X : SSet.{u}) [X.Quasicategory] where
  right : RightExtension k X
  unit : AdjunctionUnitTransformation (restriction k X) right.extension
  isUnit : letI := functorSimplicialSet_quasicategory (simplexCategoryNerve.{u}).op X
    letI := functorSimplicialSet_quasicategory (truncatedIndex.{u} k) X
    unit.IsUnit

/-- These choices exist whenever the target admits countable limits. -/
theorem nonempty_matchingAdjunction (k : WithBot ℕ) (X : SSet.{u}) [X.Quasicategory]
    (hX : AdmitsCountableLimits X) : Nonempty (MatchingAdjunction k X) := by
  obtain ⟨R⟩ := nonempty_rightExtension k X hX
  let : (simplicialObjectCategory X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (truncatedIndex.{u} k)).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 R.adjunction
  exact ⟨⟨R, η, hη⟩⟩

/-- The ambient simplicial diagram of matching objects for the given cutoff. -/
@[expose] def MatchingAdjunction.cosk {k : WithBot ℕ} {X : SSet.{u}} [X.Quasicategory]
    (R : MatchingAdjunction k X) (U : SimplicialObjectIn X) : SimplicialObjectIn X :=
  R.right.diagram (inclusion k ≫ U)

/-- The actual original coskeleton unit at the chosen diagram. -/
def MatchingAdjunction.unitAt {k : WithBot ℕ} {X : SSet.{u}} [X.Quasicategory]
    (R : MatchingAdjunction k X) (U : SimplicialObjectIn X) :
    let v := functionSpaceVertexEquiv _ X
    (simplicialObjectCategory X).Edge (v U) (v (R.cosk U)) := by
  dsimp only
  have h : (restriction k X ≫ R.right.extension).app (op ⦋0⦌) (functionSpaceVertexEquiv _ X U) =
      functionSpaceVertexEquiv _ X (R.cosk U) := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
      functionSpaceVertexEquiv_pre, MatchingAdjunction.cosk, RightExtension.diagram,
      Equiv.apply_symm_apply]
  exact (R.unit.component _).ofEq rfl h

private theorem diagramEvaluation_vertex {B X : SSet.{u}} (p : Δ[0] ⟶ B) (U : B ⟶ X) :
    (diagramEvaluation p X).app (op ⦋0⦌) (functionSpaceVertexEquiv B X U) =
      SSet.yonedaEquiv (p ≫ U) := by
  rw [← diagramPoint_eval, SSet.yonedaEquiv_comp]
  rfl

/-- The evaluated unit edge, with the original diagram degrees as its endpoints. -/
def MatchingAdjunction.component {k : WithBot ℕ} {X : SSet.{u}} [X.Quasicategory]
    (R : MatchingAdjunction k X) (U : SimplicialObjectIn X) (n : ℕ) :
    X.Edge (SSet.yonedaEquiv (U.degree n)) (SSet.yonedaEquiv ((R.cosk U).degree n)) := by
  let p : (Δ[0] : SSet.{u}) ⟶ (simplexCategoryNerve.{u}).op := SSet.const (simplexDegreeVertex.{u} n)
  refine ((R.unitAt U).map (diagramEvaluation p X)).ofEq ?_ ?_
  all_goals
    rw [diagramEvaluation_vertex, SimplicialObjectIn.yonedaEquiv_degree, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]

/-- The original matching map `Uₙ ⟶ (cosk_{n-1} U)ₙ`. -/
abbrev matchingMap {X : SSet.{u}} [X.Quasicategory] (R : ∀ k, MatchingAdjunction k X)
    (U : SimplicialObjectIn X) (n : ℕ) :=
  (R (matchingCutoff n)).component U n

/-- An original hypercover has an effective epimorphism to its matching
object in every degree, including degree zero. -/
@[expose] def IsHypercover {X : SSet.{u}} [X.Quasicategory] (R : ∀ k, MatchingAdjunction k X)
    (U : SimplicialObjectIn X) : Prop :=
  ∀ n, IsEffectiveEpimorphism (matchingMap R U n)

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
