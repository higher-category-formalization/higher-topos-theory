module

import HigherToposTheory.Chapter5.FatDiagramSliceAdjunction
import HigherToposTheory.Chapter5.FiberInitialSectionAdjunction
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.InitialObjectDuality
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# The fat slice adjunction for a moving diagram

The inclusion of the initial vertex of `Δ[1]` is left adjoint to `Δ[1] ⟶ Δ[0]`
and is not an equivalence. The indexing shape is the walking arrow, and the
transformation moves the constant diagram at `0` to the constant diagram at `1`.
-/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open HigherToposTheory.DiagramSliceAdjunction
open HigherToposTheory.IntervalCorrespondence (intervalFace)
open scoped Simplicial

namespace FatDiagramSliceAdjunctionExamples

noncomputable section

private abbrev Point : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev label (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev toPoint : I ⟶ Point := stdSimplex.isTerminalObj₀.from I
private abbrev initialVertex : Point ⟶ I := SSet.const (label 0)

private theorem initialVertex_adjoint : IsQuasicategoryLeftAdjoint initialVertex toPoint := by
  have hp := MarkedSSet.isCartesianFibration_toPoint I
  let : InnerFibration toPoint := hp.innerFibration
  apply isQuasicategoryLeftAdjoint_of_fiberInitialSection hp initialVertex
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  intro x
  let v := initialVertex.app (op ⦋0⦌) x
  let d : Point ⟶ Point := SSet.const (toPoint.app (op ⦋0⦌) v)
  let : IsIso d := by
    rw [stdSimplex.isTerminalObj₀.hom_ext d (𝟙 _)]
    infer_instance
  let e := asIso (pullback.fst toPoint d)
  let y := strictFiberVertex toPoint v rfl
  let : (pullback toPoint d).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  change LeanFormalizations.Quasicategories.IsInitial _ y
  apply (SimplicialMap.isHInitial_iff_isInitial y).1
  apply (SimplicialMap.isHInitial_iff_of_iso e y).1
  rw [show e.hom.app (op ⦋0⦌) y = v from strictFiberVertex_fst toPoint v rfl]
  exact isHInitial_stdSimplex_zero

private def overPointIso {J : SSet.{0}} (q : J ⟶ Point) : simplicialOvercategory q ≅ Point where
  hom := stdSimplex.isTerminalObj₀.from _
  inv := (simplicialOvercategoryHomEquiv q Point).symm
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  hom_inv_id := (simplicialOvercategoryHomEquiv q _).injective
    (Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _))
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem exists_pointLimit {J : SSet.{0}} (q : J ⟶ Point) :
    ∃ c, IsInfinityLimit q c := by
  let x : Point _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hx : LeanFormalizations.Quasicategories.IsFinal Point x := by
    intro n f _
    exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨(overPointIso q).inv.app (op ⦋0⦌) x, hx.map_iso (overPointIso q).symm⟩

private theorem limits_point (K : SSet.{0}) : HasDiagramLimits K Point := by
  intro p
  obtain ⟨c, hc⟩ := exists_pointLimit p
  obtain ⟨⟨c, rfl⟩, rfl⟩ := (simplicialOvercategoryVertexEquiv p).symm.surjective c
  exact ⟨c, rfl, hc⟩

private def moving : SSet.Homotopy (toPoint ≫ initialVertex) (SSet.const (label 1) : I ⟶ I) :=
  simplicialHomotopyOfCylinder (snd I I)
    ((lift_snd _ _).trans (SSet.comp_const _ _).symm) (lift_snd _ _)

private theorem diagrams_ne : toPoint ≫ initialVertex ≠ (SSet.const (label 1) : I ⟶ I) := by
  intro h
  have h' := congrArg (fun k : I ⟶ I ↦ stdSimplex.obj₀Equiv (k.app (op ⦋0⦌) (label 0))) h
  exact absurd h' (by decide)

/-- The two diagrams differ, and the lemma applies to the transformation
between them for a left adjoint that is not an equivalence. The right adjoint
is the composite with the pullback along the mate. -/
example : toPoint ≫ initialVertex ≠ (SSet.const (label 1) : I ⟶ I) ∧
    ∃ (η : AdjunctionUnitTransformation initialVertex toPoint) (d : MixedDiagram η moving)
      (t : FatPostcomposition moving) (B : FatPullbackAlong d.mate.transformation),
      IsQuasicategoryLeftAdjoint (fatOvercategoryPostcomp toPoint initialVertex ≫ t.functor)
        (fatOvercategoryPostcomp (SSet.const (label 1)) toPoint ≫ B.functor) := by
  obtain ⟨t⟩ := exists_fatPostcomposition moving
  obtain ⟨η, _, d, B, h⟩ := exists_rightAdjoint_fatPostcomposition initialVertex_adjoint
    exists_pointLimit (limits_point I) t
  exact ⟨diagrams_ne, η, d, t, B, h⟩

end
end FatDiagramSliceAdjunctionExamples
