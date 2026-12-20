module

import HigherToposTheory.Chapter5.AssociatedProductTriangles
import HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction

/-!
A literal family of triangles on the walking arrow. The parameter is the identity
of the walking arrow, and the right endpoint of the cylinder is the point. The
family is constructed in the product and then classified by the representing
pullback.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory
open HigherToposTheory HigherToposTheory.IntervalCorrespondence
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev pt : SSet.{0} := Δ[0]
private abbrev f : I ⟶ pt := stdSimplex.isTerminalObj₀.from I
private abbrev M := cocartesianIntervalCorrespondence f
private abbrev H := cocartesianIntervalCylinder f
private abbrev d : pt ⟶ pt := 𝟙 _

private def literalTriangle : I ⊗ (Δ[2] : SSet.{0}) ⟶ M.total :=
  I ◁ productTriangleProjection ≫ H.hom

private def probe : RawCommaProbe M H d I where
  parameter := 𝟙 I
  triangle := literalTriangle
  bottom_eq := by
    rw [literalTriangle, ← whiskerLeft_comp_assoc,
      show productTriangleBottom.{0} ≫ productTriangleProjection = 𝟙 _ by decide]
    simp
  apex_eq := by
    rw [literalTriangle, ← whiskerLeft_comp_assoc,
      show productTriangleApex.{0} ≫ productTriangleProjection = stdSimplex.δ (0 : Fin 2) by decide]
    have h : I ◁ stdSimplex.δ (0 : Fin 2) = fst I pt ≫ intervalFace I 1 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const,
          stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [h, Category.assoc, H.atTarget, Category.id_comp, ← Category.assoc]
    exact congrArg (· ≫ M.targetInclusion) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private def classified : I ⟶ rawComma M H d := (rawCommaHomEquiv M H d I).symm probe

private theorem classified_triangle : rawCommaTriangle M H d classified = literalTriangle := by
  simpa only [classified, rawCommaHomEquiv_triangle, probe] using
    congrArg RawCommaProbe.triangle ((rawCommaHomEquiv M H d I).apply_symm_apply probe)

example :
    (β_ I I).hom ≫ uncurry (classified ≫ rawCommaToMixed M H d ≫ pullback.fst _ _ ≫
      pullback.fst (arrowEndpoint M.total 1) (d ≫ M.targetInclusion)) =
        (I ◁ stdSimplex.δ (1 : Fin 3)) ≫ literalTriangle := by
  rw [← classified_triangle, rawCommaToMixed_face]

example :
    (β_ I I).hom ≫ uncurry (classified ≫ rawCommaToRight M H d ≫ pullback.fst _ _ ≫
      pullback.fst (arrowEndpoint pt 1) d) ≫ M.targetInclusion =
        (I ◁ stdSimplex.δ (0 : Fin 3)) ≫ literalTriangle := by
  rw [← classified_triangle, rawCommaToRight_face]

-- The classified family distinguishes the two vertices of the parameter.
example : stdSimplex.δ (1 : Fin 2) ≫ classified ≠ stdSimplex.δ (0 : Fin 2) ≫ classified := by
  intro h
  have hp : classified ≫ rawCommaParameter M H d = 𝟙 I := by
    simpa only [classified, rawCommaHomEquiv_parameter, probe] using
      congrArg RawCommaProbe.parameter ((rawCommaHomEquiv M H d I).apply_symm_apply probe)
  have hh := congrArg (· ≫ rawCommaParameter M H d) h
  rw [Category.assoc, Category.assoc, hp, Category.comp_id, Category.comp_id] at hh
  exact (by decide : (stdSimplex.δ (1 : Fin 2) : pt ⟶ I) ≠ stdSimplex.δ (0 : Fin 2)) hh
