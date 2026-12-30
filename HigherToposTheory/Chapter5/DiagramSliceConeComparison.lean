module

public import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
public import HigherToposTheory.Chapter5.DiagramSliceAdjunction
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-!
# Comparing cones along a diagram homotopy

Applying a functor to the cones of a diagram and then postcomposing with a
given homotopy of diagrams gives a comparison over the original apex. For
the shape adjunction this is the cone map over `RTop`.
-/

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace HigherToposTheory.DiagramSliceAdjunction

noncomputable section

variable {C D K : SSet.{v}} {p : K ⟶ C} {d : K ⟶ D} (F : C ⟶ D)
  {h : SSet.Homotopy (p ≫ F) d}

/-- Apply the functor and then postcompose with the diagram homotopy, over the original apex. -/
def Postcomposition.coneComparison (t : Postcomposition h) :
    Over.mk (simplicialOvercategoryProjection p) ⟶
      Over.mk (pullback.snd (simplicialOvercategoryProjection d) F) :=
  Over.homMk (pullback.lift (simplicialOvercategoryPostcomp p F ≫ t.functor)
    (simplicialOvercategoryProjection p) (by
      rw [Category.assoc, t.functor_projection, simplicialOvercategoryPostcomp_projection]))
    (pullback.lift_snd _ _ _)

theorem Postcomposition.coneComparison_left_fst (t : Postcomposition h) :
    (t.coneComparison F).left ≫ pullback.fst (simplicialOvercategoryProjection d) F =
      simplicialOvercategoryPostcomp p F ≫ t.functor :=
  pullback.lift_fst _ _ _

theorem Postcomposition.categoricalEquivalences_coneComparison [C.Quasicategory]
    [D.Quasicategory] (t : Postcomposition h)
    (hf : RightFibrationPointwiseEquivalence (t.coneComparison F)) :
    categoricalEquivalences (t.coneComparison F).left := by
  have hp := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection p)
  have hd := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection d)
  exact ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence
    (t.coneComparison F) hp (rightFibrations.pullback_snd _ _ hd)).1 hf).categoricalEquivalences

end

end HigherToposTheory.DiagramSliceAdjunction
