module

import HigherToposTheory.Chapter4.WeakExponentialLimit.WalkingArrowFactors
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrow
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
The two horizontal edges of the square are nonconstant diagrams. The vertical
transformation between them cuts the prism into two cones, and their common
arrow runs from `(0,0)` to `(1,1)`. Test the split with the parameter `Δ[1]`.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory SSet
open HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace WalkingPrismExample

noncomputable section

open WalkingArrowPrism

private abbrev I : SSet.{0} := Δ[1]
private abbrev P : SSet.{0} := Δ[0]

private def edge (i : Fin 2) : I ⟶ I ⊗ I := lift (𝟙 I) (pt I ≫ stdSimplex.δ i)

example (i : Fin 2) : edge i ≫ fst _ _ = 𝟙 I := lift_fst _ _

private abbrev Z := edge 1
private abbrev E := edge 0

private theorem bottom : simplicialJoinInl I P ≫ cut I = pt I ≫ stdSimplex.δ 1 := by
  rw [cut, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    simplicialJoinStdIso_zero_zero_inl]

private theorem top : simplicialJoinInr I P ≫ cut I = stdSimplex.δ 0 := by
  rw [cut, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    simplicialJoinStdIso_zero_zero_inr]

private def square : I ⟶ RightTransformations Z E := by
  refine (prismEquiv Z E I).symm ⟨I ◁ cut I, ?_, ?_⟩
  · rw [← whiskerLeft_comp, bottom, Z, edge, comp_lift, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, lift_fst]
    · rw [whiskerLeft_snd, lift_snd, ← Category.assoc, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (snd I I ≫ pt I) (fst I I ≫ pt I)]
  · rw [← whiskerLeft_comp, top, E, edge, comp_lift, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, lift_fst]
    · rw [whiskerLeft_snd, lift_snd, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (fst I P ≫ pt I) (snd I P)]

private theorem diagonal : (middleEquiv Z E I ((square ≫ toLower Z E) ≫ lowerMiddle Z E)).val =
    lift (cut I) (cut I) := by
  rw [middleEquiv_lowerMiddle, lowerEquiv_toLower, ← Category.assoc, lowerFace_lower,
    square, Equiv.apply_symm_apply]
  exact (lift_whiskerLeft _ _ _).trans (by rw [Category.id_comp])

example : (middleEquiv Z E I ((square ≫ toUpper Z E) ≫ upperMiddle Z E)).val =
    lift (cut I) (cut I) := by
  rw [middleEquiv_upperMiddle, upperEquiv_toUpper, ← Category.assoc, upperFace_upper,
    square, Equiv.apply_symm_apply]
  exact (lift_whiskerLeft _ _ _).trans (by rw [Category.id_comp])

example : (isPullback_rightTransformations Z E).lift (square ≫ toUpper Z E)
    (square ≫ toLower Z E) (by rw [Category.assoc, Category.assoc,
      (isPullback_rightTransformations Z E).w]) = square := by
  apply (isPullback_rightTransformations Z E).hom_ext
  · rw [IsPullback.lift_fst]
  · rw [IsPullback.lift_snd]

/-- On the common twisted vertex, the original comparison reads exactly the
moving square's diagonal, independently of which leg is used. -/
private theorem diagonalEnd :
    (sectionSpaceHomEquiv (twistedArrowProjection (I ⊗ I)) _ I
      (square ≫ rightTransformationsToEnd Z E ≫ walkingArrowEndRight Z E ≫
        walkingArrowRightMiddle Z E)).val =
    blocks (snd P I) (fst P I ≫ (stdSimplex.opIso ⦋0⦌).inv) ≫
      twistedArrowMap (lift (cut I) (cut I)) := by
  rw [← Category.assoc (rightTransformationsToEnd Z E), comparison_right, Category.assoc,
    lowerRight_middle, ← Category.assoc, ← Category.assoc, middleEnd_val, diagonal]

example :
    square ≫ rightTransformationsToEnd Z E ≫ walkingArrowEndLeft Z E ≫ walkingArrowLeftMiddle Z E =
      (square ≫ toUpper Z E) ≫ upperMiddle Z E ≫ middleEnd Z E := by
  rw [← Category.assoc (rightTransformationsToEnd Z E), comparison_left, Category.assoc,
    upperLeft_middle, Category.assoc]

private theorem squareComparison :
    HasSimplicialHomotopyInverse (rightTransformationsToEnd Z E) := by
  have : (I ⊗ I).Quasicategory := SSet.quasicategory_of_innerFibration (snd I I)
  exact endComparisonEquivalence_stdSimplex_one _ Z E

end

end WalkingPrismExample
