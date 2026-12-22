module

public import HigherToposTheory.Chapter5.ArrowTriangleFamilies
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import all HigherToposTheory.Chapter5.ArrowTriangleFamilies

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C T : SSet.{u}} (f g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)

/-- The varying left column of the original square. -/
abbrev mappingSquareLeft := arrowEndpointFamily (f ≫ arrowEndCotensor C 0) (g ≫ arrowEndCotensor C 0)

/-- The varying right column of the original square. -/
abbrev mappingSquareRight := arrowEndpointFamily (f ≫ arrowEndCotensor C 1) (g ≫ arrowEndCotensor C 1)

/-- The varying long diagonal of the original square. -/
abbrev mappingSquareLong := arrowEndpointFamily (f ≫ arrowEndCotensor C 0) (g ≫ arrowEndCotensor C 1)

theorem mappingSquareUpper_match :
    arrowFamilyArrow (f ≫ arrowEndCotensor C 0) (g ≫ arrowEndCotensor C 0) ≫ arrowEndCotensor C 1 =
      ((mappingSquareLeft f g).hom ≫ g) ≫ arrowEndCotensor C 0 :=
  (arrowFamilyArrow_target _ _).trans (Category.assoc _ _ _).symm

theorem mappingSquareLower_match :
    ((mappingSquareRight f g).hom ≫ f) ≫ arrowEndCotensor C 1 =
      arrowFamilyArrow (f ≫ arrowEndCotensor C 1) (g ≫ arrowEndCotensor C 1) ≫ arrowEndCotensor C 0 :=
  (Category.assoc _ _ _).trans (arrowFamilyArrow_source _ _).symm

/-- The actual upper triangle, as a filler of the left column and upper row. -/
abbrev mappingSquareUpper :=
  triangleFillers (arrowFamilyArrow (f ≫ arrowEndCotensor C 0) (g ≫ arrowEndCotensor C 0))
    ((mappingSquareLeft f g).hom ≫ g) (mappingSquareUpper_match f g)

/-- The actual lower triangle, as a filler of the lower row and right column. -/
abbrev mappingSquareLower :=
  triangleFillers ((mappingSquareRight f g).hom ≫ f)
    (arrowFamilyArrow (f ≫ arrowEndCotensor C 1) (g ≫ arrowEndCotensor C 1))
    (mappingSquareLower_match f g)

abbrev mappingSquareUpperTriangle :=
  triangleFillersTriangle (arrowFamilyArrow (f ≫ arrowEndCotensor C 0) (g ≫ arrowEndCotensor C 0))
    ((mappingSquareLeft f g).hom ≫ g) (mappingSquareUpper_match f g)

abbrev mappingSquareLowerTriangle :=
  triangleFillersTriangle ((mappingSquareRight f g).hom ≫ f)
    (arrowFamilyArrow (f ≫ arrowEndCotensor C 1) (g ≫ arrowEndCotensor C 1))
    (mappingSquareLower_match f g)

abbrev mappingSquareUpperBase := (mappingSquareUpper f g).hom ≫ (mappingSquareLeft f g).hom

abbrev mappingSquareLowerBase := (mappingSquareLower f g).hom ≫ (mappingSquareRight f g).hom

/-- Restriction from the upper triangle to the long diagonal, over the
original parameter and with the original endpoints. -/
def mappingSquareUpperToLong :
    Over.mk (mappingSquareUpperBase f g) ⟶ mappingSquareLong f g := by
  let m := triangleFillersDiagonal
    (arrowFamilyArrow (f ≫ arrowEndCotensor C 0) (g ≫ arrowEndCotensor C 0))
    ((mappingSquareLeft f g).hom ≫ g) (mappingSquareUpper_match f g)
  let w := m.left ≫ arrowFamilyArrow _ _
  let s := (mappingSquareUpper f g).hom
  let v := (mappingSquareLeft f g).hom
  have hm : m.left ≫ _ = s := Over.w m
  have h₀ : w ≫ arrowEndCotensor C 0 = (s ≫ v) ≫ f ≫ arrowEndCotensor C 0 := by
    calc
      _ = m.left ≫ (_ ≫ arrowEndCotensor C 0) := Category.assoc _ _ _
      _ = m.left ≫ _ ≫ _ := congrArg (m.left ≫ ·) (arrowFamilyArrow_source _ _)
      _ = s ≫ arrowFamilyArrow (f ≫ arrowEndCotensor C 0) (g ≫ arrowEndCotensor C 0) ≫
          arrowEndCotensor C 0 := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hm)
      _ = s ≫ v ≫ f ≫ arrowEndCotensor C 0 := congrArg (s ≫ ·) (arrowFamilyArrow_source _ _)
      _ = _ := (Category.assoc _ _ _).symm
  have h₁ : w ≫ arrowEndCotensor C 1 = (s ≫ v) ≫ g ≫ arrowEndCotensor C 1 := by
    calc
      _ = m.left ≫ (_ ≫ arrowEndCotensor C 1) := Category.assoc _ _ _
      _ = m.left ≫ _ ≫ _ := congrArg (m.left ≫ ·) (arrowFamilyArrow_target _ _)
      _ = s ≫ (v ≫ g) ≫ arrowEndCotensor C 1 :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hm)
      _ = s ≫ v ≫ g ≫ arrowEndCotensor C 1 := congrArg (s ≫ ·) (Category.assoc _ _ _)
      _ = _ := (Category.assoc _ _ _).symm
  exact Over.homMk (arrowFamilyLift (s ≫ v) w h₀ h₁) (arrowFamilyLift_base _ _ _ _)

/-- Restriction from the lower triangle to the long diagonal, over the
original parameter and with the original endpoints. -/
def mappingSquareLowerToLong :
    Over.mk (mappingSquareLowerBase f g) ⟶ mappingSquareLong f g := by
  let m := triangleFillersDiagonal ((mappingSquareRight f g).hom ≫ f)
    (arrowFamilyArrow (f ≫ arrowEndCotensor C 1) (g ≫ arrowEndCotensor C 1))
    (mappingSquareLower_match f g)
  let w := m.left ≫ arrowFamilyArrow _ _
  let s := (mappingSquareLower f g).hom
  let v := (mappingSquareRight f g).hom
  have hm : m.left ≫ _ = s := Over.w m
  have h₀ : w ≫ arrowEndCotensor C 0 = (s ≫ v) ≫ f ≫ arrowEndCotensor C 0 := by
    calc
      _ = m.left ≫ (_ ≫ arrowEndCotensor C 0) := Category.assoc _ _ _
      _ = m.left ≫ _ ≫ _ := congrArg (m.left ≫ ·) (arrowFamilyArrow_source _ _)
      _ = s ≫ (v ≫ f) ≫ arrowEndCotensor C 0 :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hm)
      _ = s ≫ v ≫ f ≫ arrowEndCotensor C 0 := congrArg (s ≫ ·) (Category.assoc _ _ _)
      _ = _ := (Category.assoc _ _ _).symm
  have h₁ : w ≫ arrowEndCotensor C 1 = (s ≫ v) ≫ g ≫ arrowEndCotensor C 1 := by
    calc
      _ = m.left ≫ (_ ≫ arrowEndCotensor C 1) := Category.assoc _ _ _
      _ = m.left ≫ _ ≫ _ := congrArg (m.left ≫ ·) (arrowFamilyArrow_target _ _)
      _ = s ≫ arrowFamilyArrow (f ≫ arrowEndCotensor C 1) (g ≫ arrowEndCotensor C 1) ≫
          arrowEndCotensor C 1 := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hm)
      _ = s ≫ v ≫ g ≫ arrowEndCotensor C 1 := congrArg (s ≫ ·) (arrowFamilyArrow_target _ _)
      _ = _ := (Category.assoc _ _ _).symm
  exact Over.homMk (arrowFamilyLift (s ≫ v) w h₀ h₁) (arrowFamilyLift_base _ _ _ _)

@[reassoc]
theorem mappingSquareUpperToLong_arrow :
    (mappingSquareUpperToLong f g).left ≫ arrowFamilyArrow _ _ =
      mappingSquareUpperTriangle f g ≫ (pre (stdSimplex.δ (1 : Fin 3))).app C := by
  unfold mappingSquareUpperToLong
  simp only [Over.homMk_left, arrowFamilyLift_arrow, triangleFillersDiagonal_arrow]

@[reassoc]
theorem mappingSquareLowerToLong_arrow :
    (mappingSquareLowerToLong f g).left ≫ arrowFamilyArrow _ _ =
      mappingSquareLowerTriangle f g ≫ (pre (stdSimplex.δ (1 : Fin 3))).app C := by
  unfold mappingSquareLowerToLong
  simp only [Over.homMk_left, arrowFamilyLift_arrow, triangleFillersDiagonal_arrow]

end

end HigherToposTheory
