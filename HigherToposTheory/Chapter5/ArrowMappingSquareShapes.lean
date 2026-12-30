module

public import HigherToposTheory.Chapter2.LeftAnodynePrism
import all HigherToposTheory.Chapter6.ArrowPullbacks
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.InnerAnodyneRestriction
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import HigherToposTheory.Chapter5.CompactDiagramShapes

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The horizontal row of the ordered square at the indicated endpoint. -/
abbrev mappingSquareRow (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))

/-- The vertical column of the ordered square at the indicated endpoint. -/
abbrev mappingSquareColumn (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

/-- The long diagonal common to both triangles of the ordered square. -/
abbrev mappingSquareDiagonal : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)

/-- The two actual triangles of the mapping cylinder square are glued along
the common long diagonal. -/
theorem isPushout_mappingSquareTriangles :
    IsPushout (stdSimplex.δ (1 : Fin 3)) (stdSimplex.δ (1 : Fin 3))
      (prismSimplex.{u} (m := 1) 0) (prismSimplex (m := 1) 1) :=
  isPushout_squareTriangles

theorem mappingSquareTriangle_upper_start :
    stdSimplex.δ (2 : Fin 3) ≫ prismSimplex.{u} (m := 1) 0 = mappingSquareColumn 0 := by
  apply yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases j <;> rfl

theorem mappingSquareTriangle_upper_finish :
    stdSimplex.δ (0 : Fin 3) ≫ prismSimplex.{u} (m := 1) 0 = mappingSquareRow 1 := by
  apply yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases j <;> rfl

theorem mappingSquareTriangle_lower_start :
    stdSimplex.δ (2 : Fin 3) ≫ prismSimplex.{u} (m := 1) 1 = mappingSquareRow 0 := by
  apply yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases j <;> rfl

theorem mappingSquareTriangle_lower_finish :
    stdSimplex.δ (0 : Fin 3) ≫ prismSimplex.{u} (m := 1) 1 = mappingSquareColumn 1 := by
  apply yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases j <;> rfl

theorem mappingSquareTriangle_diagonal (i : Fin 2) :
    stdSimplex.δ (1 : Fin 3) ≫ prismSimplex.{u} (m := 1) i = mappingSquareDiagonal :=
  triangle_diagonal i

/-- The actual internal hom of the square is the pullback of its two
triangle restrictions along the common diagonal. -/
theorem isPullback_mappingSquareRestriction (C : SSet.{u}) :
    IsPullback ((pre (prismSimplex.{u} (m := 1) 0)).app C)
      ((pre (prismSimplex.{u} (m := 1) 1)).app C)
      ((pre (stdSimplex.δ (1 : Fin 3))).app C)
      ((pre (stdSimplex.δ (1 : Fin 3))).app C) :=
  isPullback_pre_of_isPushout isPushout_mappingSquareTriangles C

/-- In a quasicategory the restriction of triangle data to the two short
edges has the right lifting property against every monomorphism. -/
theorem rlp_monomorphisms_restrictMappingTriangle (C : SSet.{u}) [C.Quasicategory] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((pre (horn.{u} 2 1).ι).app C) :=
  (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).rlp_pre

end

end HigherToposTheory
