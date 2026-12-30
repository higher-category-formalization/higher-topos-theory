module

public import HigherToposTheory.Chapter7.CellLikeSheafMaps
public import HigherToposTheory.Chapter7.ToposShape.ShapeEquivalence
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SheafTopos

/-!
# Shapes of topological spaces

Let `X` be a small topological space. The global sections and the constant sheaf functor form a
geometric morphism `globalSectionsMorphism X` from `Shv(X)` to `𝒮`. So the shape of `Shv(X)` is the
pro-space `K ↦ Γ(X, K)`, where `K` also denotes the constant sheaf. It is equivalent to the final
pro-space if and only if `X` has trivial shape in the sense of `HasTrivialSheafShape`.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

variable (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]

/-- The geometric morphism `Shv(X) ⟶ 𝒮` given by the global sections. Its inverse image is the
constant sheaf functor. -/
@[expose] def globalSectionsMorphism :
    GeometricMorphism.{u, u + 1} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) spaces.{u} where
  sourceTopos := isInfinityTopos_sheavesOfSpace X
  targetTopos := by exact isInfinityTopos_spaces
  pushforward := sheafGlobalSections X spaces.{u}
  inverseImage := constantSheafFunctor X
  adjunction := constantSheafFunctor_isLeftAdjoint X
  leftExact := isLeftExact_constantSheafFunctor X

/-- The shape of `Shv(X)` is the pro-space `K ↦ Γ(X, K)`, where `K` also denotes the constant
sheaf. -/
theorem toposShape_globalSectionsMorphism :
    ∃ h, toposShape (globalSectionsMorphism X) =
      proVertex (constantSheafFunctor X ≫ sheafGlobalSections X spaces.{u}) h := ⟨_, rfl⟩

variable {X}

/-- The shape of `Shv(X)` is equivalent to the final pro-space if and only if `X` has trivial shape
in the sense of `HasTrivialSheafShape`. -/
theorem nonempty_toposShape_globalSectionsMorphism_iso_id_iff :
    Nonempty (HomotopyCategory.mk (toposShape (globalSectionsMorphism X)) ≅
      HomotopyCategory.mk (proVertex (𝟙 spaces.{u}) isProSpace_id)) ↔ HasTrivialSheafShape X :=
  (nonempty_toposShape_iso_id_iff _).trans (hasTrivialSheafShape_iff_isFullyFaithful X).symm

end

end HigherToposTheory.ToposShape
