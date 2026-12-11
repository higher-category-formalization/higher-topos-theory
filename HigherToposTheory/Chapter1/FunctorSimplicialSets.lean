module

public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Functor simplicial sets

The Cartesian internal hom realizes the functor simplicial set of HTT
Notation 1.2.7.2. Its simplices are maps out of the product with a standard
simplex, and their restrictions use the corresponding maps of standard
simplices. Its vertices are simplicial maps, its edges are natural
transformations, and its equivalences are natural equivalences. By HTT
Proposition 1.2.7.3(1), a quasicategory target makes the internal hom a
quasicategory for every simplicial source.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The simplicial set of maps from `K` to `C`, given by the Cartesian internal hom. -/
def functorSimplicialSet (K C : SSet.{u}) : SSet.{u} := (ihom K).obj C

/-- A simplex of the functor simplicial set corresponds to a map from the actual product. -/
noncomputable def functorSimplicialSetSimplexEquiv (K C : SSet.{u}) (n : SimplexCategory) :
    (functorSimplicialSet K C).obj (op n) ≃ (K ⊗ SSet.stdSimplex.obj n ⟶ C) :=
  SSet.yonedaEquiv.symm.trans ((ihom.adjunction K).homEquiv _ _).symm

/-- Restricting a simplex precomposes its product map with the corresponding simplex map. -/
theorem functorSimplicialSetSimplexEquiv_naturality (K C : SSet.{u}) {m n : SimplexCategory}
    (f : m ⟶ n) (x : (functorSimplicialSet K C).obj (op n)) :
    functorSimplicialSetSimplexEquiv K C m ((functorSimplicialSet K C).map f.op x) =
      (K ◁ SSet.stdSimplex.map f) ≫ functorSimplicialSetSimplexEquiv K C n x := by
  change ((ihom K).obj C).obj (op n) at x
  change uncurry (SSet.yonedaEquiv.symm (((ihom K).obj C).map f.op x)) =
    (K ◁ SSet.stdSimplex.map f) ≫ uncurry (SSet.yonedaEquiv.symm x)
  rw [← SSet.yonedaEquiv_symm_naturality_left, uncurry_natural_left]

/-- The vertices of the functor simplicial set are simplicial maps. -/
noncomputable def functorSimplicialSetVertexEquiv (K C : SSet.{u}) :
    (functorSimplicialSet K C) _⦋0⦌ ≃ (K ⟶ C) :=
  let e := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  (functorSimplicialSetSimplexEquiv K C ⦋0⦌).trans
    (((Iso.refl K ⊗ᵢ e) ≪≫ ρ_ K).homCongr (Iso.refl C))

/-- HTT Proposition 1.2.7.3(1). The source need only be a simplicial set. -/
theorem functorSimplicialSet_quasicategory (K C : SSet.{u}) [C.Quasicategory] :
    (functorSimplicialSet K C).Quasicategory := by
  change ((ihom K).obj C).Quasicategory
  infer_instance

end HigherToposTheory
