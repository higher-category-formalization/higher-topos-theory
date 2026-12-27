module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
public import Mathlib.CategoryTheory.WithTerminal.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import LeanFormalizations.Quasicategories.LeftRightFibrations
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation

/-! The final-vertex square for the opposite standard simplex diagram. -/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

private abbrev finalVertexObj (n : ℕ) : (AsSmall.{u} SimplexCategory)ᵒᵖ :=
  op (AsSmall.up.obj ⦋n⦌)

private abbrev finalVertexHom (n : ℕ) :
    finalVertexObj.{u} n ⟶ finalVertexObj.{u} 0 :=
  (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).op

private abbrev finalVertexTimeHom : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le _)

private def finalVertexIndexCone (n : ℕ) :
    PullbackCone
      (show (finalVertexObj.{u} 0, (0 : Fin 2)) ⟶ (finalVertexObj 0, (1 : Fin 2)) from
        (𝟙 _, finalVertexTimeHom))
      (show (finalVertexObj.{u} n, (1 : Fin 2)) ⟶ (finalVertexObj 0, (1 : Fin 2)) from
        (finalVertexHom n, 𝟙 _)) :=
  PullbackCone.mk (W := (finalVertexObj n, (0 : Fin 2))) (finalVertexHom n, 𝟙 _)
    (𝟙 _, finalVertexTimeHom) (by ext <;> simp)

/-- The final-vertex comparison square in the opposite simplex category times the
walking arrow. The apex is `(n, 0)`, and the cospan is
`(0, 0) ⟶ (0, 1) ← (n, 1)`. -/
noncomputable def finalVertexSquareIndex (n : ℕ) :
    WithInitial (AsSmall.{u} WalkingCospan) ⥤ (AsSmall.{u} SimplexCategory)ᵒᵖ × Fin 2 :=
  let c := (finalVertexIndexCone.{u} n).whisker (AsSmall.equiv : WalkingCospan ≌ _).inverse
  WithInitial.lift (Z := c.pt) _ c.π.app (fun _ _ f => by
    have h := c.π.naturality f
    change 𝟙 c.pt ≫ _ = _ at h
    rw [Category.id_comp] at h
    exact h.symm)

/-- The standard simplex map induced by the last vertex is right anodyne. -/
theorem rightAnodyneExtensions_stdSimplex_map_lastVertex (n : ℕ) :
    rightAnodyneExtensions
      (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) := by
  have h : (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
    rfl
  rw [h]
  exact rightAnodyneExtensions_stdSimplex_lastVertex n

end HigherToposTheory
