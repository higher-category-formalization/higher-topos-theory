module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Mapping path fibers for the Wieland tower

For the Sullivan argument in HTT Warning 7.2.2.31, we keep the two endpoint
maps explicit so that the construction is independent of the path object.
-/

@[expose] public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

variable {X Y P : SSet.{0}} (f : X ⟶ Y) (y : Y _⦋0⦌) (e₀ e₁ : P ⟶ Y)

/-- Pairs of a simplex of `X` and a path from its image under `f` to `y`. -/
noncomputable def fiberOf : SSet.{0} where
  obj k := {p : X.obj k × P.obj k // e₀.app k p.2 = f.app k p.1 ∧
    e₁.app k p.2 = (SSet.const (X := X) y).app k p.1}
  map {k l} θ := ↾fun p ↦ ⟨(X.map θ p.val.1, P.map θ p.val.2), by
    constructor
    · exact (e₀.naturality_apply θ _).trans
        ((congrArg (Y.map θ) p.property.1).trans (f.naturality_apply θ _).symm)
    · exact (e₁.naturality_apply θ _).trans
        ((congrArg (Y.map θ) p.property.2).trans
          ((SSet.const (X := X) y).naturality_apply θ _).symm)⟩
  map_id k := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    simp
  map_comp θ φ := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Subtype.ext (Prod.ext (X.map_comp_apply θ φ _) (P.map_comp_apply θ φ _))

/-- Forget the path to recover the simplex of the preceding stage. -/
noncomputable def fiberProj : fiberOf f y e₀ e₁ ⟶ X where
  app _ := ↾fun p ↦ p.val.1
  naturality _ _ _ := rfl

/-- The path from the image of the projected simplex to the chosen vertex. -/
noncomputable def fiberPath : fiberOf f y e₀ e₁ ⟶ P where
  app _ := ↾fun p ↦ p.val.2
  naturality _ _ _ := rfl

/-- A degreewise finite stage and path object give a degreewise finite fiber. -/
theorem finite_fiberOf (hX : ∀ k, Finite (X.obj k)) (hP : ∀ k, Finite (P.obj k))
    (k : SimplexCategoryᵒᵖ) : Finite ((fiberOf f y e₀ e₁).obj k) := by
  change Finite {p : X.obj k × P.obj k // _}
  infer_instance

end HigherToposTheory.WielandTower
