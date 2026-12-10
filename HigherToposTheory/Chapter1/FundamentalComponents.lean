module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Components of the fundamental groupoid

The zero- and one-dimensional cases of HTT Example 1.1.1.4 are path components
and the fundamental groupoid. A path between two points represents an isomorphism
in the groupoid, so quotienting the two object types gives the same components.
-/

@[expose] public section

open CategoryTheory
open scoped unitInterval

universe u

namespace HigherToposTheory

/-- Path components correspond to isomorphism classes of objects in the
fundamental groupoid. -/
noncomputable def pathComponentsEquivFundamentalGroupoid (X : Type u) [TopologicalSpace X] :
    ZerothHomotopy X ≃ isomorphismClasses.obj (Cat.of (FundamentalGroupoid X)) := by
  change Quotient (pathSetoid X) ≃ Quotient (isIsomorphicSetoid (FundamentalGroupoid X))
  refine Quotient.congr (FundamentalGroupoid.equiv X).symm fun x y ↦ ?_
  change Joined x y ↔ IsIsomorphic (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk y)
  rw [Groupoid.isIsomorphic_iff_nonempty_hom]
  constructor
  · rintro ⟨p⟩
    exact ⟨FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)⟩
  · rintro ⟨p⟩
    exact Quotient.inductionOn p (fun q ↦ ⟨q⟩)

/-- The equivalence sends the path component of a point to its isomorphism class. -/
@[simp]
theorem pathComponentsEquivFundamentalGroupoid_mk {X : Type u} [TopologicalSpace X] (x : X) :
    pathComponentsEquivFundamentalGroupoid X (ZerothHomotopy.mk x) =
      Quotient.mk (isIsomorphicSetoid (FundamentalGroupoid X)) (FundamentalGroupoid.mk x) :=
  rfl

example {X : Type u} [TopologicalSpace X] (x y : X) :
    (FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) = Path.Homotopic.Quotient x y :=
  rfl

private def realUnitPath : Path (0 : ℝ) 1 where
  toFun t := (t : ℝ)
  continuous_toFun := continuous_subtype_val
  source' := rfl
  target' := rfl

example :
    (0 : ℝ) ≠ 1 ∧
      ZerothHomotopy.mk (0 : ℝ) = ZerothHomotopy.mk 1 ∧
        Quotient.mk (isIsomorphicSetoid (FundamentalGroupoid ℝ)) (FundamentalGroupoid.mk 0) =
          Quotient.mk (isIsomorphicSetoid (FundamentalGroupoid ℝ)) (FundamentalGroupoid.mk 1) := by
  have h := ZerothHomotopy.sound realUnitPath
  exact ⟨zero_ne_one, h, congrArg (pathComponentsEquivFundamentalGroupoid ℝ) h⟩

end HigherToposTheory
