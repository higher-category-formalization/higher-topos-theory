module

import HigherToposTheory.Chapter4.WeakExponentialLimit.RelativeSymmetricUnitEdge
import all Examples.WeakExponentialRelativeSymmetricUnit
import all Examples.WeakExponentialCofinalUnit
import all Examples.WeakExponentialExponentMate

/-!
# The symmetric unit on the edge `0 ⟶ 3`

Apply the relative walking-arrow theorem before using thinness to solve
higher-dimensional problems. The local transformation has the original
strict fiber values and the two transpose triangles. Its two labels are
different, and the one at `0` is not an identity.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace WeakExponentialExponentMateExamples

noncomputable section

private abbrev i : Δ[1] ⟶ C := SSet.yonedaEquiv.symm rise.edge
private abbrev v (a : Fin 2) : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm a

private theorem movingEdgeLift :
    ∃ (s : Δ[0] ⟶ comparisonEnd (𝟙 C) (L ≫ R))
      (p : Δ[0] ⟶ RightTransformations (i ≫ 𝟙 C) (i ≫ L ≫ R))
      (η : AdjunctionUnitTransformation L R),
      let t := p ≫ rightTransformationsToEnd (i ≫ 𝟙 C) (i ≫ L ≫ R)
      (∀ a, t ≫ comparisonEndIdentityFiber (i ≫ 𝟙 C) (i ≫ L ≫ R) a =
          s ≫ comparisonEndIdentityFiber (𝟙 C) (L ≫ R) (i.app (op ⦋0⦌) a) ∧
        chosen.SymmetricUnitTriangles (point 1) interchange (i.app (op ⦋0⦌) a)
          (MappingEnd.edgeAt t (Edge.id a).edge)) ∧
      η.IsUnit ∧ IsQuasicategoryLeftAdjoint L R ∧
      MappingEnd.edgeAt t (Edge.id (v 0)).edge = (η.component (point 0)).edge ∧
      MappingEnd.edgeAt t (Edge.id (v 1)).edge = (η.component (point 3)).edge ∧
      MappingEnd.edgeAt t (Edge.id (v 0)).edge ≠ MappingEnd.edgeAt t (Edge.id (v 1)).edge ∧
      MappingEnd.edgeAt t (Edge.id (v 0)).edge ≠ (Edge.id (point 0)).edge := by
  obtain ⟨s, _, localLift, globalLift⟩ :=
    chosen.exists_symmetricUnit_edge_lifts (point 1) interchange
  obtain ⟨p, hp⟩ := localLift i
  obtain ⟨hl, η, hu, ha⟩ := globalLift fun _ j ↦
    movingRelative ((movingNormalized s).restrict j) _
  let t := p ≫ rightTransformationsToEnd (i ≫ 𝟙 C) (i ≫ L ≫ R)
  have eq (a : (Δ[1] : SSet.{0}) _⦋0⦌) : MappingEnd.edgeAt t (Edge.id a).edge =
      (η.component (i.app (op ⦋0⦌) a)).edge := by
    rw [(ha _).1, ← comparisonEndIdentityFiber_edge _ _ a t, (hp a).1]
    exact comparisonEndIdentityFiber_edge (𝟙 C) (L ≫ R) (i.app (op ⦋0⦌) a) s
  have h₀ := eq (v 0)
  have h₁ := eq (v 1)
  rw [show i.app (op ⦋0⦌) (v 0) = point 0 by rfl] at h₀
  rw [show i.app (op ⦋0⦌) (v 1) = point 3 by rfl] at h₁
  refine ⟨s, p, η, hp, hu, hl, h₀, h₁, ?_, ?_⟩
  · rw [h₀, h₁]
    intro he
    have e := (η.component (point 0)).src_eq
    rw [he, (η.component (point 3)).src_eq] at e
    exact (by decide : (3 : A) ≠ 0) (nerveEquiv.symm.injective e)
  · rw [h₀]
    exact unitAtZero_moves _

end

end WeakExponentialExponentMateExamples
