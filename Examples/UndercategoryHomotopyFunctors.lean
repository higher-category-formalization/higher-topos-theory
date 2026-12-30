module

import HigherToposTheory.Chapter5.LeftFibrationHomotopyFunctors

/-!
On the discrete infinity-category with two objects, let `p` be the identity diagram. There is
no cone under `p`, so the values of `F_p` are empty and `F_p` is not corepresentable. The functor
of the diagram given by one object is corepresented by this object.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open scoped Simplicial MonoidalClosed

namespace UndercategoryHomotopyFunctorsExamples

private abbrev D : SSet.{0} := (discreteKan Bool).obj

private theorem endpoints_eq {X : SSet.{0}} (h : X ⊗ Δ[1] ⟶ D) (x : X _⦋0⦌) :
    (SSet.ι₀ ≫ h).app (op ⦋0⦌) x = (SSet.ι₁ ≫ h).app (op ⦋0⦌) x := by
  let e : (X ⊗ Δ[1] : SSet.{0}) _⦋1⦌ := (X.σ 0 x, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have h₀ := congrArg (fun f ↦ f e) (h.naturality (SimplexCategory.δ (1 : Fin 2)).op)
  have h₁ := congrArg (fun f ↦ f e) (h.naturality (SimplexCategory.δ (0 : Fin 2)).op)
  have e₀ : (X ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op e =
      SSet.ι₀.app (op ⦋0⦌) x := by
    apply Prod.ext
    · exact X.δ_comp_σ_succ_apply (i := (0 : Fin 1)) x
    · apply stdSimplex.ext
      intro i
      fin_cases i
      rfl
  have e₁ : (X ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op e =
      SSet.ι₁.app (op ⦋0⦌) x := by
    apply Prod.ext
    · exact X.δ_comp_σ_self_apply (i := (0 : Fin 1)) x
    · apply stdSimplex.ext
      intro i
      fin_cases i
      rfl
  have h₂ := h₀.trans h₁.symm
  change h.app (op ⦋0⦌) (SSet.ι₀.app _ x) = h.app (op ⦋0⦌) (SSet.ι₁.app _ x)
  rw [← e₀, ← e₁]
  exact h₂

private theorem no_cone (a : Δ[0] ⟶ fatUndercategory (𝟙 D)) : False := by
  let g := fatUndercategoryHomEquiv (𝟙 D) Δ[0] a
  have h (b : Bool) := endpoints_eq (fatJoinCylinder D Δ[0] ≫ g.val)
    ((b, stdSimplex.obj₀Equiv.symm 0) : (D ⊗ Δ[0] : SSet.{0}) _⦋0⦌)
  simp only [ι₀_fatJoinCylinder_assoc, ι₁_fatJoinCylinder_assoc, g.property] at h
  exact Bool.false_ne_true ((h false).trans (h true).symm)

example : ¬ IsEnrichedCorepresentable (undercategoryHomotopyFunctor (𝟙 D)) := by
  rintro ⟨c, η, -⟩
  obtain ⟨y, hy⟩ := (homotopyEnrichmentVertexEquiv D).surjective c
  rw [homotopyEnrichmentVertexEquiv_apply] at hy
  subst hy
  let F := fatUndercategoryFiber (𝟙 D) (SSet.const y : Δ[0] ⟶ D)
  let : F.KanComplex := kanComplex_fatUndercategoryFiber _ _
  let ζ : toSimplicialGeometricHomotopyCategory.obj (𝟙_ SSet.{0}) ⟶
      toSimplicialGeometricHomotopyCategory.obj F :=
    Functor.OplaxMonoidal.η toSimplicialGeometricHomotopyCategory ≫ η ≫
      (undercategoryHomotopyActionObjIso (𝟙 D) y).hom
  obtain ⟨a, -⟩ := surjective_map_into_kan_of_geometric_localization _ ζ
  exact no_cone (toUnit _ ≫ a ≫ pullback.fst _ _)

example (x : D _⦋0⦌) :
    IsEnrichedCorepresentable (undercategoryHomotopyFunctor (SSet.const x : Δ[0] ⟶ D)) :=
  ⟨_, _, undercategoryHomotopyFunctor_vertex_isCorepresentedBy x⟩

end UndercategoryHomotopyFunctorsExamples
