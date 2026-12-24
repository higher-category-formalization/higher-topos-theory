module

import HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupIsomorphism

/-! Import test for the homotopy groups of a space as groups, HTT Remark 6.5.1.6. -/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial MonObj

universe u

/-- The isomorphism of groups for a given structure of a group object on `t`: the bijection does not
have to come from the existence theorem. -/
example {X : KanCat.{u}} {x : X.obj _⦋0⦌}
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).HomotopyCategory]
    (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u}))
      (SSet.const (spaces.ofKan X)) (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge))
    {n : ℕ} {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (spaces.ofKan X)) (hlim : IsLimitDiagram q)
    {t : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    {τ : Edge (cotensorEvaluation q hq
      (LeanFormalizations.Quasicategories.boundaryLastVertex (n + 1))) t}
    {σ : Edge (sphereVertex X (n + 1)) t} [GrpObj (HomotopyCategory.mk t)]
    (hG : letI := sphereEvaluationGrpObj hq hlim; IsMonHom (homMk τ))
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge))
    (hστ : homMk σ = sphereCotensorComparison hq hlim ≫ homMk τ) :
    letI := X.property
    ∃ _ : Group ((fibreComponentsFunctor P).obj (HomotopyCategory.mk t)),
      Nonempty (SimplicialHomotopyGroup X.obj (n + 1) x ≃*
        (fibreComponentsFunctor P).obj (HomotopyCategory.mk t)) := by
  let := X.property
  have hσ := isLocalizationMorphism_of_sphereCotensorComparison hq hlim hστ hτ
  obtain ⟨M, hM, -⟩ := existsUnique_group_fibreComponents P (HomotopyCategory.mk t)
  exact ⟨M, ⟨MulEquiv.mk' (fibreHomotopyGroupEquiv P hσ)
    (simplicialHomotopyGroupEquiv_mul P hq hlim hG hστ hσ hM)⟩⟩

example : List Lean.Name := [
  ``IsSphereHomotopyGroup.exists_mulEquiv_simplicialHomotopyGroup,
  ``isIso_homMk_of_fibres,
  ``bijective_fibrePoint,
  ``SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse]
