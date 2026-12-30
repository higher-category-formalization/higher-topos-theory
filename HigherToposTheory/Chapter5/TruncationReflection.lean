module

public import HigherToposTheory.Chapter5.AccessibleSmallSetLocalization
public import HigherToposTheory.Chapter5.TruncationFoldFamily
public import HigherToposTheory.Chapter5.TruncationReflectionUnits

import HigherToposTheory.Chapter5.SphericalFoldLocality
import HigherToposTheory.Chapter5.TruncationFoldGenerators

/-! # Accessible truncation reflection

[HTT Proposition 5.5.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=515),
April 2017, printed p. 497, obtains the truncation reflector by localizing
at a small family of the original spherical folds. -/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences
open scoped Simplicial

universe u w

namespace HigherToposTheory.TruncationReflection

noncomputable section

/-- An original small family of spherical folds detects the original
truncated vertices. Its indices are the vertices of the small Ind generator. -/
theorem exists_small_spherical_fold_family
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {k : ℤ} (hk : -2 ≤ k)
    (hC : IsIndPresentableQuasicategory.{u,w} C) :
    ∃ (F : ConstantColimitFold (∂Δ[(k + 2).toNat] : SSet.{max (u + 1) w})
        (functorSimplicialSet C C) ((functorSimplicialSetVertexEquiv C C).symm (𝟙 C)))
      (S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)),
      Small.{u} S ∧
      S ⊆ Set.range (fun x : C _⦋0⦌ ↦ edgeOfArrowVertex (F.arrowFamily.app (op ⦋0⦌) x)) ∧
      ∀ z : C _⦋0⦌, IsLocal S z ↔ IsTruncatedObject k z := by
  let K := (∂Δ[(k + 2).toNat] : SSet.{max (u + 1) w})
  have hK : FunctorToTypes.Small.{u} K := by
    intro n
    change Small.{u} {x : (Δ[(k + 2).toNat] : SSet.{max (u + 1) w}).obj n // x ∈ (∂Δ[(k + 2).toNat]).obj n}
    infer_instance
  have h : ∀ x : C _⦋0⦌, ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = SSet.const x ∧ IsColimitDiagram q :=
    fun x ↦ @hC.2 K hK (SSet.const x)
  obtain ⟨F⟩ := ConstantColimitFold.exists_family h
  obtain ⟨κ, hκ, hA⟩ := hC.1
  obtain ⟨G, g, _, hg⟩ := exists_compact_generating_family hκ hA
  have hG := smallArrowColimitGenerators_of_foldFamily F h (fun J hJ d ↦ @hC.2 J hJ d) g
    (fun x ↦ by
      obtain ⟨J, hJ, _, q, hq, hx, hBase⟩ := hg x
      exact ⟨J, hJ, q, hq, hx, hBase⟩)
  exact ⟨F, _, hG.small, hG.subset, fun z ↦
    (isLocal_iff_isLocal_of_smallArrowColimitGenerators (fun J hJ d ↦ @hC.2 J hJ d) hG z).symm.trans
      (isLocal_sphericalFolds_iff_truncated hk F h z)⟩

/-- **HTT Proposition 5.5.6.18.** The inclusion of the full subcategory of
`k`-truncated objects of a presentable quasicategory has an accessible left
adjoint. The theorem retains its coherent unit and a common rank at which
the reflector and the inclusion preserve the original small filtered colimit
cones. The target is presentable as in Remark 5.5.6.21. -/
theorem exists_accessibleTruncationReflection
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {k : ℤ} (hk : -2 ≤ k)
    (hC : IsIndPresentableQuasicategory.{u,w} C) :
    let D := (truncatedObjects k C : SSet.{max (u + 1) w})
    IsIndPresentableQuasicategory.{u,w} D ∧
      ∃ L : C ⟶ D, IsQuasicategoryLeftAdjoint L (truncatedObjects k C).ι ∧
        (∃ η : AdjunctionUnitTransformation L (truncatedObjects k C).ι,
          η.IsUnit ∧ ∀ x : C _⦋0⦌, IsLocalizationMorphism (truncatedObjectProperty k C)
            (SSet.yonedaEquiv.symm (η.component x).edge)) ∧
        ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{max (u + 1) w,u,u} L κ ∧
          IsSmallKappaContinuous.{max (u + 1) w,u,u} (truncatedObjects k C).ι κ := by
  dsimp only
  obtain ⟨_, S, hS, _, hLocal⟩ := exists_small_spherical_fold_family hk hC
  let := hS
  have hEq : localObjects S = truncatedObjectProperty k C :=
    funext fun x ↦ propext (hLocal (HomotopyCategory.objEquiv x))
  have hEqFull : localSubcategory S = truncatedObjects k C := congrArg (fullSubcategory C) hEq
  rw [← hEqFull]
  obtain ⟨_, hD, L, hL, ⟨η, hη, hηS⟩, κ, hι, hSaturation⟩ :=
    exists_accessibleSmallSetLocalization (S := S) hC
  have hCL : HasSmallKappaFilteredColimits.{max (u + 1) w,u,u} C κ :=
    ⟨inferInstance, hι.domain.isRegular, fun {_} hK _ p ↦ @hC.2 _ hK p⟩
  refine ⟨hD, L, hL, ⟨η, hη, ?_⟩, κ,
    ⟨hCL, hι.domain.quasicategory, fun _ q hq ↦ hL.isColimitDiagram_comp q hq⟩, hι⟩
  intro x
  rw [← hEq, isLocalizationMorphism_localObjects_iff]
  refine ⟨?_, ((hSaturation _).1).2 (hηS x)⟩
  rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 1),
    ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply, (η.component x).tgt_eq]
  let y := L.app (op ⦋0⦌) x
  exact (mem_fullSubcategory_obj_zero (localObjects S) y.val).1 y.property

/-- Every prescribed vertex has an original truncation arrow, given by the
component of the coherent reflection unit. -/
theorem exists_truncationLocalizationMorphism
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {k : ℤ} (hk : -2 ≤ k)
    (hC : IsIndPresentableQuasicategory.{u,w} C) (x : C _⦋0⦌) :
    ∃ f : (Δ[1] : SSet.{max (u + 1) w}) ⟶ C,
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
        IsLocalizationMorphism (truncatedObjectProperty k C) f := by
  obtain ⟨_, L, _, ⟨η, _, hη⟩, _⟩ := exists_accessibleTruncationReflection hk hC
  refine ⟨SSet.yonedaEquiv.symm (η.component x).edge, ?_, hη x⟩
  rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0),
    ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply, (η.component x).src_eq]

end

end HigherToposTheory.TruncationReflection
