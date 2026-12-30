import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter5.ProductAdjunctions
import HigherToposTheory.Chapter6.LiteralPresentableSubcategories
import HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.UniversalColimits
import Examples.LiteralAccessibility

/-!
# Objects and morphisms of `Pr^L` and `Pr^R`

* The ∞-category of spaces is an object of `Pr^L` and of `Pr^R`.
* The finite subsets of `ℕ` form an accessible ∞-category that is an object of neither, because it
  does not have small colimits.
* The constant functor from spaces to spaces with value the one-point space is a morphism of `Pr^R`.
  It is not a morphism of `Pr^L`: it sends the empty space, which is initial, to the one-point
  space, which is not.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial IsFinal)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.LiteralPresentableSubcategories

/-- The ∞-category of spaces as an object of the ∞-category of large ∞-categories. -/
private noncomputable abbrev spacesObject : SmallQuasicategory.{u + 1} :=
  ⟨spaces.{u}, inferInstance⟩

/-- The ∞-category of spaces is an object of `Pr^L` and of `Pr^R`. -/
theorem spaces_mem_prL_and_prR :
    catInfinity.vertexEquiv.symm spacesObject.{u} ∈ prL.{u}.obj (op ⦋0⦌) ∧
      catInfinity.vertexEquiv.symm spacesObject.{u} ∈ prR.{u}.obj (op ⦋0⦌) := by
  rw [mem_prL_obj_zero_iff_isIndAccessible, mem_prR_obj_zero_iff_isIndAccessible,
    Equiv.apply_symm_apply, and_self_iff]
  exact isIndAccessible_and_admitsSmallColimits_spaces

/-- The finite subsets of `ℕ` form an accessible ∞-category that is an object of neither `Pr^L` nor
`Pr^R`. -/
theorem finset_nat_accessible_not_mem :
    IsIndAccessible.{0} (nerve (ULift.{1} (Finset ℕ))) ∧
      catInfinity.vertexEquiv.symm ⟨nerve (ULift.{1} (Finset ℕ)), inferInstance⟩ ∉
        prL.{0}.obj (op ⦋0⦌) ∧
      catInfinity.vertexEquiv.symm ⟨nerve (ULift.{1} (Finset ℕ)), inferInstance⟩ ∉
        prR.{0}.obj (op ⦋0⦌) := by
  rw [mem_prL_obj_zero_iff_isIndAccessible, mem_prR_obj_zero_iff_isIndAccessible,
    Equiv.apply_symm_apply, and_self_iff]
  obtain ⟨h, h'⟩ := LiteralAccessibility.nerve_finset_nat_accessible_not_admitsSmallColimits
  exact ⟨h, fun hP ↦ h' hP.2⟩

/-- The one-point space. -/
private noncomputable abbrev point : spaces.{u} _⦋0⦌ := spaces.ofKan onePointSpace.{u}

/-- The constant functor from spaces to spaces with value the one-point space. -/
private noncomputable abbrev constPoint : spaces.{u} ⟶ spaces.{u} := SSet.const point

private theorem small_initial : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := fun d ↦ by
  have : IsEmpty ((⊥_ SSet.{u + 1}).obj d) := by
    exact ⟨fun x ↦ ((initial.to ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})).app d x).2⟩
  infer_instance

private theorem exists_isInitial_spaces : ∃ x : spaces.{u} _⦋0⦌, IsInitial spaces.{u} x := by
  have := small_initial.{u}
  obtain ⟨c, -, hc⟩ :=
    isIndAccessible_and_admitsSmallColimits_spaces.{u}.2 (initial.to spaces.{u})
  let e := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u + 1})) (Δ[0] : SSet.{u + 1})
  refine ⟨SSet.yonedaEquiv (e.hom ≫ c), (isInitial_iff_isColimitDiagram_empty _).2 ?_⟩
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  exact (congrArg (IsColimitDiagram (K := ⊥_ SSet)) (e.inv_hom_id_assoc c)).mpr hc

/-- A functor that preserves small colimits preserves initial objects. -/
private theorem isInitial_map {C D : SSet.{u + 1}} {F : C ⟶ D}
    (hF : PreservesSmallColimits.{u, u + 1} F) {x : C _⦋0⦌} (hx : IsInitial C x) :
    IsInitial D (F.app (op ⦋0⦌) x) := by
  rw [isInitial_iff_isColimitDiagram_empty] at hx ⊢
  simpa only [Category.assoc, SSet.const_comp] using @hF _ small_initial _ hx

/-- The one-point space is not initial, since it has no map to the empty space. -/
private theorem not_isInitial_point : ¬ IsInitial spaces.{u} point := by
  intro h
  obtain ⟨s, h₁, h₀⟩ := h.exists_hom (spaces.ofKan presheaves.emptySpace)
  obtain ⟨p⟩ := (nonempty_edge_onePointSpace_iff _).1 ⟨Edge.mk s h₁ h₀⟩
  rw [spaces.vertexEquiv_ofKan] at p
  exact PEmpty.elim p

/-- The constant functor with value the one-point space is a morphism of `Pr^R`. -/
theorem constPoint_mem_prR :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv spacesObject spacesObject).symm constPoint.{u}).val ∈
      prR.{u}.obj (op ⦋1⦌) := by
  have hS := isIndAccessible_and_admitsSmallColimits_spaces.{u}
  refine (mem_prR_edgeEquiv_symm_iff_isIndAccessible _).2 ⟨hS, hS,
    .const (AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 hS.1) _, ?_⟩
  obtain ⟨x, hx⟩ := exists_isInitial_spaces.{u}
  have h₁ : PreservesSmallLimits.{u, u + 1} (stdSimplex.isTerminalObj₀.from spaces.{u}) :=
    PreservesSmallLimits.of_isQuasicategoryLeftAdjoint
      (isQuasicategoryLeftAdjoint_const_of_isInitial hx)
  have h₂ : PreservesSmallLimits.{u, u + 1}
      (SSet.const point : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) :=
    PreservesSmallLimits.of_isQuasicategoryLeftAdjoint
      (isQuasicategoryLeftAdjoint_const_of_isFinal isFinal_onePointSpace)
  have h : PreservesSmallLimits.{u, u + 1} (stdSimplex.isTerminalObj₀.from spaces.{u} ≫
      (SSet.const point : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) :=
    PreservesSmallLimits.comp @h₁ @h₂
  rw [SSet.comp_const] at h
  exact @h

/-- The constant functor with value the one-point space is not a morphism of `Pr^L`. -/
theorem constPoint_not_mem_prL :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv spacesObject spacesObject).symm constPoint.{u}).val ∉
      prL.{u}.obj (op ⦋1⦌) := by
  rw [mem_prL_edgeEquiv_symm_iff_isIndAccessible]
  rintro ⟨-, -, h⟩
  obtain ⟨x, hx⟩ := exists_isInitial_spaces.{u}
  have := isInitial_map h hx
  exact not_isInitial_point (by simpa [SimplexCategory.const_eq_id] using this)

end HigherToposTheory.Examples.LiteralPresentableSubcategories
