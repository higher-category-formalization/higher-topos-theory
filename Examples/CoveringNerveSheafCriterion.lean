module

import HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import Mathlib.Topology.Category.TopCat.Opens

/-! The original two-singleton cover of the discrete two-point space. -/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite SSet TopologicalSpace
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples

noncomputable section

local instance : TopologicalSpace (Fin 2) := ⊥
local instance : DiscreteTopology (Fin 2) := ⟨rfl⟩

private abbrev B := Opens (Fin 2)

private def singletonOpen (i : Fin 2) : B :=
  ⟨{i}, isOpen_discrete _⟩

private def singletonSieve : Set B :=
  {V | ∃ i, V ≤ singletonOpen i}

private theorem singletonSieve_lower : IsLowerSet singletonSieve :=
  fun _ _ h ⟨i, hi⟩ ↦ ⟨i, h.trans hi⟩

private theorem singletonSieve_generates : GeneratesCoveringSieve singletonOpen singletonSieve :=
  fun _ ↦ Iff.rfl

private def openCoverage (U : B) (S : Set B) : Prop :=
  ∀ x ∈ U, ∃ V ∈ S, x ∈ V

private theorem singletonSieve_covers : openCoverage (⊤ : B) singletonSieve :=
  fun x _ ↦ ⟨singletonOpen x, ⟨x, le_rfl⟩, Set.mem_singleton x⟩

private theorem singletonOpens_distinct : singletonOpen 0 ≠ singletonOpen 1 := by
  intro h
  have h₀ : (0 : Fin 2) ∈ singletonOpen 0 := Set.mem_singleton _
  have h₁ : (0 : Fin 2) ∈ singletonOpen 1 := h ▸ h₀
  exact (by decide : (0 : Fin 2) ≠ 1) (Set.mem_singleton_iff.1 h₁)

private abbrev F : Bᵒᵖ ⥤ SSet.{0} := (Functor.const Bᵒᵖ).obj (Δ[0] : SSet.{0})

private theorem fibrantValues (V : Bᵒᵖ) : (F.obj V).KanComplex := by
  change (Δ[0] : SSet.{0}).KanComplex
  exact (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance

private def mappingToPoint (P : Bᵒᵖ ⥤ SSet.{0}) :
    simplicialPresheafMappingSpace P F ≅ (Δ[0] : SSet.{0}) where
  hom := stdSimplex.isTerminalObj₀.from _
  inv :=
    { app n := TypeCat.ofHom (fun _ ↦ (Functor.isTerminalConst _ stdSimplex.isTerminalObj₀).from _)
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro x
        exact (Functor.isTerminalConst _ stdSimplex.isTerminalObj₀).hom_ext _ _ }
  hom_inv_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact (Functor.isTerminalConst _ stdSimplex.isTerminalObj₀).hom_ext _ _
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem precomp_toPoint_weakEquivalence {P Q : Bᵒᵖ ⥤ SSet.{0}} (g : P ⟶ Q) :
    simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp F g) := by
  have h : simplicialPresheafMappingPrecomp F g =
      (mappingToPoint Q).hom ≫ (mappingToPoint P).inv := by
    apply (cancel_mono (mappingToPoint P).hom).1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h]
  exact simplicialGeometricWeakEquivalences.of_isIso _

private theorem isSheaf : IsSimplicialPresheafSheaf openCoverage F := by
  intro U S hS hU hcover R r hR hr
  exact precomp_toPoint_weakEquivalence _

example : singletonOpen 0 ≠ singletonOpen 1 ∧ openCoverage (⊤ : B) singletonSieve ∧
    simplicialGeometricWeakEquivalences
      (coveringNerveRestriction F (s := singletonOpen) (U := ⊤) (fun _ ↦ le_top)) := by
  refine ⟨singletonOpens_distinct, singletonSieve_covers, ?_⟩
  exact (isLocalAtCoveringSieve_iff_coveringNerveRestriction F fibrantValues singletonSieve_lower
    (fun _ _ ↦ le_top) singletonSieve_generates).1
      (isSheaf _ _ singletonSieve_lower (fun _ _ ↦ le_top) singletonSieve_covers)

example : IsLocalAtCoveringSieve F singletonSieve_lower
    (U := (⊤ : B)) (fun _ _ ↦ le_top) := by
  let e := isLocalAtCoveringSieve_iff_coveringNerveRestriction F fibrantValues singletonSieve_lower
    (U := (⊤ : B)) (fun _ _ ↦ le_top) singletonSieve_generates
  exact e.2 (e.1 (isSheaf _ _ singletonSieve_lower (fun _ _ ↦ le_top) singletonSieve_covers))

example :
    coveringNerveAugmentation singletonSieve_lower singletonSieve_generates ≫
      sieveInclusion singletonSieve_lower (U := (⊤ : B)) (fun _ _ ↦ le_top) =
    coveringNerveToSingleton (s := singletonOpen) (U := (⊤ : B)) (fun _ ↦ le_top) ≫
      (coveringNervePresheaf_punit_iso (⊤ : B)).hom :=
  coveringNerveAugmentation_sieveInclusion _ _ _

private def emptyOpenVertex (i : Fin 2) :
    ((coveringNervePresheaf singletonOpen).obj (op ⊥)).obj (op ⦋0⦌) :=
  (orderedSimplexEquiv ⦋0⦌).symm ⟨fun _ ↦ ⟨i, bot_le⟩, monotone_const⟩

-- Over the empty open, the actual nerve map identifies the two generator vertices.
example : ¬ Function.Injective ((coveringNerveToSingleton (s := singletonOpen)
    (U := (⊤ : B)) (fun _ ↦ le_top)).app (op ⊥) |>.app (op ⦋0⦌)) := by
  intro hi
  have he := hi (a₁ := emptyOpenVertex 0) (a₂ := emptyOpenVertex 1) (by
    apply (orderedSimplexEquiv ⦋0⦌).injective
    ext k)
  have h := congrArg (fun x ↦ (orderedSimplexEquiv ⦋0⦌ x 0).1) he
  simp only [emptyOpenVertex, Equiv.apply_symm_apply] at h
  change (0 : Fin 2) = 1 at h
  exact (by decide : (0 : Fin 2) ≠ 1) h

end

end HigherToposTheory.Examples
