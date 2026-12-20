module

import HigherToposTheory.Chapter1.KappaGoodCellTreeRefinement
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.Data.Nat.Cast.WithTop

/-! The vertex above all natural numbers forces a strict thinning at ℵ₀. -/

open CategoryTheory Limits HigherToposTheory CellTree

namespace KappaGoodCellTreeRefinementExample

private abbrev A := WithTop ℕ

private abbrev root : Type := PUnit

private instance : Fact (Cardinal.aleph0.{0}).IsRegular :=
  Cardinal.fact_isRegular_aleph0

private def base : Under root := Under.mk (𝟙 root)

private def baseInitial : IsInitial base :=
  IsInitial.ofUniqueHom (fun Y ↦ Under.homMk Y.hom (by simp [base]))
    (fun Y f ↦ by
      apply Under.UnderMorphism.ext
      change f.right = Y.hom
      simpa [base] using Under.w f)

private def diagram : A ⥤ Under root := (Functor.const A).obj base

private theorem latching_isIso (a : A) : IsIso (latchingMap diagram a) := by
  let F := restrict diagram (Set.Iio a)
  let c : Cocone F := { pt := base, ι := { app := fun _ ↦ 𝟙 _ } }
  let hc : IsColimit c := IsColimit.mk (fun s ↦ baseInitial.to s.pt)
    (fun s j ↦ baseInitial.hom_ext _ _) (fun s m _ ↦ baseInitial.hom_ext _ _)
  let iso : colimit F ≅ base := (colimit.isColimit F).coconePointUniqueUpToIso hc
  have he : iso.hom = latchingMap diagram a := by
    apply colimit.hom_ext
    intro j
    exact (colimit.ι_desc c j).trans (ι_latchingMap diagram a j).symm
  rw [← he]
  exact iso.isIso_hom

private noncomputable def tree : CellTree (⊤ : MorphismProperty (Type)) root A where
  diagram := diagram
  cellSource _ := PEmpty
  cellTarget _ := PEmpty
  cell _ := 𝟙 PEmpty
  cell_mem _ := trivial
  attach _ := ↾isEmptyElim
  cellMap _ := ↾isEmptyElim
  isPushout a := by
    let := latching_isIso a
    let : IsIso (latchingMap diagram a).right :=
      inferInstanceAs (IsIso ((Under.forget root).map (latchingMap diagram a)))
    exact IsPushout.of_horiz_isIso ⟨by
      apply ConcreteCategory.hom_ext
      exact isEmptyElim⟩

private theorem emptyPresentable : IsCardinalPresentable (PEmpty : Type) Cardinal.aleph0.{0} := by
  let F : Discrete (PEmpty : Type) ⥤ Type := (Functor.const _).obj PEmpty
  let c : Cocone F :=
    { pt := PEmpty
      ι := { app := fun j ↦ isEmptyElim j } }
  let hc : IsColimit c := IsColimit.mk (fun _ ↦ ↾isEmptyElim)
    (fun _ ↦ isEmptyElim) (fun _ f _ ↦ by
      apply ConcreteCategory.hom_ext
      exact isEmptyElim)
  let : ∀ j, IsCardinalPresentable (F.obj j) Cardinal.aleph0.{0} := fun j ↦ isEmptyElim j
  let : IsEmpty (Arrow (Discrete (PEmpty : Type))) := ⟨fun f ↦ isEmptyElim f.left⟩
  refine isCardinalPresentable_of_isColimit c hc Cardinal.aleph0.{0} ?_
  rw [hasCardinalLT_aleph0_iff]
  infer_instance

private noncomputable def refined : tree.KappaGoodRefinement Cardinal.aleph0.{0} :=
  tree.kappaGoodRefinement _ (fun _ ↦ emptyPresentable) (fun _ ↦ emptyPresentable)

private noncomputable def last : refined.Vertex := refined.vertexEquiv.symm ⊤

/-- The original top vertex has infinitely many strict predecessors. Its new
support is finite, so at least one original relation into it disappears. -/
example : ∃ n : ℕ, ¬ refined.vertexEquiv.symm (n : A) ≤ last := by
  by_contra! hall
  let f (n : ℕ) : Set.Iio last :=
    ⟨refined.vertexEquiv.symm (n : A), lt_of_le_of_ne (hall n)
      (fun h ↦ (WithTop.coe_ne_top : (n : A) ≠ ⊤) (refined.vertexEquiv.symm.injective h))⟩
  have hf : Function.Injective f :=
    fun _ _ h ↦ WithTop.coe_injective (refined.vertexEquiv.symm.injective (congrArg Subtype.val h))
  have hfinite := (refined.good.predecessors last).of_injective f hf
  rw [hasCardinalLT_aleph0_iff] at hfinite
  let : Finite ℕ := hfinite
  exact not_finite ℕ

private theorem properLower : IsLowerSet (Set.Iio (⊤ : A)) :=
  IsLowerSet.Iio _

/-- The comparison is invertible on a proper original lower set and on the whole tree. -/
example :
    IsIso (colimit.desc _ (thinningCocone refined.vertexEquiv refined.monotone tree.diagram
      refined.tree.diagram refined.comparison (U := refined.vertexEquiv ⁻¹' Set.Iio (⊤ : A))
      (V := Set.Iio (⊤ : A)) (fun _ h ↦ h))) ∧
    IsIso (colimit.desc _ (thinningCocone refined.vertexEquiv refined.monotone tree.diagram
      refined.tree.diagram refined.comparison (U := refined.vertexEquiv ⁻¹' (Set.univ : Set A))
      (V := Set.univ) (fun _ h ↦ h))) := by
  constructor
  · rw [← thinningColimitIso_hom _ _ _ _ _ refined.latching_pushout properLower]
    infer_instance
  · rw [← thinningColimitIso_hom _ _ _ _ _ refined.latching_pushout
      (B := Set.univ) (fun _ _ _ _ ↦ Set.mem_univ _)]
    infer_instance

end KappaGoodCellTreeRefinementExample
