module

import HigherToposTheory.Chapter3.MarkedCofibrations
import Mathlib.CategoryTheory.Types.Basic

/-!
A chain in the category under a point. Its finite stages are points, but at the
limit it acquires a second element. The earlier-stage colimit map is a proper
monomorphism, as allowed in HTT Definition A.1.2.2. In simplicial sets the two-face
composite illustrates Proposition A.1.2.3 for the class of monomorphisms.
-/

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

namespace HigherToposTheory.SourceWeakSaturationExample

private def point : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ false)

private def start : Under (PUnit : Type) := Under.mk (𝟙 (PUnit : Type))
private def finish : Under (PUnit : Type) := Under.mk point

private def attach : start ⟶ finish :=
  Under.homMk point (Category.id_comp point)

private noncomputable def stage : WithTop ℕ →o Fin 2 where
  toFun j := if j = ⊤ then 1 else 0
  monotone' i j h := by
    by_cases hi : i = ⊤
    · have hj : j = ⊤ := top_unique (hi ▸ h)
      simp [hi, hj]
    · by_cases hj : j = ⊤ <;> simp [hi, hj]

private noncomputable def chain : WithTop ℕ ⥤ Under (PUnit : Type) :=
  stage.monotone.functor ⋙ ComposableArrows.mk₁ attach

private theorem chain_obj_finite {j : WithTop ℕ} (h : j < ⊤) : chain.obj j = start := by
  change (ComposableArrows.mk₁ attach).obj (if j = ⊤ then 1 else 0) = start
  simp [h.ne]

private theorem chain_obj_top : chain.obj ⊤ = finish := by
  change (ComposableArrows.mk₁ attach).obj (if (⊤ : WithTop ℕ) = ⊤ then 1 else 0) = finish
  simp

private noncomputable def earlierInitial (j : Set.Iio (⊤ : WithTop ℕ)) :
    IsInitial ((earlierStages chain ⊤).obj j) :=
  Under.mkIdInitial.ofIso (eqToIso (chain_obj_finite j.2).symm)

private noncomputable def earlierCocone : Cocone (earlierStages chain ⊤) where
  pt := Under.mk (𝟙 (PUnit : Type))
  ι.app j := (earlierInitial j).to _
  ι.naturality i _ _ := (earlierInitial i).hom_ext _ _

private noncomputable def earlierColimit : IsColimit earlierCocone where
  desc t := Under.mkIdInitial.to t.pt
  fac _ j := (earlierInitial j).hom_ext _ _
  uniq _ _ _ := Under.mkIdInitial.hom_ext _ _

private noncomputable def limitComparison : start ⟶ finish :=
  earlierColimit.desc ((Set.principalSegIio (⊤ : WithTop ℕ)).cocone chain) ≫
    eqToHom chain_obj_top

example : Order.IsSuccLimit (⊤ : WithTop ℕ) ∧
    Mono limitComparison.right ∧ ¬ IsIso limitComparison.right := by
  have he : limitComparison.right = point := by
    have h := Under.w limitComparison
    change 𝟙 (PUnit : Type) ≫ limitComparison.right = point at h
    exact (Category.id_comp _).symm.trans h
  have hm : Mono point :=
    (CategoryTheory.mono_iff_injective point).2 (fun {_ _} _ ↦ Subsingleton.elim _ _)
  have hn : ¬IsIso point := by
    intro h
    obtain ⟨x, hx⟩ := (CategoryTheory.isIso_iff_bijective point).1 h |>.2 true
    change false = true at hx
    contradiction
  exact ⟨by simp [WithTop.isSuccLimit_iff], he.symm ▸ hm, he.symm ▸ hn⟩

/-- The vertex inclusion obtained by composing two proper face inclusions is monic. -/
example : Mono (SSet.stdSimplex.δ.{0} (1 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3)) := by
  have h : IsSourceWeaklySaturated.{0} (monomorphisms SSet.{0}) :=
    (isWeaklySaturated_iff_sourceWeaklySaturated _).mp inferInstance
  exact h.comp_mem (show Mono (SSet.stdSimplex.δ.{0} (1 : Fin 2)) by infer_instance)
    (show Mono (SSet.stdSimplex.δ.{0} (0 : Fin 3)) by infer_instance)

end HigherToposTheory.SourceWeakSaturationExample
