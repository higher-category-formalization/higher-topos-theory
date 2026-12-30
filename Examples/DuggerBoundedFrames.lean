module

import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBoundedFrames
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# The bounded enlargement of the standard simplices

The resulting small diagram contains the two different maps of the vertex
into the interval even after applying a frame operation. Its own fibrant
objects suffice to test the derived counit.
-/

open CategoryTheory Limits HomotopicalAlgebra SimplexCategory SSet MorphismProperty
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open HigherToposTheory.WeakExponentialLimit.Dugger
open scoped Simplicial

namespace DuggerBoundedFramesExample

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory
  smallBoundary

open CategoryTheory.Prod in
private theorem moving :
    ∃ (C : Type) (_ : SmallCategory C) (Y : C ⥤ SSet.{0})
        (F : C × SimplexCategory ⥤ SSet.{0}),
      IsQuillenAdjunction (adjunction F) ∧ (∀ j, ∃ c, Y.obj c = F.obj j) ∧
      (∃ (c d : C) (f g : c ⟶ d), ∀ n : SimplexCategory,
        F.map (f ×ₘ 𝟙 n) ≠ F.map (g ×ₘ 𝟙 n)) ∧
      (HomotopyDense F ↔ ∀ a, IsFibrant (Y.obj a) →
        let p := factorizationData (cofibrations _) (trivialFibrations _)
          (initial.to ((singular F).obj (Y.obj a)))
        WeakEquivalence (derivedCounit F p.p)) := by
  let : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{0} SSet.{0} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{0} modelCategoryQuillen.J.{0} := by
    unfold modelCategoryQuillen.J
    infer_instance
  have hJ : modelCategoryQuillen.J.{0}.rlp = fibrations SSet.{0} := rfl
  obtain ⟨C, _, Y, _, _, hY, F, π, hπ, q, hcl, hw, _⟩ :=
    exists_boundedPresentation boundary_rlp hJ stdSimplex.obj
  obtain ⟨c, hc⟩ := hY ⦋0⦌
  obtain ⟨d, hd⟩ := hY ⦋1⦌
  let a (i : Fin 2) := eqToHom hc ≫ stdSimplex.map (δ i) ≫ eqToHom hd.symm
  refine ⟨C, inferInstance, Y, F, q, hcl, ⟨c, d, Y.preimage (a 0), Y.preimage (a 1), ?_⟩, hw⟩
  intro n e
  have hi : cofibrations _ (initial.to (Y.obj c)) := by
    change Mono (initial.to (Y.obj c))
    infer_instance
  have := hasLiftingProperty_of_wfs _ _ hi (hπ (c, n))
  let s : CommSq (initial.to _) (initial.to (Y.obj c)) (π.app (c, n)) (𝟙 _) :=
    ⟨initial.hom_ext _ _⟩
  have : Epi (π.app (c, n)) := epi_of_epi_fac s.fac_right
  have h : Y.map (Y.preimage (a 0)) = Y.map (Y.preimage (a 1)) := by
    apply (cancel_epi (π.app (c, n))).1
    exact (π.naturality (Y.preimage (a 0) ×ₘ 𝟙 n)).symm.trans
      ((congrArg (fun k ↦ k ≫ π.app (d, n)) e).trans
        (π.naturality (Y.preimage (a 1) ×ₘ 𝟙 n)))
  rw [Y.map_preimage, Y.map_preimage] at h
  exact zero_ne_one (δ_injective (stdSimplex.map_injective
    ((cancel_mono (eqToHom hd.symm)).1 ((cancel_epi (eqToHom hc)).1 h))))

end DuggerBoundedFramesExample
