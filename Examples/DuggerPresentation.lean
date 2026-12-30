module

import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerPresentation
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Moving fixture for the unconditional Dugger presheaf presentation

Apply `exists_homotopyDensePresentation` to the standard simplices in
`SSet.{0}`. The resulting small full frame-closed diagram distinguishes the
two endpoint maps into the interval across all cosimplicial degrees, and
satisfies `HomotopyDense`, `HomotopicallySurjective`, and `VerticalEdges`
unconditionally (not merely conditionally on fibrant test targets).
-/

open CategoryTheory Limits HomotopicalAlgebra SimplexCategory SSet MorphismProperty
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open HigherToposTheory.WeakExponentialLimit.Dugger
open scoped Simplicial

namespace DuggerPresentationExample

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory
  projectiveLocallyPresentable smallBoundary

open CategoryTheory.Prod in
private theorem moving :
    ∃ (C : Type) (sC : SmallCategory C),
      letI := sC
      ∃ (Y : C ⥤ SSet.{0}) (F : C × SimplexCategory ⥤ SSet.{0})
        (π : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y),
        IsQuillenAdjunction (adjunction F) ∧
        (∀ j, ∃ c, Y.obj c = F.obj j) ∧
        (∃ (c d : C) (f g : c ⟶ d), ∀ n : SimplexCategory,
          F.map (f ×ₘ 𝟙 n) ≠ F.map (g ×ₘ 𝟙 n)) ∧
        HomotopyDense F ∧
        HomotopicallySurjective (projectiveBoundary_rlp C) (adjunction F) ∧
        (∀ (X : SSet.{0}) [IsFibrant X],
          let p := factorizationData (cofibrations _) (trivialFibrations _)
            (initial.to ((singular F).obj X))
          let d := factorizationData (trivialCofibrations _) (fibrations _)
            (derivedCounit F p.p)
          WeakEquivalence (derivedCounit F p.p) ∧
          ∀ c, IsCofibrant (Y.obj c) → VerticalEdges π c d.p) := by
  let : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{0} SSet.{0} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{0} modelCategoryQuillen.J.{0} := by
    unfold modelCategoryQuillen.J
    infer_instance
  have hJ : modelCategoryQuillen.J.{0}.rlp = fibrations SSet.{0} := rfl
  obtain ⟨C, sC, Y, _, _, hY, F, π, hπ, q, hcl, hd, hs, hve⟩ :=
    exists_homotopyDensePresentation boundary_rlp hJ stdSimplex.obj
  let := sC
  obtain ⟨c, hc⟩ := hY ⦋0⦌
  obtain ⟨d, hd₁⟩ := hY ⦋1⦌
  let a (i : Fin 2) := eqToHom hc ≫ stdSimplex.map (δ i) ≫ eqToHom hd₁.symm
  refine ⟨C, sC, Y, F, π, q, hcl, ⟨c, d, Y.preimage (a 0), Y.preimage (a 1), ?_⟩,
    hd, hs, fun X _ ↦ ?_⟩
  · intro n e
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
      ((cancel_mono (eqToHom hd₁.symm)).1 ((cancel_epi (eqToHom hc)).1 h))))
  · let p := factorizationData (cofibrations _) (trivialFibrations _)
      (initial.to ((singular F).obj X))
    let : IsCofibrant p.Z := (isCofibrant_iff_of_isInitial p.i initialIsInitial).2
      ((cofibration_iff _).2 p.hi)
    exact ⟨derivedCounit_of_homotopyDense F q hd p.p p.hp, hve X⟩

end DuggerPresentationExample
