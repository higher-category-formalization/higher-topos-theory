module

import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerSmallTargets
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Resolving the standard simplex diagram

The projective replacement of `Δ[–]` distinguishes the two face maps in
the diagram variable. Even after lifting through the counit, the two
vertices of the interval remain distinct.
-/

open CategoryTheory Limits HomotopicalAlgebra SimplexCategory SSet MorphismProperty
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open HigherToposTheory.WeakExponentialLimit.Dugger
open scoped Simplicial

namespace DuggerResolutionsExample

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory
  smallBoundary

private theorem vertexCofibrant : IsCofibrant (Δ[0] : SSet.{0}) := by
  rw [isCofibrant_iff, cofibration_iff]
  change Mono (initial.to (Δ[0] : SSet.{0}))
  infer_instance

open CategoryTheory.Prod in
private theorem moving :
    ∃ (F : SimplexCategory × SimplexCategory ⥤ SSet.{0}),
      IsQuillenAdjunction (adjunction F) ∧
      F.map (δ (0 : Fin 2) ×ₘ 𝟙 ⦋0⦌) ≠ F.map (δ (1 : Fin 2) ×ₘ 𝟙 ⦋0⦌) ∧
      let d := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _)
        (initial.to ((singular F).obj Δ[1]))
      ∃ g₀ g₁ : Δ[0] ⟶ (realization F).obj d.Z, g₀ ≠ g₁ ∧
        g₀ ≫ derivedCounit F d.p = stdSimplex.map (δ (0 : Fin 2)) ∧
        g₁ ≫ derivedCounit F d.p = stdSimplex.map (δ (1 : Fin 2)) := by
  let : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{0} SSet.{0} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  obtain ⟨F, p, hp, q⟩ := exists_quillenResolution boundary_rlp stdSimplex.{0}
  have h : stdSimplex.{0}.map (δ (0 : Fin 2)) ≠ stdSimplex.map (δ (1 : Fin 2)) :=
    fun eq ↦ zero_ne_one (δ_injective (stdSimplex.map_injective eq))
  let : IsCofibrant (stdSimplex.{0}.obj ⦋0⦌) := vertexCofibrant
  refine ⟨F, q, ?_, ?_⟩
  · let a : F.obj (⦋0⦌, ⦋0⦌) ⟶ Δ[0] := p.app (⦋0⦌, ⦋0⦌)
    have : HasLiftingProperty (initial.to Δ[0]) a :=
      hasLiftingProperty_of_wfs (initial.to Δ[0]) a
        ((cofibration_iff _).1 ((isCofibrant_iff _).1 vertexCofibrant)) (hp _)
    let sq : CommSq (initial.to _) (initial.to Δ[0]) a (𝟙 _) := ⟨initial.hom_ext _ _⟩
    have : Epi a := epi_of_epi_fac sq.fac_right
    intro eq
    apply h
    apply (cancel_epi a).1
    exact (p.naturality (δ (0 : Fin 2) ×ₘ 𝟙 ⦋0⦌)).symm.trans
      ((congrArg (fun k ↦ k ≫ p.app (⦋1⦌, ⦋0⦌)) eq).trans
        (p.naturality (δ (1 : Fin 2) ×ₘ 𝟙 ⦋0⦌)))
  · let d := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _)
      (initial.to ((singular F).obj Δ[1]))
    obtain ⟨g₀, h₀⟩ := derivedCounit_lift_generator F p ⦋0⦌ (hp _) d.p d.hp
      (stdSimplex.map (δ (0 : Fin 2)))
    obtain ⟨g₁, h₁⟩ := derivedCounit_lift_generator F p ⦋0⦌ (hp _) d.p d.hp
      (stdSimplex.map (δ (1 : Fin 2)))
    refine ⟨g₀, g₁, ?_, h₀, h₁⟩
    intro eq
    exact h (h₀.symm.trans ((congrArg (fun k ↦ k ≫ derivedCounit F d.p) eq).trans h₁))

/-- The full enlargement contains both distinct interval vertices, and
the small vertical-edge criterion applies to its actual resolution. -/
private theorem enlarged :
    ∃ (C : Type) (_ : SmallCategory C) (Y : C ⥤ SSet.{0}),
      (∃ (c d : C) (f g : c ⟶ d), Y.map f ≠ Y.map g) ∧
      ∃ (F : C × SimplexCategory ⥤ SSet.{0}) (π : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y),
        (∀ j, trivialFibrations _ (π.app j)) ∧ IsQuillenAdjunction (adjunction F) ∧
        ∃ (ι : Type) (A : ι → SSet.{0}), (∀ i, IsFibrant (A i)) ∧
          (HomotopyDense F ↔ ∀ i,
            let p := factorizationData (cofibrations _) (trivialFibrations _)
              (initial.to ((singular F).obj (A i)))
            let d := factorizationData (trivialCofibrations _) (fibrations _)
              (derivedCounit F p.p)
            ∀ c, IsCofibrant (Y.obj c) → VerticalEdges π c d.p) := by
  let : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{0} SSet.{0} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{0} modelCategoryQuillen.J.{0} := by
    unfold modelCategoryQuillen.J
    infer_instance
  have hJ : modelCategoryQuillen.J.{0}.rlp = fibrations SSet.{0} := rfl
  obtain ⟨C, _, Y, _, _, hY, h⟩ := exists_small_edgePresentation boundary_rlp hJ stdSimplex.obj
  obtain ⟨c, hc⟩ := hY ⦋0⦌
  obtain ⟨d, hd⟩ := hY ⦋1⦌
  let a (i : Fin 2) := eqToHom hc ≫ stdSimplex.map (δ i) ≫ eqToHom hd.symm
  refine ⟨C, inferInstance, Y, ⟨c, d, Y.preimage (a 0), Y.preimage (a 1), ?_⟩, h⟩
  rw [Y.map_preimage, Y.map_preimage]
  intro e
  exact zero_ne_one (δ_injective (stdSimplex.map_injective
    ((cancel_mono (eqToHom hd.symm)).1 ((cancel_epi (eqToHom hc)).1 e))))

end DuggerResolutionsExample
