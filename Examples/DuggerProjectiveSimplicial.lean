module

import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerPresentation
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Moving fixture for projective presheaf simplicial compatibility and unconditional Dugger presentation

1. On `SimplexCategoryᵒᵖ ⥤ SSet.{0}` with the standard end-enrichment and
   pointwise Cartesian tensors/cotensors, the representable presheaf
   `F = (representableFrame SimplexCategory).obj (⦋1⦌, ⦋0⦌)` is projectively
   cofibrant and nonconstant; its tensor with `Δ[1]` moves in both the diagram
   and simplicial directions, its pushout-products with `∂Δ[1] ↪ Δ[1]` and
   `Λ[1, 0] ↪ Δ[1]` are respectively a projective cofibration and a projective
   trivial cofibration, and `T.simplexProjection F 1` is a projective weak
   equivalence.
2. `exists_unconditionalDuggerPresentation` applies directly to `SSet.{0}`
   with no residual enrichment or tensor/cotensor hypothesis, yielding a left
   proper, combinatorial, simplicial localization of `Cᵒᵖ ⥤ SSet.{0}` Quillen
   equivalent to `SSet.{0}` (witnessed alongside the two distinct endpoint maps
   `Δ[0] ⟶ Δ[1]`).
-/

open CategoryTheory Limits HomotopicalAlgebra SimplexCategory SSet MorphismProperty Opposite
open MonoidalCategory HigherToposTheory HigherToposTheory.WeakExponentialLimit
open HigherToposTheory.WeakExponentialLimit.Dugger
open scoped Simplicial

namespace DuggerProjectiveSimplicialExample

noncomputable section

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory
  projectiveLocallyPresentable smallBoundary

private abbrev J := SimplexCategoryᵒᵖ

local instance : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  projectivePresheafEnrichedOrdinaryCategory J

private abbrev T : SimplicialTensorCotensor (C := J ⥤ SSet.{0}) :=
  projectivePresheafTensorCotensor J

private abbrev F : J ⥤ SSet.{0} :=
  (representableFrame SimplexCategory).obj (⦋1⦌, ⦋0⦌)

private theorem isCofibrant_F : IsCofibrant F := by
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  intro X Y p hp
  have htriv : trivialFibrations SSet.{0} (p.app (op ⦋1⦌)) := by
    have hf : fibrations SSet.{0} (p.app (op ⦋1⦌)) := by
      have h := hp.1
      rw [projectiveKanQuillenModelCategory_fibrations] at h
      exact h (op ⦋1⦌)
    have hw : weakEquivalences SSet.{0} (p.app (op ⦋1⦌)) := by
      have h := hp.2
      rw [projectiveKanQuillenModelCategory_weakEquivalences] at h
      exact h (op ⦋1⦌)
    exact ⟨hf, hw⟩
  have hlift : HasLiftingProperty (initial.to (Δ[0] : SSet.{0})) (p.app (op ⦋1⦌)) :=
    hasLiftingProperty_of_wfs (W₁ := cofibrations SSet.{0}) (W₂ := trivialFibrations SSet.{0})
      _ _ ((cofibration_iff _).1 ((modelCategoryQuillen.cofibration_iff _).2 inferInstance)) htriv
  refine ⟨fun {a b} sq ↦ ?_⟩
  let y : (Y.obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
    ((b.app (op ⦋1⦌)).app (op ⦋0⦌)) (ULift.up (𝟙 ⦋1⦌, 𝟙 ⦋0⦌))
  let sq0 : CommSq (initial.to (X.obj (op ⦋1⦌))) (initial.to (Δ[0] : SSet.{0}))
      (p.app (op ⦋1⦌)) (SSet.yonedaEquiv.symm y) :=
    ⟨initial.hom_ext _ _⟩
  let x : (X.obj (op ⦋1⦌)).obj (op ⦋0⦌) := SSet.yonedaEquiv sq0.lift
  have hpx : (p.app (op ⦋1⦌)).app (op ⦋0⦌) x = y := by
    have h := congrArg SSet.yonedaEquiv sq0.fac_right
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h
  refine ⟨⟨⟨simplexMap (P := X) (c := ⦋1⦌) (n := ⦋0⦌) x, initial.hom_ext _ _, ?_⟩⟩⟩
  have hcomp := simplexMap_comp (P := X) (c := ⦋1⦌) (n := ⦋0⦌) x p
  rw [hpx] at hcomp
  refine hcomp.trans ?_
  have hb_eq : simplexMap (P := Y) (c := ⦋1⦌) (n := ⦋0⦌) y = b := by
    apply (flatten SimplexCategory).functor.map_injective
    dsimp [simplexMap]
    rw [Functor.map_preimage]
    let e := (flatten SimplexCategory).counitIso.app (uliftYoneda.{0}.obj (⦋1⦌, ⦋0⦌))
    let y' : ((flatten SimplexCategory).functor.obj Y).obj (op (⦋1⦌, ⦋0⦌)) := y
    have h1 : uliftYonedaEquiv.symm y' =
        e.inv ≫ (flatten SimplexCategory).functor.map b := by
      apply uliftYonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    change e.hom ≫ uliftYonedaEquiv.symm y' = _
    rw [h1, Iso.hom_inv_id_assoc]
    rfl
  exact hb_eq

private theorem moving_tensor_and_modelCompatible :
    ((T.tensor.obj F).obj Δ[1]).map (δ (0 : Fin 2)).op ≠
      ((T.tensor.obj F).obj Δ[1]).map (δ (1 : Fin 2)).op ∧
    (T.tensor.obj F).map (stdSimplex.map (δ (0 : Fin 2))) ≠
      (T.tensor.obj F).map (stdSimplex.map (δ (1 : Fin 2))) ∧
    Cofibration (T.pushoutProduct (initial.to F) (boundary.{0} 1).ι) ∧
    trivialCofibrations (J ⥤ SSet.{0}) (T.pushoutProduct (initial.to F) (horn.{0} 1 0).ι) ∧
    WeakEquivalence (T.simplexProjection F 1) := by
  have hT := projectivePresheafTensorCotensor_isModelCompatible J
  let := isCofibrant_F
  refine ⟨?_, ?_, ?_, ?_, T.weakEquivalence_simplexProjection hT F 1⟩
  · intro h
    rw [projectivePresheafTensorCotensor_tensor] at h
    let v : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hpt := congrArg
      (fun m ↦ (m.app (op ⦋0⦌) (ULift.up (𝟙 ⦋1⦌, 𝟙 ⦋0⦌), v)).1.down.1) h
    have he : (δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌) ≫ 𝟙 ⦋1⦌ = δ (1 : Fin 2) ≫ 𝟙 ⦋1⦌ := hpt
    rw [Category.comp_id, Category.comp_id] at he
    exact zero_ne_one (δ_injective he)
  · intro h
    rw [projectivePresheafTensorCotensor_tensor] at h
    let v : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hpt := congrArg
      (fun m ↦ ((m.app (op ⦋1⦌)).app (op ⦋0⦌) (ULift.up (𝟙 ⦋1⦌, 𝟙 ⦋0⦌), v)).2) h
    have he : ((stdSimplex.map (δ (0 : Fin 2))).app (op ⦋0⦌)) v =
        ((stdSimplex.map (δ (1 : Fin 2))).app (op ⦋0⦌)) v := hpt
    have hval := congrArg (fun x : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ (stdSimplex.obj₀Equiv x : Fin 2)) he
    have h0 : stdSimplex.obj₀Equiv (((stdSimplex.map (δ (0 : Fin 2))).app (op ⦋0⦌)) v) = 1 := by
      rfl
    have h1 : stdSimplex.obj₀Equiv (((stdSimplex.map (δ (1 : Fin 2))).app (op ⦋0⦌)) v) = 0 := by
      rfl
    exact one_ne_zero (h0.symm.trans (hval.trans h1))
  · exact hT.1 (initial.to F) (boundary.{0} 1).ι inferInstance inferInstance
  · exact hT.2 (initial.to F) (horn.{0} 1 0).ι inferInstance inferInstance
      (Or.inr (anodyneExtensions.horn_ι 0))

private theorem unconditional_dugger_sset :
    ∃ (C : Type) (sC : SmallCategory C),
      letI := sC
      let N := Cᵒᵖ ⥤ SSet.{0}
      letI : EnrichedOrdinaryCategory SSet.{0} N := projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
      ∃ (G : C × SimplexCategory ⥤ SSet.{0}) (m : ModelCategory N),
        letI := m
        IsLeftProper N ∧ (projectivePresheafTensorCotensor Cᵒᵖ).IsModelCompatible ∧
        IsSimplicialModelCategory.{0} N ∧
        (projectiveGenerators Cᵒᵖ modelCategoryQuillen.I.{0}).rlp = trivialFibrations N ∧
        (∃ R : MorphismProperty N, IsSmall.{0} R ∧ R.rlp = fibrations N) ∧
        (∃ q : IsQuillenAdjunction (adjunction G), q.WeakEquivalenceCriterion) ∧
        stdSimplex.map (δ (0 : Fin 2)) ≠ stdSimplex.map (δ (1 : Fin 2)) ∧
        ∀ i : Fin 2, WeakEquivalence (stdSimplex.map (δ i)) := by
  let : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{0} SSet.{0} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{0} modelCategoryQuillen.J.{0} := by
    unfold modelCategoryQuillen.J
    infer_instance
  have hJ : modelCategoryQuillen.J.{0}.rlp = fibrations SSet.{0} := rfl
  obtain ⟨C, sC, G, m, hp, ht, hsimp, _, _, hI', hR, hq⟩ :=
    exists_unconditionalDuggerPresentation boundary_rlp hJ
  let := sC
  let := m
  refine ⟨C, sC, G, m, hp, ht, hsimp, hI', hR, hq, ?_, ?_⟩
  · intro e
    exact zero_ne_one (δ_injective (stdSimplex.map_injective e))
  · intro i
    exact (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_stdSimplex _)

end

end DuggerProjectiveSimplicialExample
