module

import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.CartesianFibrationExtension

open CategoryTheory CartesianMonoidalCategory HigherToposTheory Limits MonoidalCategory SSet
open HigherToposTheory.MarkedSSet (cartesianEquivalence_tfae)
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev K : SSet.{0} := Λ[2, 1]
private abbrev i : K ⟶ (Δ[2] : SSet.{0}) := Λ[2, 1].ι
private abbrev p : I ⊗ K ⟶ K := snd I K
private abbrev baseEdge : I ⟶ K := horn₂₁.ι₀₁
private abbrev vertex : (Δ[0] : SSet.{0}) ⟶ K := SSet.const (innerHornTwoOneVertex 0)

-- The inclusion is a categorical equivalence, but its source has an unfilled horn.
-- The actual comparison on the walking-arrow product preserves the original nonconstant
-- base edge on each leg of the pullback and induces an equivalence on the strict first fiber.
example : ¬ IsIso i ∧
    ∃ (Y : SSet.{0}) (q : Y ⟶ (Δ[2] : SSet.{0})), IsCartesianFibration q ∧
      ∃ (f : I ⊗ K ⟶ pullback q i) (w : f ≫ pullback.snd q i = p),
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap w vertex) ∧
        ∃ d : I ⟶ I ⊗ K, d ≫ p = baseEdge ∧
          d ≫ f ≫ pullback.snd q i = baseEdge ∧
          d ≫ f ≫ pullback.fst q i ≫ q = baseEdge ≫ i := by
  refine ⟨?_, ?_⟩
  · intro hi
    let : IsIso i := hi
    have hB : (Δ[2] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 2
    have hT := (innerFibration_iff _).1 ((quasicategory_iff_innerFibration _).1 hB)
    apply not_quasicategory_horn_two_one
    apply (quasicategory_iff_innerFibration _).2
    apply (innerFibration_iff _).2
    rw [show terminal.from K = i ≫ terminal.from _ from terminal.hom_ext _ _]
    exact innerFibrations.comp_mem _ _ (innerFibrations.of_isIso i) hT
  · let : I.Quasicategory := quasicategory_stdSimplex 1
    have h : IsBifibration (𝟙 (I ⊗ K)) :=
      ⟨⟨MorphismProperty.of_isIso _ _⟩, fun _ _ _ _ _ ↦ inferInstance,
        fun _ _ _ _ _ ↦ inferInstance⟩
    have hp : IsCartesianFibration p := by
      simpa only [Category.id_comp] using h.isCartesianFibration_snd
    obtain ⟨Y, q, hq, hqS, m, hm⟩ :=
      hp.exists_extension_of_categoricalEquivalence SimplicialMap.isCategoricalEquivalence_horn_two_one
    let f : I ⊗ K ⟶ pullback q i := m.left.hom
    have w : f ≫ pullback.snd q i = p := congrArg MarkedSSet.Hom.hom (Over.w m)
    have hFiber : ∀ s : (Δ[0] : SSet.{0}) ⟶ K,
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap w s) :=
      ((cartesianEquivalence_tfae hp hqS m).out 1 3).mp hm
    let d : I ⟶ I ⊗ K := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) baseEdge
    have hd : d ≫ p = baseEdge := lift_snd _ _
    have hEdge : d ≫ f ≫ pullback.snd q i = baseEdge := by rw [w, hd]
    refine ⟨Y, q, hq, f, w, hFiber vertex, d, hd, hEdge, ?_⟩
    rw [pullback.condition]
    simpa only [Category.assoc] using congrArg (· ≫ i) hEdge
