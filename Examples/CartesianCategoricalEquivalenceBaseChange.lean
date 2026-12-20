module

import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev J : SSet.{0} := coherentIso

private theorem arrowProjection_cartesian (S : SSet.{0}) :
    IsCartesianFibration (snd I S) := by
  let : I.Quasicategory := quasicategory_stdSimplex 1
  have h : IsBifibration (𝟙 (I ⊗ S)) :=
    ⟨⟨MorphismProperty.of_isIso _ _⟩, fun _ _ _ _ _ ↦ inferInstance,
      fun _ _ _ _ _ ↦ inferInstance⟩
  simpa only [Category.id_comp] using h.isCartesianFibration_snd

-- The strict fiber of the walking-arrow projection over the source of J misses
-- every vertex over its target. Its inclusion is still a categorical equivalence.
example : ¬ innerAnodyneExtensions coherentIso.sourceInclusion.{0} ∧
    ¬ IsIso (pullback.fst (snd I J) coherentIso.sourceInclusion) ∧
    SimplicialMap.IsCategoricalEquivalence (pullback.fst (snd I J) coherentIso.sourceInclusion) := by
  refine ⟨coherentIso.not_innerAnodyne_sourceInclusion, ?_,
    (arrowProjection_cartesian J).isCategoricalEquivalence_pullback_fst
      (.of_categoricalEquivalences _ coherentIso.categoricalEquivalence_sourceInclusion)⟩
  intro h
  let a := pullback.fst (snd I J) coherentIso.sourceInclusion
  let : IsIso a := h
  let y : (Δ[0] : SSet.{0}) ⟶ I ⊗ J :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (SSet.const coherentIso.x₁)
  let z := y ≫ inv a ≫ pullback.snd (snd I J) coherentIso.sourceInclusion
  have hz : z ≫ coherentIso.sourceInclusion = SSet.const coherentIso.x₁ := by
    dsimp only [z]
    rw [Category.assoc, Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
    exact lift_snd _ _
  exact SimplicialMap.coherentIso_sourceInclusion_app_ne_target
    (z.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    (ConcreteCategory.congr_hom (NatTrans.congr_app hz (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0))

-- The base equivalence can also be a projection onto a non-quasicategory.
example : let K : SSet.{0} := Λ[2, 1]
    ¬ K.Quasicategory ∧ ¬ Mono (fst K J) ∧
      SimplicialMap.IsCategoricalEquivalence (pullback.fst (snd I K) (fst K J)) := by
  intro K
  refine ⟨not_quasicategory_horn_two_one, ?_,
    (arrowProjection_cartesian K).isCategoricalEquivalence_pullback_fst
      (.of_categoricalEquivalences _ (categoricalEquivalence_of_rlp_monomorphisms
        (coherentIso.rlp_cylinder_fst K)))⟩
  intro h
  let : Mono (fst K J) := h
  let a : (Δ[0] : SSet.{0}) ⟶ K := SSet.const (innerHornTwoOneVertex 0)
  have he : lift a (SSet.const coherentIso.x₀) = lift a (SSet.const coherentIso.x₁) :=
    (cancel_mono (fst K J)).1 (by simp)
  have hv := congrArg (fun f ↦ f ≫ snd K J) he
  simp only [lift_snd] at hv
  rw [← coherentIso.sourceInclusion_eq_const] at hv
  exact SimplicialMap.coherentIso_sourceInclusion_app_ne_target (stdSimplex.obj₀Equiv.symm 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hv (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0))
