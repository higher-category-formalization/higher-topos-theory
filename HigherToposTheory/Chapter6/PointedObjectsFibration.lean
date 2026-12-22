module

public import HigherToposTheory.Chapter2.FibrationClasses
public import HigherToposTheory.Chapter7.PointedObjects
public import LeanFormalizations.Quasicategories.CylinderMappingFiber

import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter7.PointedObjects

/-!
# Evaluation of pointed objects

For an ∞-category `C` with a final object, the evaluation `C_* ⟶ C` at the target is a left
fibration. Here `C_*` is the full subcategory of `Fun(Δ¹, C)` spanned by the arrows with final
source. The evaluations at both ends form a bifibration, and the final objects form a contractible
Kan complex, so every arrow of `C_*` is coCartesian over `C`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
  (arrowEndpoint arrowEndpoints cylinderMappingFiber IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem isBifibration_pointedObjects (C : SSet.{u}) [C.Quasicategory] :
    IsBifibration (lift (pointedObjectsTarget C) (pointedObjectsSource C)) := by
  refine (isBifibration_arrowEndpoint C).of_isPullback (g := (pointedObjects C).ι) (a := 𝟙 C)
    (b := (fullSubcategory C (stronglyFinal C)).ι) ?_
  have h := isPullback_pointedObjects C
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ h.lift s.fst (s.snd ≫ snd _ _) ?_) ?_ ?_ ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp [pointedObjectsTarget]
    · simp [h.w]
  · have := s.condition =≫ snd _ _
    simpa using this
  · intro s
    exact h.lift_fst _ _ _
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · have := s.condition =≫ fst _ _
      simpa [pointedObjectsTarget] using this
    · simp
  · intro s m h₁ h₂
    refine h.hom_ext (h₁.trans (h.lift_fst _ _ _).symm) ?_
    rw [h.lift_snd, ← h₂, Category.assoc, lift_snd]

/-- **Evaluation of pointed objects.** If `C` has a final object, then the evaluation of pointed
objects at the target is a left fibration. -/
theorem isLeftFibration_pointedObjectsTarget {C : SSet.{u}} [C.Quasicategory]
    (hC : ∃ t, IsFinal C t) : IsLeftFibration (pointedObjectsTarget C) := by
  obtain ⟨t, ht⟩ := hC
  let F : SSet.{u} := fullSubcategory C (stronglyFinal C)
  have : F.KanComplex := (fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk t, (stronglyFinal_iff_isFinal _).2 ht⟩).1
  have : F.op.Quasicategory := quasicategory_op
  have : IsGroupoid F.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  have h := (isBifibration_iff_bifibrationOp _).1 (isBifibration_pointedObjects C)
  have hs : bifibrationOp (lift (pointedObjectsTarget C) (pointedObjectsSource C)) ≫ snd _ _ =
      SSet.opFunctor.map (pointedObjectsTarget C) := by
    rw [bifibrationOp_snd, lift_fst]
  rw [isLeftFibration_iff_op_isRightFibration, ← hs,
    isRightFibration_iff_isCartesianFibration_and_isCartesianEdge]
  refine ⟨h.isCartesianFibration_snd, fun f ↦ ?_⟩
  have hf := (h.isCartesianEdge_snd_iff_isIso (Edge.mk' (SSet.yonedaEquiv f))).2
    (isIso_homMk_of_opposite_of_homotopyGroupoid _)
  rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at hf

/-- **The fibres of the evaluation of pointed objects.** Let `t` be a final object of `C`. The fibre
of `C_* ⟶ C` over `z` is equivalent to the mapping space `Map(t, z)`: it is the simplicial set of
arrows with target `z` and final source, and `Map(t, z)` is its fibre over the point `t` of the
contractible Kan complex of final objects. -/
theorem exists_mappingSpace_equivalence_pointedObjectsTarget_fiber {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} (ht : IsFinal C t) (z : C _⦋0⦌) :
    ∃ c : cylinderMappingFiber t z ⟶
        pullback (pointedObjectsTarget C) (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C),
      categoricalEquivalences c ∧
        c ≫ pullback.fst _ _ ≫ (pointedObjects C).ι = pullback.fst _ _ := by
  let F : SSet.{u} := fullSubcategory C (stronglyFinal C)
  let P := pullback (pointedObjectsTarget C) (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)
  let q : P ⟶ F := pullback.fst _ _ ≫ pointedObjectsSource C
  -- the source is a right fibration on the fibre
  have hb : IsBifibration (lift (pullback.snd _ _ : P ⟶ Δ[0]) q) := by
    refine (isBifibration_pointedObjects C).of_isPullback (g := pullback.fst _ _)
      (a := SSet.const z) (b := 𝟙 F) ?_
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ pullback.lift s.fst (s.snd ≫ fst _ _) ?_)
      ?_ ?_ ?_⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simp [F, pullback.condition]
      · simp [q, F]
    · have := s.condition =≫ fst _ _
      simpa [F, SSet.comp_const] using this
    · intro s
      exact pullback.lift_fst _ _ _
    · intro s
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · have := s.condition =≫ snd _ _
        simpa [q, F] using this
    · intro s m h₁ h₂
      apply pullback.hom_ext
      · rw [h₁, pullback.lift_fst]
      · rw [pullback.lift_snd, ← h₂, Category.assoc, lift_fst]
  have hF : F.KanComplex := (fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk t, (stronglyFinal_iff_isFinal _).2 ht⟩).1
  have : (Δ[0] : SSet.{u}).Quasicategory := inferInstance
  have hq : IsCartesianFibration q := by
    have h := hb.isCartesianFibration_snd
    rwa [lift_snd] at h
  have hc := hq.isCategoricalEquivalence_pullback_fst
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_finalVertexPoint ht))
  -- the fibre over `t` is the mapping space
  let M := cylinderMappingFiber t z
  let i : M ⟶ (ihom (Δ[1] : SSet.{u})).obj C := pullback.fst _ _
  have hi : i ≫ arrowEndpoints C = SSet.const (Y := C ⊗ C) (t, z) :=
    pullback.condition.trans (SSet.comp_const _ _)
  have hi₀ : i ≫ arrowEndpoint C 0 = SSet.const t := by
    have h := congrArg (· ≫ fst C C) hi
    rwa [Category.assoc, arrowEndpoints, lift_fst] at h
  have hi₁ : i ≫ arrowEndpoint C 1 = SSet.const z := by
    have h := congrArg (· ≫ snd C C) hi
    rwa [Category.assoc, arrowEndpoints, lift_snd] at h
  let j : M ⟶ (pointedObjects C : SSet.{u}) := (isPullback_pointedObjects C).lift i
    (stdSimplex.isTerminalObj₀.from M ≫ finalVertexPoint ht) (by
      rw [hi₀, Category.assoc, finalVertexPoint_ι, SSet.comp_const])
  have hj : j ≫ (pointedObjects C).ι = i := (isPullback_pointedObjects C).lift_fst _ _ _
  have hj' : j ≫ pointedObjectsSource C = stdSimplex.isTerminalObj₀.from M ≫ finalVertexPoint ht :=
    (isPullback_pointedObjects C).lift_snd _ _ _
  let c : M ⟶ P := pullback.lift j (stdSimplex.isTerminalObj₀.from M) (by
    rw [pointedObjectsTarget, ← Category.assoc, hj, hi₁, SSet.comp_const])
  have hcj : c ≫ pullback.fst _ _ = j := pullback.lift_fst _ _ _
  have hpb : IsPullback c (stdSimplex.isTerminalObj₀.from M) q (finalVertexPoint ht) := by
    refine ⟨⟨by rw [← Category.assoc, hcj, hj']⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ pullback.lift (s.fst ≫ pullback.fst _ _ ≫ (pointedObjects C).ι)
        (stdSimplex.isTerminalObj₀.from _) ?_) ?_ ?_ ?_⟩⟩
    · have hs : (s.fst ≫ pullback.fst _ _) ≫ pointedObjectsSource C =
          s.snd ≫ finalVertexPoint ht := by
        rw [Category.assoc]
        exact s.condition
      have h₀ : (s.fst ≫ pullback.fst _ _ ≫ (pointedObjects C).ι) ≫ arrowEndpoint C 0 =
          SSet.const t := by
        rw [Category.assoc, Category.assoc, (isPullback_pointedObjects C).w, ← Category.assoc,
          ← Category.assoc, hs, Category.assoc, finalVertexPoint_ι, SSet.comp_const]
      have h₁ : (s.fst ≫ pullback.fst _ _ ≫ (pointedObjects C).ι) ≫ arrowEndpoint C 1 =
          SSet.const z := by
        rw [Category.assoc, Category.assoc]
        refine (congrArg (s.fst ≫ ·) pullback.condition).trans ?_
        rw [SSet.comp_const, SSet.comp_const]
      refine Eq.trans ?_ (SSet.comp_const _ _).symm
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, arrowEndpoints, lift_fst, h₀]
        rfl
      · rw [Category.assoc, arrowEndpoints, lift_snd, h₁]
        rfl
    · intro s
      apply pullback.hom_ext
      · apply (cancel_mono (pointedObjects C).ι).1
        refine Eq.trans (congrArg (· ≫ (pointedObjects C).ι)
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hcj))) ?_
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hj).trans ?_)
        exact (pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · intro s
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · intro s m h₁ h₂
      apply pullback.hom_ext
      · rw [pullback.lift_fst, ← h₁, Category.assoc, ← Category.assoc c, hcj, hj]
        rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨c, ?_, by rw [← Category.assoc, hcj, hj]⟩
  rw [← hpb.isoPullback_hom_fst]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    hc.categoricalEquivalences

end HigherToposTheory
