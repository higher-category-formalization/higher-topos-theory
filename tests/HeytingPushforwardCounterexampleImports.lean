module

import HigherToposTheory.Chapter7.HeytingPushforwardCounterexample

/-!
Narrow-import regression test for
`HigherToposTheory.Chapter7.HeytingPushforwardCounterexample` (refutation of the non-spectral
printed statement of HTT Corollary `7.2.4.15`, Hub `#3856` / `#4224`).
-/

open CategoryTheory Opposite SSet TopologicalSpace HigherToposTheory
open HigherToposTheory.HeytingPushforwardCounterexample

universe u

section NarrowImportChecks

/-- Multi-step derivation 1: combining open-cover sheaf preservation of `IsHeytingKanSheaf` along
`badMap`, the `k = -1` strong connectivity theorem, the `k = 0` counterexample theorem, and the
four-way equivalence `isStronglyConnective_tfae` (HTT Theorem `7.2.4.14`), the non-spectral direct
image `pushforwardSheaf continuous_badMap counterexampleStack` satisfies absolute global vanishing
at `k = -1` while failing both relative and absolute global vanishing at `k = 0`. -/
example :
    SatisfiesGlobalVanishingAbs
      (pushforwardSheaf continuous_badMap counterexampleStack.{u}) (-1) ∧
    ¬ SatisfiesGlobalVanishingRel
      (pushforwardSheaf continuous_badMap counterexampleStack.{u}) 0 ∧
    ¬ SatisfiesGlobalVanishingAbs
      (pushforwardSheaf continuous_badMap counterexampleStack.{u}) 0 := by
  have : IsHeytingSpace CounterexampleTarget.{u} := isHeytingSpace_target
  have hHeyt := isHeytingKanSheaf_pushforward_counterexampleStack.{u}
  have hTfaeNeg := isStronglyConnective_tfae hasHeytingDimLE_target_one hHeyt (-1)
  have hTfaeZero := isStronglyConnective_tfae hasHeytingDimLE_target_one hHeyt 0
  have hStrongNeg := isStronglyConnective_pushforward_counterexampleStack_neg_one.{u}
  have hNotZero := not_isStronglyConnective_pushforward_counterexampleStack.{u}
  exact ⟨(hTfaeNeg.out 3 2).mp hStrongNeg,
    fun hRel ↦ hNotZero ((hTfaeZero.out 1 3).mp hRel),
    fun hAbs ↦ hNotZero ((hTfaeZero.out 2 3).mp hAbs)⟩

/-- Multi-step derivation 2: for every countable-ordinal index `α : OmegaOneIndex.{u}`, the slice
open `W_α = [0, α] × {openPt} ≤ badPreimageOpen` is nonempty and carries an explicit augmentation-`1`
tail section `Finsupp.single α 1`, yet no global torsor trivialization
`TorsorHom (trivial _ badPreimageOpen) tailTorsor` exists whose associated global tail section
restricts to it. -/
example (α : OmegaOneIndex.{u}) :
    ∃ (Wα : Opens CounterexampleSource.{u}) (hWα : Wα ≤ badPreimageOpen.{u})
      (_ : Nonempty Wα) (sα : TailSection Wα 1),
      ¬ ∃ φ : TorsorHom (TorsorObj.trivial tailSubgroup.{u} badPreimageOpen.{u}) tailTorsor.{u},
          ∀ x : Wα, (homTrivialTailTorsorEquivSection φ).toFun ⟨x.1, hWα x.2⟩ = sα.toFun x := by
  let Wα : Opens CounterexampleSource.{u} :=
    ⟨(omegaOneHomeo.symm ⁻¹' (Subtype.val ⁻¹' Set.Iic (indexOrd α))) ×ˢ
        ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{u}),
      ((SuccOrder.isOpen_Iic.preimage continuous_subtype_val).preimage
        omegaOneHomeo.symm.continuous).prod
        SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.2.2.1⟩
  have hWα : Wα ≤ badPreimageOpen.{u} := by
    intro x hx
    rw [mem_badPreimageOpen_iff]
    exact ⟨lt_of_le_of_lt hx.1 (indexOrd_lt_omega_one α), hx.2⟩
  have hPt : (indexToInterval α, SierpinskiTwo.openPt) ∈ Wα := by
    refine ⟨?_, rfl⟩
    change (omegaOneHomeo.symm (indexToInterval α)).1 ≤ indexOrd α
    simp [indexToInterval]
  let sα : TailSection Wα 1 :=
    { toFun := fun _ ↦ Finsupp.single α 1
      isLocallyConstant := fun _ ↦ ⟨Set.univ, isOpen_univ, trivial, fun _ _ ↦ rfl⟩
      tail := fun x γ hγ ↦ by
        have hEq := Finset.mem_singleton.mp (Finsupp.support_single_subset hγ)
        subst hEq
        exact x.2.1
      aug_eq := fun _ ↦ aug_single α }
  refine ⟨Wα, hWα, ⟨⟨(indexToInterval α, SierpinskiTwo.openPt), hPt⟩⟩, sα, ?_⟩
  rintro ⟨φ, _⟩
  exact isEmpty_global_tailSection_one.false (homTrivialTailTorsorEquivSection φ)

def exportedDeclarations : List Lean.Name := [
  ``HigherToposTheory.HeytingPushforwardCounterexample.t0Space_sierpinskiTwo,
  ``HigherToposTheory.HeytingPushforwardCounterexample.openPt_specializes_closedPt,
  ``HigherToposTheory.HeytingPushforwardCounterexample.cSlice,
  ``HigherToposTheory.HeytingPushforwardCounterexample.gSlice,
  ``HigherToposTheory.HeytingPushforwardCounterexample.pairOpen,
  ``HigherToposTheory.HeytingPushforwardCounterexample.slices_subset,
  ``HigherToposTheory.HeytingPushforwardCounterexample.open_eq_pair,
  ``HigherToposTheory.HeytingPushforwardCounterexample.classify_compact_open,
  ``HigherToposTheory.HeytingPushforwardCounterexample.closure_pair,
  ``HigherToposTheory.HeytingPushforwardCounterexample.frontier_pair,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isHeytingSpace_prod_sierpinskiTwo,
  ``HigherToposTheory.HeytingPushforwardCounterexample.hasHeytingDimLE_prod_sierpinskiTwo_one,
  ``HigherToposTheory.HeytingPushforwardCounterexample.no_generic_in_closed_T1,
  ``HigherToposTheory.HeytingPushforwardCounterexample.sierpinskiSliceMap,
  ``HigherToposTheory.HeytingPushforwardCounterexample.sierpinskiSliceMap_preimage_openPt,
  ``HigherToposTheory.HeytingPushforwardCounterexample.continuous_sierpinskiSliceMap,
  ``HigherToposTheory.HeytingPushforwardCounterexample.not_isSpectralMap_sierpinskiSliceMap,
  ``HigherToposTheory.HeytingPushforwardCounterexample.cocompactClosed_image_dim_sierpinskiSliceMap,
  ``HigherToposTheory.HeytingPushforwardCounterexample.OmegaOneIndex,
  ``HigherToposTheory.HeytingPushforwardCounterexample.omegaOneIntervalTop,
  ``HigherToposTheory.HeytingPushforwardCounterexample.OmegaOneInterval,
  ``HigherToposTheory.HeytingPushforwardCounterexample.omegaOneHomeo,
  ``HigherToposTheory.HeytingPushforwardCounterexample.CounterexampleSource,
  ``HigherToposTheory.HeytingPushforwardCounterexample.CounterexampleTarget,
  ``HigherToposTheory.HeytingPushforwardCounterexample.countableOrdinalsSet,
  ``HigherToposTheory.HeytingPushforwardCounterexample.badMap,
  ``HigherToposTheory.HeytingPushforwardCounterexample.compactSpace_omegaOneInterval,
  ``HigherToposTheory.HeytingPushforwardCounterexample.t2Space_omegaOneInterval,
  ``HigherToposTheory.HeytingPushforwardCounterexample.clopen_basis_omegaOneInterval,
  ``HigherToposTheory.HeytingPushforwardCounterexample.indexOrd,
  ``HigherToposTheory.HeytingPushforwardCounterexample.indexOrd_lt_omega_one,
  ``HigherToposTheory.HeytingPushforwardCounterexample.escapesFinite_omegaOneIndex,
  ``HigherToposTheory.HeytingPushforwardCounterexample.indexToInterval,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isOpen_countableOrdinalsSet,
  ``HigherToposTheory.HeytingPushforwardCounterexample.not_isCompact_countableOrdinalsSet,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isHeytingSpace_source,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isHeytingSpace_target,
  ``HigherToposTheory.HeytingPushforwardCounterexample.hasHeytingDimLE_source_one,
  ``HigherToposTheory.HeytingPushforwardCounterexample.hasHeytingDimLE_target_one,
  ``HigherToposTheory.HeytingPushforwardCounterexample.continuous_badMap,
  ``HigherToposTheory.HeytingPushforwardCounterexample.not_isSpectralMap_badMap,
  ``HigherToposTheory.HeytingPushforwardCounterexample.cocompactClosed_image_dim_badMap,
  ``HigherToposTheory.HeytingPushforwardCounterexample.CoeffGroup,
  ``HigherToposTheory.HeytingPushforwardCounterexample.aug,
  ``HigherToposTheory.HeytingPushforwardCounterexample.aug_zero,
  ``HigherToposTheory.HeytingPushforwardCounterexample.aug_single,
  ``HigherToposTheory.HeytingPushforwardCounterexample.aug_add,
  ``HigherToposTheory.HeytingPushforwardCounterexample.aug_neg,
  ``HigherToposTheory.HeytingPushforwardCounterexample.aug_sub,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TailAt,
  ``HigherToposTheory.HeytingPushforwardCounterexample.tailAt_zero,
  ``HigherToposTheory.HeytingPushforwardCounterexample.tailAt_add,
  ``HigherToposTheory.HeytingPushforwardCounterexample.tailAt_neg,
  ``HigherToposTheory.HeytingPushforwardCounterexample.tailAt_sub,
  ``HigherToposTheory.HeytingPushforwardCounterexample.tailSubgroup,
  ``HigherToposTheory.HeytingPushforwardCounterexample.genericSingletonOpen,
  ``HigherToposTheory.HeytingPushforwardCounterexample.badPreimageOpen,
  ``HigherToposTheory.HeytingPushforwardCounterexample.mem_badPreimageOpen_iff,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TailSection,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isEmpty_global_tailSection_one,
  ``HigherToposTheory.HeytingPushforwardCounterexample.mem_inf₂,
  ``HigherToposTheory.HeytingPushforwardCounterexample.mem_inf₃,
  ``HigherToposTheory.HeytingPushforwardCounterexample.LocalCoeffSec,
  ``HigherToposTheory.HeytingPushforwardCounterexample.LocalCoeffSec.ext,
  ``HigherToposTheory.HeytingPushforwardCounterexample.LocalCoeffSec.zero,
  ``HigherToposTheory.HeytingPushforwardCounterexample.LocalCoeffSec.add,
  ``HigherToposTheory.HeytingPushforwardCounterexample.LocalCoeffSec.neg,
  ``HigherToposTheory.HeytingPushforwardCounterexample.LocalCoeffSec.res,
  ``HigherToposTheory.HeytingPushforwardCounterexample.LocalCoeffSec.existsUnique_glue,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorObj,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorObj.cocycle_self,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorObj.res,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorObj.trivial,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorHom,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorHom.ext,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorHom.id,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorHom.comp,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorHom.comp_apply,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorHom.inv,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorHom.res,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorHom.id_comp,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorHom.comp_id,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorHom.comp_assoc,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorHom.inv_comp,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorHom.comp_inv,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorHom.res_comp,
  ``HigherToposTheory.HeytingPushforwardCounterexample.TorsorHom.localTrivialization,
  ``HigherToposTheory.HeytingPushforwardCounterexample.torsorGroupoid,
  ``HigherToposTheory.HeytingPushforwardCounterexample.torsorResFunctor,
  ``HigherToposTheory.HeytingPushforwardCounterexample.torsorStackFunctor,
  ``HigherToposTheory.HeytingPushforwardCounterexample.classifyingStack,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isGroupoid_torsorStackFunctor_obj,
  ``HigherToposTheory.HeytingPushforwardCounterexample.kanComplex_classifyingStack,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isSimplicialPresheafSheaf_classifyingStack,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isSheaf_classifyingStack,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isHeytingKanSheaf_classifyingStack,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isSheaf_pushforwardSheaf_of_continuous,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isSimplicialPresheafSheaf_pushforwardSheaf_of_continuous,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isHeytingKanSheaf_pushforwardSheaf_of_isSheaf,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isStronglyConnective_classifyingStack_zero,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isStronglyConnective_neg_one_of_dim_one,
  ``HigherToposTheory.HeytingPushforwardCounterexample.counterexampleStack,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isSimplicialPresheafSheaf_counterexampleStack,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isSheaf_counterexampleStack,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isHeytingKanSheaf_counterexampleStack,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isStronglyConnective_counterexampleStack,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isSimplicialPresheafSheaf_pushforward_counterexampleStack,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isSheaf_pushforward_counterexampleStack,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isHeytingKanSheaf_pushforward_counterexampleStack,
  ``HigherToposTheory.HeytingPushforwardCounterexample.tailTorsor,
  ``HigherToposTheory.HeytingPushforwardCounterexample.homTrivialTailTorsorEquivSection,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isEmpty_hom_trivial_tailTorsor,
  ``HigherToposTheory.HeytingPushforwardCounterexample.not_isStronglyConnective_pushforward_counterexampleStack,
  ``HigherToposTheory.HeytingPushforwardCounterexample.isStronglyConnective_pushforward_counterexampleStack_neg_one,
  ``HigherToposTheory.not_forall_pushforwardSheaf_isStronglyConnective_of_continuous]

end NarrowImportChecks
