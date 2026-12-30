module

import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.EtaleColimitEdgeDetection
import HigherToposTheory.Chapter6.EtaleSliceFunctor
import HigherToposTheory.Chapter6.SliceTopoi
import all Examples.EtaleToposSubcategory

/-!
# Examples for `HigherToposTheory.Chapter6.EtaleColimitEdgeDetection`

Discriminating moving witnesses and negative controls for
`HigherToposTheory.Chapter6.EtaleColimitEdgeDetection` (Assertion `(*)` of HTT Theorem 6.3.5.13
and unconditional HTT Proposition 6.3.5.14 for `etaleSliceFunctor`), using narrow imports only:

1. **Unconditional `RTop^ét` ↔ `LTop^ét` edge transport (`edge_mem_lTopEt_of_opEdgeMap_rTopEt`,
   `edge_mem_rTopEt_of_opEdgeMap_rTopOpToLTop`, `edge_mem_rTopEt_of_areHomotopic`):**
   exercised on the non-equivalence étale slice projection `𝒮_{/twoPoints} ⟶ 𝒮`.
2. **Negative non-étale dual-edge control:** using
   `Examples.EtaleToposSubcategory.exists_notMem_rTopEt`, applies
   `edge_mem_rTopEt_of_opEdgeMap_rTopOpToLTop` contrapositively to prove that the `LTop` dual
   `opEdgeMap eBad ≫ rTopOpToLTop` of a non-étale geometric morphism does NOT lie in
   `EtaleSliceFunctor.lTopEt`, and via `edge_mem_rTopEt_of_areHomotopic` that no edge homotopic
   to `eBad` lies in `rTopEt`.
3. **Unconditional HTT Proposition 6.3.5.14 on a non-constant moving diagram
   (`exists_limitDiagram_sliceBaseOp`, `isLimitDiagram_etaleSliceFunctor_comp_inclusion`):**
   lifts the non-constant point-inclusion edge
   `twoPointsFalseEdge : onePointSpacesVertex ⟶ twoPointsSpace` in `spaces.{u}` to a moving
   `Δ[1]ᵒᵖ`-diagram in `(sliceBase spaces.{u})ᵒᵖ`, forms its limit cone, and proves that
   `etaleSliceFunctor isInfinityTopos_spaces ≫ etaleUndercategoryInclusion isInfinityTopos_spaces`
   preserves this limit cone in `LTop_{𝒮/}`.
4. **Conditional reduced capstone assembly:** parameterized explicitly by the three open upstream
   hypotheses `(inp : EtaleSheafInputs.{u})`, `(hGpd : EtaleGroupoidRealizationEtale.{u})`, and
   `(hFF : EtaleSliceFullFaithfulnessHypothesis.{u})`, exercises
   `categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful`,
   `etaleColimitEdgeDetection_of_etaleSliceFullFaithfulness`,
   `admitsSmallColimits_rTopEt_of_etaleSliceFullFaithfulness`,
   `preservesSmallColimits_rTopEt_ι_of_etaleSliceFullFaithfulness`,
   `colimitLeg_mem_rTopEt_of_etaleSliceFullFaithfulness`, and
   `etaleSmallColimits_and_remark_6_3_5_2_c_of_etaleSliceFullFaithfulness`.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.EtaleColimitEdgeDetection
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.EtaleSmallColimitsAssembly
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.EtaleColimitEdgeDetection

noncomputable section

private theorem small_stdSimplex_one :
    FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 2}) := by
  intro d
  let : Finite ((Δ[1] : SSet.{u + 2}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

/-! ### 1. Unconditional `RTop^ét` ↔ `LTop^ét` transport on a non-equivalence étale edge -/

/-- The non-equivalence étale slice projection `𝒮_{/twoPoints} ⟶ 𝒮` transports into
`EtaleSliceFunctor.lTopEt` via `edge_mem_lTopEt_of_opEdgeMap_rTopEt`, transports back into
`rTopEt` via `edge_mem_rTopEt_of_opEdgeMap_rTopOpToLTop`, and transfers étaleness to every
homotopic edge in `RTop` via `edge_mem_rTopEt_of_areHomotopic`. -/
theorem etale_slice_edge_transport_roundtrip :
    ∃ e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}),
      ¬ IsIso (homMk (Edge.mk' (SSet.yonedaEquiv e))) ∧
      SSet.yonedaEquiv (opEdgeMap e ≫ rTopOpToLTop.{u}) ∈
        EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌) ∧
      SSet.yonedaEquiv e ∈ rTopEt.{u}.obj (op ⦋1⦌) ∧
      (∀ a : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}),
        AreHomotopic a e → SSet.yonedaEquiv a ∈ rTopEt.{u}.obj (op ⦋1⦌)) := by
  obtain ⟨eSub, hNotIso⟩ := HigherToposTheory.Examples.EtaleToposSubcategory.exists_not_isIso_rTopEt.{u}
  let e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) := SSet.yonedaEquiv.symm eSub.1
  have heMem : SSet.yonedaEquiv e ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
    rw [Equiv.apply_symm_apply]
    exact eSub.2
  have hNotIsoRTop : ¬ IsIso (homMk (Edge.mk' (SSet.yonedaEquiv e))) := by
    intro hIso
    apply hNotIso
    have hEq : SSet.yonedaEquiv e = eSub.1 := Equiv.apply_symm_apply _ _
    have hIso' : IsIso (homMk (Edge.mk' eSub.1)) := hEq ▸ hIso
    exact (isIso_homMk_rTopEt_iff (Edge.mk' eSub)).2 hIso'
  have hLTop : SSet.yonedaEquiv (opEdgeMap e ≫ rTopOpToLTop.{u}) ∈
      EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌) :=
    edge_mem_lTopEt_of_opEdgeMap_rTopEt heMem
  have hBack : SSet.yonedaEquiv e ∈ rTopEt.{u}.obj (op ⦋1⦌) :=
    edge_mem_rTopEt_of_opEdgeMap_rTopOpToLTop hLTop
  exact ⟨e, hNotIsoRTop, hLTop, hBack, fun a ha ↦ edge_mem_rTopEt_of_areHomotopic ha hBack⟩

/-! ### 2. Negative control: non-étale morphism dual lies outside `EtaleSliceFunctor.lTopEt` -/

/-- Negative control via `edge_mem_rTopEt_of_opEdgeMap_rTopOpToLTop` and
`edge_mem_rTopEt_of_areHomotopic`: the non-étale geometric morphism from
`Examples.EtaleToposSubcategory.exists_notMem_rTopEt` has its `LTop` dual strictly outside
`EtaleSliceFunctor.lTopEt`, and no edge homotopic to it lies in `rTopEt`. -/
theorem exists_nonEtale_edge_dual_notMem_lTopEt :
    ∃ eBad : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}),
      SSet.yonedaEquiv (opEdgeMap eBad ≫ rTopOpToLTop.{u}) ∉
        EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌) ∧
      (∀ a : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}),
        AreHomotopic eBad a → SSet.yonedaEquiv a ∉ rTopEt.{u}.obj (op ⦋1⦌)) := by
  obtain ⟨s, hs⟩ := HigherToposTheory.Examples.EtaleToposSubcategory.exists_notMem_rTopEt.{u}
  let eBad : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) := SSet.yonedaEquiv.symm s
  have heNotMem : SSet.yonedaEquiv eBad ∉ rTopEt.{u}.obj (op ⦋1⦌) := by
    rw [Equiv.apply_symm_apply]
    exact hs
  exact ⟨eBad,
    fun hL ↦ heNotMem (edge_mem_rTopEt_of_opEdgeMap_rTopOpToLTop hL),
    fun a ha hMem ↦ heNotMem (edge_mem_rTopEt_of_areHomotopic ha hMem)⟩

/-! ### 3. Unconditional HTT Proposition 6.3.5.14 on a moving `Δ[1]ᵒᵖ`-diagram in `(sliceBase 𝒮)ᵒᵖ` -/

/-- Unconditional moving witness for `exists_limitDiagram_sliceBaseOp` and
`isLimitDiagram_etaleSliceFunctor_comp_inclusion` (HTT Proposition 6.3.5.14): lift the
non-constant point-inclusion edge `twoPointsFalseEdge : 1 ⟶ twoPoints` in `spaces.{u}` to a
`Δ[1]ᵒᵖ`-diagram `d` in `(sliceBase spaces.{u})ᵒᵖ`, form its limit cone `c`, and verify that
`etaleSliceFunctor isInfinityTopos_spaces ≫ etaleUndercategoryInclusion isInfinityTopos_spaces`
preserves `c` in `LTop_{𝒮/}`. -/
theorem etaleSliceFunctor_preserves_twoPointsFalseEdge_limit :
    let d : (Δ[1] : SSet.{u + 2}).op ⟶ (sliceBase spaces.{u}).op :=
      opFunctor.map (SSet.yonedaEquiv.symm (ULift.up twoPointsFalseEdge.{u}.edge))
    ∃ c : simplicialJoin (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2}).op ⟶
        (sliceBase spaces.{u}).op,
      simplicialJoinInr (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2}).op ≫ c = d ∧
      IsLimitDiagram c ∧
      IsLimitDiagram (c ≫ etaleSliceFunctor isInfinityTopos_spaces.{u} ≫
        etaleUndercategoryInclusion isInfinityTopos_spaces.{u}) := by
  intro d
  have : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 2}) := small_stdSimplex_one.{u}
  obtain ⟨c, hcBase, hcLim⟩ := exists_limitDiagram_sliceBaseOp isInfinityTopos_spaces.{u} d
  exact ⟨c, hcBase, hcLim,
    isLimitDiagram_etaleSliceFunctor_comp_inclusion isInfinityTopos_spaces.{u} c hcLim⟩

/-! ### 4. Conditional reduced capstone assembly (explicit upstream hypotheses) -/

/-- Exercising `categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful`,
`etaleColimitEdgeDetection_of_etaleSliceFullFaithfulness`, and
`etaleSmallColimits_and_remark_6_3_5_2_c_of_etaleSliceFullFaithfulness` explicitly parameterized
by `(inp, hGpd, hFF)` on `spaces.{u}` and on the moving étale slice edge `𝒮_{/twoPoints} ⟶ 𝒮`. -/
theorem conditional_reduced_capstone_on_spaces
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    (hFF : EtaleSliceFullFaithfulnessHypothesis.{u}) :
    SSet.categoricalEquivalences (etaleSliceFunctor isInfinityTopos_spaces.{u}) ∧
    EtaleColimitEdgeDetection.{u} (Δ[1] : SSet.{u + 2}) ∧
    PresheafAmbient.AdmitsSmallColimits.{u, u + 2} (rTopEt.{u} : SSet.{u + 2}) ∧
    PresheafAmbient.PreservesSmallColimits.{u, u + 2} rTopEt.{u}.ι := by
  have : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 2}) := small_stdSimplex_one.{u}
  obtain ⟨hAdm, hPres, -⟩ :=
    etaleSmallColimits_and_remark_6_3_5_2_c_of_etaleSliceFullFaithfulness inp hGpd hFF
  exact ⟨categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful
      isInfinityTopos_spaces.{u} (hFF isInfinityTopos_spaces.{u}),
    etaleColimitEdgeDetection_of_etaleSliceFullFaithfulness hFF (Δ[1] : SSet.{u + 2}),
    hAdm, hPres⟩

end

end HigherToposTheory.Examples.EtaleColimitEdgeDetection
