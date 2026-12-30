module

import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter6.SpacesVsSetSheaves
import HigherToposTheory.Chapter7.LocallyFiniteSupportHomotopyEquivalence
import HigherToposTheory.Chapter7.RealizedCoveringNerve
import HigherToposTheory.Chapter7.SequentialDirectLimitParacompact
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Examples and Negative Control for HTT Remark 7.1.5.3

This file exercises the exported theorems of
`HigherToposTheory.Chapter7.LocallyFiniteSupportHomotopyEquivalence` on concrete Book objects:

1. **Non-Kan `Map^0` strictly inside `Map` (`X = Y = *`, `V = Fin 3`, `F(*) ≅ Λ[2, 1]`)**:
   - Constructs the explicit unbuffered concatenation `1`-simplex `unbufferedPath` traversing
     edge `01` on `[0, 1/2]` and edge `12` on `[1/2, 1]` (following `@Yonoha`'s point-case path
     construction in Hub `#3548#issuecomment-7947879350`,
     <https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3548#issuecomment-7947879350>).
   - Proves `unbufferedPath ∉ Map^0_1`, so `Map^0 < Map` strictly and `halfMaxRetraction` is
     non-identity on `unbufferedPath` (specifically collapsing coordinate `0` from `1/5` to `0` at
     `t = 2/5`).
   - Invokes `hasSimplicialHomotopyInverse_locallyFiniteSliceMappingSpace_ι`,
     `simplicialGeometricWeakEquivalences_locallyFiniteSliceMappingSpace_ι`,
     `hasSimplicialHomotopyInverse_of_printedStraightLineClosed_paracompactOpens`,
     `simplicialGeometricWeakEquivalences_of_printedStraightLineClosed_paracompactOpens`, and
     `hasSimplicialHomotopyInverse_locallyFiniteMapSubcomplex_ι`.

2. **Non-constant open-cover support datum over `Y = I`**:
   - On the unit interval `Y = I` with `p = 𝟙 I`, `V = Fin 2`, and non-constant support opens
     `U({0}) = [0, 3/4)`, `U({1}) = (1/4, 1]`, `U({0, 1}) = (1/4, 3/4)`, invokes
     `hasSimplicialHomotopyInverse_of_printedStraightLineClosed_paracompactOpens` and
     `simplicialGeometricWeakEquivalences_of_printedStraightLineClosed_paracompactOpens`.

3. **Negative control (straight-line closure on `M¹` cannot be dropped)**:
   - On `Λ[2, 1]`, lets `badIntermediate := Map^0 ⊔ ofSimplex unbufferedPath`.
   - Constructs a simplicial classifying map `badClassifier : badIntermediate ⟶ B(ZMod 2)`
     vanishing on `Map^0` and sending `unbufferedPath` to `1 : ZMod 2`.
   - Proves that **neither** inclusion `Map^0 ↪ badIntermediate` **nor**
     `badIntermediate ↪ Map` is a weak homotopy equivalence (or simplicial homotopy equivalence),
     and hence `badIntermediate` fails both `IsStraightLineClosed` and
     `IsPrintedStraightLineClosed`.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open TopologicalSpace Convexity HigherToposTheory.BaseChangeRealization
open HigherToposTheory.LocallyFiniteSupportHomotopyEquivalence
open HigherToposTheory.SpacesOverBaseModel
open LeanFormalizations.Quasicategories
open scoped Simplicial unitInterval

namespace HigherToposTheory.Examples.LocallyFiniteSupportHomotopyEquivalence

noncomputable section

private theorem kanComplex_of_iso {A B : SSet.{0}} (e : A ≅ B) [A.KanComplex] : B.KanComplex := by
  apply SSet.KanComplex.iff.2
  intro n i f hf
  have hg : SSet.horn.IsCompatible (fun j hj ↦ f j hj ≫ e.inv) := by
    obtain ⟨h, hh⟩ := hf.exists_desc
    simpa only [← Category.assoc, hh] using SSet.horn.IsCompatible.of_hom (h ≫ e.inv)
  obtain ⟨g, hgf⟩ := SSet.KanComplex.iff.1 inferInstance (fun j hj ↦ f j hj ≫ e.inv) hg
  refine ⟨g ≫ e.hom, fun j hj ↦ ?_⟩
  rw [← Category.assoc, hgf j hj, Category.assoc, e.inv_hom_id, Category.comp_id]

/-! ### Part 1: Non-Kan `Map^0 ⊊ Map` on `X = Y = *`, `V = Fin 3`, `F(*) ≅ Λ[2, 1]` -/

private abbrev pt : TopCat.{0} := TopCat.of PUnit.{1}

private abbrev ptOver : Over pt := Over.mk (𝟙 pt)

private abbrev topPt : paracompactOpens pt := ⟨⊤, univ_mem_paracompactOpenBasis⟩

private abbrev botPt : paracompactOpens pt := ⟨⊥, empty_mem_paracompactOpenBasis⟩

private def hornSupport : Finset (Fin 3) → paracompactOpens pt :=
  fun V₀ ↦ if (0 : Fin 3) ∈ V₀ ∧ (2 : Fin 3) ∈ V₀ then botPt else topPt

private theorem hornSupport_anti {V₀ V₁ : Finset (Fin 3)} (h : V₀ ⊆ V₁) :
    hornSupport V₁ ≤ hornSupport V₀ := by
  dsimp only [hornSupport]
  by_cases h1 : (0 : Fin 3) ∈ V₁ ∧ (2 : Fin 3) ∈ V₁ <;>
    by_cases h0 : (0 : Fin 3) ∈ V₀ ∧ (2 : Fin 3) ∈ V₀
  · simp [h1, h0]
  · simp only [h1, h0, ↓reduceIte]; exact show (⊥ : Opens pt) ≤ ⊤ from bot_le
  · exfalso; exact h1 ⟨h h0.1, h h0.2⟩
  · simp [h1, h0]

private abbrev hornPresheaf : (paracompactOpens pt)ᵒᵖ ⥤ SSet.{0} :=
  cellularPresheafOfSupport hornSupport hornSupport_anti

private abbrev hornIncl :=
  cellularPresheafOfSupport_ι hornSupport hornSupport_anti

private abbrev hornMapFull : SSet.{0} :=
  sliceMappingSpace ptOver (RelativeRealization.obj hornPresheaf)

private abbrev hornMap0 : hornMapFull.Subcomplex :=
  locallyFiniteSliceMappingSpace hornSupport hornSupport_anti ptOver

/-- The `1`-simplex `0 → 1` in `hornPresheaf(topPt)`. -/
private def cellEdge01 : (hornPresheaf.obj (op topPt)) _⦋1⦌ :=
  let s : (orderedSimplex (Fin 3)) _⦋1⦌ :=
    (orderedSimplexEquiv ⦋1⦌).symm ⟨fun i ↦ if i = 0 then (0 : Fin 3) else 1, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | decide | exact absurd hij (by decide)⟩
  ⟨s, by
    change topPt ≤ hornSupport (orderedSimplexVertices s)
    dsimp only [hornSupport]
    have h2 : ¬ ((0 : Fin 3) ∈ orderedSimplexVertices s ∧ (2 : Fin 3) ∈ orderedSimplexVertices s) := by
      rintro ⟨_, h2⟩
      simp only [s, orderedSimplexVertices, Finset.mem_image, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply] at h2
      obtain ⟨i, hi⟩ := h2
      fin_cases i <;> exact absurd hi (by decide)
    simp [h2]⟩

/-- The `1`-simplex `1 → 2` in `hornPresheaf(topPt)`. -/
private def cellEdge12 : (hornPresheaf.obj (op topPt)) _⦋1⦌ :=
  let s : (orderedSimplex (Fin 3)) _⦋1⦌ :=
    (orderedSimplexEquiv ⦋1⦌).symm ⟨fun i ↦ if i = 0 then (1 : Fin 3) else 2, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | decide | exact absurd hij (by decide)⟩
  ⟨s, by
    change topPt ≤ hornSupport (orderedSimplexVertices s)
    dsimp only [hornSupport]
    have h0 : ¬ ((0 : Fin 3) ∈ orderedSimplexVertices s ∧ (2 : Fin 3) ∈ orderedSimplexVertices s) := by
      rintro ⟨h0, _⟩
      simp only [s, orderedSimplexVertices, Finset.mem_image, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply] at h0
      obtain ⟨i, hi⟩ := h0
      fin_cases i <;> exact absurd hi (by decide)
    simp [h0]⟩

/-- Helper to build a point of `StdSimplex ℝ (Fin 2)` from `t ∈ [0, 1]`. -/
private def simplex2OfReal (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ if i = 0 then 1 - t else t)
  nonneg i := by fin_cases i <;> simp <;> linarith
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    change (1 - t) + t = 1
    ring

private theorem simplex2OfReal_weights_zero (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (simplex2OfReal t ht0 ht1).weights 0 = 1 - t := rfl

private theorem simplex2OfReal_weights_one (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (simplex2OfReal t ht0 ht1).weights 1 = t := rfl

private theorem relWeights_cellEdge01 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (v : Fin 3) :
    (relWeights hornIncl
      (RelativeRealization.ι hornPresheaf topPt ⦋1⦌ cellEdge01
        (⟨PUnit.unit, trivial⟩, simplex2OfReal t ht0 ht1))).weights v =
      if v = 0 then 1 - t else if v = 1 then t else 0 := by
  rw [relWeights_ι]
  change ((simplex2OfReal t ht0 ht1).map (cellVertices hornIncl cellEdge01)).weights v = _
  rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (by intro _; simp), Fin.sum_univ_two]
  have hv0 : cellVertices hornIncl cellEdge01 0 = 0 := rfl
  have hv1 : cellVertices hornIncl cellEdge01 1 = 1 := rfl
  rw [hv0, hv1, simplex2OfReal_weights_zero, simplex2OfReal_weights_one]
  fin_cases v <;> simp

private theorem relWeights_cellEdge12 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (v : Fin 3) :
    (relWeights hornIncl
      (RelativeRealization.ι hornPresheaf topPt ⦋1⦌ cellEdge12
        (⟨PUnit.unit, trivial⟩, simplex2OfReal t ht0 ht1))).weights v =
      if v = 1 then 1 - t else if v = 2 then t else 0 := by
  rw [relWeights_ι]
  change ((simplex2OfReal t ht0 ht1).map (cellVertices hornIncl cellEdge12)).weights v = _
  rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (by intro _; simp), Fin.sum_univ_two]
  have hv0 : cellVertices hornIncl cellEdge12 0 = 1 := rfl
  have hv1 : cellVertices hornIncl cellEdge12 1 = 2 := rfl
  rw [hv0, hv1, simplex2OfReal_weights_zero, simplex2OfReal_weights_one]
  fin_cases v <;> simp

/-- The unbuffered concatenation path `γ ∈ Map_1` traversing edge `01` on `t ∈ [0, 1/2]` and
edge `12` on `t ∈ [1/2, 1]` (following `@Yonoha`'s point-case path in Hub
`#3548#issuecomment-7947879350`). -/
private def unbufferedPath : hornMapFull _⦋1⦌ := by
  let leftHalf : C(pt × StdSimplex ℝ (Fin 2), RelativeRealization.Space hornPresheaf) :=
    (RelativeRealization.ι hornPresheaf topPt ⦋1⦌ cellEdge01).comp
      ⟨fun z ↦ (⟨PUnit.unit, trivial⟩,
          simplex2OfReal (min (2 * z.2.weights 1) 1)
            (le_min (by have : (0 : ℝ) ≤ z.2.weights 1 := z.2.nonneg 1; linarith) zero_le_one)
            (min_le_right _ _)),
        continuous_const.prodMk (by
          rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff]
          apply continuous_pi; intro i
          have h1 : Continuous (fun z : pt × StdSimplex ℝ (Fin 2) ↦ min (2 * z.2.weights 1) 1) :=
            (continuous_const.mul ((StdSimplex.continuous_weights_apply ℝ 1).comp continuous_snd)).min
              continuous_const
          fin_cases i
          · exact continuous_const.sub h1
          · exact h1)⟩
  let rightHalf : C(pt × StdSimplex ℝ (Fin 2), RelativeRealization.Space hornPresheaf) :=
    (RelativeRealization.ι hornPresheaf topPt ⦋1⦌ cellEdge12).comp
      ⟨fun z ↦ (⟨PUnit.unit, trivial⟩,
          simplex2OfReal (max (2 * z.2.weights 1 - 1) 0)
            (le_max_right _ _)
            (max_le (by
              have htot := z.2.total
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at htot
              have h0 : (0 : ℝ) ≤ z.2.weights 0 := z.2.nonneg 0
              linarith) zero_le_one)),
        continuous_const.prodMk (by
          rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff]
          apply continuous_pi; intro i
          have h1 : Continuous (fun z : pt × StdSimplex ℝ (Fin 2) ↦
              max (2 * z.2.weights 1 - 1) 0) :=
            ((continuous_const.mul
              ((StdSimplex.continuous_weights_apply ℝ 1).comp continuous_snd)).sub
              continuous_const).max continuous_const
          fin_cases i
          · exact continuous_const.sub h1
          · exact h1)⟩
  let fFun : pt × StdSimplex ℝ (Fin 2) → RelativeRealization.Space hornPresheaf :=
    fun z ↦ if z.2.weights 1 ≤ (1 / 2 : ℝ) then leftHalf z else rightHalf z
  have hfCont : Continuous fFun := by
    have : Mono hornIncl := mono_cellularPresheafOfSupport_ι hornSupport hornSupport_anti
    refine Continuous.if_le leftHalf.continuous rightHalf.continuous
      ((StdSimplex.continuous_weights_apply ℝ 1).comp continuous_snd) continuous_const ?_
    intro z hz
    apply relSpace_ext hornIncl paracompactOpens_inf_mem
    · rfl
    · apply StdSimplex.weights_inj.1; ext v
      dsimp only [leftHalf, rightHalf, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [relWeights_cellEdge01, relWeights_cellEdge12]
      have hL : min (2 * z.2.weights 1) 1 = 1 := by rw [hz]; norm_num
      have hR : max (2 * z.2.weights 1 - 1) 0 = 0 := by rw [hz]; norm_num
      rw [hL, hR]
      fin_cases v <;> norm_num
  exact ⟨⟨fFun, hfCont⟩, fun _ ↦ rfl⟩

private theorem unbufferedPath_weights (z : pt × StdSimplex ℝ (Fin 2)) (v : Fin 3) :
    (relWeights hornIncl (unbufferedPath.1 z)).weights v =
      if z.2.weights 1 ≤ (1 / 2 : ℝ) then
        (if v = 0 then 1 - 2 * z.2.weights 1 else if v = 1 then 2 * z.2.weights 1 else 0)
      else
        (if v = 1 then 2 - 2 * z.2.weights 1 else if v = 2 then 2 * z.2.weights 1 - 1 else 0) := by
  by_cases hle : z.2.weights 1 ≤ (1 / 2 : ℝ)
  · simp only [hle, ↓reduceIte]
    change (relWeights hornIncl (if z.2.weights 1 ≤ (1 / 2 : ℝ) then _ else _)).weights v = _
    simp only [hle, ↓reduceIte]
    change (relWeights hornIncl (RelativeRealization.ι hornPresheaf topPt ⦋1⦌ cellEdge01
      (⟨PUnit.unit, trivial⟩, simplex2OfReal (min (2 * z.2.weights 1) 1) _ _))).weights v = _
    rw [relWeights_cellEdge01]
    have hmin : min (2 * z.2.weights 1) 1 = 2 * z.2.weights 1 := min_eq_left (by linarith)
    rw [hmin]
  · simp only [hle, ↓reduceIte]
    change (relWeights hornIncl (if z.2.weights 1 ≤ (1 / 2 : ℝ) then _ else _)).weights v = _
    simp only [hle, ↓reduceIte]
    change (relWeights hornIncl (RelativeRealization.ι hornPresheaf topPt ⦋1⦌ cellEdge12
      (⟨PUnit.unit, trivial⟩, simplex2OfReal (max (2 * z.2.weights 1 - 1) 0) _ _))).weights v = _
    rw [relWeights_cellEdge12]
    have hmax : max (2 * z.2.weights 1 - 1) 0 = 2 * z.2.weights 1 - 1 := max_eq_left (by linarith)
    rw [hmax]
    fin_cases v
    · simp
    · simp; ring
    · simp

/-- `unbufferedPath` does NOT belong to `Map^0`: at the midpoint `t = 1/2`, both
`tsupport (w_0)` and `tsupport (w_2)` contain `((), midpoint)`, contradicting
`O_0 ∩ O_2 ⊆ π⁻¹(U({0, 2})) = ∅`. -/
private theorem unbufferedPath_notMem_hornMap0 :
    unbufferedPath ∉ hornMap0.obj (op ⦋1⦌) := by
  rintro ⟨O, _, _, hOsupp, hOinter⟩
  let mid : pt × StdSimplex ℝ (Fin 2) := (PUnit.unit, simplex2OfReal (1 / 2) (by norm_num) (by norm_num))
  have hcont : Continuous (fun t : I ↦ (PUnit.unit,
      simplex2OfReal (t : ℝ) t.2.1 t.2.2) : I → pt × StdSimplex ℝ (Fin 2)) :=
    continuous_const.prodMk (by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff]
      apply continuous_pi; intro i
      fin_cases i
      · exact continuous_const.sub continuous_subtype_val
      · exact continuous_subtype_val)
  let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmid0 : mid ∈ tsupport (fun z ↦ (relWeights hornIncl (unbufferedPath.1 z)).weights 0) := by
    rw [tsupport, mem_closure_iff]
    intro U hUopen hmidU
    have hopenI : IsOpen ((fun t : I ↦ (PUnit.unit, simplex2OfReal (t : ℝ) t.2.1 t.2.2)) ⁻¹' U) :=
      hUopen.preimage hcont
    have hmemI : halfI ∈ (fun t : I ↦ (PUnit.unit, simplex2OfReal (t : ℝ) t.2.1 t.2.2)) ⁻¹' U := hmidU
    rw [Metric.isOpen_iff] at hopenI
    obtain ⟨ε, hεpos, hball⟩ := hopenI halfI hmemI
    let δ : ℝ := min (ε / 2) (1 / 4)
    have hδpos : 0 < δ := lt_min (half_pos hεpos) (by norm_num)
    let t0 : I := ⟨1 / 2 - δ, by have : δ ≤ 1 / 4 := min_le_right _ _; linarith, by linarith⟩
    have ht0U : (PUnit.unit, simplex2OfReal (t0 : ℝ) t0.2.1 t0.2.2) ∈ U := by
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hδle : δ ≤ ε / 2 := min_le_left _ _
      change abs ((1 / 2 - δ) - 1 / 2) < ε
      rw [show (1 / 2 - δ) - 1 / 2 = -δ by ring, abs_neg, abs_of_pos hδpos]
      linarith
    refine ⟨(PUnit.unit, simplex2OfReal (t0 : ℝ) t0.2.1 t0.2.2), ht0U, ?_⟩
    change (relWeights hornIncl (unbufferedPath.1 _)).weights 0 ≠ 0
    rw [unbufferedPath_weights]
    have ht0w : (simplex2OfReal (t0 : ℝ) t0.2.1 t0.2.2).weights 1 = 1 / 2 - δ := rfl
    rw [ht0w]
    simp only [show 1 / 2 - δ ≤ 1 / 2 by linarith, ↓reduceIte]
    linarith
  have hmid2 : mid ∈ tsupport (fun z ↦ (relWeights hornIncl (unbufferedPath.1 z)).weights 2) := by
    rw [tsupport, mem_closure_iff]
    intro U hUopen hmidU
    have hopenI : IsOpen ((fun t : I ↦ (PUnit.unit, simplex2OfReal (t : ℝ) t.2.1 t.2.2)) ⁻¹' U) :=
      hUopen.preimage hcont
    have hmemI : halfI ∈ (fun t : I ↦ (PUnit.unit, simplex2OfReal (t : ℝ) t.2.1 t.2.2)) ⁻¹' U := hmidU
    rw [Metric.isOpen_iff] at hopenI
    obtain ⟨ε, hεpos, hball⟩ := hopenI halfI hmemI
    let δ : ℝ := min (ε / 2) (1 / 4)
    have hδpos : 0 < δ := lt_min (half_pos hεpos) (by norm_num)
    let t2 : I := ⟨1 / 2 + δ, by linarith, by have : δ ≤ 1 / 4 := min_le_right _ _; linarith⟩
    have ht2U : (PUnit.unit, simplex2OfReal (t2 : ℝ) t2.2.1 t2.2.2) ∈ U := by
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hδle : δ ≤ ε / 2 := min_le_left _ _
      change abs ((1 / 2 + δ) - 1 / 2) < ε
      rw [show (1 / 2 + δ) - 1 / 2 = δ by ring, abs_of_pos hδpos]
      linarith
    refine ⟨(PUnit.unit, simplex2OfReal (t2 : ℝ) t2.2.1 t2.2.2), ht2U, ?_⟩
    change (relWeights hornIncl (unbufferedPath.1 _)).weights 2 ≠ 0
    rw [unbufferedPath_weights]
    have ht2w : (simplex2OfReal (t2 : ℝ) t2.2.1 t2.2.2).weights 1 = 1 / 2 + δ := rfl
    rw [ht2w]
    simp only [show ¬ (1 / 2 + δ ≤ 1 / 2) by linarith, ↓reduceIte,
      show (2 : Fin 3) ≠ 1 by decide]
    linarith
  have hInter : mid ∈ ⋂ v ∈ ({(0 : Fin 3), 2} : Finset (Fin 3)), O v := by
    rw [Set.mem_iInter₂]
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv2
    · exact hOsupp 0 hmid0
    · rw [Finset.mem_singleton.1 hv2]
      exact hOsupp 2 hmid2
  have hBot := hOinter {0, 2} hInter
  change PUnit.unit ∈ (hornSupport {0, 2}).1 at hBot
  have hEq : hornSupport {0, 2} = botPt := by simp [hornSupport]
  rw [hEq] at hBot
  exact hBot

/-- Positive witness #1: `halfMaxRetraction` is genuinely non-identity on `unbufferedPath`,
and collapses its `0`-coordinate from `1/5` to `0` at `t = 2/5`. -/
example :
    (((halfMaxRetraction paracompactOpens_inf_mem hornSupport hornSupport_anti ptOver).app
        (op ⦋1⦌) unbufferedPath).1 ≠ unbufferedPath) ∧
    (relWeights hornIncl (unbufferedPath.1 (PUnit.unit,
        simplex2OfReal (2 / 5) (by norm_num) (by norm_num)))).weights 0 = 1 / 5 ∧
    (relWeights hornIncl ((((halfMaxRetraction paracompactOpens_inf_mem hornSupport
        hornSupport_anti ptOver).app (op ⦋1⦌) unbufferedPath).1).1 (PUnit.unit,
        simplex2OfReal (2 / 5) (by norm_num) (by norm_num)))).weights 0 = 0 := by
  let z25 : pt × StdSimplex ℝ (Fin 2) :=
    (PUnit.unit, simplex2OfReal (2 / 5) (by norm_num) (by norm_num))
  have hw0 : (relWeights hornIncl (unbufferedPath.1 z25)).weights 0 = 1 / 5 := by
    rw [unbufferedPath_weights]
    have hle : z25.2.weights 1 ≤ 1 / 2 := by
      change (2 / 5 : ℝ) ≤ 1 / 2; norm_num
    simp only [hle, ↓reduceIte]
    change 1 - 2 * (2 / 5 : ℝ) = 1 / 5
    norm_num
  have hw1 : (relWeights hornIncl (unbufferedPath.1 z25)).weights 1 = 4 / 5 := by
    rw [unbufferedPath_weights]
    have hle : z25.2.weights 1 ≤ 1 / 2 := by
      change (2 / 5 : ℝ) ≤ 1 / 2; norm_num
    simp only [hle, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide]
    change 2 * (2 / 5 : ℝ) = 4 / 5
    norm_num
  refine ⟨fun hEq ↦ unbufferedPath_notMem_hornMap0 (hEq ▸
      ((halfMaxRetraction paracompactOpens_inf_mem hornSupport hornSupport_anti ptOver).app
        (op ⦋1⦌) unbufferedPath).2), hw0, ?_⟩
  have hRet := halfMaxRetraction_weights paracompactOpens_inf_mem hornSupport hornSupport_anti
    ptOver unbufferedPath z25 0
  rw [hRet, halfMaxCutoff_weights]
  have hM : (4 / 5 : ℝ) ≤ maxWeight (relWeights hornIncl (unbufferedPath.1 z25)) :=
    hw1 ▸ weight_le_maxWeight _ 1
  have hex : halfMaxExcess (relWeights hornIncl (unbufferedPath.1 z25)) 0 = 0 := by
    dsimp only [halfMaxExcess]
    rw [hw0]
    exact max_eq_right (by linarith)
  rw [hex, zero_div]

/-- Positive witness #1 (continued): Both inclusions `Map^0 ↪ ⊤` and `⊤ ↪ Map` on `Λ[2, 1]`
are simplicial homotopy equivalences and weak homotopy equivalences via HTT Remark 7.1.5.3. -/
example :
    HasSimplicialHomotopyInverse hornMap0.ι ∧
    simplicialGeometricWeakEquivalences hornMap0.ι ∧
    (HasSimplicialHomotopyInverse (SSet.Subcomplex.homOfLE (le_top : hornMap0 ≤ ⊤)) ∧
      HasSimplicialHomotopyInverse (⊤ : hornMapFull.Subcomplex).ι) ∧
    (simplicialGeometricWeakEquivalences (SSet.Subcomplex.homOfLE (le_top : hornMap0 ≤ ⊤)) ∧
      simplicialGeometricWeakEquivalences (⊤ : hornMapFull.Subcomplex).ι) := by
  have : ((⊤ : hornMapFull.Subcomplex) : SSet.{0}).KanComplex := by
    have : hornMapFull.KanComplex := sliceMappingSpace_kanComplex ptOver _
    exact kanComplex_of_iso (SSet.Subcomplex.topIso hornMapFull).symm
  have hPrinted : IsPrintedStraightLineClosed hornSupport hornSupport_anti ptOver ⊤ := by
    intro m a _ g' _ _ _ H hHbase _
    refine ⟨SSet.Subcomplex.lift (cylOfHomotopy H hHbase) (fun _ _ _ ↦ trivial),
      SSet.Subcomplex.lift_ι _ _⟩
  exact ⟨hasSimplicialHomotopyInverse_locallyFiniteSliceMappingSpace_ι
      hornSupport hornSupport_anti paracompactOpens_inf_mem ptOver,
    simplicialGeometricWeakEquivalences_locallyFiniteSliceMappingSpace_ι
      hornSupport hornSupport_anti paracompactOpens_inf_mem ptOver,
    hasSimplicialHomotopyInverse_of_printedStraightLineClosed_paracompactOpens
      hornSupport hornSupport_anti ptOver (le_top : hornMap0 ≤ ⊤) hPrinted,
    simplicialGeometricWeakEquivalences_of_printedStraightLineClosed_paracompactOpens
      hornSupport hornSupport_anti ptOver (le_top : hornMap0 ≤ ⊤) hPrinted⟩

/-- Compatibility check on `OrderedSupportData` / `locallyFiniteMapSubcomplex` for `Λ[2, 1]`. -/
example :
    let D : OrderedSupportData (paracompactOpens pt) (Fin 3) :=
      ⟨hornSupport, fun _ _ h ↦ hornSupport_anti h, rfl⟩
    HasSimplicialHomotopyInverse (locallyFiniteMapSubcomplex D ptOver).ι ∧
      simplicialGeometricWeakEquivalences (locallyFiniteMapSubcomplex D ptOver).ι := by
  let D : OrderedSupportData (paracompactOpens pt) (Fin 3) :=
    ⟨hornSupport, fun _ _ h ↦ hornSupport_anti h, rfl⟩
  exact ⟨hasSimplicialHomotopyInverse_locallyFiniteMapSubcomplex_ι
      paracompactOpens_inf_mem D ptOver,
    simplicialGeometricWeakEquivalences_locallyFiniteMapSubcomplex_ι
      paracompactOpens_inf_mem D ptOver⟩

/-! ### Part 2: Non-Constant Open-Cover Support Datum Over `Y = I` -/

private abbrev unitSpace : TopCat.{0} := TopCat.of I

private abbrev unitOver : Over unitSpace := Over.mk (𝟙 unitSpace)

private theorem open_mem_paracompactOpens_I {U : Opens unitSpace} :
    U ∈ paracompactOpens unitSpace :=
  isOpen_mem_paracompactOpenBasis_of_pseudoMetric U.isOpen

private def intervalLeftOpen : paracompactOpens unitSpace :=
  ⟨⟨Set.ofPred (fun t : I ↦ (t : ℝ) < 3 / 4), isOpen_lt continuous_subtype_val continuous_const⟩,
    open_mem_paracompactOpens_I⟩

private def intervalRightOpen : paracompactOpens unitSpace :=
  ⟨⟨Set.ofPred (fun t : I ↦ (1 / 4 : ℝ) < (t : ℝ)), isOpen_lt continuous_const continuous_subtype_val⟩,
    open_mem_paracompactOpens_I⟩

private def intervalMidOpen : paracompactOpens unitSpace :=
  ⟨intervalLeftOpen.1 ⊓ intervalRightOpen.1,
    paracompactOpens_inf_mem intervalLeftOpen intervalRightOpen⟩

private def intervalTopOpen : paracompactOpens unitSpace :=
  ⟨⊤, univ_mem_paracompactOpenBasis⟩

private def intervalSupport : Finset (Fin 2) → paracompactOpens unitSpace := fun V₀ ↦
  if (0 : Fin 2) ∈ V₀ ∧ (1 : Fin 2) ∈ V₀ then intervalMidOpen
  else if (0 : Fin 2) ∈ V₀ then intervalLeftOpen
  else if (1 : Fin 2) ∈ V₀ then intervalRightOpen
  else intervalTopOpen

private theorem intervalSupport_anti {V₀ V₁ : Finset (Fin 2)} (h : V₀ ⊆ V₁) :
    intervalSupport V₁ ≤ intervalSupport V₀ := by
  dsimp only [intervalSupport]
  by_cases h10 : (0 : Fin 2) ∈ V₁ <;> by_cases h11 : (1 : Fin 2) ∈ V₁ <;>
    by_cases h00 : (0 : Fin 2) ∈ V₀ <;> by_cases h01 : (1 : Fin 2) ∈ V₀
  all_goals simp_all only [and_self, and_true, and_false, ↓reduceIte, le_rfl]
  · exact show intervalLeftOpen.1 ⊓ intervalRightOpen.1 ≤ intervalLeftOpen.1 from inf_le_left
  · exact show intervalLeftOpen.1 ⊓ intervalRightOpen.1 ≤ intervalRightOpen.1 from inf_le_right
  · exact show intervalMidOpen.1 ≤ (⊤ : Opens unitSpace) from le_top
  · exact absurd (h h01) h11
  · exact absurd (h h01) h11
  · exact show intervalLeftOpen.1 ≤ (⊤ : Opens unitSpace) from le_top
  · exact absurd (h h00) h10
  · exact absurd (h h00) h10
  · exact show intervalRightOpen.1 ≤ (⊤ : Opens unitSpace) from le_top
  · exact absurd (h h00) h10
  · exact absurd (h h00) h10
  · exact absurd (h h01) h11

/-- Positive witness #2: HTT Remark 7.1.5.3 on a non-constant open-cover support datum over `I`. -/
example :
    let M0 := locallyFiniteSliceMappingSpace intervalSupport intervalSupport_anti unitOver
    HasSimplicialHomotopyInverse (SSet.Subcomplex.homOfLE (le_top : M0 ≤ ⊤)) ∧
      HasSimplicialHomotopyInverse
        (⊤ : (sliceMappingSpace unitOver
          (RelativeRealization.obj
            (cellularPresheafOfSupport intervalSupport intervalSupport_anti))).Subcomplex).ι ∧
      simplicialGeometricWeakEquivalences (SSet.Subcomplex.homOfLE (le_top : M0 ≤ ⊤)) ∧
      simplicialGeometricWeakEquivalences
        (⊤ : (sliceMappingSpace unitOver
          (RelativeRealization.obj
            (cellularPresheafOfSupport intervalSupport intervalSupport_anti))).Subcomplex).ι := by
  let M := sliceMappingSpace unitOver
    (RelativeRealization.obj (cellularPresheafOfSupport intervalSupport intervalSupport_anti))
  let M0 := locallyFiniteSliceMappingSpace intervalSupport intervalSupport_anti unitOver
  have : ((⊤ : M.Subcomplex) : SSet.{0}).KanComplex := by
    have : M.KanComplex := sliceMappingSpace_kanComplex unitOver _
    exact kanComplex_of_iso (SSet.Subcomplex.topIso M).symm
  have hPrinted : IsPrintedStraightLineClosed intervalSupport intervalSupport_anti unitOver ⊤ := by
    intro m a _ g' _ _ _ H hHbase _
    refine ⟨SSet.Subcomplex.lift (cylOfHomotopy H hHbase) (fun _ _ _ ↦ trivial),
      SSet.Subcomplex.lift_ι _ _⟩
  have hHE := hasSimplicialHomotopyInverse_of_printedStraightLineClosed_paracompactOpens
    intervalSupport intervalSupport_anti unitOver (le_top : M0 ≤ ⊤) hPrinted
  have hWE := simplicialGeometricWeakEquivalences_of_printedStraightLineClosed_paracompactOpens
    intervalSupport intervalSupport_anti unitOver (le_top : M0 ≤ ⊤) hPrinted
  exact ⟨hHE.1, hHE.2, hWE.1, hWE.2⟩

/-! ### Part 3: Negative Control — Dropping Straight-Line Closure Breaks Remark 7.1.5.3 -/

/-- Intermediate subcomplex `Map^0 ⊔ ofSimplex unbufferedPath` strictly between `Map^0` and `Map`,
failing straight-line closure. -/
private abbrev badIntermediate : hornMapFull.Subcomplex :=
  hornMap0 ⊔ SSet.Subcomplex.ofSimplex unbufferedPath

private theorem hornMap0_le_badIntermediate : hornMap0 ≤ badIntermediate :=
  le_sup_left

private theorem unbufferedPath_mem_badIntermediate :
    unbufferedPath ∈ badIntermediate.obj (op ⦋1⦌) :=
  Or.inr (SSet.Subcomplex.mem_ofSimplex_obj unbufferedPath)

private abbrev Z2G : Type := Multiplicative (ZMod 2)

private abbrev BZ2 : SSet.{0} := nerve (SingleObj Z2G)

/-- The trivial `n`-simplex of `BZ2` (all morphisms equal to `1`). -/
private def bz2Triv (n : ℕ) : BZ2 _⦋n⦌ :=
  (Functor.const (Fin (n + 1))).obj (SingleObj.star Z2G)

/-- The non-trivial `1`-simplex of `BZ2` labeled by `1 ∈ ZMod 2`. -/
private def bz2One : BZ2 _⦋1⦌ :=
  ComposableArrows.mk₁ (show SingleObj.star Z2G ⟶ SingleObj.star Z2G from
    Multiplicative.ofAdd (1 : ZMod 2))

private theorem bz2_map_const_eq_triv {n : ℕ} (k : ⦋n⦌ ⟶ ⦋1⦌)
    (hconst : ∀ i j : Fin (n + 1), k.toOrderHom i = k.toOrderHom j) :
    BZ2.map k.op bz2One = bz2Triv n := by
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
  have hi' : i < n := hi
  let a : Fin (n + 1) := ⟨i, Nat.lt_succ_of_lt hi'⟩
  let b : Fin (n + 1) := ⟨i + 1, Nat.succ_lt_succ hi'⟩
  have hab : a ≤ b := Nat.le_succ i
  have heq : k.toOrderHom a = k.toOrderHom b := hconst a b
  have hmono : k.toOrderHom a ≤ k.toOrderHom b := k.toOrderHom.monotone hab
  change bz2One.map (homOfLE hmono) = 𝟙 _
  generalize k.toOrderHom a = x, k.toOrderHom b = y at heq hmono
  subst heq
  exact bz2One.map_id _

/-- If `k : ⦋n⦌ ⟶ ⦋1⦌` is surjective, pulling `unbufferedPath` back along `k` cannot lie in
`hornMap0` (because a section `s : ⦋1⦌ ⟶ ⦋n⦌` recovers `unbufferedPath`). -/
private theorem unbufferedPath_map_notMem_hornMap0 {n : ℕ} (k : ⦋n⦌ ⟶ ⦋1⦌)
    (hsurj : Function.Surjective k.toOrderHom) :
    hornMapFull.map k.op unbufferedPath ∉ hornMap0.obj (op ⦋n⦌) := by
  intro hmem
  obtain ⟨i0, hi0⟩ := hsurj 0
  obtain ⟨i1, hi1⟩ := hsurj 1
  have hi01 : i0 ≤ i1 := by
    by_contra hlt
    have hgt : i1 ≤ i0 := le_of_lt (not_le.1 hlt)
    have h10 := k.toOrderHom.monotone hgt
    rw [hi1, hi0] at h10
    exact absurd h10 (by decide)
  let s : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨fun j ↦ if j = 0 then i0 else i1, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact hi01
    · exact absurd hab (by decide)
    · exact le_rfl⟩
  have hsk : s ≫ k = 𝟙 ⦋1⦌ := by
    ext j
    fin_cases j
    · exact congrArg Fin.val hi0
    · exact congrArg Fin.val hi1
  have hback : hornMapFull.map s.op (hornMapFull.map k.op unbufferedPath) ∈ hornMap0.obj (op ⦋1⦌) :=
    hornMap0.map s.op hmem
  have hcomp : hornMapFull.map s.op (hornMapFull.map k.op unbufferedPath) = unbufferedPath := by
    change (hornMapFull.map k.op ≫ hornMapFull.map s.op) unbufferedPath = unbufferedPath
    rw [← hornMapFull.map_comp, ← op_comp, hsk, op_id, hornMapFull.map_id]
    rfl
  exact unbufferedPath_notMem_hornMap0 (hcomp ▸ hback)

private def stdSimplexVertex {n : ℕ} (j : Fin (n + 1)) : StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.single j 1
  nonneg i := by simp only [Finsupp.single_apply]; split_ifs <;> norm_num
  total := by simp [Finsupp.sum_single_index]

/-- A non-constant pullback `hornMapFull.map k.op unbufferedPath` uniquely determines `k : ⦋n⦌ ⟶ ⦋1⦌`
because `unbufferedPath` evaluates to vertex `0` at `t = 0` and vertex `2` at `t = 1`. -/
private theorem unbufferedPath_map_injective {n : ℕ} (k₁ k₂ : ⦋n⦌ ⟶ ⦋1⦌)
    (h : hornMapFull.map k₁.op unbufferedPath = hornMapFull.map k₂.op unbufferedPath) :
    k₁ = k₂ := by
  ext j
  have hEval := congrArg (fun τ : hornMapFull _⦋n⦌ ↦
    (relWeights hornIncl (τ.1 (PUnit.unit, stdSimplexVertex j))).weights 2) h
  change (relWeights hornIncl (unbufferedPath.1
      (PUnit.unit, (stdSimplexVertex j).map k₁.toOrderHom))).weights 2 =
    (relWeights hornIncl (unbufferedPath.1
      (PUnit.unit, (stdSimplexVertex j).map k₂.toOrderHom))).weights 2 at hEval
  have hw_eval : ∀ (k : ⦋n⦌ ⟶ ⦋1⦌),
      ((stdSimplexVertex j).map k.toOrderHom).weights 1 =
        if k.toOrderHom j = 1 then (1 : ℝ) else 0 := by
    intro k
    rw [StdSimplex.weights_map]
    change (Finsupp.mapDomain k.toOrderHom (Finsupp.single j (1 : ℝ))) 1 = _
    rw [Finsupp.mapDomain_single, Finsupp.single_apply]
  rw [unbufferedPath_weights, unbufferedPath_weights, hw_eval k₁, hw_eval k₂] at hEval
  revert hEval
  generalize k₁.toOrderHom j = a
  generalize k₂.toOrderHom j = b
  fin_cases a <;> fin_cases b <;> intro hE <;> first | rfl | (norm_num at hE)

/-- Strict simplicial map `badIntermediate ⟶ BZ2` sending all of `Map^0` to `bz2Triv` and
`unbufferedPath` (and its surjective degeneracies) to `bz2One`. -/
private def badClassifierApp (d : SimplexCategoryᵒᵖ) (x : (badIntermediate : SSet.{0}).obj d) :
    BZ2.obj d := by
  classical
  exact if h : ∃ k : d.unop ⟶ ⦋1⦌, hornMapFull.map k.op unbufferedPath = x.1 then
    BZ2.map (Classical.choose h).op bz2One
  else bz2Triv d.unop.len

private def badClassifier : (badIntermediate : SSet.{0}) ⟶ BZ2 where
  app d := ↾badClassifierApp d
  naturality {d e} f := by
    classical
    rcases d with ⟨⟨n⟩⟩; rcases e with ⟨⟨m⟩⟩; rcases f with ⟨f⟩
    apply ConcreteCategory.hom_ext; rintro ⟨x, hx⟩
    change (if h : ∃ k' : ⦋m⦌ ⟶ ⦋1⦌, hornMapFull.map k'.op unbufferedPath = hornMapFull.map f.op x then
        BZ2.map (Classical.choose h).op bz2One
      else bz2Triv m) =
      BZ2.map f.op (if h : ∃ k : ⦋n⦌ ⟶ ⦋1⦌, hornMapFull.map k.op unbufferedPath = x then
        BZ2.map (Classical.choose h).op bz2One
      else bz2Triv n)
    by_cases h1 : ∃ k : ⦋n⦌ ⟶ ⦋1⦌, hornMapFull.map k.op unbufferedPath = x
    · let k := Classical.choose h1
      have hk : hornMapFull.map k.op unbufferedPath = x := Classical.choose_spec h1
      have h2 : ∃ k' : ⦋m⦌ ⟶ ⦋1⦌, hornMapFull.map k'.op unbufferedPath = hornMapFull.map f.op x := by
        refine ⟨f ≫ k, ?_⟩
        rw [op_comp, hornMapFull.map_comp]; exact congrArg (hornMapFull.map f.op) hk
      simp only [h1, h2, ↓reduceDIte]
      have hkeq : Classical.choose h2 = f ≫ k := by
        apply unbufferedPath_map_injective
        rw [Classical.choose_spec h2, ← hk, op_comp, hornMapFull.map_comp]; rfl
      rw [hkeq, op_comp, BZ2.map_comp]; rfl
    · simp only [h1, ↓reduceDIte]
      have hx0 : x ∈ hornMap0.obj (op ⦋n⦌) := by
        rcases hx with h0 | hof
        · exact h0
        · exfalso
          rw [SSet.Subcomplex.mem_ofSimplex_obj_iff] at hof
          obtain ⟨k, hk⟩ := hof
          exact h1 ⟨k, hk⟩
      have hfx0 : hornMapFull.map f.op x ∈ hornMap0.obj (op ⦋m⦌) := hornMap0.map f.op hx0
      by_cases h2 : ∃ k' : ⦋m⦌ ⟶ ⦋1⦌, hornMapFull.map k'.op unbufferedPath = hornMapFull.map f.op x
      · simp only [h2, ↓reduceDIte]
        let k' := Classical.choose h2
        have hk' : hornMapFull.map k'.op unbufferedPath = hornMapFull.map f.op x :=
          Classical.choose_spec h2
        have hnotSurj : ¬ Function.Surjective k'.toOrderHom :=
          fun hsurj ↦ unbufferedPath_map_notMem_hornMap0 k' hsurj (hk'.symm ▸ hfx0)
        have hconst : ∀ i j : Fin (m + 1), k'.toOrderHom i = k'.toOrderHom j := by
          intro i j
          have hmiss : (∀ u, k'.toOrderHom u ≠ 0) ∨ (∀ u, k'.toOrderHom u ≠ 1) := by
            by_contra hboth
            push Not at hboth
            obtain ⟨⟨u0, hu0⟩, ⟨u1, hu1⟩⟩ := hboth
            apply hnotSurj
            intro y; fin_cases y
            · exact ⟨u0, hu0⟩
            · exact ⟨u1, hu1⟩
          rcases hmiss with hno0 | hno1
          · have hi : k'.toOrderHom i = 1 := by
              have := hno0 i; generalize k'.toOrderHom i = a at this ⊢; fin_cases a <;> simp_all
            have hj : k'.toOrderHom j = 1 := by
              have := hno0 j; generalize k'.toOrderHom j = a at this ⊢; fin_cases a <;> simp_all
            exact hi.trans hj.symm
          · have hi : k'.toOrderHom i = 0 := by
              have := hno1 i; generalize k'.toOrderHom i = a at this ⊢; fin_cases a <;> simp_all
            have hj : k'.toOrderHom j = 0 := by
              have := hno1 j; generalize k'.toOrderHom j = a at this ⊢; fin_cases a <;> simp_all
            exact hi.trans hj.symm
        rw [bz2_map_const_eq_triv k' hconst]
        rfl
      · simp only [h2, ↓reduceDIte]; rfl

/-- The constant trivial map `badIntermediate ⟶ BZ2`. -/
private def badTrivMap : (badIntermediate : SSet.{0}) ⟶ BZ2 where
  app d := ↾fun _ ↦ bz2Triv d.unop.len
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; rfl

private theorem badClassifier_on_hornMap0 :
    SSet.Subcomplex.homOfLE hornMap0_le_badIntermediate ≫ badClassifier =
      SSet.Subcomplex.homOfLE hornMap0_le_badIntermediate ≫ badTrivMap := by
  classical
  apply NatTrans.ext; funext d; rcases d with ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext; rintro ⟨x, hx⟩
  change badClassifierApp (op ⦋m⦌) ⟨x, hornMap0_le_badIntermediate (op ⦋m⦌) hx⟩ = bz2Triv m
  dsimp only [badClassifierApp]
  split_ifs with h
  · let k := Classical.choose h
    have hk : hornMapFull.map k.op unbufferedPath = x := Classical.choose_spec h
    have hnotSurj : ¬ Function.Surjective k.toOrderHom :=
      fun hsurj ↦ unbufferedPath_map_notMem_hornMap0 k hsurj (hk.symm ▸ hx)
    have hconst : ∀ i j : Fin (m + 1), k.toOrderHom i = k.toOrderHom j := by
      intro i j
      have hmiss : (∀ u, k.toOrderHom u ≠ 0) ∨ (∀ u, k.toOrderHom u ≠ 1) := by
        by_contra hboth; push Not at hboth
        obtain ⟨⟨u0, hu0⟩, ⟨u1, hu1⟩⟩ := hboth
        apply hnotSurj; intro y; fin_cases y
        · exact ⟨u0, hu0⟩
        · exact ⟨u1, hu1⟩
      rcases hmiss with hno0 | hno1
      · have hi : k.toOrderHom i = 1 := by
          have := hno0 i; generalize k.toOrderHom i = a at this ⊢; fin_cases a <;> simp_all
        have hj : k.toOrderHom j = 1 := by
          have := hno0 j; generalize k.toOrderHom j = a at this ⊢; fin_cases a <;> simp_all
        exact hi.trans hj.symm
      · have hi : k.toOrderHom i = 0 := by
          have := hno1 i; generalize k.toOrderHom i = a at this ⊢; fin_cases a <;> simp_all
        have hj : k.toOrderHom j = 0 := by
          have := hno1 j; generalize k.toOrderHom j = a at this ⊢; fin_cases a <;> simp_all
        exact hi.trans hj.symm
    exact bz2_map_const_eq_triv k hconst
  · rfl

private theorem badClassifier_on_unbufferedPath :
    badClassifier.app (op ⦋1⦌) ⟨unbufferedPath, unbufferedPath_mem_badIntermediate⟩ = bz2One := by
  classical
  change badClassifierApp (op ⦋1⦌) ⟨unbufferedPath, unbufferedPath_mem_badIntermediate⟩ = bz2One
  dsimp only [badClassifierApp]
  have h1 : ∃ k : ⦋1⦌ ⟶ ⦋1⦌, hornMapFull.map k.op unbufferedPath = unbufferedPath :=
    ⟨𝟙 ⦋1⦌, by simp⟩
  simp only [h1, ↓reduceDIte]
  have hEq : Classical.choose h1 = 𝟙 ⦋1⦌ :=
    unbufferedPath_map_injective _ _ ((Classical.choose_spec h1).trans (by simp))
  rw [hEq, op_id, BZ2.map_id]; rfl

/-- The edge `0 → 1` as a `1`-simplex of `hornMap0`. -/
private def edge01Simplex : hornMap0.obj (op ⦋1⦌) :=
  ⟨⟨(RelativeRealization.ι hornPresheaf topPt ⦋1⦌ cellEdge01).comp
      ⟨fun z ↦ (⟨PUnit.unit, trivial⟩, z.2), continuous_const.prodMk continuous_snd⟩,
      fun _ ↦ rfl⟩, by
    refine ⟨fun v ↦ if v = 2 then ∅ else Set.univ,
      fun v ↦ by dsimp only; split_ifs <;> [exact isOpen_empty; exact isOpen_univ],
      locallyFinite_of_finite _,
      fun v ↦ ?_, fun V₀ z hz ↦ ?_⟩
    · dsimp only; split_ifs with hv
      · subst hv
        refine closure_minimal (fun z hz ↦ ?_) isClosed_empty
        apply hz
        change (relWeights hornIncl (RelativeRealization.ι hornPresheaf topPt ⦋1⦌ cellEdge01
          (⟨PUnit.unit, trivial⟩, z.2))).weights 2 = 0
        rw [relWeights_ι]
        change ((z.2.map (cellVertices hornIncl cellEdge01)).weights 2) = 0
        rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
          Finsupp.sum_fintype _ _ (by intro _; simp), Fin.sum_univ_two]
        have hv0 : cellVertices hornIncl cellEdge01 0 = 0 := rfl
        have hv1 : cellVertices hornIncl cellEdge01 1 = 1 := rfl
        rw [hv0, hv1]
        simp
      · exact Set.subset_univ _
    · by_cases h2 : (2 : Fin 3) ∈ V₀
      · exfalso; exact Set.mem_iInter₂.1 hz 2 h2
      · change PUnit.unit ∈ (hornSupport V₀).1
        simp [hornSupport, h2]⟩

/-- The edge `1 → 2` as a `1`-simplex of `hornMap0`. -/
private def edge12Simplex : hornMap0.obj (op ⦋1⦌) :=
  ⟨⟨(RelativeRealization.ι hornPresheaf topPt ⦋1⦌ cellEdge12).comp
      ⟨fun z ↦ (⟨PUnit.unit, trivial⟩, z.2), continuous_const.prodMk continuous_snd⟩,
      fun _ ↦ rfl⟩, by
    refine ⟨fun v ↦ if v = 0 then ∅ else Set.univ,
      fun v ↦ by dsimp only; split_ifs <;> [exact isOpen_empty; exact isOpen_univ],
      locallyFinite_of_finite _,
      fun v ↦ ?_, fun V₀ z hz ↦ ?_⟩
    · dsimp only; split_ifs with hv
      · subst hv
        refine closure_minimal (fun z hz ↦ ?_) isClosed_empty
        apply hz
        change (relWeights hornIncl (RelativeRealization.ι hornPresheaf topPt ⦋1⦌ cellEdge12
          (⟨PUnit.unit, trivial⟩, z.2))).weights 0 = 0
        rw [relWeights_ι]
        change ((z.2.map (cellVertices hornIncl cellEdge12)).weights 0) = 0
        rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
          Finsupp.sum_fintype _ _ (by intro _; simp), Fin.sum_univ_two]
        have hv0 : cellVertices hornIncl cellEdge12 0 = 1 := rfl
        have hv1 : cellVertices hornIncl cellEdge12 1 = 2 := rfl
        rw [hv0, hv1]
        simp
      · exact Set.subset_univ _
    · by_cases h0 : (0 : Fin 3) ∈ V₀
      · exfalso; exact Set.mem_iInter₂.1 hz 0 h0
      · change PUnit.unit ∈ (hornSupport V₀).1
        simp [hornSupport, h0]⟩

private def deg0 : ⦋1⦌ ⟶ ⦋0⦌ :=
  SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩

/-- Any simplicial homotopy `H : SSet.Homotopy f g` into `BZ2` relates the edge labels on any
`1`-simplex `e` by `f(e) * h(d₀ e) = h(d₁ e) * g(e)`. -/
private theorem bz2_homotopy_edge_eq {A : SSet.{0}} {f g : A ⟶ BZ2}
    (H : SSet.Homotopy f g) (e : A _⦋1⦌) :
    let label : BZ2 _⦋1⦌ → Z2G := fun α ↦ α.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    let hVert : A _⦋0⦌ → Z2G := fun x ↦
      label (H.h.app (op ⦋1⦌) (A.map deg0.op x, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
    label (f.app (op ⦋1⦌) e) * hVert (A.map (SimplexCategory.δ (0 : Fin 2)).op e) =
      hVert (A.map (SimplexCategory.δ (1 : Fin 2)).op e) * label (g.app (op ⦋1⦌) e) := by
  intro label hVert
  -- Upper triangle `u : Δ[2] → Δ[1] × Δ[1]` with `0 ↦ (0,0), 1 ↦ (1,0), 2 ↦ (1,1)`.
  let u1 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ if i = 0 then 0 else 1, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | decide | exact absurd hab (by decide)⟩
  let u2 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ if i = 2 then 1 else 0, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | decide | exact absurd hab (by decide)⟩
  -- Lower triangle `l : Δ[2] → Δ[1] × Δ[1]` with `0 ↦ (0,0), 1 ↦ (0,1), 2 ↦ (1,1)`.
  let l1 : ⦋2⦌ ⟶ ⦋1⦌ := u2
  let l2 : ⦋2⦌ ⟶ ⦋1⦌ := u1
  let xU : (A ⊗ (Δ[1] : SSet.{0})) _⦋2⦌ := (A.map u1.op e, stdSimplex.objEquiv.symm u2)
  let xL : (A ⊗ (Δ[1] : SSet.{0})) _⦋2⦌ := (A.map l1.op e, stdSimplex.objEquiv.symm l2)
  let sU : BZ2 _⦋2⦌ := H.h.app (op ⦋2⦌) xU
  let sL : BZ2 _⦋2⦌ := H.h.app (op ⦋2⦌) xL
  have hDiag : BZ2.map (SimplexCategory.δ (1 : Fin 3)).op sU =
      BZ2.map (SimplexCategory.δ (1 : Fin 3)).op sL := by
    have hNatU := H.h.naturality_apply (SimplexCategory.δ (1 : Fin 3)).op xU
    have hNatL := H.h.naturality_apply (SimplexCategory.δ (1 : Fin 3)).op xL
    change BZ2.map (SimplexCategory.δ (1 : Fin 3)).op (H.h.app (op ⦋2⦌) xU) =
      BZ2.map (SimplexCategory.δ (1 : Fin 3)).op (H.h.app (op ⦋2⦌) xL)
    rw [← hNatU, ← hNatL]
    congr 1
    apply Prod.ext
    · change (A.map u1.op ≫ A.map (SimplexCategory.δ (1 : Fin 3)).op) e =
        (A.map l1.op ≫ A.map (SimplexCategory.δ (1 : Fin 3)).op) e
      rw [← A.map_comp, ← A.map_comp, ← op_comp, ← op_comp]
      have hSimp : SimplexCategory.δ (1 : Fin 3) ≫ u1 = SimplexCategory.δ (1 : Fin 3) ≫ l1 := by
        ext j; fin_cases j <;> decide
      rw [hSimp]
    · apply stdSimplex.objEquiv.injective
      change SimplexCategory.δ (1 : Fin 3) ≫ u2 = SimplexCategory.δ (1 : Fin 3) ≫ l2
      ext j; fin_cases j <;> decide
  have hU_eq : label (BZ2.map (SimplexCategory.δ (1 : Fin 3)).op sU) =
      label (BZ2.map (SimplexCategory.δ (2 : Fin 3)).op sU) *
        label (BZ2.map (SimplexCategory.δ (0 : Fin 3)).op sU) := by
    have hcomp : sU.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        sU.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
        sU.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) :=
      (sU.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
        (homOfLE (by decide : (1 : Fin 3) ≤ 2))).symm
    exact (hcomp.symm.trans (SingleObj.comp_as_mul Z2G _ _)).trans
      (mul_comm (label (BZ2.map (SimplexCategory.δ (0 : Fin 3)).op sU))
        (label (BZ2.map (SimplexCategory.δ (2 : Fin 3)).op sU)))
  have hL_eq : label (BZ2.map (SimplexCategory.δ (1 : Fin 3)).op sL) =
      label (BZ2.map (SimplexCategory.δ (2 : Fin 3)).op sL) *
        label (BZ2.map (SimplexCategory.δ (0 : Fin 3)).op sL) := by
    have hcomp : sL.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        sL.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
        sL.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) :=
      (sL.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
        (homOfLE (by decide : (1 : Fin 3) ≤ 2))).symm
    exact (hcomp.symm.trans (SingleObj.comp_as_mul Z2G _ _)).trans
      (mul_comm (label (BZ2.map (SimplexCategory.δ (0 : Fin 3)).op sL))
        (label (BZ2.map (SimplexCategory.δ (2 : Fin 3)).op sL)))
  have hU2 : BZ2.map (SimplexCategory.δ (2 : Fin 3)).op sU = f.app (op ⦋1⦌) e := by
    have hNat := H.h.naturality_apply (SimplexCategory.δ (2 : Fin 3)).op xU
    change BZ2.map (SimplexCategory.δ (2 : Fin 3)).op (H.h.app (op ⦋2⦌) xU) = f.app (op ⦋1⦌) e
    rw [← hNat]
    have hEq0 : ((A ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (2 : Fin 3)).op) xU =
        (SSet.ι₀.app (op ⦋1⦌)) e := by
      apply Prod.ext
      · change (A.map u1.op ≫ A.map (SimplexCategory.δ (2 : Fin 3)).op) e = e
        rw [← A.map_comp, ← op_comp]
        have hid : SimplexCategory.δ (2 : Fin 3) ≫ u1 = 𝟙 ⦋1⦌ := by ext j; fin_cases j <;> decide
        rw [hid, op_id, A.map_id]; rfl
      · apply stdSimplex.objEquiv.injective
        change SimplexCategory.δ (2 : Fin 3) ≫ u2 =
          stdSimplex.objEquiv.{0} (stdSimplex.const.{0} 1 (0 : Fin 2) (op ⦋1⦌))
        ext j; fin_cases j <;> rfl
    rw [hEq0]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋1⦌)) e
  have hU0 : BZ2.map (SimplexCategory.δ (0 : Fin 3)).op sU =
      H.h.app (op ⦋1⦌) (A.map deg0.op (A.map (SimplexCategory.δ (0 : Fin 2)).op e),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    have hNat := H.h.naturality_apply (SimplexCategory.δ (0 : Fin 3)).op xU
    change BZ2.map (SimplexCategory.δ (0 : Fin 3)).op (H.h.app (op ⦋2⦌) xU) = _
    rw [← hNat]
    congr 1
    apply Prod.ext
    · change (A.map u1.op ≫ A.map (SimplexCategory.δ (0 : Fin 3)).op) e =
        (A.map (SimplexCategory.δ (0 : Fin 2)).op ≫ A.map deg0.op) e
      rw [← A.map_comp, ← A.map_comp, ← op_comp, ← op_comp]
      have hSimp : SimplexCategory.δ (0 : Fin 3) ≫ u1 = deg0 ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext j; fin_cases j <;> decide
      rw [hSimp]
    · apply stdSimplex.objEquiv.injective
      change SimplexCategory.δ (0 : Fin 3) ≫ u2 = 𝟙 ⦋1⦌
      ext j; fin_cases j <;> decide
  have hL2 : BZ2.map (SimplexCategory.δ (2 : Fin 3)).op sL =
      H.h.app (op ⦋1⦌) (A.map deg0.op (A.map (SimplexCategory.δ (1 : Fin 2)).op e),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    have hNat := H.h.naturality_apply (SimplexCategory.δ (2 : Fin 3)).op xL
    change BZ2.map (SimplexCategory.δ (2 : Fin 3)).op (H.h.app (op ⦋2⦌) xL) = _
    rw [← hNat]
    congr 1
    apply Prod.ext
    · change (A.map l1.op ≫ A.map (SimplexCategory.δ (2 : Fin 3)).op) e =
        (A.map (SimplexCategory.δ (1 : Fin 2)).op ≫ A.map deg0.op) e
      rw [← A.map_comp, ← A.map_comp, ← op_comp, ← op_comp]
      have hSimp : SimplexCategory.δ (2 : Fin 3) ≫ l1 = deg0 ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext j; fin_cases j <;> decide
      rw [hSimp]
    · apply stdSimplex.objEquiv.injective
      change SimplexCategory.δ (2 : Fin 3) ≫ l2 = 𝟙 ⦋1⦌
      ext j; fin_cases j <;> decide
  have hL0 : BZ2.map (SimplexCategory.δ (0 : Fin 3)).op sL = g.app (op ⦋1⦌) e := by
    have hNat := H.h.naturality_apply (SimplexCategory.δ (0 : Fin 3)).op xL
    change BZ2.map (SimplexCategory.δ (0 : Fin 3)).op (H.h.app (op ⦋2⦌) xL) = g.app (op ⦋1⦌) e
    rw [← hNat]
    have hEq1 : ((A ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (0 : Fin 3)).op) xL =
        (SSet.ι₁.app (op ⦋1⦌)) e := by
      apply Prod.ext
      · change (A.map l1.op ≫ A.map (SimplexCategory.δ (0 : Fin 3)).op) e = e
        rw [← A.map_comp, ← op_comp]
        have hid : SimplexCategory.δ (0 : Fin 3) ≫ l1 = 𝟙 ⦋1⦌ := by ext j; fin_cases j <;> decide
        rw [hid, op_id, A.map_id]; rfl
      · apply stdSimplex.objEquiv.injective
        change SimplexCategory.δ (0 : Fin 3) ≫ l2 =
          stdSimplex.objEquiv.{0} (stdSimplex.const.{0} 1 (1 : Fin 2) (op ⦋1⦌))
        ext j; fin_cases j <;> rfl
    rw [hEq1]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋1⦌)) e
  have hUL := congrArg label hDiag
  rw [hU_eq, hL_eq, hU2, hU0, hL2, hL0] at hUL
  exact hUL

private theorem map_delta1_eq_simplex2_0 (s : StdSimplex ℝ (Fin 1)) :
    s.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom = simplex2OfReal 0 le_rfl zero_le_one := by
  have h0 : (s.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom).weights 1 = 0 := by
    rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
      Finsupp.sum_fintype _ _ (by intro _; simp)]
    have h01' : (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0 := by decide
    simp [h01']
  have htot := (s.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom).total
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, h0] at htot
  apply StdSimplex.weights_inj.1; ext i
  fin_cases i
  · change (s.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom).weights 0 = 1 - 0
    linarith
  · exact h0

private theorem map_delta0_eq_simplex2_1 (s : StdSimplex ℝ (Fin 1)) :
    s.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom = simplex2OfReal 1 zero_le_one le_rfl := by
  have h1 : (s.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom).weights 1 = 1 := by
    rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
      Finsupp.sum_fintype _ _ (by intro _; simp)]
    have htot := s.total
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at htot
    have h01' : (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 = 1 := by decide
    simp [h01']
  have htot := (s.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom).total
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, h1] at htot
  apply StdSimplex.weights_inj.1; ext i
  fin_cases i
  · change (s.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom).weights 0 = 1 - 1
    linarith
  · exact h1

private theorem not_nonempty_homotopy_badClassifier_badTrivMap :
    ¬ Nonempty (SSet.Homotopy badClassifier badTrivMap) := by
  rintro ⟨H⟩
  let e01 : (badIntermediate : SSet.{0}) _⦋1⦌ := ⟨edge01Simplex.1, Or.inl edge01Simplex.2⟩
  let e12 : (badIntermediate : SSet.{0}) _⦋1⦌ := ⟨edge12Simplex.1, Or.inl edge12Simplex.2⟩
  let eγ : (badIntermediate : SSet.{0}) _⦋1⦌ :=
    ⟨unbufferedPath, unbufferedPath_mem_badIntermediate⟩
  have h01 := bz2_homotopy_edge_eq H e01
  have h12 := bz2_homotopy_edge_eq H e12
  have hγ := bz2_homotopy_edge_eq H eγ
  have hcls01 : badClassifier.app (op ⦋1⦌) e01 = bz2Triv 1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app badClassifier_on_hornMap0 (op ⦋1⦌)) edge01Simplex
  have hcls12 : badClassifier.app (op ⦋1⦌) e12 = bz2Triv 1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app badClassifier_on_hornMap0 (op ⦋1⦌)) edge12Simplex
  have hclsγ : badClassifier.app (op ⦋1⦌) eγ = bz2One := badClassifier_on_unbufferedPath
  have hv0 : (badIntermediate : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op e01 =
      (badIntermediate : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op eγ := by
    apply Subtype.ext; apply Subtype.ext; ext ⟨_, s⟩
    have : Mono hornIncl := mono_cellularPresheafOfSupport_ι hornSupport hornSupport_anti
    apply relSpace_ext hornIncl paracompactOpens_inf_mem
    · rfl
    · apply StdSimplex.weights_inj.1; ext v
      change (relWeights hornIncl (RelativeRealization.ι hornPresheaf topPt ⦋1⦌ cellEdge01
          (⟨PUnit.unit, trivial⟩, s.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom))).weights v =
        (relWeights hornIncl (unbufferedPath.1 (PUnit.unit,
          s.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom))).weights v
      rw [map_delta1_eq_simplex2_0, relWeights_cellEdge01, unbufferedPath_weights,
        simplex2OfReal_weights_one]
      fin_cases v <;> norm_num
  have hv1 : (badIntermediate : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op e01 =
      (badIntermediate : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op e12 := by
    apply Subtype.ext; apply Subtype.ext; ext ⟨_, s⟩
    have : Mono hornIncl := mono_cellularPresheafOfSupport_ι hornSupport hornSupport_anti
    apply relSpace_ext hornIncl paracompactOpens_inf_mem
    · rfl
    · apply StdSimplex.weights_inj.1; ext v
      change (relWeights hornIncl (RelativeRealization.ι hornPresheaf topPt ⦋1⦌ cellEdge01
          (⟨PUnit.unit, trivial⟩, s.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom))).weights v =
        (relWeights hornIncl (RelativeRealization.ι hornPresheaf topPt ⦋1⦌ cellEdge12
          (⟨PUnit.unit, trivial⟩, s.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom))).weights v
      rw [map_delta0_eq_simplex2_1, map_delta1_eq_simplex2_0,
        relWeights_cellEdge01, relWeights_cellEdge12]
      fin_cases v <;> norm_num
  have hv2 : (badIntermediate : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op e12 =
      (badIntermediate : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op eγ := by
    apply Subtype.ext; apply Subtype.ext; ext ⟨_, s⟩
    have : Mono hornIncl := mono_cellularPresheafOfSupport_ι hornSupport hornSupport_anti
    apply relSpace_ext hornIncl paracompactOpens_inf_mem
    · rfl
    · apply StdSimplex.weights_inj.1; ext v
      change (relWeights hornIncl (RelativeRealization.ι hornPresheaf topPt ⦋1⦌ cellEdge12
          (⟨PUnit.unit, trivial⟩, s.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom))).weights v =
        (relWeights hornIncl (unbufferedPath.1 (PUnit.unit,
          s.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom))).weights v
      rw [map_delta0_eq_simplex2_1, relWeights_cellEdge12, unbufferedPath_weights,
        simplex2OfReal_weights_one]
      fin_cases v <;> norm_num
  dsimp only at h01 h12 hγ
  rw [hcls01] at h01
  rw [hcls12] at h12
  rw [hclsγ] at hγ
  change (1 : Z2G) * _ = _ * (1 : Z2G) at h01 h12
  change Multiplicative.ofAdd (1 : ZMod 2) * _ = _ * (1 : Z2G) at hγ
  rw [one_mul, mul_one] at h01 h12
  rw [mul_one] at hγ
  rw [← hv0, ← h01, hv1, ← h12, hv2] at hγ
  have h10 : Multiplicative.ofAdd (1 : ZMod 2) = (1 : Z2G) :=
    mul_right_cancel (by rw [one_mul]; exact hγ)
  exact absurd (congrArg Multiplicative.toAdd h10) (by decide)

/-- Negative control: dropping straight-line closure on `M¹` breaks **both** inclusions in
HTT Remark 7.1.5.3 (`Map^0 ↪ badIntermediate` and `badIntermediate ↪ Map` both fail to be
weak homotopy equivalences and simplicial homotopy equivalences), and hence `badIntermediate`
is not straight-line closed. -/
example :
    ¬ simplicialGeometricWeakEquivalences
        (SSet.Subcomplex.homOfLE hornMap0_le_badIntermediate) ∧
    ¬ simplicialGeometricWeakEquivalences badIntermediate.ι ∧
    ¬ HasSimplicialHomotopyInverse (SSet.Subcomplex.homOfLE hornMap0_le_badIntermediate) ∧
    ¬ HasSimplicialHomotopyInverse badIntermediate.ι ∧
    ¬ IsStraightLineClosed hornSupport hornSupport_anti ptOver badIntermediate piecewiseTime ∧
    ¬ IsPrintedStraightLineClosed hornSupport hornSupport_anti ptOver badIntermediate := by
  have hnot1 : ¬ simplicialGeometricWeakEquivalences
      (SSet.Subcomplex.homOfLE hornMap0_le_badIntermediate) := by
    intro hwe
    have hIso : IsIso (toKanHomotopyCategory.map
        (SSet.Subcomplex.homOfLE hornMap0_le_badIntermediate)) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hwe
    have hMapEq : toKanHomotopyCategory.map badClassifier =
        toKanHomotopyCategory.map badTrivMap := by
      have hcomp : toKanHomotopyCategory.map
          (SSet.Subcomplex.homOfLE hornMap0_le_badIntermediate ≫ badClassifier) =
          toKanHomotopyCategory.map
          (SSet.Subcomplex.homOfLE hornMap0_le_badIntermediate ≫ badTrivMap) :=
        congrArg toKanHomotopyCategory.map badClassifier_on_hornMap0
      rw [Functor.map_comp, Functor.map_comp] at hcomp
      exact (cancel_epi (toKanHomotopyCategory.map
        (SSet.Subcomplex.homOfLE hornMap0_le_badIntermediate))).1 hcomp
    have hHomRep : Nonempty (SSet.Homotopy
        (kanReplacement.map badClassifier) (kanReplacement.map badTrivMap)) :=
      (KanHomotopyCategory.classOf_eq_iff_homotopy _ _).1 hMapEq
    let : BZ2.KanComplex := HigherToposTheory.SpacesVsSetSheaves.kanComplex_nerve_singleObj Z2G
    obtain ⟨r, ⟨hLeft⟩, _⟩ := hasSimplicialHomotopyInverse_kanReplacementUnit BZ2
    obtain ⟨Hrep⟩ := hHomRep
    have h1 : Nonempty (SSet.Homotopy badClassifier
        (kanReplacementUnit.app (badIntermediate : SSet.{0}) ≫
          kanReplacement.map badClassifier ≫ r)) := by
      have hNat := kanReplacementUnit.naturality badClassifier
      rw [← Category.assoc, ← hNat, Category.assoc]
      exact (equivalence_simplicialHomotopy _ BZ2).symm
        (KanHomotopyCategory.homotopy_precomp badClassifier hLeft)
    have h2 : Nonempty (SSet.Homotopy
        (kanReplacementUnit.app (badIntermediate : SSet.{0}) ≫
          kanReplacement.map badClassifier ≫ r)
        (kanReplacementUnit.app (badIntermediate : SSet.{0}) ≫
          kanReplacement.map badTrivMap ≫ r)) :=
      KanHomotopyCategory.homotopy_precomp _
        ((KanHomotopyCategory.homotopy_postcomp Hrep r).some)
    have h3 : Nonempty (SSet.Homotopy
        (kanReplacementUnit.app (badIntermediate : SSet.{0}) ≫
          kanReplacement.map badTrivMap ≫ r) badTrivMap) := by
      have hNat := kanReplacementUnit.naturality badTrivMap
      rw [← Category.assoc, ← hNat, Category.assoc]
      exact KanHomotopyCategory.homotopy_precomp badTrivMap hLeft
    have hTot : Nonempty (SSet.Homotopy badClassifier badTrivMap) :=
      (equivalence_simplicialHomotopy _ BZ2).trans h1
        ((equivalence_simplicialHomotopy _ BZ2).trans h2 h3)
    exact not_nonempty_homotopy_badClassifier_badTrivMap hTot
  have hnot2 : ¬ simplicialGeometricWeakEquivalences badIntermediate.ι := by
    intro hwe2
    apply hnot1
    have h0 := simplicialGeometricWeakEquivalences_locallyFiniteSliceMappingSpace_ι
      hornSupport hornSupport_anti paracompactOpens_inf_mem ptOver
    have hIso0 : IsIso (toKanHomotopyCategory.map hornMap0.ι) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 h0
    have hIso2 : IsIso (toKanHomotopyCategory.map badIntermediate.ι) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hwe2
    have hFac : SSet.Subcomplex.homOfLE hornMap0_le_badIntermediate ≫ badIntermediate.ι =
        hornMap0.ι := SSet.Subcomplex.homOfLE_ι _
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    have hCompIso : IsIso (toKanHomotopyCategory.map
        (SSet.Subcomplex.homOfLE hornMap0_le_badIntermediate) ≫
        toKanHomotopyCategory.map badIntermediate.ι) := by
      rw [← Functor.map_comp, hFac]; exact hIso0
    exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map badIntermediate.ι)
  have hnotStraight : ¬ IsStraightLineClosed hornSupport hornSupport_anti ptOver
      badIntermediate piecewiseTime := fun hs ↦
    hnot1 (simplicialGeometricWeakEquivalences_locallyFinite_to_intermediate
      hornSupport hornSupport_anti paracompactOpens_inf_mem ptOver
      hornMap0_le_badIntermediate piecewiseTime_zero piecewiseTime_one hs)
  exact ⟨hnot1, hnot2,
    fun h ↦ hnot1 (simplicialGeometricWeakEquivalences_of_homotopyInverse h),
    fun h ↦ hnot2 (simplicialGeometricWeakEquivalences_of_homotopyInverse h),
    hnotStraight,
    fun hp ↦ hnotStraight hp.isStraightLineClosed⟩

end

end HigherToposTheory.Examples.LocallyFiniteSupportHomotopyEquivalence
