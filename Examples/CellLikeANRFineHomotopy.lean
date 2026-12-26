module

import HigherToposTheory.Chapter7.CellLikeANRFineHomotopy
import HigherToposTheory.Chapter7.CellLikeANRSourceReduction
import Mathlib.Topology.TietzeExtension

/-!
# Moving examples for `CellLikeANRFineHomotopy`

Concrete witnesses exercising:
1. Open star-refinements on `ℝ` (`exists_isStarRefinement_of_metrizable`).
2. Haver's Lemma 2 (`exists_isUVInfinityStarRefinement`) on the moving projection
   `Prod.fst : ℝ × I → ℝ`.
3. ANR close-maps homotopy (`exists_cover_homotopic_of_close_anr`) and locally finite nerve
   domination (`exists_locallyFinite_nerve_domination_anr`) on the noncompact locally compact
   `σ`-compact ANR `ℝ` and on the infinite-dimensional Hilbert cube `ℕ → I`!
-/

open HigherToposTheory
open HigherToposTheory.CellLikeANRGeometry
open HigherToposTheory.CellLikeANRHaver
open HigherToposTheory.CellLikeANRFineHomotopy
open HigherToposTheory.CellLikeANRSourceReduction
open scoped unitInterval

namespace Examples.CellLikeANRFineHomotopy

noncomputable section

private instance : TietzeExtension.{0, 0} I :=
  .of_retract ⟨Subtype.val, continuous_subtype_val⟩
    ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩ (by ext x; simp)

/-- The real line `ℝ` is a locally compact, `σ`-compact ANR. -/
private theorem anr_real : IsAbsoluteNeighborhoodRetract ℝ :=
  isAbsoluteNeighborhoodRetract_of_homeomorph
    (isAbsoluteNeighborhoodRetract_of_isOpen_tietzeExtension (isOpen_univ : IsOpen (Set.univ : Set ℝ)))
    (Homeomorph.Set.univ ℝ).symm

/-- The Hilbert cube `ℕ → I` is a compact (hence locally compact and `σ`-compact)
infinite-dimensional ANR. -/
private theorem anr_hilbertCube : IsAbsoluteNeighborhoodRetract (ℕ → I) :=
  isAbsoluteNeighborhoodRetract_of_homeomorph
    (isAbsoluteNeighborhoodRetract_of_isOpen_tietzeExtension (isOpen_univ : IsOpen (Set.univ : Set (ℕ → I))))
    (Homeomorph.Set.univ (ℕ → I)).symm

/-- Moving witness: the infinite-dimensional Hilbert cube `ℕ → I` admits arbitrarily fine locally
finite simplicial nerve dominations for every open cover. -/
example (α : Set (Set (ℕ → I))) (hα : IsOpenCover α) :
    ∃ (K : LocallyFiniteComplex ℕ) (ψ : C(ℕ → I, K.Realization)) (h : C(K.Realization, ℕ → I)),
      (∀ κ ∈ K.simplices, ∃ A ∈ α, h '' K.closedSimplex κ ⊆ A) ∧
      ∃ H : (h.comp ψ).Homotopy (ContinuousMap.id (ℕ → I)), HomotopyLimitedBy H α :=
  exists_locallyFinite_nerve_domination_anr anr_hilbertCube hα

/-- Moving witness: the noncompact locally compact ANR `ℝ` admits an open cover controlling
`α`-homotopies of close maps for the moving cover `{(n - 1, n + 1) | n : ℤ}`. -/
example :
    ∃ β : Set (Set ℝ), IsOpenCover β ∧
      ∀ {Z : Type} [TopologicalSpace Z] (f g : C(Z, ℝ)),
        MapsClose f g β →
          ∃ H : f.Homotopy g,
            HomotopyLimitedBy H (Set.range fun n : ℤ ↦ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1)) := by
  refine exists_cover_homotopic_of_close_anr anr_real ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact isOpen_Ioo
  · ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_sUnion.2
      ⟨Set.Ioo ((⌊x⌋ : ℝ) - 1) ((⌊x⌋ : ℝ) + 1), ⟨⌊x⌋, rfl⟩, ?_, ?_⟩⟩
    · linarith [Int.floor_le x]
    · exact Int.lt_floor_add_one x

/-- Moving witness: Haver's Lemma 2 (`exists_isUVInfinityStarRefinement_chain`) applies to the
non-trivial proper `UV^∞` projection `Prod.fst : ℝ × I → ℝ`. -/
example (α : Set (Set ℝ)) (hα : IsOpenCover α) :
    ∃ 𝒰 : ℕ → Set (Set ℝ), 𝒰 0 = α ∧ (∀ n, IsOpenCover (𝒰 n)) ∧
      ∀ n, IsUVInfinityStarRefinement (ContinuousMap.fst : C(ℝ × I, ℝ)) (𝒰 (n + 1)) (𝒰 n) := by
  have hp : IsProperMap (ContinuousMap.fst : C(ℝ × I, ℝ)) :=
    isProperMap_fst_of_compactSpace
  have hUV : IsUVInfinityMap (ContinuousMap.fst : C(ℝ × I, ℝ)) := by
    refine ⟨fun y ↦ ⟨(y, 0), rfl⟩, fun y ↦ ?_⟩
    refine ⟨⟨(y, 0), rfl⟩, fun U hU hSub ↦ ?_⟩
    have hComp : IsCompact ((ContinuousMap.fst : C(ℝ × I, ℝ)) ⁻¹' {y}) :=
      hp.isCompact_preimage isCompact_singleton
    have hX : IsAbsoluteNeighborhoodRetract (ℝ × I) :=
      isAbsoluteNeighborhoodRetract_of_homeomorph
        (isAbsoluteNeighborhoodRetract_of_isOpen_tietzeExtension (isOpen_univ : IsOpen (Set.univ : Set (ℝ × I))))
        (Homeomorph.Set.univ (ℝ × I)).symm
    let u₀ : U := ⟨(y, 0), hSub rfl⟩
    have hNull : (⟨fun k : (ContinuousMap.fst : C(ℝ × I, ℝ)) ⁻¹' {y} ↦ ⟨k.1, hSub k.2⟩,
        continuous_subtype_val.subtype_mk _⟩ : C(_, U)).Homotopic (ContinuousMap.const _ u₀) := by
      refine ⟨{
        toFun := fun p ↦ ⟨(y, ⟨(1 - (p.1 : ℝ)) * (p.2.1.2 : ℝ), by
          have ht0 : (0 : ℝ) ≤ p.1 := p.1.2.1
          have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
          have hs0 : (0 : ℝ) ≤ p.2.1.2 := p.2.1.2.2.1
          have hs1 : (p.2.1.2 : ℝ) ≤ 1 := p.2.1.2.2.2
          constructor <;> nlinarith⟩), hSub rfl⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_const.prodMk ?_) _
          refine Continuous.subtype_mk ?_ _
          have ht : Continuous (fun p : I × ((ContinuousMap.fst : C(ℝ × I, ℝ)) ⁻¹' {y}) ↦ (p.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have hs : Continuous (fun p : I × ((ContinuousMap.fst : C(ℝ × I, ℝ)) ⁻¹' {y}) ↦ (p.2.1.2 : ℝ)) :=
            continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
          exact (continuous_const.sub ht).mul hs
        map_zero_left := fun k ↦ by
          apply Subtype.ext
          apply Prod.ext
          · exact k.2.symm
          · apply Subtype.ext; simp
        map_one_left := fun k ↦ by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · apply Subtype.ext; simp [u₀] }⟩
    obtain ⟨V, hV_open, hFibV, hVU, hNullV⟩ :=
      exists_open_nhds_nullHomotopic hX hComp hU hSub hNull
    exact ⟨V, hV_open, hFibV, hVU, u₀, hNullV⟩
  exact exists_isUVInfinityStarRefinement_chain hp.isClosedMap hUV hα

end

end Examples.CellLikeANRFineHomotopy
