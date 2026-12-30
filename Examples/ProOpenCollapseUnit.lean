module

import all Examples.ProOpenInverseImage
import all Examples.ProOpenSheafRestriction
import HigherToposTheory.Chapter7.ClosedSubtoposPullbackSheaves
import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter6.AdjunctionCounits
import Mathlib.RingTheory.Spectrum.Prime.Topology
import HigherToposTheory.Chapter7.ProOpenCollapseUnit

/-! The collapse unit at two lifted prime opens of `Spec ℤ`. -/

open CategoryTheory Opposite SSet TopologicalSpace PrimeSpectrum
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.ProOpenSheafRestriction.CollapseUnitExamples

open InverseImageExamples MonotoneCollage

private def primeOpen (n : ℕ) : CompactOpen SpecZ :=
  ⟨⟨liftedBasicOpen n, isOpen_liftedBasicOpen n⟩, isCompact_liftedBasicOpen n⟩

private theorem trace_primeOpen_eq_top (p q : ℕ) [Fact p.Prime]
    (hq : q.Prime) (hqp : q ≠ p) :
    ((liftedSpecZFilter p).trace (primeOpen q)).1 = ⊤ := by
  apply top_unique
  intro x _
  exact (liftedSpecZFilter p).core_subset (basicOpen_mem_of_ne p hq hqp) x.2

private theorem trace_primeOpen_ne_top (p : ℕ) [Fact p.Prime] :
    ((liftedSpecZFilter p).trace (primeOpen p)).1 ≠ ⊤ := by
  intro h
  have hx : (⟨liftedPrimePoint p, liftedPrimePoint_mem_core p⟩ : (liftedSpecZFilter p).core) ∈
      ((liftedSpecZFilter p).trace (primeOpen p)).1 :=
    h.symm ▸ Set.mem_univ _
  exact (mem_basicOpen _ _).1 hx (Ideal.mem_span_singleton_self _)

set_option backward.isDefEq.respectTransparency false in
example [Fact (Nat.Prime 2)]
    (G : nerve (MonotoneCollage (liftedSpecZFilter 2).trace)ᵒᵖ ⟶ spaces.{0}) :
    let 𝓕 := liftedSpecZFilter 2
    (𝓕.trace (primeOpen 3)).1 = ⊤ ∧ (𝓕.trace (primeOpen 2)).1 ≠ ⊤ ∧
      ∀ n : ℕ, n = 2 ∨ n = 3 →
        ((𝓕.collapsePrecompositionUnit.component (functionSpaceVertexEquiv _ spaces.{0} G)).map
          (evalAtVertex (posetOpVertex (source (primeOpen n))) spaces.{0})).edge =
        (posetRestrictionEdge G (target_le_source.2 (le_refl (𝓕.trace (primeOpen n))))).edge := by
  exact ⟨trace_primeOpen_eq_top 2 3 Nat.prime_three (by decide), trace_primeOpen_ne_top 2,
    fun n _ ↦ (liftedSpecZFilter 2).collapsePrecompositionUnit_evalSource G (primeOpen n)⟩

private noncomputable abbrev primeSheaf (n : ℕ) := openSubterminal.{0} (primeOpen n).1

private noncomputable abbrev pulledPrimeSheaf (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  (sheafPullback (liftedSpecZFilter p).inclusion).app (op ⦋0⦌) (primeSheaf n)

private theorem pullSections_iff (p : ℕ) [Fact p.Prime] (n : ℕ)
    (V : Opens (liftedSpecZFilter p).core) :
    Nonempty ((sheafSections (pulledPrimeSheaf p n) V) _⦋0⦌) ↔
      V ≤ ((liftedSpecZFilter p).trace (primeOpen n)).1 := by
  let : (sheavesOfSpace (liftedSpecZFilter p).core spaces.{0} : SSet.{1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace (liftedSpecZFilter p).core).quasicategory
  obtain ⟨i⟩ := ClosedSubtoposPullback.nonempty_iso_sheafPullback_openSubterminal
    (liftedSpecZFilter p).inclusion (primeOpen n).1
  have ⟨f⟩ := (nonempty_homotopyHom_iff_nonempty_edge _ _).1 ⟨i.hom⟩
  have ⟨g⟩ := (nonempty_homotopyHom_iff_nonempty_edge _ _).1 ⟨i.inv⟩
  exact ⟨fun h ↦ nonempty_sheafSections_openSubterminal_iff.1
      (nonempty_sheafSections_of_edge f V h),
    fun h ↦ nonempty_sheafSections_of_edge g V
      (nonempty_sheafSections_openSubterminal_iff.2 h)⟩

private theorem trace_primeOpen_has_generic (p : ℕ) [Fact p.Prime] :
    (((liftedSpecZFilter p).trace (primeOpen p)).1 :
      Set (liftedSpecZFilter p).core).Nonempty := by
  let x : SpecZ := ⟨Examples.zeroPoint⟩
  have hx (n : ℤ) (hn : n ≠ 0) : x ∈ liftedBasicOpen n := by
    exact (mem_basicOpen n _).2 (show n ∉ (⊥ : Ideal ℤ) from hn)
  have hcore : x ∈ (liftedSpecZFilter p).core := by
    rw [CompactOpenFilter.mem_core]
    rintro V ⟨_, _, n, hn, hnV⟩
    exact hnV (hx n (fun h ↦ hn (h ▸ dvd_zero _)))
  refine ⟨⟨x, hcore⟩, hx _ ?_⟩
  exact_mod_cast (Fact.out : p.Prime).ne_zero

set_option backward.isDefEq.respectTransparency false in
/-- Over the core of the filter at `(2)`, the two original legs have distinct targets.
The same comparison carries both legs to the chosen pullback unit. The subterminal
represented by `D(2)` has a section at its proper trace and no section on the core. -/
example [Fact (Nat.Prime 2)]
    (η : AdjunctionUnitTransformation (sheafPullback (liftedSpecZFilter 2).inclusion)
      (sheafDirectImage (liftedSpecZFilter 2).inclusion spaces.{0})) (hη : η.IsUnit) :
    let 𝓕 := liftedSpecZFilter 2
    ∃ c : mapHomotopyCategory (coherentSheafRestriction SpecZ spaces.{0}) ⋙
        mapHomotopyCategory 𝓕.compactOpenExtension ≅
      mapHomotopyCategory (sheafPullback 𝓕.inclusion) ⋙
        mapHomotopyCategory (coherentSheafRestriction 𝓕.core spaces.{0}),
      (∀ n : ℕ, n = 2 ∨ n = 3 →
        let U := primeOpen n
        let F := primeSheaf n
        let K := 𝓕.trace U
        let ev := (compactOpenSheaves 𝓕.core spaces.{0}).ι ≫
          evalAtVertex (posetOpVertex K) spaces.{0}
        ∃ h : (mapHomotopyCategory ev).obj
            ((mapHomotopyCategory (coherentSheafRestriction 𝓕.core spaces.{0})).obj
              (HomotopyCategory.mk (pulledPrimeSheaf 2 n))) =
              HomotopyCategory.mk (sheafValue (pulledPrimeSheaf 2 n) K.1),
          homMk (𝓕.collageLegAtStage F K (U := U) le_rfl) ≫
            (mapHomotopyCategory ev).map (c.hom.app (HomotopyCategory.mk F)) ≫ eqToHom h =
            homMk (𝓕.chosenPullbackUnitAtStage η F U)) ∧
      (𝓕.trace (primeOpen 3)).1 = ⊤ ∧
      (((𝓕.trace (primeOpen 2)).1 : Set 𝓕.core)).Nonempty ∧
      Nonempty ((sheafSections (pulledPrimeSheaf 2 2) (𝓕.trace (primeOpen 2)).1) _⦋0⦌) ∧
      ¬ Nonempty ((sheafSections (pulledPrimeSheaf 2 2) ⊤) _⦋0⦌) := by
  let 𝓕 := liftedSpecZFilter 2
  obtain ⟨c, hc⟩ := 𝓕.exists_pullbackUnitAtStages η hη
  refine ⟨c, fun n _ ↦ ⟨_, hc (primeSheaf n) (primeOpen n)⟩,
    trace_primeOpen_eq_top 2 3 Nat.prime_three (by decide), trace_primeOpen_has_generic 2,
    (pullSections_iff 2 2 _).2 le_rfl, fun h ↦ ?_⟩
  exact trace_primeOpen_ne_top 2 (top_unique ((pullSections_iff 2 2 ⊤).1 h))

set_option backward.isDefEq.respectTransparency false in
/-- Restricting from the whole core to the generic trace adds the literal stage `D(2)`
to the index. The cocone comparison is a single join simplex over the original base. -/
example [Fact (Nat.Prime 2)] (F₀ : nerve (CompactOpen SpecZ)ᵒᵖ ⟶ spaces.{0}) :
    let 𝓕 := liftedSpecZFilter 2
    let K := 𝓕.trace (primeOpen 2)
    let J := nerve (𝓕.Neighborhood (⊤ : CompactOpen 𝓕.core))ᵒᵖ
    let J' := nerve (𝓕.Neighborhood K)ᵒᵖ
    (¬ (⊤ : CompactOpen 𝓕.core) ≤ 𝓕.trace (primeOpen 2)) ∧
      ∃ (stage : 𝓕.Neighborhood K)
        (q' : simplicialJoin J' (Δ[0] : SSet.{1}) ⟶ spaces.{0})
        (w : simplicialJoin J (Δ[1] : SSet.{1}) ⟶ spaces.{0}),
        stage.1 = primeOpen 2 ∧ IsColimitDiagram q' ∧
        simplicialJoinBifunctor.map (𝟙 J ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ w =
          simplicialJoinBifunctor.map (nerveMap
            (𝓕.neighborhoodIncl (show K ≤ ⊤ from le_top)).monotone.functor.op ×ₘ
              𝟙 (Δ[0] : SSet.{1})) ≫ q' := by
  let 𝓕 := liftedSpecZFilter 2
  let K := 𝓕.trace (primeOpen 2)
  have h : K ≤ (⊤ : CompactOpen 𝓕.core) := le_top
  obtain ⟨q, q', w, hq, hq', hb, hs, ht, ha⟩ := 𝓕.exists_neighborhoodCocone_restriction F₀ h
  refine ⟨fun htop ↦ trace_primeOpen_ne_top 2 (top_unique ?_), ⟨primeOpen 2, le_rfl⟩,
    q', w, rfl, hq', ht⟩
  exact fun x hx ↦ htop hx

set_option backward.isDefEq.respectTransparency false in
/-- The actual restriction on the chosen pullback of the `D(2)` subterminal goes from a
whole-core value with no sections to its inhabited generic-trace value. -/
example [Fact (Nat.Prime 2)]
    (η : AdjunctionUnitTransformation (sheafPullback (liftedSpecZFilter 2).inclusion)
      (sheafDirectImage (liftedSpecZFilter 2).inclusion spaces.{0})) (hη : η.IsUnit) :
    let 𝓕 := liftedSpecZFilter 2
    let F₀ := compactOpensInclusion SpecZ ≫ sheafDiagram (primeSheaf 2)
    let K := 𝓕.trace (primeOpen 2)
    let p := 𝓕.neighborhoodBase F₀ ⊤
    let p' := 𝓕.neighborhoodBase F₀ K
    ∃ (q : (simplicialUndercategory p) _⦋0⦌)
      (q' : (simplicialUndercategory p') _⦋0⦌),
      (simplicialUndercategoryProjection p).app (op ⦋0⦌) q =
        sheafValue (pulledPrimeSheaf 2 2) ⊤ ∧
      (simplicialUndercategoryProjection p').app (op ⦋0⦌) q' =
        sheafValue (pulledPrimeSheaf 2 2) K.1 ∧
      Nonempty (Edge q ((𝓕.neighborhoodChange F₀ (show K ≤ ⊤ from le_top)).app (op ⦋0⦌) q')) ∧
      ¬ Nonempty ((sheafSections (pulledPrimeSheaf 2 2) ⊤) _⦋0⦌) := by
  let 𝓕 := liftedSpecZFilter 2
  let K := 𝓕.trace (primeOpen 2)
  obtain ⟨q, hq, hcolim, hmap⟩ := 𝓕.exists_pullbackNeighborhoodRestriction (primeSheaf 2) η hη
  obtain ⟨e, he⟩ := hmap ⊤ K le_top
  exact ⟨q ⊤, q K, hq ⊤, hq K, ⟨e⟩,
    fun h ↦ trace_primeOpen_ne_top 2 (top_unique ((pullSections_iff 2 2 ⊤).1 h))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The coherent comparison at the nonconstant `D(2)` subterminal is represented by an
equivalence of compact-open sheaves over the core with its proper generic-point trace. -/
example [Fact (Nat.Prime 2)]
    (η : AdjunctionUnitTransformation (sheafPullback (liftedSpecZFilter 2).inclusion)
      (sheafDirectImage (liftedSpecZFilter 2).inclusion spaces.{0})) (hη : η.IsUnit) :
    let 𝓕 := liftedSpecZFilter 2
    let F := primeSheaf 2
    ∃ e : Edge ((coherentSheafRestriction SpecZ spaces.{0} ≫ 𝓕.compactOpenExtension).app (op ⦋0⦌) F)
      ((sheafPullback 𝓕.inclusion ≫ coherentSheafRestriction 𝓕.core spaces.{0}).app (op ⦋0⦌) F),
      IsIso (homMk e) ∧ (𝓕.trace (primeOpen 2)).1 ≠ ⊤ := by
  obtain ⟨β, γ, α, hβ, hγ, hi, he, hF⟩ := (liftedSpecZFilter 2).exists_pullbackUnitComparisonHomotopy η hη
  exact ⟨SliceClassification.homEdge α (primeSheaf 2), hF _, trace_primeOpen_ne_top 2⟩

end HigherToposTheory.ProOpenSheafRestriction.CollapseUnitExamples
