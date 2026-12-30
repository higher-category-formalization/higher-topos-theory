module

import HigherToposTheory.Chapter7.NisnevichToposHypercomplete
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Concrete witnesses for the Nisnevich ∞-topos (HTT Remark 7.2.4.22)

1. `Spec ℤ` is a Noetherian scheme of Krull dimension exactly `1` (not `0`), so its small
   Nisnevich `∞`-topos `nisnevichSheaves (Spec (.of ℤ))` has locally and globally homotopy
   dimension at most `1` and is hypercomplete.
2. `Spec ℚ` is a Noetherian scheme of Krull dimension `0`, so its small Nisnevich `∞`-topos
   has homotopy dimension at most `0` and is hypercomplete.
3. The Zariski cover `D(2) ∪ D(3) = Spec ℤ` gives a genuinely nontrivial Nisnevich distinguished
   square on `Spec ℤ` (`D(2)` misses `(2)`, `D(3)` misses `(3)`, and `(0) ∈ D(2) ∩ D(3)`).
4. The Nisnevich skyscraper sheaf at the closed point `(2) ∈ Spec ℤ` is a nonconstant Nisnevich
   sheaf on `EtaleQc (Spec (.of ℤ))`: it has two distinct global sections over `Spec ℤ`, while its
   sections over the open subscheme `D(2)` form a subsingleton.
-/

open CategoryTheory AlgebraicGeometry HigherToposTheory SSet TopologicalSpace Opposite
open HigherToposTheory.NisnevichDistinguishedSquare
open HigherToposTheory.NisnevichGeometricCover
open HigherToposTheory.NisnevichSmallSite
open HigherToposTheory.NisnevichToposHypercomplete
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.NisnevichHomotopyDimension

noncomputable section

/-- The closed point `(2)` of `Spec ℤ`. -/
def primeTwo : Spec (.of ℤ) :=
  ⟨Ideal.span {(2 : ℤ)}, Ideal.span_singleton_prime (by norm_num) |>.2 Int.prime_two⟩

/-- The closed point `(3)` of `Spec ℤ`. -/
def primeThree : Spec (.of ℤ) :=
  ⟨Ideal.span {(3 : ℤ)}, Ideal.span_singleton_prime (by norm_num) |>.2 Int.prime_three⟩

/-- The generic point `(0)` of `Spec ℤ`. -/
def genericInt : Spec (.of ℤ) :=
  ⟨⊥, Ideal.isPrime_bot⟩

/-- `Spec ℤ` has Krull dimension at most `1`. -/
theorem topologicalKrullDim_specInt_le_one : topologicalKrullDim (Spec (.of ℤ)) ≤ 1 := by
  change topologicalKrullDim (PrimeSpectrum ℤ) ≤ 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact Ring.krullDimLE_iff.1 inferInstance

/-- `Spec ℤ` does NOT have Krull dimension `≤ 0`: `(0) < (2)` is a strict chain of primes. -/
theorem not_topologicalKrullDim_specInt_le_zero : ¬ topologicalKrullDim (Spec (.of ℤ)) ≤ 0 := by
  intro h
  have h1 : (1 : WithBot ℕ∞) ≤ topologicalKrullDim (PrimeSpectrum ℤ) := by
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    have hlt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ) <
        ⟨Ideal.span {(2 : ℤ)}, Ideal.span_singleton_prime (by norm_num) |>.2 Int.prime_two⟩ := by
      refine lt_of_le_of_ne bot_le fun heq ↦ ?_
      have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := by
        have hEq : (⊥ : Ideal ℤ) = Ideal.span {(2 : ℤ)} := congrArg PrimeSpectrum.asIdeal heq
        rw [hEq]
        exact Ideal.subset_span (Set.mem_singleton (2 : ℤ))
      norm_num at h2
    exact Order.one_le_krullDim_iff.2 ⟨_, _, hlt⟩
  have h0 : (1 : WithBot ℕ∞) ≤ 0 := h1.trans h
  exact absurd h0 (by decide)

/-- The small Nisnevich `∞`-topos of `Spec ℤ` has locally homotopy dimension `≤ 1`, globally
homotopy dimension `≤ 1`, and is hypercomplete. -/
theorem nisnevichSheaves_specInt :
    IsLocallyOfHomotopyDimensionLE.{0} (nisnevichSheaves (Spec (.of ℤ)) : SSet.{1}) 1 ∧
    (∀ t, IsFinal (nisnevichSheaves (Spec (.of ℤ)) : SSet.{1}) t →
      HasHomotopyDimensionLE (nisnevichSheaves (Spec (.of ℤ)) : SSet.{1}) t 1) ∧
    hypercompletion (nisnevichSheaves (Spec (.of ℤ)) : SSet.{1}) = ⊤ :=
  ⟨isLocallyOfHomotopyDimensionLE_nisnevichSheaves (Spec (.of ℤ)) topologicalKrullDim_specInt_le_one,
   fun _ ht ↦ hasHomotopyDimensionLE_nisnevichSheaves (Spec (.of ℤ))
     topologicalKrullDim_specInt_le_one ht,
   hypercompletion_nisnevichSheaves_eq_top (Spec (.of ℤ)) topologicalKrullDim_specInt_le_one⟩

/-- `Spec ℚ` has Krull dimension at most `0`. -/
theorem topologicalKrullDim_specRat_le_zero : topologicalKrullDim (Spec (.of ℚ)) ≤ 0 := by
  change topologicalKrullDim (PrimeSpectrum ℚ) ≤ 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact Ring.krullDimLE_iff.1 inferInstance

/-- The small Nisnevich `∞`-topos of `Spec ℚ` has homotopy dimension `≤ 0` and is hypercomplete. -/
theorem nisnevichSheaves_specRat :
    (∀ t, IsFinal (nisnevichSheaves (Spec (.of ℚ)) : SSet.{1}) t →
      HasHomotopyDimensionLE (nisnevichSheaves (Spec (.of ℚ)) : SSet.{1}) t 0) ∧
    hypercompletion (nisnevichSheaves (Spec (.of ℚ)) : SSet.{1}) = ⊤ :=
  ⟨fun _ ht ↦ hasHomotopyDimensionLE_nisnevichSheaves (Spec (.of ℚ))
     topologicalKrullDim_specRat_le_zero ht,
   hypercompletion_nisnevichSheaves_eq_top (Spec (.of ℚ)) topologicalKrullDim_specRat_le_zero⟩

/-- Basic open `D(2) ⊆ Spec ℤ`. -/
def openD2 : (Spec (.of ℤ)).Opens := PrimeSpectrum.basicOpen (2 : ℤ)

/-- Basic open `D(3) ⊆ Spec ℤ`. -/
def openD3 : (Spec (.of ℤ)).Opens := PrimeSpectrum.basicOpen (3 : ℤ)

theorem primeTwo_not_mem_openD2 : primeTwo ∉ (openD2 : Set (Spec (.of ℤ))) := by
  change (2 : ℤ) ∉ primeTwo.asIdeal → False
  intro h
  exact h (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))

theorem primeThree_not_mem_openD3 : primeThree ∉ (openD3 : Set (Spec (.of ℤ))) := by
  change (3 : ℤ) ∉ primeThree.asIdeal → False
  intro h
  exact h (Ideal.subset_span (Set.mem_singleton (3 : ℤ)))

theorem genericInt_mem_openD2_inter_openD3 :
    genericInt ∈ (openD2 : Set (Spec (.of ℤ))) ∩ (openD3 : Set (Spec (.of ℤ))) := by
  constructor
  · change (2 : ℤ) ∉ (⊥ : Ideal ℤ); norm_num
  · change (3 : ℤ) ∉ (⊥ : Ideal ℤ); norm_num

/-- `D(2)` and `D(3)` cover `Spec ℤ` and form a genuinely nontrivial Nisnevich distinguished
square on `Spec ℤ`. -/
theorem isNisnevichDistinguished_openD2_openD3 :
    IsNisnevichDistinguished openD2.ι openD3.ι where
  openImmersion := inferInstance
  etale := inferInstance
  isIso_closedComplement := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    ext z
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    have hnot2 : closedComplementι openD2.ι z ∉ (openD2 : Set (Spec (.of ℤ))) := by
      have hmem : closedComplementι openD2.ι z ∈ Set.range (closedComplementι openD2.ι) := ⟨z, rfl⟩
      rw [range_closedComplementι, Scheme.Opens.range_ι] at hmem
      exact hmem
    have h2 : (2 : ℤ) ∈ (closedComplementι openD2.ι z).asIdeal := by
      by_contra h
      exact hnot2 h
    have h3 : closedComplementι openD2.ι z ∈ (openD3 : Set (Spec (.of ℤ))) := by
      change (3 : ℤ) ∉ (closedComplementι openD2.ι z).asIdeal
      intro h3_mem
      have h1 : (1 : ℤ) ∈ (closedComplementι openD2.ι z).asIdeal := by
        have := (closedComplementι openD2.ι z).asIdeal.sub_mem h3_mem h2
        norm_num at this
        exact this
      exact (closedComplementι openD2.ι z).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := openD3.ι) (g := closedComplementι openD2.ι)
      ⟨closedComplementι openD2.ι z, h3⟩ z rfl
    exact ⟨w, hw⟩

/-- The Nisnevich skyscraper sheaf at `(2) ∈ Spec ℤ` is a nonconstant Nisnevich sheaf: it has
two distinct global sections over `Spec ℤ`, while its sections over `D(2)` form a subsingleton. -/
theorem nisnevichSkyscraperSheaf_primeTwo_nonconstant :
    Presheaf.IsSheaf (nisnevichEtaleQcTopology (Spec (.of ℤ)))
      (nisnevichSkyscraperSheaf (Spec (.of ℤ)) primeTwo) ∧
    Nontrivial ((nisnevichSkyscraperSheaf (Spec (.of ℤ)) primeTwo).obj
      (op (EtaleQc.base (Spec (.of ℤ))))) ∧
    Subsingleton ((nisnevichSkyscraperSheaf (Spec (.of ℤ)) primeTwo).obj
      (op (EtaleQc.openSub (EtaleQc.base (Spec (.of ℤ))) openD2))) := by
  refine ⟨isSheaf_nisnevichSkyscraperSheaf (Spec (.of ℤ)) primeTwo, ?_, ?_⟩
  · refine ⟨⟨fun _ ↦ ULift.up True, fun _ ↦ ULift.up False, fun h ↦ ?_⟩⟩
    let t₀ : { t : Spec ((Spec (.of ℤ)).residueField primeTwo) ⟶ (EtaleQc.base (Spec (.of ℤ))).scheme //
        t ≫ (EtaleQc.base (Spec (.of ℤ))).hom = (Spec (.of ℤ)).fromSpecResidueField primeTwo } :=
      ⟨(Spec (.of ℤ)).fromSpecResidueField primeTwo, Category.comp_id _⟩
    have hEq := congrFun h t₀
    exact true_ne_false (congrArg ULift.down hEq)
  · refine ⟨fun φ ψ ↦ funext fun ⟨t, ht⟩ ↦ ?_⟩
    exfalso
    have hne : Nonempty (Spec ((Spec (.of ℤ)).residueField primeTwo)) := inferInstance
    obtain ⟨pt⟩ := hne
    have himg : openD2.ι (t pt) = primeTwo := by
      let t' : Spec ((Spec (.of ℤ)).residueField primeTwo) ⟶ (openD2 : Scheme.{0}) := t
      have ht' : t' ≫ openD2.ι = (Spec (.of ℤ)).fromSpecResidueField primeTwo :=
        (congrArg (t' ≫ ·) (Category.comp_id openD2.ι).symm).trans ht
      have h1 : openD2.ι (t' pt) = ((Spec (.of ℤ)).fromSpecResidueField primeTwo) pt :=
        congrArg (fun f : Spec ((Spec (.of ℤ)).residueField primeTwo) ⟶ Spec (.of ℤ) ↦ f pt) ht'
      exact h1.trans (Scheme.fromSpecResidueField_apply primeTwo pt)
    have hmem : primeTwo ∈ (openD2 : Set (Spec (.of ℤ))) := himg ▸ (t pt).2
    exact primeTwo_not_mem_openD2 hmem

end

end HigherToposTheory.Examples.NisnevichHomotopyDimension
