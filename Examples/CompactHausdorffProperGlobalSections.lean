module

import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
import HigherToposTheory.Chapter7.CompactHausdorffProperGlobalSections
import Mathlib.Topology.UnitInterval

/-!
# Concrete Instances of HTT Corollary 7.3.4.11

We verify **HTT Corollary 7.3.4.11** (`HigherToposTheory.CompactHausdorffProperGlobalSections`) on
three genuinely non-trivial small compact Hausdorff topological spaces in `Type 1`:

1. **The Cantor space `CantorSpace := ULift.{1} (ℕ → Bool)`**: infinite, uncountable, totally
   disconnected, compact Hausdorff, and non-discrete, with a proper nonempty clopen cylinder
   `⊥ < cantorCylinder0 < ⊤`. We verify all three public properness theorems on `CantorSpace`.
2. **The closed unit interval `UnitIntervalSpace := ULift.{1} unitInterval`**: connected,
   uncountable, compact Hausdorff. We verify properness of global sections in both the
   `SheafToposProducts` and `CellLikeShapeEquivalence` presentations.
3. **The discrete two-point space `TwoPointSpace := ULift.{1} Bool`**: disconnected compact
   Hausdorff, carrying the non-constant moving sheaf `openSubterminal {true}` (nonempty sections
   over `{true}` and empty sections over `{false}`), confirming that `Shv(TwoPointSpace)` is
   non-trivial while its global sections geometric morphism `Γ : Shv(TwoPointSpace) ⟶ 𝒮` is
   proper.
-/

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.CompactHausdorffProperGlobalSections
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactHausdorffProperGlobalSections

noncomputable section

/-! ### 1. The Cantor space `ℕ → Bool` -/

/-- The Cantor space `ℕ → Bool`, lifted to `Type 1` (the universe of simplices of `spaces.{0}`). -/
abbrev CantorSpace : Type 1 := ULift.{1} (ℕ → Bool)

/-- The clopen cylinder `{x ∈ 2^ℕ | x(0) = true}`. -/
def cantorCylinder0 : Opens CantorSpace :=
  ⟨(fun x : CantorSpace ↦ x.down 0) ⁻¹' ({true} : Set Bool),
    (isOpen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply 0).comp continuous_uliftDown)⟩

/-- `cantorCylinder0` is a proper nonempty open subset (`⊥ < cantorCylinder0 < ⊤`), witnessing
that `CantorSpace` has a non-trivial open lattice. -/
theorem cantorCylinder0_strict_between :
    (⊥ : Opens CantorSpace) < cantorCylinder0 ∧ cantorCylinder0 < (⊤ : Opens CantorSpace) := by
  constructor
  · refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have hmem : (ULift.up (fun _ ↦ true) : CantorSpace) ∈ (⊥ : Opens CantorSpace) := by
      rw [h]; exact Set.mem_singleton true
    exact hmem
  · refine lt_of_le_of_ne le_top fun h ↦ ?_
    have hmem : (ULift.up (fun _ ↦ false) : CantorSpace) ∈ cantorCylinder0 := by
      rw [h]; trivial
    exact Bool.false_ne_true (Set.mem_singleton_iff.1 hmem)

/-- `CantorSpace` is not discrete: the singleton `{fun _ ↦ false}` is not open. -/
theorem not_isOpen_cantor_singleton :
    ¬ IsOpen ({ULift.up (fun _ ↦ false)} : Set CantorSpace) := by
  intro hopen
  have hopen' : IsOpen ({(fun _ : ℕ ↦ false)} : Set (ℕ → Bool)) := by
    have hpre : ULift.up ⁻¹' ({ULift.up (fun _ ↦ false)} : Set CantorSpace) =
        {(fun _ : ℕ ↦ false)} := by
      ext f; simp
    rw [← hpre]
    exact hopen.preimage continuous_uliftUp
  rw [isOpen_pi_iff] at hopen'
  obtain ⟨I, u, hmem, hsub⟩ := hopen' (fun _ ↦ false) rfl
  let n : ℕ := I.sup id + 1
  have hn : n ∉ I := fun hI ↦ Nat.not_succ_le_self (I.sup id) (Finset.le_sup (f := id) hI)
  let g : ℕ → Bool := fun k ↦ if k = n then true else false
  have hg : g ∈ Set.pi (I : Set ℕ) fun i ↦ u i := by
    intro i hi
    have hne : i ≠ n := fun h ↦ hn (h ▸ hi)
    change (if i = n then true else false) ∈ u i
    rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hne h))]
    exact (hmem i hi).2
  have hge : g = fun _ ↦ false := hsub hg
  have hval := congrFun hge n
  simp [g] at hval

/-- **HTT Corollary 7.3.4.11** for the Cantor space (`SheafToposProducts` presentation). -/
theorem isProperGeometricMorphism_cantorGlobalSections :
    IsProperGeometricMorphism
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism CantorSpace
        isInfinityTopos_spaces.{0}) :=
  isProperGeometricMorphism_sheafGlobalSections CantorSpace

/-- **HTT Corollary 7.3.4.11** for every geometric morphism `Shv(CantorSpace) ⟶ 𝒮`. -/
theorem isProperGeometricMorphism_cantor_any
    (p : GeometricMorphism.{0, 1} (sheavesOfSpace CantorSpace spaces.{0} : SSet.{1}) spaces.{0}) :
    IsProperGeometricMorphism p :=
  isProperGeometricMorphism_of_sheavesOfSpace_to_spaces CantorSpace p

/-- **HTT Corollary 7.3.4.11** for the Cantor space (`CellLikeShapeEquivalence` presentation). -/
theorem isProperGeometricMorphism_cantorCellLikeGlobalSections :
    IsProperGeometricMorphism
      (CellLikeShapeEquivalence.sheafGlobalSectionsGeometricMorphism CantorSpace) :=
  isProperGeometricMorphism_cellLikeSheafGlobalSections CantorSpace

/-! ### 2. The closed unit interval `[0, 1]` -/

/-- The closed unit interval `[0, 1]`, lifted to `Type 1`. -/
abbrev UnitIntervalSpace : Type 1 := ULift.{1} unitInterval

/-- **HTT Corollary 7.3.4.11** for `[0, 1]` (`SheafToposProducts` presentation). -/
theorem isProperGeometricMorphism_unitIntervalGlobalSections :
    IsProperGeometricMorphism
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism UnitIntervalSpace
        isInfinityTopos_spaces.{0}) :=
  isProperGeometricMorphism_sheafGlobalSections UnitIntervalSpace

/-- **HTT Corollary 7.3.4.11** for `[0, 1]` (`CellLikeShapeEquivalence` presentation). -/
theorem isProperGeometricMorphism_unitIntervalCellLikeGlobalSections :
    IsProperGeometricMorphism
      (CellLikeShapeEquivalence.sheafGlobalSectionsGeometricMorphism UnitIntervalSpace) :=
  isProperGeometricMorphism_cellLikeSheafGlobalSections UnitIntervalSpace

/-! ### 3. The discrete two-point space and a non-constant moving sheaf -/

/-- The discrete two-point space, lifted to `Type 1`. -/
abbrev TwoPointSpace : Type 1 := ULift.{1} Bool

/-- The clopen singleton `{b}` in `TwoPointSpace`. -/
def twoPointOpen (b : Bool) : Opens TwoPointSpace :=
  ⟨{ULift.up b}, isOpen_discrete _⟩

/-- A non-constant moving sheaf of spaces on `TwoPointSpace`: contractible over `{true}` and
empty over `{false}`. -/
def movingTwoPointSheaf : (sheavesOfSpace TwoPointSpace spaces.{0} : SSet.{1}) _⦋0⦌ :=
  openSubterminal (twoPointOpen true)

/-- `movingTwoPointSheaf` has a section over `{true}` and no section over `{false}`. -/
theorem movingTwoPointSheaf_sections :
    Nonempty ((sheafSections movingTwoPointSheaf (twoPointOpen true)) _⦋0⦌) ∧
    IsEmpty ((sheafSections movingTwoPointSheaf (twoPointOpen false)) _⦋0⦌) := by
  refine ⟨nonempty_sheafSections_openSubterminal_iff.2 le_rfl, ?_⟩
  rw [← not_nonempty_iff]
  dsimp only [movingTwoPointSheaf]
  rw [nonempty_sheafSections_openSubterminal_iff]
  intro hle
  have hmem : (ULift.up false : TwoPointSpace) ∈ twoPointOpen true := hle (Set.mem_singleton _)
  exact Bool.false_ne_true (congrArg ULift.down hmem)

/-- **HTT Corollary 7.3.4.11** for `TwoPointSpace`. -/
theorem isProperGeometricMorphism_twoPointGlobalSections :
    IsProperGeometricMorphism
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism TwoPointSpace
        isInfinityTopos_spaces.{0}) :=
  isProperGeometricMorphism_sheafGlobalSections TwoPointSpace

end

end HigherToposTheory.Examples.CompactHausdorffProperGlobalSections
