module

public import HigherToposTheory.Chapter7.ClassicalDimensionComparison
public import HigherToposTheory.Chapter7.CoveringDimensionSpheres
public import HigherToposTheory.Chapter7.LocalCoveringDimension
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Topology
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Order.T5

/-!
# Classical Dimension Coincidence, Printed Frontier Wording, and Non-Separable Separation (HTT Remark 7.2.3.4)

Complements `InductiveAndInverseLimitDim.lean`, `InductiveDimensionOne.lean`,
`InductiveDimensionComparison.lean`, `CoveringDimensionComparison.lean`, and
`ClassicalDimensionComparison.lean` to complete **HTT Remark 7.2.3.4** (April 9, 2017,
[PDF p. 756](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=756), printed p. 738):

1. **Literal Printed Parenthetical Wording vs Classical Brouwer–Čech `Ind`**:
   - `HasPrintedLargeInductiveDimLE`: formalizes the literal parenthetical wording on printed
     p. 738 (every closed `K ⊆ U` has an open neighborhood `V` whose frontier has *small*
     inductive dimension `≤ n - 1`).
   - `hasPrintedLargeInductiveDimLE_iff_hasLargeInductiveDimLE`: on every second-countable `T3`
     space (in particular every separable metrizable space), this literal wording agrees with
     classical Brouwer–Čech `HasLargeInductiveDimLE` for all `n : ℕ`.
   - `hasClassicalDimLE_tfae_separable_metrizable`: 5-way finite-level TFAE on separable
     metrizable spaces identifying `HasCoveringDimLE`, `HasFiniteCoveringDimLE`,
     `HasSmallInductiveDimLE`, `HasLargeInductiveDimLE`, and `HasPrintedLargeInductiveDimLE`.
2. **Locally Compact Hausdorff Separation & Printed-vs-Classical `Ind` Divergence**:
   - `DeletedCompactPlank κ`: `(OnePoint κ × OnePoint ℕ) \ {(∞, ∞)}` for an uncountable discrete
     type `κ`. It is an open (hence locally compact Hausdorff) subspace of the 0-dimensional
     compact Hausdorff space `OnePoint κ × OnePoint ℕ`, yet satisfies `smallInductiveDim = 0`,
     `largeInductiveDim = 1`, and `coveringDim = 1`.
   - On the product `DeletedCompactPlank κ₁ × DeletedCompactPlank κ₂` with
     `#(DeletedCompactPlank κ₂) < #κ₁`, `HasSmallInductiveDimLE _ 0` and
     `HasPrintedLargeInductiveDimLE _ 1` hold while `¬ HasLargeInductiveDimLE _ 1`, formally
     separating the literal printed p. 738 parenthetical wording from classical `Ind` on a locally
     compact Hausdorff space.
3. **Normal Hausdorff Separation & Stone–Čech Formal-Property Contrast (Dowker's Space `M`)**:
   - `DowkerSpace`: Dowker's normal Hausdorff space (Dowker 1955; Engelking, *Dimension Theory*,
     Example 2.2.11), built as a subspace of `[0, ω₁) × [0, 1]`.
   - Proves `NormalSpace DowkerSpace`, `T2Space DowkerSpace`, `smallInductiveDim DowkerSpace = 0`,
     `largeInductiveDim DowkerSpace = 1`, `¬ HasFiniteCoveringDimLE DowkerSpace 0`, and
     `HasFiniteCoveringDimLE DowkerSpace 1`.
   - Contrasts formal properties of `dim` and `ind` across Stone–Čech compactification
     (HTT Remarks 7.2.3.2 & 7.2.3.4): while `HasFiniteCoveringDimLE X n ↔ HasCoveringDimLE (StoneCech X) n`
     holds for every normal space, `smallInductiveDim DowkerSpace = 0` whereas
     `¬ HasSmallInductiveDimLE (StoneCech DowkerSpace) 0` and
     `coveringDim (StoneCech DowkerSpace) = 1`.
4. **Concrete Separable Metrizable Evaluations**:
   - `smallInductiveDim_unitInterval`, `largeInductiveDim_unitInterval`, `smallInductiveDim_real`,
     and `largeInductiveDim_real`: exact values `ind = Ind = dim = 1` on `[0, 1]` and `ℝ`.

## References & Provenance

- J. Lurie, *Higher Topos Theory* (April 9, 2017 PDF), Remark 7.2.3.4 (PDF p. 756, printed p. 738)
  and Remark 7.2.3.2 (PDF p. 755, printed p. 737).
- C. H. Dowker, *Local dimension of normal spaces*, Quart. J. Math. Oxford (2) **6** (1955),
  101–120 (Example M).
- R. Engelking, *Dimension Theory*, North-Holland (1978), Example 2.2.11.
- All Lean proofs in this module are original, built atop Mathlib and the mounted Book modules
  `InductiveAndInverseLimitDim`, `InductiveDimensionComparison`, `CoveringDimensionComparison`,
  `ClassicalDimensionComparison`, `CoveringDimension`, `CoveringDimensionSpheres`, and
  `LocalCoveringDimension`.
-/

public section

open Filter Set TopologicalSpace Topology
open scoped Cardinal Ordinal Topology unitInterval

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Literal Printed p. 738 Parenthetical Wording & Separable Metrizable TFAE -/

/-- **Literal printed p. 738 parenthetical wording of HTT Remark 7.2.3.4.**
On printed p. 738 (PDF p. 756), Lurie parenthetically writes *"every point of `X` (every closed
subset of `X`) has arbitrarily small open neighborhoods `U` such that `∂ U` has small inductive
dimension `≤ n - 1`"*. This predicate records that literal reading (requiring `HasSmallInductiveDimLE`
on the frontier rather than recursing on `HasLargeInductiveDimLE`). -/
@[expose]
def HasPrintedLargeInductiveDimLE (X : Type u) [TopologicalSpace X] : ℕ → Prop
  | 0 =>
    ∀ (K U : Set X), IsClosed K → IsOpen U → K ⊆ U →
      ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ frontier V = ∅
  | n + 1 =>
    ∀ (K U : Set X), IsClosed K → IsOpen U → K ⊆ U →
      ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ HasSmallInductiveDimLE (frontier V) n

theorem hasPrintedLargeInductiveDimLE_zero_iff (X : Type u) [TopologicalSpace X] :
    HasPrintedLargeInductiveDimLE X 0 ↔ HasLargeInductiveDimLE X 0 :=
  Iff.rfl

theorem HasLargeInductiveDimLE.hasPrintedLargeInductiveDimLE {X : Type u} [TopologicalSpace X]
    [T1Space X] {n : ℕ} (h : HasLargeInductiveDimLE X n) :
    HasPrintedLargeInductiveDimLE X n := by
  cases n with
  | zero => exact h
  | succ n =>
    intro K U hKc hUo hKU
    obtain ⟨V, hVo, hKV, hVU, hFr⟩ := h K U hKc hUo hKU
    exact ⟨V, hVo, hKV, hVU, hFr.hasSmallInductiveDimLE⟩

/-- Any space with `ind X ≤ n` automatically satisfies the literal printed p. 738 parenthetical
bound at level `n + 1` (by taking `V = U` and applying subspace heredity of `ind`). -/
theorem HasSmallInductiveDimLE.hasPrintedLargeInductiveDimLE_succ {X : Type u} [TopologicalSpace X]
    {n : ℕ} (h : HasSmallInductiveDimLE X n) :
    HasPrintedLargeInductiveDimLE X (n + 1) := by
  intro K U _ hUo hKU
  exact ⟨U, hUo, hKU, Subset.rfl, h.of_subtype (frontier U)⟩

/-- On every second-countable `T3` space (in particular every separable metrizable space), the
literal printed p. 738 parenthetical wording agrees with classical Brouwer–Čech large inductive
dimension at every finite level `n : ℕ`. -/
theorem hasPrintedLargeInductiveDimLE_iff_hasLargeInductiveDimLE (X : Type u) [TopologicalSpace X]
    [T3Space X] [SecondCountableTopology X] (n : ℕ) :
    HasPrintedLargeInductiveDimLE X n ↔ HasLargeInductiveDimLE X n := by
  cases n with
  | zero => exact Iff.rfl
  | succ n =>
    constructor
    · intro h K U hKc hUo hKU
      obtain ⟨V, hVo, hKV, hVU, hFr⟩ := h K U hKc hUo hKU
      exact ⟨V, hVo, hKV, hVU, (InductiveDimensionComparison.small_iff_large n).mp hFr⟩
    · exact HasLargeInductiveDimLE.hasPrintedLargeInductiveDimLE

/-- **HTT Remark 7.2.3.4 (all-level separable metrizable coincidence).** For every separable
metrizable space `X` and every `n : ℕ`, covering dimension, finite covering dimension, small
inductive dimension, classical large inductive dimension, and the literal printed p. 738
parenthetical bound all coincide. -/
theorem hasClassicalDimLE_tfae_separable_metrizable (X : Type u) [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] (n : ℕ) :
    List.TFAE
      [ HasCoveringDimLE X n
      , HasFiniteCoveringDimLE X n
      , HasSmallInductiveDimLE X n
      , HasLargeInductiveDimLE X n
      , HasPrintedLargeInductiveDimLE X n ] := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  tfae_have 1 ↔ 2 := hasCoveringDimLE_iff_hasFiniteCoveringDimLE
  tfae_have 2 → 3 := CoveringDimensionComparison.small_of_cover
  tfae_have 3 ↔ 4 := InductiveDimensionComparison.small_iff_large n
  tfae_have 4 → 1 := HasLargeInductiveDimLE.hasCoveringDimLE
  tfae_have 5 ↔ 4 := hasPrintedLargeInductiveDimLE_iff_hasLargeInductiveDimLE X n
  tfae_finish

/-! ### Section 2: Deleted Compactified Plank & Printed-vs-Classical `Ind` Separation -/

/-- The deleted compactified plank `(OnePoint κ × OnePoint ℕ) \ {(∞, ∞)}` equipped with the
subspace topology from `OnePoint κ × OnePoint ℕ`. When `κ` is discrete, this is an open
(hence locally compact Hausdorff) subspace of the 0-dimensional compact Hausdorff space
`OnePoint κ × OnePoint ℕ`. -/
abbrev DeletedCompactPlank (κ : Type u) [TopologicalSpace κ] : Type u :=
  { p : OnePoint κ × OnePoint ℕ // p ≠ (OnePoint.infty, OnePoint.infty) }

/-- The ambient compactification `OnePoint κ × OnePoint ℕ` of a discrete space `κ` times `ℕ` is
compact Hausdorff and 0-dimensional in `dim`, `ind`, and `Ind`. -/
theorem hasCoveringDimLE_zero_onePoint_prod_nat (κ : Type u) [TopologicalSpace κ]
    [DiscreteTopology κ] :
    HasCoveringDimLE (OnePoint κ × OnePoint ℕ) 0 ∧
    HasSmallInductiveDimLE (OnePoint κ × OnePoint ℕ) 0 ∧
    HasLargeInductiveDimLE (OnePoint κ × OnePoint ℕ) 0 := by
  have hTD : TotallyDisconnectedSpace (OnePoint κ × OnePoint ℕ) := inferInstance
  have hDim : HasCoveringDimLE (OnePoint κ × OnePoint ℕ) 0 :=
    ((hasCoveringDimLE_zero_tfae_compact_t2 (OnePoint κ × OnePoint ℕ)).out 1 4).mpr hTD
  exact ⟨hDim,
    ((hasCoveringDimLE_zero_tfae_compact_t2 (OnePoint κ × OnePoint ℕ)).out 1 2).mp hDim,
    ((hasCoveringDimLE_zero_tfae_compact_t2 (OnePoint κ × OnePoint ℕ)).out 1 3).mp hDim⟩

theorem locallyCompactSpace_deletedCompactPlank (κ : Type u) [TopologicalSpace κ]
    [DiscreteTopology κ] :
    LocallyCompactSpace (DeletedCompactPlank κ) := by
  have hOpen : IsOpen { p : OnePoint κ × OnePoint ℕ | p ≠ (OnePoint.infty, OnePoint.infty) } :=
    isClosed_singleton.isOpen_compl
  exact hOpen.locallyCompactSpace

/-- The deleted compactified plank has small inductive dimension `0` (inherited from its compact
Hausdorff 0-dimensional ambient space). -/
theorem hasSmallInductiveDimLE_zero_deletedCompactPlank (κ : Type u) [TopologicalSpace κ]
    [DiscreteTopology κ] :
    HasSmallInductiveDimLE (DeletedCompactPlank κ) 0 :=
  (hasCoveringDimLE_zero_onePoint_prod_nat κ).2.1.of_subtype
    { p : OnePoint κ × OnePoint ℕ | p ≠ (OnePoint.infty, OnePoint.infty) }

theorem smallInductiveDim_deletedCompactPlank (κ : Type u) [TopologicalSpace κ]
    [DiscreteTopology κ] :
    smallInductiveDim (DeletedCompactPlank κ) = ((0 : ℕ∞) : WithBot ℕ∞) := by
  have : Nonempty (DeletedCompactPlank κ) := ⟨⟨(OnePoint.infty, (0 : ℕ)), by simp⟩⟩
  apply le_antisymm
  · exact (smallInductiveDim_le_nat_iff _ 0).mpr (hasSmallInductiveDimLE_zero_deletedCompactPlank κ)
  · unfold smallInductiveDim
    simp only [not_isEmpty_of_nonempty, ↓reduceIte, WithBot.coe_le_coe]
    exact le_sInf fun d _ ↦ bot_le

/-- Right edge `A = {∞} × ℕ` inside `DeletedCompactPlank κ`. -/
private def plankRightEdge (κ : Type u) [TopologicalSpace κ] : Set (DeletedCompactPlank κ) :=
  { p | p.1.1 = OnePoint.infty }

/-- Top edge `B = κ × {∞}` inside `DeletedCompactPlank κ`. -/
private def plankTopEdge (κ : Type u) [TopologicalSpace κ] : Set (DeletedCompactPlank κ) :=
  { p | p.1.2 = OnePoint.infty }

private theorem isClosed_plankRightEdge (κ : Type u) [TopologicalSpace κ] :
    IsClosed (plankRightEdge κ) :=
  OnePoint.isClosed_infty.preimage (continuous_fst.comp continuous_subtype_val)

private theorem isClosed_plankTopEdge (κ : Type u) [TopologicalSpace κ] :
    IsClosed (plankTopEdge κ) :=
  OnePoint.isClosed_infty.preimage (continuous_snd.comp continuous_subtype_val)

private theorem disjoint_plankEdges (κ : Type u) [TopologicalSpace κ] :
    Disjoint (plankRightEdge κ) (plankTopEdge κ) := by
  rw [Set.disjoint_left]
  intro p hpA hpB
  exact p.2 (Prod.ext hpA hpB)

/-- Every open neighborhood of `(∞, ↑n)` in `DeletedCompactPlank κ` contains `(↑x, ↑n)` for all
but finitely many `x : κ`. -/
private theorem exists_finite_compl_mem_of_mem_open_rightEdge {κ : Type u} [TopologicalSpace κ]
    [DiscreteTopology κ] {V : Set (DeletedCompactPlank κ)} (hVo : IsOpen V) (n : ℕ)
    (hn : (⟨(OnePoint.infty, (n : OnePoint ℕ)), by simp⟩ : DeletedCompactPlank κ) ∈ V) :
    ∃ F : Set κ, F.Finite ∧ ∀ x : κ, x ∉ F →
      (⟨((x : OnePoint κ), (n : OnePoint ℕ)), by simp⟩ : DeletedCompactPlank κ) ∈ V := by
  obtain ⟨W, hWo, hWEq⟩ := isOpen_induced_iff.mp hVo
  have hMem : ((OnePoint.infty : OnePoint κ), (n : OnePoint ℕ)) ∈ W := by
    have hn' : (⟨(OnePoint.infty, (n : OnePoint ℕ)), by simp⟩ : DeletedCompactPlank κ) ∈
        Subtype.val ⁻¹' W := hWEq.symm ▸ hn
    exact hn'
  obtain ⟨U₁, U₂, hU₁o, _, hInfU₁, hnU₂, hProdSub⟩ := isOpen_prod_iff.mp hWo _ _ hMem
  have hComp : IsCompact (((↑) : κ → OnePoint κ) ⁻¹' U₁)ᶜ :=
    (OnePoint.isOpen_iff_of_mem' hInfU₁).mp hU₁o |>.1
  refine ⟨(((↑) : κ → OnePoint κ) ⁻¹' U₁)ᶜ, hComp.finite_of_discrete, fun x hx ↦ ?_⟩
  have hxU₁ : (x : OnePoint κ) ∈ U₁ := by
    by_contra hNot
    exact hx hNot
  have hInW : ((x : OnePoint κ), (n : OnePoint ℕ)) ∈ W := hProdSub (Set.mk_mem_prod hxU₁ hnU₂)
  rw [← hWEq]
  exact hInW

/-- For fixed `x : κ`, the sequence `(↑x, ↑n)` converges to `(↑x, ∞)` in `DeletedCompactPlank κ`. -/
private theorem mem_closure_topEdge_of_forall_nat {κ : Type u} [TopologicalSpace κ]
    {V : Set (DeletedCompactPlank κ)} (x : κ)
    (hAll : ∀ n : ℕ, (⟨((x : OnePoint κ), (n : OnePoint ℕ)), by simp⟩ : DeletedCompactPlank κ) ∈ V) :
    (⟨((x : OnePoint κ), OnePoint.infty), by simp⟩ : DeletedCompactPlank κ) ∈ closure V := by
  rw [mem_closure_iff]
  intro O hOo hMem
  obtain ⟨W, hWo, hWEq⟩ := isOpen_induced_iff.mp hOo
  have hInW : ((x : OnePoint κ), (OnePoint.infty : OnePoint ℕ)) ∈ W := by
    have hm' : (⟨((x : OnePoint κ), OnePoint.infty), by simp⟩ : DeletedCompactPlank κ) ∈
        Subtype.val ⁻¹' W := hWEq.symm ▸ hMem
    exact hm'
  obtain ⟨U₁, U₂, _, hU₂o, hxU₁, hInfU₂, hProdSub⟩ := isOpen_prod_iff.mp hWo _ _ hInW
  have hFin : ((((↑) : ℕ → OnePoint ℕ) ⁻¹' U₂)ᶜ).Finite :=
    ((OnePoint.isOpen_iff_of_mem' hInfU₂).mp hU₂o).1.finite_of_discrete
  obtain ⟨n, hnNot⟩ := (Set.infinite_univ.sdiff hFin).nonempty
  have hnU₂ : (n : OnePoint ℕ) ∈ U₂ := by
    by_contra hNot
    exact hnNot.2 hNot
  refine ⟨⟨((x : OnePoint κ), (n : OnePoint ℕ)), by simp⟩, ?_, hAll n⟩
  rw [← hWEq]
  exact hProdSub (Set.mk_mem_prod hxU₁ hnU₂)

/-- Every open neighborhood `V` of `plankRightEdge κ` disjoint from `plankTopEdge κ` contains all
but countably many points of `plankTopEdge κ` in its frontier. -/
private theorem exists_countable_compl_topEdge_subset_frontier {κ : Type u} [TopologicalSpace κ]
    [DiscreteTopology κ] {V : Set (DeletedCompactPlank κ)} (hVo : IsOpen V)
    (hAV : plankRightEdge κ ⊆ V) (hVB : V ⊆ (plankTopEdge κ)ᶜ) :
    ∃ F : Set κ, F.Countable ∧ ∀ x : κ, x ∉ F →
      (⟨((x : OnePoint κ), OnePoint.infty), by simp⟩ : DeletedCompactPlank κ) ∈ frontier V := by
  choose Fn hFnFin hFnMem using fun n : ℕ ↦
    exists_finite_compl_mem_of_mem_open_rightEdge hVo n (hAV rfl)
  refine ⟨⋃ n : ℕ, Fn n, Set.countable_iUnion fun n ↦ (hFnFin n).countable, fun x hx ↦ ?_⟩
  have hAll : ∀ n : ℕ, (⟨((x : OnePoint κ), (n : OnePoint ℕ)), by simp⟩ : DeletedCompactPlank κ) ∈ V :=
    fun n ↦ hFnMem n x (fun hMem ↦ hx (Set.mem_iUnion.mpr ⟨n, hMem⟩))
  have hCl := mem_closure_topEdge_of_forall_nat x hAll
  have hNotV : (⟨((x : OnePoint κ), OnePoint.infty), by simp⟩ : DeletedCompactPlank κ) ∉ V :=
    fun hIn ↦ hVB hIn rfl
  exact ⟨hCl, fun hInt ↦ hNotV (interior_subset hInt)⟩

/-- When `κ` is uncountable and discrete, `DeletedCompactPlank κ` is not normal and fails
`HasLargeInductiveDimLE _ 0`. -/
theorem not_hasLargeInductiveDimLE_zero_deletedCompactPlank (κ : Type u) [TopologicalSpace κ]
    [DiscreteTopology κ] (hκ : ¬ Countable κ) :
    ¬ HasLargeInductiveDimLE (DeletedCompactPlank κ) 0 := by
  intro hZero
  obtain ⟨V, hVo, hAV, hVB, hFr⟩ := hZero (plankRightEdge κ) (plankTopEdge κ)ᶜ
    (isClosed_plankRightEdge κ) (isClosed_plankTopEdge κ).isOpen_compl
    (Set.disjoint_left.mp (disjoint_plankEdges κ))
  obtain ⟨F, hFCount, hFFr⟩ := exists_countable_compl_topEdge_subset_frontier hVo hAV hVB
  have hEx : ∃ x : κ, x ∉ F := by
    by_contra hAll
    push Not at hAll
    have hUniv : F = (Set.univ : Set κ) := Set.eq_univ_of_forall hAll
    have hCountUniv : (Set.univ : Set κ).Countable := hUniv ▸ hFCount
    exact hκ (Set.countable_univ_iff.mp hCountUniv)
  obtain ⟨x, hx⟩ := hEx
  have hxFr := hFFr x hx
  rw [hFr] at hxFr
  exact hxFr

theorem not_hasFiniteCoveringDimLE_zero_deletedCompactPlank (κ : Type u) [TopologicalSpace κ]
    [DiscreteTopology κ] (hκ : ¬ Countable κ) :
    ¬ HasFiniteCoveringDimLE (DeletedCompactPlank κ) 0 := by
  intro hDim
  -- Apply `HasFiniteCoveringDimLE _ 0` to the 2-set open cover `{Aᶜ, Bᶜ}`:
  let U : Bool → Set (DeletedCompactPlank κ) := fun b ↦
    if b then (plankTopEdge κ)ᶜ else (plankRightEdge κ)ᶜ
  have hUo : ∀ b, IsOpen (U b) := fun b ↦ by
    cases b
    · exact (isClosed_plankRightEdge κ).isOpen_compl
    · exact (isClosed_plankTopEdge κ).isOpen_compl
  have hUCov : (⋃ b, U b) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    by_cases hp : p ∈ plankTopEdge κ
    · exact Set.mem_iUnion.mpr ⟨false, fun hA ↦ Set.disjoint_left.mp (disjoint_plankEdges κ) hA hp⟩
    · exact Set.mem_iUnion.mpr ⟨true, hp⟩
  obtain ⟨V, hVo, hVCov, hVSub, hVOrd⟩ :=
    (hasFiniteCoveringDimLE_iff_fintype.{u, 0}.mp hDim) Bool U hUo hUCov
  have hDisj : Disjoint (V true) (V false) := by
    rw [Set.disjoint_left]
    intro p hpT hpF
    let f : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
    have hfInj : Function.Injective f := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [f]
    refine (hasCoverOrderLE_iff_forall_notMem.mp hVOrd p f hfInj) fun r ↦ ?_
    fin_cases r <;> assumption
  have hAV : plankRightEdge κ ⊆ V true := by
    intro p hpA
    have hp : p ∈ ⋃ b, V b := by rw [hVCov]; trivial
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hp
    cases b
    · exact (hVSub false hb hpA).elim
    · exact hb
  have hVB : V true ⊆ (plankTopEdge κ)ᶜ := hVSub true
  have hClosed : IsClosed (V true) := by
    have hEq : V true = (V false)ᶜ := by
      ext p
      simp only [Set.mem_compl_iff]
      constructor
      · exact fun hT hF ↦ Set.disjoint_left.mp hDisj hT hF
      · intro hNotF
        have hp : p ∈ ⋃ b, V b := by rw [hVCov]; trivial
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hp
        cases b
        · exact (hNotF hb).elim
        · exact hb
    rw [hEq]
    exact (hVo false).isClosed_compl
  obtain ⟨F, hFCount, hFFr⟩ := exists_countable_compl_topEdge_subset_frontier (hVo true) hAV hVB
  have hEx : ∃ x : κ, x ∉ F := by
    by_contra hAll
    push Not at hAll
    exact hκ (Set.countable_univ_iff.mp ((Set.eq_univ_of_forall hAll) ▸ hFCount))
  obtain ⟨x, hx⟩ := hEx
  have hxFr := hFFr x hx
  rw [frontier, hClosed.closure_eq, (hVo true).interior_eq, Set.sdiff_self] at hxFr
  exact hxFr

theorem not_hasCoveringDimLE_zero_deletedCompactPlank (κ : Type u) [TopologicalSpace κ]
    [DiscreteTopology κ] (hκ : ¬ Countable κ) :
    ¬ HasCoveringDimLE (DeletedCompactPlank κ) 0 :=
  fun h ↦ not_hasFiniteCoveringDimLE_zero_deletedCompactPlank κ hκ h.toFinite

/-- Every interior point `(↑x, ↑n)` of `DeletedCompactPlank κ` is isolated; hence the frontier of
any open subset lies inside the discrete union `plankRightEdge κ ∪ plankTopEdge κ`, giving
`HasLargeInductiveDimLE (DeletedCompactPlank κ) 1`. -/
theorem hasLargeInductiveDimLE_one_deletedCompactPlank (κ : Type u) [TopologicalSpace κ]
    [DiscreteTopology κ] :
    HasLargeInductiveDimLE (DeletedCompactPlank κ) 1 := by
  intro K U _ hUo hKU
  refine ⟨U, hUo, hKU, Subset.rfl, ?_⟩
  -- Every point of `frontier U` is isolated in `frontier U`, so `frontier U` is discrete!
  have hDisc : DiscreteTopology (frontier U) := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨p, hpFr⟩
    rcases p with ⟨⟨a, b⟩, hne⟩
    cases a with
    | infty =>
      cases b with
      | infty => exact (hne rfl).elim
      | coe n =>
        -- Open set `{q | q.1.2 = ↑n}` intersects `plankRightEdge ∪ plankTopEdge` only at `(∞, ↑n)`:
        have hOpenN : IsOpen ({q : DeletedCompactPlank κ | q.1.2 = (n : OnePoint ℕ)}) := by
          have hSing : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
            rw [← Set.image_singleton, OnePoint.isOpen_image_coe]
            exact isOpen_discrete _
          exact hSing.preimage (continuous_snd.comp continuous_subtype_val)
        have hEq : ({⟨⟨(OnePoint.infty, (n : OnePoint ℕ)), hne⟩, hpFr⟩} : Set (frontier U)) =
            Subtype.val ⁻¹' {q : DeletedCompactPlank κ | q.1.2 = (n : OnePoint ℕ)} := by
          ext ⟨q, hqFr⟩
          simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_ofPred_eq]
          constructor
          · intro hEq
            have hqEq := congrArg Subtype.val hEq
            exact congrArg (fun r : DeletedCompactPlank κ ↦ r.1.2) hqEq
          · intro hq2
            apply Subtype.ext; apply Subtype.ext
            rcases q with ⟨⟨qa, qb⟩, hqne⟩
            dsimp at hq2
            subst hq2
            cases qa with
            | infty => rfl
            | coe x =>
              -- `(↑x, ↑n)` is isolated in `DeletedCompactPlank κ`, contradicting `∈ frontier U`:
              exfalso
              have hIso : IsOpen ({⟨((x : OnePoint κ), (n : OnePoint ℕ)), hqne⟩} :
                  Set (DeletedCompactPlank κ)) := by
                have hO1 : IsOpen ({(x : OnePoint κ)} : Set (OnePoint κ)) := by
                  rw [← Set.image_singleton, OnePoint.isOpen_image_coe]; exact isOpen_discrete _
                have hO2 : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
                  rw [← Set.image_singleton, OnePoint.isOpen_image_coe]; exact isOpen_discrete _
                have hProd : IsOpen (({(x : OnePoint κ)} : Set (OnePoint κ)) ×ˢ
                    ({(n : OnePoint ℕ)} : Set (OnePoint ℕ))) := hO1.prod hO2
                convert hProd.preimage continuous_subtype_val using 1
                ext r; simp [Subtype.ext_iff, Prod.ext_iff]
              have hNotU : (⟨((x : OnePoint κ), (n : OnePoint ℕ)), hqne⟩ : DeletedCompactPlank κ) ∉ U :=
                ((hUo.frontier_eq ▸ hqFr) : _ ∈ closure U \ U).2
              have hInCl := (mem_closure_iff.mp hqFr.1) _ hIso rfl
              obtain ⟨r, rfl, hrU⟩ := hInCl
              exact hNotU hrU
        rw [hEq]
        exact hOpenN.preimage continuous_subtype_val
    | coe x =>
      cases b with
      | infty =>
        have hOpenX : IsOpen ({q : DeletedCompactPlank κ | q.1.1 = (x : OnePoint κ)}) := by
          have hSing : IsOpen ({(x : OnePoint κ)} : Set (OnePoint κ)) := by
            rw [← Set.image_singleton, OnePoint.isOpen_image_coe]
            exact isOpen_discrete _
          exact hSing.preimage (continuous_fst.comp continuous_subtype_val)
        have hEq : ({⟨⟨((x : OnePoint κ), OnePoint.infty), hne⟩, hpFr⟩} : Set (frontier U)) =
            Subtype.val ⁻¹' {q : DeletedCompactPlank κ | q.1.1 = (x : OnePoint κ)} := by
          ext ⟨q, hqFr⟩
          simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_ofPred_eq]
          constructor
          · intro hEq
            have hqEq := congrArg Subtype.val hEq
            exact congrArg (fun r : DeletedCompactPlank κ ↦ r.1.1) hqEq
          · intro hq1
            apply Subtype.ext; apply Subtype.ext
            rcases q with ⟨⟨qa, qb⟩, hqne⟩
            dsimp at hq1
            subst hq1
            cases qb with
            | infty => rfl
            | coe n =>
              exfalso
              have hIso : IsOpen ({⟨((x : OnePoint κ), (n : OnePoint ℕ)), hqne⟩} :
                  Set (DeletedCompactPlank κ)) := by
                have hO1 : IsOpen ({(x : OnePoint κ)} : Set (OnePoint κ)) := by
                  rw [← Set.image_singleton, OnePoint.isOpen_image_coe]; exact isOpen_discrete _
                have hO2 : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
                  rw [← Set.image_singleton, OnePoint.isOpen_image_coe]; exact isOpen_discrete _
                have hProd : IsOpen (({(x : OnePoint κ)} : Set (OnePoint κ)) ×ˢ
                    ({(n : OnePoint ℕ)} : Set (OnePoint ℕ))) := hO1.prod hO2
                convert hProd.preimage continuous_subtype_val using 1
                ext r; simp [Subtype.ext_iff, Prod.ext_iff]
              have hNotU : (⟨((x : OnePoint κ), (n : OnePoint ℕ)), hqne⟩ : DeletedCompactPlank κ) ∉ U :=
                ((hUo.frontier_eq ▸ hqFr) : _ ∈ closure U \ U).2
              obtain ⟨r, rfl, hrU⟩ := (mem_closure_iff.mp hqFr.1) _ hIso rfl
              exact hNotU hrU
        rw [hEq]
        exact hOpenX.preimage continuous_subtype_val
      | coe n =>
        exfalso
        have hIso : IsOpen ({⟨((x : OnePoint κ), (n : OnePoint ℕ)), hne⟩} :
            Set (DeletedCompactPlank κ)) := by
          have hO1 : IsOpen ({(x : OnePoint κ)} : Set (OnePoint κ)) := by
            rw [← Set.image_singleton, OnePoint.isOpen_image_coe]; exact isOpen_discrete _
          have hO2 : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
            rw [← Set.image_singleton, OnePoint.isOpen_image_coe]; exact isOpen_discrete _
          have hProd : IsOpen (({(x : OnePoint κ)} : Set (OnePoint κ)) ×ˢ
              ({(n : OnePoint ℕ)} : Set (OnePoint ℕ))) := hO1.prod hO2
          convert hProd.preimage continuous_subtype_val using 1
          ext r; simp [Subtype.ext_iff, Prod.ext_iff]
        have hNotU : (⟨((x : OnePoint κ), (n : OnePoint ℕ)), hne⟩ : DeletedCompactPlank κ) ∉ U :=
          ((hUo.frontier_eq ▸ hpFr) : _ ∈ closure U \ U).2
        obtain ⟨r, rfl, hrU⟩ := (mem_closure_iff.mp hpFr.1) _ hIso rfl
        exact hNotU hrU
  intro A B _ hBo hAB
  refine ⟨A, isOpen_discrete A, Subset.rfl, hAB, ?_⟩
  exact (isClopen_discrete A).frontier_eq

theorem largeInductiveDim_deletedCompactPlank (κ : Type u) [TopologicalSpace κ]
    [DiscreteTopology κ] (hκ : ¬ Countable κ) :
    largeInductiveDim (DeletedCompactPlank κ) = ((1 : ℕ∞) : WithBot ℕ∞) := by
  have : Nonempty (DeletedCompactPlank κ) := ⟨⟨(OnePoint.infty, (0 : ℕ)), by simp⟩⟩
  apply le_antisymm
  · exact (largeInductiveDim_le_nat_iff _ 1).mpr (hasLargeInductiveDimLE_one_deletedCompactPlank κ)
  · by_contra hLt
    have hLe0 : largeInductiveDim (DeletedCompactPlank κ) ≤ ((0 : ℕ∞) : WithBot ℕ∞) := by
      cases h : largeInductiveDim (DeletedCompactPlank κ) with
      | bot =>
        have hE := (largeInductiveDim_eq_bot_iff _).mp h
        exact hE.elim (Classical.arbitrary _)
      | coe d =>
        cases d with
        | top =>
          rw [h] at hLt
          exact (hLt (WithBot.coe_le_coe.mpr le_top)).elim
        | coe k =>
          rw [h] at hLt
          have hk : k < 1 := by
            by_contra hGe
            exact hLt (WithBot.coe_le_coe.mpr (by exact_mod_cast Nat.le_of_not_lt hGe))
          have hk0 : k = 0 := by omega
          subst hk0; rfl
    exact not_hasLargeInductiveDimLE_zero_deletedCompactPlank κ hκ
      ((largeInductiveDim_le_nat_iff _ 0).mp hLe0)

/-- Every open cover of `DeletedCompactPlank κ` has an open refinement of order `≤ 2`, so
`HasCoveringDimLE (DeletedCompactPlank κ) 1`. -/
theorem hasCoveringDimLE_one_deletedCompactPlank (κ : Type u) [TopologicalSpace κ]
    [DiscreteTopology κ] :
    HasCoveringDimLE (DeletedCompactPlank κ) 1 := by
  classical
  intro α U hUo hUCov
  -- For each `n : ℕ`, choose a slice neighborhood of `(∞, ↑n)` inside some `U (a n)`:
  have hRight (n : ℕ) : ∃ (a : α) (F : Set κ), F.Finite ∧
      { p : DeletedCompactPlank κ | p.1.2 = (n : OnePoint ℕ) ∧ ∀ x ∈ F, p.1.1 ≠ (x : OnePoint κ) } ⊆
        U a := by
    have hMem : (⟨(OnePoint.infty, (n : OnePoint ℕ)), by simp⟩ : DeletedCompactPlank κ) ∈ ⋃ i, U i := by
      rw [hUCov]; trivial
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hMem
    obtain ⟨F, hFFin, hFMem⟩ := exists_finite_compl_mem_of_mem_open_rightEdge (hUo a) n ha
    refine ⟨a, F, hFFin, fun p hp ↦ ?_⟩
    rcases p with ⟨⟨qa, qb⟩, hqne⟩
    dsimp at hp
    rcases hp with ⟨rfl, hNotF⟩
    cases qa with
    | infty => exact ha
    | coe x => exact hFMem x (fun hxF ↦ hNotF x hxF rfl)
  choose aR FR hFRFin hFRSub using hRight
  let VR (n : ℕ) : Set (DeletedCompactPlank κ) :=
    { p | p.1.2 = (n : OnePoint ℕ) ∧ ∀ x ∈ FR n, p.1.1 ≠ (x : OnePoint κ) }
  have hVRo (n : ℕ) : IsOpen (VR n) := by
    have hO1 : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
      rw [← Set.image_singleton, OnePoint.isOpen_image_coe]; exact isOpen_discrete _
    have hO2 : IsOpen (((↑) : κ → OnePoint κ) '' FR n)ᶜ :=
      OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_discrete _, (hFRFin n).isCompact⟩
    convert (hO2.prod hO1).preimage continuous_subtype_val using 1
    ext p
    simp only [VR, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_compl_iff,
      Set.mem_image, not_exists, not_and, Set.mem_singleton_iff, and_comm]
    refine and_congr Iff.rfl ⟨fun h x hx hEq ↦ h x hx hEq.symm, fun h x hx hEq ↦ h x hx hEq.symm⟩
  -- For each `x : κ`, choose a slice neighborhood of `(↑x, ∞)` inside some `U (b x)`:
  have hTop (x : κ) : ∃ (b : α) (G : Set ℕ), G.Finite ∧
      { p : DeletedCompactPlank κ | p.1.1 = (x : OnePoint κ) ∧ ∀ n ∈ G, p.1.2 ≠ (n : OnePoint ℕ) } ⊆
        U b := by
    have hMem : (⟨((x : OnePoint κ), OnePoint.infty), by simp⟩ : DeletedCompactPlank κ) ∈ ⋃ i, U i := by
      rw [hUCov]; trivial
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hMem
    obtain ⟨W, hWo, hWEq⟩ := isOpen_induced_iff.mp (hUo b)
    have hInW : ((x : OnePoint κ), (OnePoint.infty : OnePoint ℕ)) ∈ W := by
      have hb' : (⟨((x : OnePoint κ), OnePoint.infty), by simp⟩ : DeletedCompactPlank κ) ∈
          Subtype.val ⁻¹' W := hWEq.symm ▸ hb
      exact hb'
    obtain ⟨U₁, U₂, _, hU₂o, hxU₁, hInfU₂, hProdSub⟩ := isOpen_prod_iff.mp hWo _ _ hInW
    let G : Set ℕ := (((↑) : ℕ → OnePoint ℕ) ⁻¹' U₂)ᶜ
    have hGFin : G.Finite := ((OnePoint.isOpen_iff_of_mem' hInfU₂).mp hU₂o).1.finite_of_discrete
    refine ⟨b, G, hGFin, fun p hp ↦ ?_⟩
    rcases p with ⟨⟨qa, qb⟩, hqne⟩
    dsimp at hp
    rcases hp with ⟨rfl, hNotG⟩
    cases qb with
    | infty => exact hb
    | coe n =>
      have hnU₂ : (n : OnePoint ℕ) ∈ U₂ := by
        by_contra hNot
        exact hNotG n hNot rfl
      rw [← hWEq]
      exact hProdSub (Set.mk_mem_prod hxU₁ hnU₂)
  choose bT GT hGTFin hGTSub using hTop
  let VT (x : κ) : Set (DeletedCompactPlank κ) :=
    { p | p.1.1 = (x : OnePoint κ) ∧ ∀ n ∈ GT x, p.1.2 ≠ (n : OnePoint ℕ) }
  have hVTo (x : κ) : IsOpen (VT x) := by
    have hO1 : IsOpen ({(x : OnePoint κ)} : Set (OnePoint κ)) := by
      rw [← Set.image_singleton, OnePoint.isOpen_image_coe]; exact isOpen_discrete _
    have hO2 : IsOpen (((↑) : ℕ → OnePoint ℕ) '' GT x)ᶜ :=
      OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_discrete _, (hGTFin x).isCompact⟩
    convert (hO1.prod hO2).preimage continuous_subtype_val using 1
    ext p
    simp only [VT, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_compl_iff,
      Set.mem_image, not_exists, not_and, Set.mem_singleton_iff]
    refine and_congr Iff.rfl ⟨fun h n hn hEq ↦ h n hn hEq.symm, fun h n hn hEq ↦ h n hn hEq.symm⟩
  -- Remaining uncovered points are isolated interior points `(↑x, ↑n)`:
  let Rem := { p : DeletedCompactPlank κ // p ∉ (⋃ n, VR n) ∪ (⋃ x, VT x) }
  have hRemOpen (r : Rem) : IsOpen ({r.1} : Set (DeletedCompactPlank κ)) := by
    rcases r with ⟨⟨⟨qa, qb⟩, hqne⟩, hNotCov⟩
    cases qa with
    | infty =>
      cases qb with
      | infty => exact (hqne rfl).elim
      | coe n =>
        exfalso
        exact hNotCov (Or.inl (Set.mem_iUnion.mpr ⟨n, rfl, fun x _ h ↦ OnePoint.infty_ne_coe x h⟩))
    | coe x =>
      cases qb with
      | infty =>
        exfalso
        exact hNotCov (Or.inr (Set.mem_iUnion.mpr ⟨x, rfl, fun n _ h ↦ OnePoint.infty_ne_coe n h⟩))
      | coe n =>
        have hO1 : IsOpen ({(x : OnePoint κ)} : Set (OnePoint κ)) := by
          rw [← Set.image_singleton, OnePoint.isOpen_image_coe]; exact isOpen_discrete _
        have hO2 : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
          rw [← Set.image_singleton, OnePoint.isOpen_image_coe]; exact isOpen_discrete _
        convert (hO1.prod hO2).preimage continuous_subtype_val using 1
        ext q; simp [Subtype.ext_iff, Prod.ext_iff]
  have hRemIdx (r : Rem) : ∃ c : α, r.1 ∈ U c := by
    have hMem : r.1 ∈ ⋃ i, U i := by rw [hUCov]; trivial
    exact Set.mem_iUnion.mp hMem
  choose cR hcR using hRemIdx
  -- Assemble the refinement indexed by `β = ℕ ⊕ κ ⊕ Rem` and collapse along `π`:
  let β := ℕ ⊕ (κ ⊕ Rem)
  let W : β → Set (DeletedCompactPlank κ) :=
    Sum.elim VR (Sum.elim VT (fun r ↦ {r.1}))
  let π : β → α := Sum.elim aR (Sum.elim bT cR)
  have hWo : ∀ j : β, IsOpen (W j) := by
    rintro (n | x | r)
    · exact hVRo n
    · exact hVTo x
    · exact hRemOpen r
  have hWSub : ∀ j : β, W j ⊆ U (π j) := by
    rintro (n | x | r)
    · exact hFRSub n
    · exact hGTSub x
    · exact Set.singleton_subset_iff.mpr (hcR r)
  have hWCov : (⋃ j, W j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    by_cases hp : p ∈ (⋃ n, VR n) ∪ (⋃ x, VT x)
    · rcases hp with hR | hT
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hR
        exact Set.mem_iUnion.mpr ⟨Sum.inl n, hn⟩
      · obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hT
        exact Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inl x), hx⟩
    · exact Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr ⟨p, hp⟩), rfl⟩
  have hWOrd : HasCoverOrderLE W 1 := by
    rw [hasCoverOrderLE_iff_forall_notMem]
    intro p f hfInj hMem
    -- Every `f i` with `p ∈ W (f i)` determines a unique slot among `inl`, `inr inl`, `inr inr`,
    -- and `inr inr` is incompatible with `inl` and `inr inl`:
    have hInlUnique : ∀ i j : Fin 3, ∀ n₁ n₂, f i = Sum.inl n₁ → f j = Sum.inl n₂ → i = j := by
      intro i j n₁ n₂ hi hj
      have h1 : p.1.2 = (n₁ : OnePoint ℕ) := (hi ▸ hMem i).1
      have h2 : p.1.2 = (n₂ : OnePoint ℕ) := (hj ▸ hMem j).1
      have hn : n₁ = n₂ := OnePoint.coe_injective (h1.symm.trans h2)
      exact hfInj (hi.trans (by rw [hn, hj]))
    have hInrInlUnique : ∀ i j : Fin 3, ∀ x₁ x₂,
        f i = Sum.inr (Sum.inl x₁) → f j = Sum.inr (Sum.inl x₂) → i = j := by
      intro i j x₁ x₂ hi hj
      have h1 : p.1.1 = (x₁ : OnePoint κ) := (hi ▸ hMem i).1
      have h2 : p.1.1 = (x₂ : OnePoint κ) := (hj ▸ hMem j).1
      have hx : x₁ = x₂ := OnePoint.coe_injective (h1.symm.trans h2)
      exact hfInj (hi.trans (by rw [hx, hj]))
    have hInrInrUnique : ∀ i j : Fin 3, ∀ r₁ r₂,
        f i = Sum.inr (Sum.inr r₁) → f j = Sum.inr (Sum.inr r₂) → i = j := by
      intro i j r₁ r₂ hi hj
      have h1 : p = r₁.1 := by
        have := hMem i; rw [hi] at this; exact this
      have h2 : p = r₂.1 := by
        have := hMem j; rw [hj] at this; exact this
      have hr : r₁ = r₂ := Subtype.ext (h1.symm.trans h2)
      exact hfInj (hi.trans (by rw [hr, hj]))
    have hDisjRem : ∀ i j : Fin 3, ∀ r, f i = Sum.inr (Sum.inr r) →
        (∀ n, f j ≠ Sum.inl n) ∧ (∀ x, f j ≠ Sum.inr (Sum.inl x)) := by
      intro i j r hi
      have hpEq : p = r.1 := by
        have := hMem i; rw [hi] at this; exact this
      refine ⟨fun n hj ↦ ?_, fun x hj ↦ ?_⟩
      · have hMemJ := hMem j; rw [hj] at hMemJ
        exact r.2 (Or.inl (Set.mem_iUnion.mpr ⟨n, hpEq ▸ hMemJ⟩))
      · have hMemJ := hMem j; rw [hj] at hMemJ
        exact r.2 (Or.inr (Set.mem_iUnion.mpr ⟨x, hpEq ▸ hMemJ⟩))
    -- Pigeonhole on `f 0, f 1, f 2`:
    cases h0 : f 0 with
    | inl n0 =>
      cases h1 : f 1 with
      | inl n1 => exact absurd (hInlUnique 0 1 n0 n1 h0 h1) (by decide)
      | inr y1 =>
        cases y1 with
        | inl x1 =>
          cases h2 : f 2 with
          | inl n2 => exact absurd (hInlUnique 0 2 n0 n2 h0 h2) (by decide)
          | inr y2 =>
            cases y2 with
            | inl x2 => exact absurd (hInrInlUnique 1 2 x1 x2 h1 h2) (by decide)
            | inr r2 => exact (hDisjRem 2 0 r2 h2).1 n0 h0
        | inr r1 => exact (hDisjRem 1 0 r1 h1).1 n0 h0
    | inr y0 =>
      cases y0 with
      | inl x0 =>
        cases h1 : f 1 with
        | inl n1 =>
          cases h2 : f 2 with
          | inl n2 => exact absurd (hInlUnique 1 2 n1 n2 h1 h2) (by decide)
          | inr y2 =>
            cases y2 with
            | inl x2 => exact absurd (hInrInlUnique 0 2 x0 x2 h0 h2) (by decide)
            | inr r2 => exact (hDisjRem 2 1 r2 h2).1 n1 h1
        | inr y1 =>
          cases y1 with
          | inl x1 => exact absurd (hInrInlUnique 0 1 x0 x1 h0 h1) (by decide)
          | inr r1 => exact (hDisjRem 1 0 r1 h1).2 x0 h0
      | inr r0 =>
        cases h1 : f 1 with
        | inl n1 => exact (hDisjRem 0 1 r0 h0).1 n1 h1
        | inr y1 =>
          cases y1 with
          | inl x1 => exact (hDisjRem 0 1 r0 h0).2 x1 h1
          | inr r1 => exact absurd (hInrInrUnique 0 1 r0 r1 h0 h1) (by decide)
  -- Collapse `W` along `π : β → α`:
  refine ⟨fun a ↦ ⋃ (j : β) (_ : π j = a), W j,
    fun a ↦ isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hWo j, ?_, ?_,
    hasCoverOrderLE_collapse π hWOrd⟩
  · apply Set.eq_univ_of_forall
    intro p
    have hp : p ∈ ⋃ j, W j := by rw [hWCov]; trivial
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_iUnion.mpr ⟨π j, Set.mem_iUnion₂.mpr ⟨j, rfl, hj⟩⟩
  · intro a
    exact Set.iUnion₂_subset fun j hj ↦ hj ▸ hWSub j

theorem coveringDim_deletedCompactPlank (κ : Type u) [TopologicalSpace κ]
    [DiscreteTopology κ] (hκ : ¬ Countable κ) :
    coveringDim (DeletedCompactPlank κ) = ((1 : ℕ∞) : WithBot ℕ∞) := by
  have : Nonempty (DeletedCompactPlank κ) := ⟨⟨(OnePoint.infty, (0 : ℕ)), by simp⟩⟩
  apply le_antisymm
  · exact (coveringDim_le_nat_iff _ 1).mpr (hasCoveringDimLE_one_deletedCompactPlank κ)
  · by_contra hLt
    have hLe0 : coveringDim (DeletedCompactPlank κ) ≤ ((0 : ℕ∞) : WithBot ℕ∞) := by
      cases h : coveringDim (DeletedCompactPlank κ) with
      | bot =>
        have hE := (coveringDim_eq_bot_iff _).mp h
        exact hE.elim (Classical.arbitrary _)
      | coe d =>
        cases d with
        | top =>
          rw [h] at hLt
          exact (hLt (WithBot.coe_le_coe.mpr le_top)).elim
        | coe k =>
          rw [h] at hLt
          have hk : k < 1 := by
            by_contra hGe
            exact hLt (WithBot.coe_le_coe.mpr (by exact_mod_cast Nat.le_of_not_lt hGe))
          have hk0 : k = 0 := by omega
          subst hk0; rfl
    exact not_hasCoveringDimLE_zero_deletedCompactPlank κ hκ
      ((coveringDim_le_nat_iff _ 0).mp hLe0)

/-- The product of two deleted compactified planks still has small inductive dimension `0` and
therefore satisfies the literal printed p. 738 parenthetical bound at level `1`. -/
theorem hasSmallInductiveDimLE_zero_deletedCompactPlank_prod (κ₁ : Type u) (κ₂ : Type v)
    [TopologicalSpace κ₁] [DiscreteTopology κ₁] [TopologicalSpace κ₂] [DiscreteTopology κ₂] :
    HasSmallInductiveDimLE (DeletedCompactPlank κ₁ × DeletedCompactPlank κ₂) 0 := by
  have hTD : TotallyDisconnectedSpace
      ((OnePoint κ₁ × OnePoint ℕ) × (OnePoint κ₂ × OnePoint ℕ)) := inferInstance
  have hAmb : HasSmallInductiveDimLE
      ((OnePoint κ₁ × OnePoint ℕ) × (OnePoint κ₂ × OnePoint ℕ)) 0 :=
    ((hasCoveringDimLE_zero_tfae_compact_t2
      ((OnePoint κ₁ × OnePoint ℕ) × (OnePoint κ₂ × OnePoint ℕ))).out 2 4).mpr hTD
  let S : Set ((OnePoint κ₁ × OnePoint ℕ) × (OnePoint κ₂ × OnePoint ℕ)) :=
    { q | q.1 ≠ (OnePoint.infty, OnePoint.infty) ∧ q.2 ≠ (OnePoint.infty, OnePoint.infty) }
  let e : DeletedCompactPlank κ₁ × DeletedCompactPlank κ₂ ≃ₜ S :=
    { toFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      invFun := fun q ↦ (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  exact (hAmb.of_subtype S).of_homeomorph e.symm

theorem hasPrintedLargeInductiveDimLE_one_deletedCompactPlank_prod (κ₁ : Type u) (κ₂ : Type v)
    [TopologicalSpace κ₁] [DiscreteTopology κ₁] [TopologicalSpace κ₂] [DiscreteTopology κ₂] :
    HasPrintedLargeInductiveDimLE (DeletedCompactPlank κ₁ × DeletedCompactPlank κ₂) 1 :=
  (hasSmallInductiveDimLE_zero_deletedCompactPlank_prod κ₁ κ₂).hasPrintedLargeInductiveDimLE_succ

/-- **Separation of the literal printed p. 738 parenthetical wording from classical Brouwer–Čech
`Ind` on a locally compact Hausdorff space.** When `κ₂` is uncountable discrete and
`#(DeletedCompactPlank κ₂) < #κ₁`, `DeletedCompactPlank κ₁ × DeletedCompactPlank κ₂` satisfies
`ind = 0` and `HasPrintedLargeInductiveDimLE _ 1`, yet fails `HasLargeInductiveDimLE _ 1`
(so `Ind ≥ 2`). -/
theorem not_hasLargeInductiveDimLE_one_deletedCompactPlank_prod (κ₁ : Type u) (κ₂ : Type v)
    [TopologicalSpace κ₁] [DiscreteTopology κ₁] [TopologicalSpace κ₂] [DiscreteTopology κ₂]
    (hκ₂ : ¬ Countable κ₂)
    (hCard : Cardinal.lift.{u} #(DeletedCompactPlank κ₂) < Cardinal.lift.{v} #κ₁) :
    ¬ HasLargeInductiveDimLE (DeletedCompactPlank κ₁ × DeletedCompactPlank κ₂) 1 := by
  intro hOne
  let K : Set (DeletedCompactPlank κ₁ × DeletedCompactPlank κ₂) :=
    plankRightEdge κ₁ ×ˢ Set.univ
  let L : Set (DeletedCompactPlank κ₁ × DeletedCompactPlank κ₂) :=
    plankTopEdge κ₁ ×ˢ Set.univ
  have hKc : IsClosed K := (isClosed_plankRightEdge κ₁).prod isClosed_univ
  have hLc : IsClosed L := (isClosed_plankTopEdge κ₁).prod isClosed_univ
  have hKL : K ⊆ Lᶜ := fun p hpK hpL ↦
    Set.disjoint_left.mp (disjoint_plankEdges κ₁) hpK.1 hpL.1
  obtain ⟨V, hVo, hKV, hVL, hFrZero⟩ := hOne K Lᶜ hKc hLc.isOpen_compl hKL
  -- For each `(y, n) : DeletedCompactPlank κ₂ × ℕ`, the slice of `V` at `y` contains `(∞, ↑n)`,
  -- hence contains `(↑x, ↑n)` for all `x` outside a finite set `F y n ⊆ κ₁`:
  have hSlice (y : DeletedCompactPlank κ₂) (n : ℕ) :
      ∃ F : Set κ₁, F.Finite ∧ ∀ x : κ₁, x ∉ F →
        ((⟨((x : OnePoint κ₁), (n : OnePoint ℕ)), by simp⟩ : DeletedCompactPlank κ₁), y) ∈ V := by
    have hOpenSlice : IsOpen { p : DeletedCompactPlank κ₁ | (p, y) ∈ V } :=
      hVo.preimage (continuous_id.prodMk continuous_const)
    have hMem : (⟨(OnePoint.infty, (n : OnePoint ℕ)), by simp⟩ : DeletedCompactPlank κ₁) ∈
        { p : DeletedCompactPlank κ₁ | (p, y) ∈ V } := hKV ⟨rfl, trivial⟩
    exact exists_finite_compl_mem_of_mem_open_rightEdge hOpenSlice n hMem
  choose F hFFin hFMem using hSlice
  -- The union `⋃ y, ⋃ n, F y n` has cardinality `≤ #(DeletedCompactPlank κ₂) * ℵ₀ < #κ₁`:
  let UBad : Set κ₁ := ⋃ p : DeletedCompactPlank κ₂ × ℕ, F p.1 p.2
  have hEx : ∃ x₀ : κ₁, x₀ ∉ UBad := by
    by_contra hAll
    push Not at hAll
    have hUniv : UBad = Set.univ := Set.eq_univ_of_forall hAll
    have : Infinite (DeletedCompactPlank κ₂) := by
      refine Infinite.of_injective (fun n : ℕ ↦ (⟨(OnePoint.infty, (n : OnePoint ℕ)), by simp⟩ :
        DeletedCompactPlank κ₂)) fun a b hab ↦ ?_
      have := congrArg (fun p : DeletedCompactPlank κ₂ ↦ p.1.2) hab
      exact OnePoint.coe_injective this
    -- Surject `Sigma (fun p : DeletedCompactPlank κ₂ × ℕ ↦ F p.1 p.2)` onto `UBad`:
    let g : (p : DeletedCompactPlank κ₂ × ℕ) × F p.1 p.2 → UBad :=
      fun ⟨p, x⟩ ↦ ⟨x.1, Set.mem_iUnion.mpr ⟨p, x.2⟩⟩
    have hgSurj : Function.Surjective g := by
      rintro ⟨x, hx⟩
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
      exact ⟨⟨p, ⟨x, hp⟩⟩, rfl⟩
    have hLiftLe : Cardinal.lift.{v} #UBad ≤
        #((p : DeletedCompactPlank κ₂ × ℕ) × F p.1 p.2) := by
      have hSurjLift : Function.Surjective (fun s : (p : DeletedCompactPlank κ₂ × ℕ) × F p.1 p.2 ↦
          ULift.up.{v} (g s)) := fun ⟨y⟩ ↦ by
        obtain ⟨s, hs⟩ := hgSurj y
        exact ⟨s, congrArg ULift.up hs⟩
      simpa only [Cardinal.mk_uLift] using Cardinal.mk_le_of_surjective hSurjLift
    have hSumLe : #((p : DeletedCompactPlank κ₂ × ℕ) × F p.1 p.2) ≤
        Cardinal.lift.{u} #(DeletedCompactPlank κ₂) := by
      rw [Cardinal.mk_sigma]
      have h1 : (Cardinal.sum fun p : DeletedCompactPlank κ₂ × ℕ ↦ #(F p.1 p.2)) ≤
          Cardinal.sum (fun _ : DeletedCompactPlank κ₂ × ℕ ↦ (ℵ₀ : Cardinal.{u})) :=
        Cardinal.sum_le_sum _ _ fun p ↦ (Cardinal.lt_aleph0_iff_set_finite.mpr (hFFin p.1 p.2)).le
      have h2 : Cardinal.sum (fun _ : DeletedCompactPlank κ₂ × ℕ ↦ (ℵ₀ : Cardinal.{u})) =
          Cardinal.lift.{u} #(DeletedCompactPlank κ₂ × ℕ) * Cardinal.lift.{v} (ℵ₀ : Cardinal.{u}) := by
        rw [Cardinal.sum_const]
      have h3 : #(DeletedCompactPlank κ₂ × ℕ) = #(DeletedCompactPlank κ₂) := by
        rw [Cardinal.mk_prod, Cardinal.mk_denumerable ℕ, Cardinal.lift_aleph0, Cardinal.lift_uzero]
        exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk _) (Cardinal.aleph0_le_mk _)
          Cardinal.aleph0_ne_zero
      calc (Cardinal.sum fun p : DeletedCompactPlank κ₂ × ℕ ↦ #(F p.1 p.2))
          ≤ Cardinal.sum (fun _ : DeletedCompactPlank κ₂ × ℕ ↦ (ℵ₀ : Cardinal.{u})) := h1
        _ = Cardinal.lift.{u} #(DeletedCompactPlank κ₂ × ℕ) *
              Cardinal.lift.{v} (ℵ₀ : Cardinal.{u}) := h2
        _ = Cardinal.lift.{u} #(DeletedCompactPlank κ₂) * (ℵ₀ : Cardinal.{max u v}) := by
              rw [h3, Cardinal.lift_aleph0]
        _ = Cardinal.lift.{u} #(DeletedCompactPlank κ₂) := by
              have hInf : (ℵ₀ : Cardinal.{max u v}) ≤ Cardinal.lift.{u} #(DeletedCompactPlank κ₂) := by
                simpa only [Cardinal.lift_aleph0] using
                  Cardinal.lift_le.{u}.mpr (Cardinal.aleph0_le_mk (DeletedCompactPlank κ₂))
              exact Cardinal.mul_eq_left hInf hInf Cardinal.aleph0_ne_zero
    have hUBadCard : Cardinal.lift.{v} #UBad ≤ Cardinal.lift.{u} #(DeletedCompactPlank κ₂) :=
      hLiftLe.trans hSumLe
    have hEqUniv : #UBad = #κ₁ := by rw [hUniv, Cardinal.mk_univ]
    rw [hEqUniv] at hUBadCard
    exact not_lt_of_ge hUBadCard hCard
  obtain ⟨x₀, hx₀⟩ := hEx
  -- The closed copy `{(↑x₀, ∞)} × DeletedCompactPlank κ₂` lies inside `frontier V`:
  let p₀ : DeletedCompactPlank κ₁ := ⟨((x₀ : OnePoint κ₁), OnePoint.infty), by simp⟩
  have hSubFr : ∀ y : DeletedCompactPlank κ₂, (p₀, y) ∈ frontier V := by
    intro y
    have hCl : (p₀, y) ∈ closure V := by
      have hAll : ∀ n : ℕ, (⟨((x₀ : OnePoint κ₁), (n : OnePoint ℕ)), by simp⟩ :
          DeletedCompactPlank κ₁) ∈ { p | (p, y) ∈ V } := fun n ↦
        hFMem y n x₀ (fun hIn ↦ hx₀ (Set.mem_iUnion.mpr ⟨(y, n), hIn⟩))
      have hClSlice := mem_closure_topEdge_of_forall_nat x₀ hAll
      have hCont : Continuous (fun p : DeletedCompactPlank κ₁ ↦ (p, y)) :=
        continuous_id.prodMk continuous_const
      exact hCont.closure_preimage_subset V hClSlice
    have hNotV : (p₀, y) ∉ V := fun hIn ↦ hVL hIn ⟨rfl, trivial⟩
    exact ⟨hCl, fun hInt ↦ hNotV (interior_subset hInt)⟩
  let S : Set (frontier V) := { z | z.1.1 = p₀ }
  have hSc : IsClosed S := isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
  let e : DeletedCompactPlank κ₂ ≃ₜ S :=
    { toFun := fun y ↦ ⟨⟨(p₀, y), hSubFr y⟩, rfl⟩
      invFun := fun z ↦ z.1.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ by
        rcases z with ⟨⟨⟨a, b⟩, hFr⟩, ha⟩
        change a = p₀ at ha; subst ha; rfl
      continuous_toFun :=
        ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _
      continuous_invFun := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val) }
  have hPlank2Zero : HasLargeInductiveDimLE (DeletedCompactPlank κ₂) 0 :=
    (hFrZero.of_isClosed hSc).of_homeomorph e.symm
  exact not_hasLargeInductiveDimLE_zero_deletedCompactPlank κ₂ hκ₂ hPlank2Zero

/-- Concrete `Type 0` locally compact Hausdorff witness separating the literal printed p. 738
parenthetical wording (`HasPrintedLargeInductiveDimLE _ 1`) from classical Brouwer–Čech large
inductive dimension (`¬ HasLargeInductiveDimLE _ 1`), while having `ind = 0`. -/
theorem exists_locallyCompactT2_printedLarge_ne_large :
    ∃ (X : Type) (_ : TopologicalSpace X),
      LocallyCompactSpace X ∧ T2Space X ∧
      HasSmallInductiveDimLE X 0 ∧
      HasPrintedLargeInductiveDimLE X 1 ∧
      ¬ HasLargeInductiveDimLE X 1 := by
  let κ₂ : Type := ℕ → Bool
  let κ₁ : Type := Set (DeletedCompactPlank κ₂)
  let : TopologicalSpace κ₂ := ⊥
  let : DiscreteTopology κ₂ := ⟨rfl⟩
  let : TopologicalSpace κ₁ := ⊥
  let : DiscreteTopology κ₁ := ⟨rfl⟩
  have hκ₂ : ¬ Countable κ₂ := by
    intro hCount
    have hLe : #(ℕ → Bool) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hCount
    have hLt : ℵ₀ < #(ℕ → Bool) := by
      simpa only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_denumerable,
        Cardinal.lift_id] using Cardinal.cantor ℵ₀
    exact not_lt_of_ge hLe hLt
  have hCard : Cardinal.lift.{0} #(DeletedCompactPlank κ₂) < Cardinal.lift.{0} #κ₁ := by
    simpa [κ₁, Cardinal.mk_set] using Cardinal.cantor #(DeletedCompactPlank κ₂)
  have : LocallyCompactSpace (DeletedCompactPlank κ₁) :=
    locallyCompactSpace_deletedCompactPlank κ₁
  have : LocallyCompactSpace (DeletedCompactPlank κ₂) :=
    locallyCompactSpace_deletedCompactPlank κ₂
  exact ⟨DeletedCompactPlank κ₁ × DeletedCompactPlank κ₂, inferInstance, inferInstance,
    inferInstance,
    hasSmallInductiveDimLE_zero_deletedCompactPlank_prod κ₁ κ₂,
    hasPrintedLargeInductiveDimLE_one_deletedCompactPlank_prod κ₁ κ₂,
    not_hasLargeInductiveDimLE_one_deletedCompactPlank_prod κ₁ κ₂ hκ₂ hCard⟩

/-! ### Section 3: Dowker's Normal Hausdorff Space `M` & Stone–Čech Formal Property Contrast -/

/-- The first uncountable ordinal space `[0, ω₁)` equipped with the subspace (equivalently order)
topology from `Ordinal.{0}`. -/
abbrev OmegaOne : Type 1 := ↥(Set.Iio (Cardinal.aleph.{0} 1).ord)

private theorem omegaOne_ord_isSuccLimit : Order.IsSuccLimit (Cardinal.aleph 1).ord :=
  Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)

private theorem omegaOne_succ_lt {α : Ordinal.{0}} (h : α < (Cardinal.aleph 1).ord) :
    Order.succ α < (Cardinal.aleph 1).ord :=
  omegaOne_ord_isSuccLimit.succ_lt h

private theorem omegaOne_iSup_lt (f : ℕ → OmegaOne) :
    (⨆ n : ℕ, (f n).1) < (Cardinal.aleph.{0} 1).ord := by
  have hCof : (Cardinal.aleph.{0} 1).ord.cof = ℵ₁ :=
    Cardinal.isRegular_aleph_one.cof_ord
  have hCard : #ℕ < (Cardinal.aleph.{0} 1).ord.cof := by
    rw [hCof, Cardinal.mk_denumerable ℕ]
    exact Cardinal.aleph0_lt_aleph_one
  exact Ordinal.iSup_lt_of_lt_cof hCard fun n ↦ (f n).2

private def omegaOneSup (f : ℕ → OmegaOne) : OmegaOne :=
  ⟨⨆ n : ℕ, (f n).1, omegaOne_iSup_lt f⟩

private theorem le_omegaOneSup (f : ℕ → OmegaOne) (n : ℕ) : f n ≤ omegaOneSup f :=
  Ordinal.le_iSup (fun k ↦ (f k).1) n

private theorem omegaOneSup_le (f : ℕ → OmegaOne) {γ : OmegaOne} (h : ∀ n, f n ≤ γ) :
    omegaOneSup f ≤ γ :=
  Ordinal.iSup_le fun n ↦ h n

private def omegaOne_succ (α : OmegaOne) : OmegaOne :=
  ⟨Order.succ α.1, omegaOne_succ_lt α.2⟩

private theorem lt_omegaOne_succ (α : OmegaOne) : α < omegaOne_succ α :=
  Order.lt_succ α.1

private theorem isClopen_Iic_omegaOne (α : OmegaOne) : IsClopen (Set.Iic α) := by
  refine ⟨isClosed_Iic, ?_⟩
  have hEq : Set.Iic α = Set.Iio (omegaOne_succ α) := by
    ext β
    change β.1 ≤ α.1 ↔ β.1 < Order.succ α.1
    exact Order.lt_succ_iff.symm
  rw [hEq]
  exact isOpen_Iio

private theorem isClopen_Ioi_omegaOne (α : OmegaOne) : IsClopen (Set.Ioi α) := by
  have hEq : Set.Ioi α = (Set.Iic α)ᶜ := by ext β; simp
  rw [hEq]
  exact (isClopen_Iic_omegaOne α).compl

private theorem isClopen_Ioc_omegaOne (α β : OmegaOne) : IsClopen (Set.Ioc α β) := by
  have hEq : Set.Ioc α β = Set.Ioi α ∩ Set.Iic β := rfl
  rw [hEq]
  exact (isClopen_Ioi_omegaOne α).inter (isClopen_Iic_omegaOne β)

/-- A monotone sequence `f : ℕ → OmegaOne` converges in `OmegaOne` to `omegaOneSup f`. -/
private theorem tendsto_omegaOneSup {f : ℕ → OmegaOne} (hf : Monotone f) :
    Tendsto f atTop (𝓝 (omegaOneSup f)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_contra hNot
    have hLe : ∀ n : ℕ, f n ≤ a := by
      intro n
      by_contra hGt
      push Not at hGt
      exact hNot (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ lt_of_lt_of_le hGt (hf hm)⟩)
    exact not_le_of_gt ha (omegaOneSup_le f hLe)
  · exact Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ lt_of_le_of_lt (le_omegaOneSup f n) hb⟩

/-- Equivalence relation `x - y ∈ ℚ` on `ℝ`, whose quotient is uncountable and whose classes are
pairwise disjoint dense subsets of `[0, 1]`. -/
def InductiveDimensionSeparation.ratShiftSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = q
  iseqv :=
    { refl := fun x ↦ ⟨0, by simp⟩
      symm := fun ⟨q, hq⟩ ↦ ⟨-q, by push_cast; linarith⟩
      trans := fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦ ⟨q₁ + q₂, by push_cast; linarith⟩ }

private theorem not_countable_ratShiftQuotient :
    ¬ Countable (Quotient InductiveDimensionSeparation.ratShiftSetoid) := by
  intro hCount
  have hClass (c : Quotient InductiveDimensionSeparation.ratShiftSetoid) :
      { x : ℝ | Quotient.mk InductiveDimensionSeparation.ratShiftSetoid x = c }.Countable := by
    refine Quotient.inductionOn c fun x₀ ↦ ?_
    have hEq : { x : ℝ | Quotient.mk InductiveDimensionSeparation.ratShiftSetoid x =
        Quotient.mk InductiveDimensionSeparation.ratShiftSetoid x₀ } =
        Set.range (fun q : ℚ ↦ x₀ + (q : ℝ)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Quotient.eq, InductiveDimensionSeparation.ratShiftSetoid,
        Set.mem_range]
      constructor
      · rintro ⟨q, hq⟩; exact ⟨q, by linarith⟩
      · rintro ⟨q, rfl⟩; exact ⟨q, by ring⟩
    rw [hEq]
    exact Set.countable_range _
  have hUniv : (Set.univ : Set ℝ) = ⋃ c : Quotient InductiveDimensionSeparation.ratShiftSetoid,
      { x : ℝ | Quotient.mk InductiveDimensionSeparation.ratShiftSetoid x = c } := by
    ext x; simp
  have hCountR : Countable ℝ :=
    Set.countable_univ_iff.mp (hUniv ▸ Set.countable_iUnion hClass)
  -- Cantor's nested-interval proof that `ℝ` is uncountable:
  obtain ⟨f, hfSurj⟩ := exists_surjective_nat ℝ
  let step : ℕ → ℝ × ℝ → ℝ × ℝ := fun n ab ↦
    let m1 := ab.1 + (ab.2 - ab.1) / 3
    let m2 := ab.1 + 2 * (ab.2 - ab.1) / 3
    if f n ≤ m1 then (m2, ab.2) else (ab.1, m1)
  let iv : ℕ → ℝ × ℝ := Nat.rec (0, 1) step
  have hInv : ∀ n, (iv n).1 < (iv n).2 := by
    intro n
    induction n with
    | zero => norm_num [iv]
    | succ n ih =>
      change (step n (iv n)).1 < (step n (iv n)).2
      dsimp only [step]
      split_ifs <;> linarith
  have hMonoA : Monotone (fun n ↦ (iv n).1) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have hlt := hInv n
    change (iv n).1 ≤ (step n (iv n)).1
    dsimp only [step]
    split_ifs <;> linarith
  have hAntiB : Antitone (fun n ↦ (iv n).2) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hlt := hInv n
    change (step n (iv n)).2 ≤ (iv n).2
    dsimp only [step]
    split_ifs <;> linarith
  have hAB : ∀ m n, (iv m).1 ≤ (iv n).2 := fun m n ↦
    (hMonoA (le_max_left m n)).trans ((hInv (max m n)).le.trans (hAntiB (le_max_right m n)))
  let x : ℝ := sSup (Set.range fun n ↦ (iv n).1)
  have hBdd : BddAbove (Set.range fun n ↦ (iv n).1) := ⟨(iv 0).2, by rintro _ ⟨m, rfl⟩; exact hAB m 0⟩
  have hAx (n : ℕ) : (iv n).1 ≤ x := le_csSup hBdd ⟨n, rfl⟩
  have hxB (n : ℕ) : x ≤ (iv n).2 :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨m, rfl⟩; exact hAB m n)
  obtain ⟨n, hn⟩ := hfSurj x
  have hlt := hInv n
  have h1 := hAx (n + 1)
  have h2 := hxB (n + 1)
  change (step n (iv n)).1 ≤ x at h1
  change x ≤ (step n (iv n)).2 at h2
  dsimp only [step] at h1 h2
  split_ifs at h1 h2 with hle
  · linarith
  · linarith

/-- Injection of `OmegaOne` into the uncountable quotient `ℝ / ℚ`. -/
def InductiveDimensionSeparation.dowkerCoset :
    OmegaOne ↪ Quotient InductiveDimensionSeparation.ratShiftSetoid := by
  have hAlephLe : (ℵ₁ : Cardinal.{0}) ≤ #(Quotient InductiveDimensionSeparation.ratShiftSetoid) :=
    Cardinal.aleph_one_le_iff.mpr (by
      by_contra hLe
      exact not_countable_ratShiftQuotient (Cardinal.mk_le_aleph0_iff.mp (le_of_not_gt hLe)))
  have hOmegaCard : #OmegaOne ≤ #(ULift.{1} (Quotient InductiveDimensionSeparation.ratShiftSetoid)) := by
    have hEq : #OmegaOne = Cardinal.lift.{1} (ℵ₁ : Cardinal.{0}) := by
      change #(Set.Iio (Cardinal.aleph.{0} 1).ord) = Cardinal.lift.{1} (ℵ₁ : Cardinal.{0})
      rw [Ordinal.cardinalMk_Iio]
      simp
    rw [hEq, Cardinal.mk_uLift]
    exact Cardinal.lift_le.mpr hAlephLe
  exact (Classical.choice
    ((Cardinal.le_def OmegaOne (ULift.{1} (Quotient InductiveDimensionSeparation.ratShiftSetoid))).mp
      hOmegaCard)).trans Equiv.ulift.toEmbedding

/-- The `β`-th deleted dense subset `Q_β ⊆ (0, 1)` of `unitInterval` in Dowker's space `M`. -/
def InductiveDimensionSeparation.dowkerBand (β : OmegaOne) : Set unitInterval :=
  { t | Quotient.mk InductiveDimensionSeparation.ratShiftSetoid (t : ℝ) =
      InductiveDimensionSeparation.dowkerCoset β ∧ t ≠ 0 ∧ t ≠ 1 }

private theorem dowkerBand_pairwise_disjoint {β₁ β₂ : OmegaOne} {t : unitInterval}
    (h1 : t ∈ InductiveDimensionSeparation.dowkerBand β₁)
    (h2 : t ∈ InductiveDimensionSeparation.dowkerBand β₂) : β₁ = β₂ :=
  InductiveDimensionSeparation.dowkerCoset.injective (h1.1.symm.trans h2.1)

private theorem dowkerBand_dense (β : OmegaOne) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ t : unitInterval, t ∈ InductiveDimensionSeparation.dowkerBand β ∧ a < (t : ℝ) ∧ (t : ℝ) < b := by
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep (InductiveDimensionSeparation.dowkerCoset β)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - x₀ < b - x₀ by linarith)
  have h0 : 0 < x₀ + (q : ℝ) := by linarith
  have h1 : x₀ + (q : ℝ) < 1 := by linarith
  let t : unitInterval := ⟨x₀ + (q : ℝ), h0.le, h1.le⟩
  refine ⟨t, ⟨?_, ?_, ?_⟩, by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  · rw [← hx₀]
    exact Quotient.sound ⟨q, by dsimp [t]; ring⟩
  · intro hEq; have := congrArg Subtype.val hEq; dsimp [t] at this; linarith
  · intro hEq; have := congrArg Subtype.val hEq; dsimp [t] at this; linarith

/-- Underlying subset of `OmegaOne × unitInterval` defining Dowker's normal Hausdorff space `M`
(Dowker 1955; Engelking, *Dimension Theory*, Example 2.2.11). -/
def DowkerSubset : Set (OmegaOne × unitInterval) :=
  { p | ∀ β : OmegaOne, p.1 ≤ β → p.2 ∉ InductiveDimensionSeparation.dowkerBand β }

/-- **Dowker's normal Hausdorff space `M`** (Dowker 1955; Engelking, *Dimension Theory*,
Example 2.2.11): a normal Hausdorff space with `ind M = 0`, `Ind M = 1`, finite covering dimension
`1`, and `ind (StoneCech M) ≥ 1`. -/
abbrev DowkerSpace : Type 1 := ↥DowkerSubset

theorem t2Space_dowkerSpace : T2Space DowkerSpace := inferInstance

/-- Zero element `0 : OmegaOne`. -/
private def omegaOneZero : OmegaOne :=
  ⟨0, Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one)⟩

private theorem omegaOneZero_le (α : OmegaOne) : omegaOneZero ≤ α :=
  (bot_le : (0 : Ordinal) ≤ α.1)

/-- Every `t : unitInterval` eventually belongs to all slices above some ordinal `β_t < ω₁`. -/
private theorem exists_tail_mem_dowkerSubset (t : unitInterval) :
    ∃ β₀ : OmegaOne, ∀ α : OmegaOne, β₀ < α → (α, t) ∈ DowkerSubset := by
  by_cases hEx : ∃ β : OmegaOne, t ∈ InductiveDimensionSeparation.dowkerBand β
  · obtain ⟨β₀, hβ₀⟩ := hEx
    refine ⟨β₀, fun α hα β hαβ htβ ↦ ?_⟩
    have hEq := dowkerBand_pairwise_disjoint hβ₀ htβ
    exact not_lt_of_ge (hEq ▸ hαβ) hα
  · push Not at hEx
    exact ⟨omegaOneZero, fun α _ β _ ↦ hEx β⟩

private theorem mem_dowkerSubset_zero (α : OmegaOne) : (α, (0 : unitInterval)) ∈ DowkerSubset :=
  fun _ _ h ↦ h.2.1 rfl

private theorem mem_dowkerSubset_one (α : OmegaOne) : (α, (1 : unitInterval)) ∈ DowkerSubset :=
  fun _ _ h ↦ h.2.2 rfl

/-- Helper: in `OmegaOne`, every open neighborhood of a nonzero element `α` contains `Set.Ioc γ α`
for some `γ < α`. -/
private theorem exists_Ioc_subset_of_mem_open_omegaOne {α : OmegaOne} {U : Set OmegaOne}
    (hPos : omegaOneZero < α) (hUo : IsOpen U) (hαU : α ∈ U) :
    ∃ γ : OmegaOne, γ < α ∧ Set.Ioc γ α ⊆ U := by
  obtain ⟨l, u, ⟨hlα, hαu⟩, hIoo⟩ :=
    mem_nhds_iff_exists_Ioo_subset' ⟨omegaOneZero, hPos⟩ ⟨omegaOne_succ α, lt_omegaOne_succ α⟩ |>.mp
      (hUo.mem_nhds hαU)
  exact ⟨l, hlα, fun x ⟨hlx, hxα⟩ ↦ hIoo ⟨hlx, lt_of_le_of_lt hxα hαu⟩⟩

/-- Dowker's space `M` has small inductive dimension `0` (`HasSmallInductiveDimLE DowkerSpace 0`). -/
theorem hasSmallInductiveDimLE_zero_dowkerSpace : HasSmallInductiveDimLE DowkerSpace 0 := by
  intro ⟨⟨α, t⟩, hMem⟩ U hUo hInU
  obtain ⟨W, hWo, hWEq⟩ := isOpen_induced_iff.mp hUo
  have hInW : (α, t) ∈ W := by
    have h' : (⟨(α, t), hMem⟩ : DowkerSpace) ∈ Subtype.val ⁻¹' W := hWEq.symm ▸ hInU
    exact h'
  obtain ⟨U₁, U₂, hU₁o, hU₂o, hαU₁, htU₂, hProdSub⟩ := isOpen_prod_iff.mp hWo _ _ hInW
  -- Pick a clopen neighborhood `C₁ ⊆ U₁ ∩ Iic α` of `α` in `OmegaOne`:
  have hC₁Ex : ∃ C₁ : Set OmegaOne, IsClopen C₁ ∧ α ∈ C₁ ∧ C₁ ⊆ U₁ ∧ C₁ ⊆ Set.Iic α := by
    by_cases hZero : α.1 = 0
    · have hEq : Set.Iic α = {α} := by
        ext β
        simp only [Set.mem_Iic, Set.mem_singleton_iff, Subtype.ext_iff]
        change β.1 ≤ α.1 ↔ β.1 = α.1
        rw [hZero]
        exact ⟨fun h ↦ le_antisymm h (bot_le : (0 : Ordinal) ≤ _), fun h ↦ h.le⟩
      refine ⟨Set.Iic α, isClopen_Iic_omegaOne α, Set.mem_Iic.mpr le_rfl, ?_, Subset.rfl⟩
      rw [hEq]; exact Set.singleton_subset_iff.mpr hαU₁
    · have hPos : omegaOneZero < α := pos_iff_ne_zero.mpr hZero
      obtain ⟨γ, hγα, hIoc⟩ := exists_Ioc_subset_of_mem_open_omegaOne hPos hU₁o hαU₁
      exact ⟨Set.Ioc γ α, isClopen_Ioc_omegaOne γ α, ⟨hγα, le_rfl⟩, hIoc, fun _ h ↦ h.2⟩
  obtain ⟨C₁, hC₁Clopen, hαC₁, hC₁U₁, hC₁Le⟩ := hC₁Ex
  -- Pick an open interval `J ⊆ U₂` around `t` whose endpoints in `(0, 1)` lie in `dowkerBand α`:
  obtain ⟨ε, hεPos, hBall⟩ := Metric.isOpen_iff.mp hU₂o t htU₂
  have hLeft : ∃ a : ℝ, a < (t : ℝ) ∧
      (a < 0 ∨ ∃ ta : unitInterval, ta ∈ InductiveDimensionSeparation.dowkerBand α ∧ (ta : ℝ) = a) ∧
      ∀ s : unitInterval, a < (s : ℝ) → (s : ℝ) ≤ (t : ℝ) → dist s t < ε := by
    by_cases ht0 : (t : ℝ) = 0
    · refine ⟨-1, by linarith, Or.inl (by norm_num), fun s _ hst ↦ ?_⟩
      have hs0 : (s : ℝ) = 0 := le_antisymm (ht0 ▸ hst) s.2.1
      rw [Subtype.dist_eq, Real.dist_eq, ht0, hs0]; simpa using hεPos
    · have htPos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      let lo : ℝ := max 0 ((t : ℝ) - ε / 2)
      have hloLt : lo < (t : ℝ) := max_lt htPos (by linarith)
      obtain ⟨ta, htaBand, hloTa, htaT⟩ :=
        dowkerBand_dense α (le_max_left _ _) (t.2.2) hloLt
      refine ⟨(ta : ℝ), htaT, Or.inr ⟨ta, htaBand, rfl⟩, fun s hsa hst ↦ ?_⟩
      have hloLe : (t : ℝ) - ε / 2 ≤ lo := le_max_right _ _
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
  have hRight : ∃ b : ℝ, (t : ℝ) < b ∧
      (1 < b ∨ ∃ tb : unitInterval, tb ∈ InductiveDimensionSeparation.dowkerBand α ∧ (tb : ℝ) = b) ∧
      ∀ s : unitInterval, (t : ℝ) ≤ (s : ℝ) → (s : ℝ) < b → dist s t < ε := by
    by_cases ht1 : (t : ℝ) = 1
    · refine ⟨2, by linarith, Or.inl (by norm_num), fun s hts _ ↦ ?_⟩
      have hs1 : (s : ℝ) = 1 := le_antisymm s.2.2 (ht1 ▸ hts)
      rw [Subtype.dist_eq, Real.dist_eq, ht1, hs1]; simpa using hεPos
    · have htLt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
      let hi : ℝ := min 1 ((t : ℝ) + ε / 2)
      have hhiGt : (t : ℝ) < hi := lt_min htLt (by linarith)
      obtain ⟨tb, htbBand, htTb, htbHi⟩ :=
        dowkerBand_dense α t.2.1 (min_le_left _ _) hhiGt
      refine ⟨(tb : ℝ), htTb, Or.inr ⟨tb, htbBand, rfl⟩, fun s hts hsb ↦ ?_⟩
      have hhiLe : hi ≤ (t : ℝ) + ε / 2 := min_le_right _ _
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨a, hat, haProp, haDist⟩ := hLeft
  obtain ⟨b, htb, hbProp, hbDist⟩ := hRight
  let V : Set DowkerSpace := { p | p.1.1 ∈ C₁ ∧ a < (p.1.2 : ℝ) ∧ (p.1.2 : ℝ) < b }
  have hVo : IsOpen V := by
    have hO2 : IsOpen { s : unitInterval | a < (s : ℝ) ∧ (s : ℝ) < b } :=
      isOpen_Ioo.preimage continuous_subtype_val
    exact (hC₁Clopen.2.prod hO2).preimage continuous_subtype_val
  have hVc : IsClosed V := by
    have hC2 : IsClosed { s : unitInterval | a ≤ (s : ℝ) ∧ (s : ℝ) ≤ b } :=
      isClosed_Icc.preimage continuous_subtype_val
    have hEq : V = Subtype.val ⁻¹' (C₁ ×ˢ { s : unitInterval | a ≤ (s : ℝ) ∧ (s : ℝ) ≤ b }) := by
      ext ⟨⟨δ, s⟩, hδs⟩
      simp only [V, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod]
      constructor
      · rintro ⟨hδ, h1, h2⟩; exact ⟨hδ, h1.le, h2.le⟩
      · rintro ⟨hδ, h1, h2⟩
        have hδLe : δ ≤ α := hC₁Le hδ
        refine ⟨hδ, lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_⟩
        · intro hEqA
          rcases haProp with hNeg | ⟨ta, htaBand, htaEq⟩
          · linarith [s.2.1]
          · have hst : s = ta := Subtype.ext (hEqA.symm.trans htaEq.symm)
            exact hδs α hδLe (hst ▸ htaBand)
        · intro hEqB
          rcases hbProp with hGt1 | ⟨tb, htbBand, htbEq⟩
          · linarith [s.2.2]
          · have hst : s = tb := Subtype.ext (hEqB.trans htbEq.symm)
            exact hδs α hδLe (hst ▸ htbBand)
    rw [hEq]
    exact (hC₁Clopen.1.prod hC2).preimage continuous_subtype_val
  refine ⟨V, hVo, ⟨hαC₁, hat, htb⟩, ?_, ?_⟩
  · intro p hpV
    rw [← hWEq]
    refine hProdSub ⟨hC₁U₁ hpV.1, hBall ?_⟩
    rw [Metric.mem_ball]
    rcases le_total (p.1.2 : ℝ) (t : ℝ) with hLe | hGe
    · exact haDist p.1.2 hpV.2.1 hLe
    · exact hbDist p.1.2 hGe hpV.2.2
  · exact IsClopen.frontier_eq ⟨hVc, hVo⟩

theorem smallInductiveDim_dowkerSpace :
    smallInductiveDim DowkerSpace = ((0 : ℕ∞) : WithBot ℕ∞) := by
  have : Nonempty DowkerSpace := ⟨⟨(omegaOneZero, 0), mem_dowkerSubset_zero omegaOneZero⟩⟩
  apply le_antisymm
  · exact (smallInductiveDim_le_nat_iff _ 0).mpr hasSmallInductiveDimLE_zero_dowkerSpace
  · unfold smallInductiveDim
    simp only [not_isEmpty_of_nonempty, ↓reduceIte, WithBot.coe_le_coe]
    exact le_sInf fun d _ ↦ bot_le

/-- Two disjoint closed subsets of `OmegaOne` cannot both be unbounded. -/
private theorem omegaOne_disjoint_closed_bdd {A B : Set OmegaOne}
    (hAc : IsClosed A) (hBc : IsClosed B) (hDisj : Disjoint A B) :
    (∃ γ : OmegaOne, ∀ α ∈ A, α ≤ γ) ∨ (∃ γ : OmegaOne, ∀ β ∈ B, β ≤ γ) := by
  by_contra hBoth
  push Not at hBoth
  rcases hBoth with ⟨hAUnb, hBUnb⟩
  let α₀ : OmegaOne := ⟨0, Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one)⟩
  -- Build alternating strictly increasing sequences `a n ∈ A`, `b n ∈ B`:
  have hStepA (γ : OmegaOne) : ∃ α : OmegaOne, α ∈ A ∧ γ < α := by
    obtain ⟨α, hαA, hLt⟩ := hAUnb γ
    exact ⟨α, hαA, hLt⟩
  have hStepB (γ : OmegaOne) : ∃ β : OmegaOne, β ∈ B ∧ γ < β := by
    obtain ⟨β, hβB, hLt⟩ := hBUnb γ
    exact ⟨β, hβB, hLt⟩
  let seq : ℕ → OmegaOne × OmegaOne := Nat.rec
    (let a0 := (hStepA α₀).choose
     let b0 := (hStepB a0).choose
     (a0, b0))
    (fun _ p ↦
      let a' := (hStepA p.2).choose
      let b' := (hStepB a').choose
      (a', b'))
  have hA (n : ℕ) : (seq n).1 ∈ A := by
    cases n with
    | zero => exact (hStepA α₀).choose_spec.1
    | succ n => exact (hStepA (seq n).2).choose_spec.1
  have hB (n : ℕ) : (seq n).2 ∈ B := by
    cases n with
    | zero => exact (hStepB (hStepA α₀).choose).choose_spec.1
    | succ n => exact (hStepB (hStepA (seq n).2).choose).choose_spec.1
  have hAB (n : ℕ) : (seq n).1 < (seq n).2 := by
    cases n with
    | zero => exact (hStepB (hStepA α₀).choose).choose_spec.2
    | succ n => exact (hStepB (hStepA (seq n).2).choose).choose_spec.2
  have hBA (n : ℕ) : (seq n).2 < (seq (n + 1)).1 :=
    (hStepA (seq n).2).choose_spec.2
  have hMonoA : Monotone (fun n ↦ (seq n).1) :=
    monotone_nat_of_le_succ fun n ↦ (hAB n).le.trans (hBA n).le
  have hMonoB : Monotone (fun n ↦ (seq n).2) :=
    monotone_nat_of_le_succ fun n ↦ (hBA n).le.trans (hAB (n + 1)).le
  have hSupEq : omegaOneSup (fun n ↦ (seq n).1) = omegaOneSup (fun n ↦ (seq n).2) := by
    apply le_antisymm
    · exact omegaOneSup_le _ fun n ↦ (hAB n).le.trans (le_omegaOneSup (fun k ↦ (seq k).2) n)
    · exact omegaOneSup_le _ fun n ↦ (hBA n).le.trans (le_omegaOneSup (fun k ↦ (seq k).1) (n + 1))
  have hInA : omegaOneSup (fun n ↦ (seq n).1) ∈ A :=
    hAc.mem_of_tendsto (tendsto_omegaOneSup hMonoA) (Filter.Eventually.of_forall hA)
  have hInB : omegaOneSup (fun n ↦ (seq n).2) ∈ B :=
    hBc.mem_of_tendsto (tendsto_omegaOneSup hMonoB) (Filter.Eventually.of_forall hB)
  exact Set.disjoint_left.mp hDisj hInA (hSupEq ▸ hInB)

/-- Every closed subset `Set.Iic γ` of `OmegaOne` is countable and second-countable. -/
private theorem countable_Iic_omegaOne (γ : OmegaOne) : Countable (Set.Iic γ) := by
  have hLt : (Order.succ γ.1).card < ℵ₁ := by
    rw [← Cardinal.lt_ord]
    exact omegaOne_succ_lt γ.2
  have hLe : (Order.succ γ.1).card ≤ ℵ₀ := Cardinal.lt_aleph_one_iff.mp hLt
  have hSub : #(Set.Iic γ) ≤ Cardinal.lift.{1} (Order.succ γ.1).card := by
    have hInj : Function.Injective (fun x : Set.Iic γ ↦
        (⟨x.1.1, Set.mem_Iio.mpr (Order.lt_succ_iff.mpr x.2)⟩ : Set.Iio (Order.succ γ.1))) := by
      intro a b h
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    calc #(Set.Iic γ) ≤ #(Set.Iio (Order.succ γ.1)) := Cardinal.mk_le_of_injective hInj
      _ = Cardinal.lift.{1} (Order.succ γ.1).card := Ordinal.cardinalMk_Iio (Order.succ γ.1)
  have hAleph : #(Set.Iic γ) ≤ ℵ₀ := by
    calc #(Set.Iic γ) ≤ Cardinal.lift.{1} (Order.succ γ.1).card := hSub
      _ ≤ Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) := Cardinal.lift_le.mpr hLe
      _ = ℵ₀ := Cardinal.lift_aleph0
  exact Cardinal.mk_le_aleph0_iff.mp hAleph

private theorem secondCountableTopology_Iic_omegaOne (γ : OmegaOne) :
    SecondCountableTopology (Set.Iic γ) := by
  have : Countable (Set.Iic γ) := countable_Iic_omegaOne γ
  let z0 : Set.Iic γ := ⟨omegaOneZero, omegaOneZero_le γ⟩
  let B : Set (Set (Set.Iic γ)) :=
    {Set.Iic z0} ∪ Set.range (fun p : Set.Iic γ × Set.Iic γ ↦ Set.Ioc p.1 p.2)
  have hBCount : B.Countable := (Set.countable_singleton _).union (Set.countable_range _)
  have hBBasis : IsTopologicalBasis B := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro s (rfl | ⟨⟨a, b⟩, rfl⟩)
      · have hEq : Set.Iic z0 = Subtype.val ⁻¹' Set.Iic omegaOneZero := by ext x; rfl
        rw [hEq]
        exact (isClopen_Iic_omegaOne omegaOneZero).2.preimage continuous_subtype_val
      · change IsOpen (Set.Ioc a b)
        have hEq : Set.Ioc a b = Subtype.val ⁻¹' Set.Ioc a.1 b.1 := by ext x; rfl
        rw [hEq]
        exact (isClopen_Ioc_omegaOne a.1 b.1).2.preimage continuous_subtype_val
    · intro x U hxU hUo
      obtain ⟨V, hVo, hVEq⟩ := isOpen_induced_iff.mp hUo
      have hxV : x.1 ∈ V := by
        have h' : x ∈ Subtype.val ⁻¹' V := hVEq.symm ▸ hxU
        exact h'
      by_cases hx0 : x.1.1 = 0
      · have hxz : x = z0 := Subtype.ext (Subtype.ext hx0)
        refine ⟨Set.Iic z0, Or.inl rfl, hxz.le, fun y hy ↦ ?_⟩
        have hyz : y = x := by
          rw [hxz]
          exact Subtype.ext (Subtype.ext (le_antisymm hy (bot_le : (0 : Ordinal) ≤ _)))
        rwa [hyz]
      · have hPos : omegaOneZero < x.1 := pos_iff_ne_zero.mpr hx0
        obtain ⟨a, hax, hIoc⟩ := exists_Ioc_subset_of_mem_open_omegaOne hPos hVo hxV
        let a' : Set.Iic γ := ⟨a, hax.le.trans x.2⟩
        refine ⟨Set.Ioc a' x, Or.inr ⟨(a', x), rfl⟩, ⟨hax, le_rfl⟩, fun y hy ↦ ?_⟩
        rw [← hVEq]
        exact hIoc hy
  exact ⟨⟨B, hBCount, hBBasis.eq_generateFrom⟩⟩

/-- Cluster set at `ω₁` of a subset `A ⊆ DowkerSubset`, valued in `unitInterval`. -/
private def dowkerCluster (A : Set ↥DowkerSubset) : Set unitInterval :=
  { t | ∀ U : Set unitInterval, IsOpen U → t ∈ U → ∀ γ : OmegaOne,
      ∃ p ∈ A, γ < p.1.1 ∧ p.1.2 ∈ U }

private theorem isClosed_dowkerCluster (A : Set ↥DowkerSubset) : IsClosed (dowkerCluster A) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro t ht
  simp only [dowkerCluster, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at ht
  obtain ⟨U, hUo, htU, γ, hNo⟩ := ht
  refine ⟨U, fun s hsU hsCl ↦ ?_, hUo, htU⟩
  obtain ⟨p, hpA, hγp, hpU⟩ := hsCl U hUo hsU γ
  exact hNo p hpA hγp hpU

/-- Disjoint closed subsets of `DowkerSubset` have disjoint cluster sets at `ω₁`. -/
private theorem disjoint_dowkerCluster {A B : Set ↥DowkerSubset}
    (hAc : IsClosed A) (hBc : IsClosed B) (hDisj : Disjoint A B) :
    Disjoint (dowkerCluster A) (dowkerCluster B) := by
  rw [Set.disjoint_left]
  intro t htA htB
  obtain ⟨β₀, hβ₀⟩ := exists_tail_mem_dowkerSubset t
  have hStepA (γ : OmegaOne) (n : ℕ) :
      ∃ p ∈ A, γ < p.1.1 ∧ dist p.1.2 t < 1 / ((n : ℝ) + 1) := by
    have hPos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨p, hpA, hγp, hpBall⟩ :=
      htA (Metric.ball t (1 / ((n : ℝ) + 1))) Metric.isOpen_ball (Metric.mem_ball_self hPos) γ
    exact ⟨p, hpA, hγp, Metric.mem_ball.mp hpBall⟩
  have hStepB (γ : OmegaOne) (n : ℕ) :
      ∃ p ∈ B, γ < p.1.1 ∧ dist p.1.2 t < 1 / ((n : ℝ) + 1) := by
    have hPos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨p, hpB, hγp, hpBall⟩ :=
      htB (Metric.ball t (1 / ((n : ℝ) + 1))) Metric.isOpen_ball (Metric.mem_ball_self hPos) γ
    exact ⟨p, hpB, hγp, Metric.mem_ball.mp hpBall⟩
  let seq : ℕ → ↥DowkerSubset × ↥DowkerSubset := Nat.rec
    (let p0 := (hStepA β₀ 0).choose
     let q0 := (hStepB p0.1.1 0).choose
     (p0, q0))
    (fun n pq ↦
      let p' := (hStepA pq.2.1.1 (n + 1)).choose
      let q' := (hStepB p'.1.1 (n + 1)).choose
      (p', q'))
  have hpA (n : ℕ) : (seq n).1 ∈ A := by
    cases n with
    | zero => exact (hStepA β₀ 0).choose_spec.1
    | succ n => exact (hStepA (seq n).2.1.1 (n + 1)).choose_spec.1
  have hqB (n : ℕ) : (seq n).2 ∈ B := by
    cases n with
    | zero => exact (hStepB (hStepA β₀ 0).choose.1.1 0).choose_spec.1
    | succ n => exact (hStepB (hStepA (seq n).2.1.1 (n + 1)).choose.1.1 (n + 1)).choose_spec.1
  have hβ0Lt : β₀ < (seq 0).1.1.1 := (hStepA β₀ 0).choose_spec.2.1
  have hpq (n : ℕ) : (seq n).1.1.1 < (seq n).2.1.1 := by
    cases n with
    | zero => exact (hStepB (hStepA β₀ 0).choose.1.1 0).choose_spec.2.1
    | succ n => exact (hStepB (hStepA (seq n).2.1.1 (n + 1)).choose.1.1 (n + 1)).choose_spec.2.1
  have hqp (n : ℕ) : (seq n).2.1.1 < (seq (n + 1)).1.1.1 :=
    (hStepA (seq n).2.1.1 (n + 1)).choose_spec.2.1
  have hpDist (n : ℕ) : dist (seq n).1.1.2 t < 1 / ((n : ℝ) + 1) := by
    cases n with
    | zero => exact (hStepA β₀ 0).choose_spec.2.2
    | succ n => exact (hStepA (seq n).2.1.1 (n + 1)).choose_spec.2.2
  have hqDist (n : ℕ) : dist (seq n).2.1.2 t < 1 / ((n : ℝ) + 1) := by
    cases n with
    | zero => exact (hStepB (hStepA β₀ 0).choose.1.1 0).choose_spec.2.2
    | succ n => exact (hStepB (hStepA (seq n).2.1.1 (n + 1)).choose.1.1 (n + 1)).choose_spec.2.2
  have hMonoP : Monotone (fun n ↦ (seq n).1.1.1) :=
    monotone_nat_of_le_succ fun n ↦ (hpq n).le.trans (hqp n).le
  have hMonoQ : Monotone (fun n ↦ (seq n).2.1.1) :=
    monotone_nat_of_le_succ fun n ↦ (hqp n).le.trans (hpq (n + 1)).le
  let αStar : OmegaOne := omegaOneSup (fun n ↦ (seq n).1.1.1)
  have hSupEq : αStar = omegaOneSup (fun n ↦ (seq n).2.1.1) := by
    apply le_antisymm
    · exact omegaOneSup_le _ fun n ↦ (hpq n).le.trans (le_omegaOneSup (fun k ↦ (seq k).2.1.1) n)
    · exact omegaOneSup_le _ fun n ↦ (hqp n).le.trans (le_omegaOneSup (fun k ↦ (seq k).1.1.1) (n + 1))
  have hβ0Star : β₀ < αStar := lt_of_lt_of_le hβ0Lt (le_omegaOneSup (fun n ↦ (seq n).1.1.1) 0)
  let pStar : ↥DowkerSubset := ⟨(αStar, t), hβ₀ αStar hβ0Star⟩
  have hTendsto2P : Tendsto (fun n ↦ (seq n).1.1.2) atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn ↦ lt_trans (hpDist n) (lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN)⟩
  have hTendsto2Q : Tendsto (fun n ↦ (seq n).2.1.2) atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn ↦ lt_trans (hqDist n) (lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN)⟩
  have hLimP : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 pStar) := by
    rw [tendsto_subtype_rng]
    exact (tendsto_omegaOneSup hMonoP).prodMk_nhds hTendsto2P
  have hLimQ : Tendsto (fun n ↦ (seq n).2) atTop (𝓝 pStar) := by
    rw [tendsto_subtype_rng]
    have h1 : Tendsto (fun n ↦ (seq n).2.1.1) atTop (𝓝 αStar) :=
      hSupEq.symm ▸ tendsto_omegaOneSup hMonoQ
    exact h1.prodMk_nhds hTendsto2Q
  exact Set.disjoint_left.mp hDisj
    (hAc.mem_of_tendsto hLimP (Filter.Eventually.of_forall hpA))
    (hBc.mem_of_tendsto hLimQ (Filter.Eventually.of_forall hqB))

/-- If `dowkerCluster A ⊆ G` for open `G ⊆ unitInterval`, then above some `γ : OmegaOne`, all
points of `A` have second coordinate inside `G`. -/
private theorem exists_bound_of_dowkerCluster_subset {A : Set ↥DowkerSubset} {G : Set unitInterval}
    (hGo : IsOpen G) (hSub : dowkerCluster A ⊆ G) :
    ∃ γ : OmegaOne, ∀ p ∈ A, γ < p.1.1 → p.1.2 ∈ G := by
  have hComp : IsCompact Gᶜ := hGo.isClosed_compl.isCompact
  have hEach (t : unitInterval) (ht : t ∈ Gᶜ) :
      ∃ U : Set unitInterval, IsOpen U ∧ t ∈ U ∧ ∃ γ : OmegaOne, ∀ p ∈ A, γ < p.1.1 → p.1.2 ∉ U := by
    have htNot : t ∉ dowkerCluster A := fun hIn ↦ ht (hSub hIn)
    simp only [dowkerCluster, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at htNot
    obtain ⟨U, hUo, htU, γ, hNo⟩ := htNot
    exact ⟨U, hUo, htU, γ, hNo⟩
  choose U hUo htU γ hγ using hEach
  classical
  let U' (t : unitInterval) : Set unitInterval := if ht : t ∈ Gᶜ then U t ht else ∅
  let γ' (t : unitInterval) : OmegaOne :=
    if ht : t ∈ Gᶜ then γ t ht else omegaOneZero
  obtain ⟨F, hFG, hFFin, hFCov⟩ := hComp.elim_finite_subcover_image
    (c := U') (fun t ht ↦ by dsimp only [U']; split_ifs; exact hUo t ht)
    (fun t ht ↦ Set.mem_biUnion ht (by dsimp only [U']; split_ifs; exact htU t ht))
  let Ffin : Finset unitInterval := hFFin.toFinset
  let γMax : OmegaOne := Ffin.fold max omegaOneZero γ'
  have hLeMax : ∀ t ∈ Ffin, γ' t ≤ γMax := by
    intro t ht
    have hLe : ∀ (S : Finset unitInterval), t ∈ S → γ' t ≤ S.fold max omegaOneZero γ' := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro h; exact (Finset.notMem_empty _ h).elim
      | insert a s ha ih =>
        intro htIn
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp htIn with rfl | htS
        · exact le_max_left _ _
        · exact (ih htS).trans (le_max_right _ _)
    exact hLe Ffin ht
  refine ⟨γMax, fun p hpA hγp ↦ ?_⟩
  by_contra hNotG
  obtain ⟨t, htF, hpU'⟩ := Set.mem_iUnion₂.mp (hFCov hNotG)
  have htG : t ∈ Gᶜ := hFG htF
  have hpU : p.1.2 ∈ U t htG := by dsimp only [U'] at hpU'; split_ifs at hpU'; exact hpU'
  have hγtLe : γ t htG ≤ γMax := by
    have h := hLeMax t (hFFin.mem_toFinset.mpr htF)
    dsimp only [γ'] at h; split_ifs at h; exact h
  exact hγ t htG p hpA (lt_of_le_of_lt hγtLe hγp) hpU

/-- **Normality of Dowker's space `M`.** -/
theorem normalSpace_dowkerSpace : NormalSpace DowkerSpace := by
  refine ⟨fun A B hAc hBc hDisj ↦ ?_⟩
  have hClDisj := disjoint_dowkerCluster hAc hBc hDisj
  obtain ⟨G, H, hGo, hHo, hAG, hBH, hGH⟩ :=
    normal_separation (isClosed_dowkerCluster A) (isClosed_dowkerCluster B) hClDisj
  obtain ⟨γA, hγA⟩ := exists_bound_of_dowkerCluster_subset hGo hAG
  obtain ⟨γB, hγB⟩ := exists_bound_of_dowkerCluster_subset hHo hBH
  let γ : OmegaOne := max γA γB
  -- Initial clopen slice `M_{\le γ}` embeds into `Set.Iic γ × unitInterval` (second-countable `T3`,
  -- hence `NormalSpace`):
  let Mle : Set ↥DowkerSubset := { p | p.1.1 ≤ γ }
  have hMleClopen : IsClopen Mle :=
    (isClopen_Iic_omegaOne γ).preimage (continuous_fst.comp continuous_subtype_val)
  let emb : Mle → Set.Iic γ × unitInterval := fun p ↦ (⟨p.1.1.1, p.2⟩, p.1.1.2)
  have hEmb : Topology.IsEmbedding emb := by
    have hSubProd : Topology.IsEmbedding (fun q : Set.Iic γ × unitInterval ↦ (q.1.1, q.2)) :=
      Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id
    exact hSubProd.of_comp_iff.mp (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
  have : SecondCountableTopology (Set.Iic γ) := secondCountableTopology_Iic_omegaOne γ
  have : SecondCountableTopology Mle := hEmb.secondCountableTopology
  have : T3Space Mle := inferInstance
  have : NormalSpace Mle := inferInstance
  let AMle : Set Mle := Subtype.val ⁻¹' A
  let BMle : Set Mle := Subtype.val ⁻¹' B
  obtain ⟨U1', V1', hU1'o, hV1'o, hAU1', hBV1', hDisj1'⟩ :=
    normal_separation (s := AMle) (t := BMle)
      (hAc.preimage continuous_subtype_val) (hBc.preimage continuous_subtype_val)
      (hDisj.preimage Subtype.val)
  let U1 : Set ↥DowkerSubset := Subtype.val '' U1'
  let V1 : Set ↥DowkerSubset := Subtype.val '' V1'
  have hU1o : IsOpen U1 := hMleClopen.2.isOpenEmbedding_subtypeVal.isOpenMap _ hU1'o
  have hV1o : IsOpen V1 := hMleClopen.2.isOpenEmbedding_subtypeVal.isOpenMap _ hV1'o
  -- Tail clopen slice `M_{> γ}`:
  let U2 : Set ↥DowkerSubset := { p | γ < p.1.1 ∧ p.1.2 ∈ G }
  let V2 : Set ↥DowkerSubset := { p | γ < p.1.1 ∧ p.1.2 ∈ H }
  have hU2o : IsOpen U2 :=
    (isOpen_Ioi.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (hGo.preimage (continuous_snd.comp continuous_subtype_val))
  have hV2o : IsOpen V2 :=
    (isOpen_Ioi.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (hHo.preimage (continuous_snd.comp continuous_subtype_val))
  refine ⟨U1 ∪ U2, V1 ∪ V2, hU1o.union hU2o, hV1o.union hV2o, ?_, ?_, ?_⟩
  · intro p hpA
    by_cases hpLe : p.1.1 ≤ γ
    · exact Or.inl ⟨⟨p, hpLe⟩, hAU1' hpA, rfl⟩
    · exact Or.inr ⟨lt_of_not_ge hpLe, hγA p hpA (lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hpLe))⟩
  · intro p hpB
    by_cases hpLe : p.1.1 ≤ γ
    · exact Or.inl ⟨⟨p, hpLe⟩, hBV1' hpB, rfl⟩
    · exact Or.inr ⟨lt_of_not_ge hpLe, hγB p hpB (lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hpLe))⟩
  · rw [Set.disjoint_left]
    rintro p (⟨q, hqU, rfl⟩ | hpU2) (⟨r, hrV, hEq⟩ | hpV2)
    · have hqr : q = r := Subtype.ext hEq.symm
      exact Set.disjoint_left.mp hDisj1' hqU (hqr ▸ hrV)
    · exact not_lt_of_ge q.2 hpV2.1
    · exact not_lt_of_ge r.2 (hEq ▸ hpU2.1)
    · exact Set.disjoint_left.mp hGH hpU2.2 hpV2.2

instance instNormalSpaceDowkerSpace : NormalSpace DowkerSpace := normalSpace_dowkerSpace

/-- **Failure of `ind = Ind` on Dowker's normal Hausdorff space `M`**: `¬ HasLargeInductiveDimLE DowkerSpace 0`. -/
theorem not_hasLargeInductiveDimLE_zero_dowkerSpace :
    ¬ HasLargeInductiveDimLE DowkerSpace 0 := by
  intro hZero
  let K0 : Set ↥DowkerSubset := { p | p.1.2 = 0 }
  let K1 : Set ↥DowkerSubset := { p | p.1.2 = 1 }
  have hK0c : IsClosed K0 := isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
  have hK1c : IsClosed K1 := isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
  have hSub : K0 ⊆ K1ᶜ := fun p hp0 hp1 ↦ by
    have h01 : (0 : unitInterval) = 1 := hp0.symm.trans hp1
    exact zero_ne_one (congrArg Subtype.val h01)
  obtain ⟨U, hUo, hK0U, hUK1, hFr⟩ := hZero K0 K1ᶜ hK0c hK1c.isOpen_compl hSub
  have hUClopen : IsClopen U := isClopen_iff_frontier_eq_empty.mpr hFr
  -- For each `t : unitInterval`, the vertical fiber in `U` is clopen on a tail of `OmegaOne`,
  -- hence either contains a tail or is disjoint from a tail:
  have hFiberDichot (t : unitInterval) :
      (∃ γ : OmegaOne, ∀ p : ↥DowkerSubset, γ < p.1.1 → p.1.2 = t → p ∈ U) ∨
      (∃ γ : OmegaOne, ∀ p : ↥DowkerSubset, γ < p.1.1 → p.1.2 = t → p ∉ U) := by
    obtain ⟨β₀, hβ₀⟩ := exists_tail_mem_dowkerSubset t
    let A : Set OmegaOne := { α | β₀ < α ∧ ∃ h : (α, t) ∈ DowkerSubset, (⟨(α, t), h⟩ : ↥DowkerSubset) ∈ U }
    let B : Set OmegaOne := { α | β₀ < α ∧ ∃ h : (α, t) ∈ DowkerSubset, (⟨(α, t), h⟩ : ↥DowkerSubset) ∉ U }
    have hAc : IsClosed A := by
      have hMapCont : Continuous (fun α : Set.Ioi β₀ ↦ (⟨(α.1, t), hβ₀ α.1 α.2⟩ : ↥DowkerSubset)) :=
        ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
      have hPreClosed : IsClosed (Subtype.val ⁻¹' A : Set (Set.Ioi β₀)) := by
        have hEq : (Subtype.val ⁻¹' A : Set (Set.Ioi β₀)) =
            (fun α : Set.Ioi β₀ ↦ (⟨(α.1, t), hβ₀ α.1 α.2⟩ : ↥DowkerSubset)) ⁻¹' U := by
          ext α
          simp only [A, Set.mem_preimage, Set.mem_ofPred_eq]
          exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨α.2, hβ₀ α.1 α.2, h⟩⟩
        rw [hEq]
        exact hUClopen.1.preimage hMapCont
      have hSubIoi : A = Subtype.val '' (Subtype.val ⁻¹' A : Set (Set.Ioi β₀)) := by
        ext α
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun h ↦ ⟨h.1, h⟩, fun ⟨_, h⟩ ↦ h⟩
      rw [hSubIoi]
      exact (isClopen_Ioi_omegaOne β₀).1.isClosedEmbedding_subtypeVal.isClosedMap _ hPreClosed
    have hBc : IsClosed B := by
      have hMapCont : Continuous (fun α : Set.Ioi β₀ ↦ (⟨(α.1, t), hβ₀ α.1 α.2⟩ : ↥DowkerSubset)) :=
        ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
      have hPreClosed : IsClosed (Subtype.val ⁻¹' B : Set (Set.Ioi β₀)) := by
        have hEq : (Subtype.val ⁻¹' B : Set (Set.Ioi β₀)) =
            (fun α : Set.Ioi β₀ ↦ (⟨(α.1, t), hβ₀ α.1 α.2⟩ : ↥DowkerSubset)) ⁻¹' Uᶜ := by
          ext α
          simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff]
          exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨α.2, hβ₀ α.1 α.2, h⟩⟩
        rw [hEq]
        exact hUClopen.2.isClosed_compl.preimage hMapCont
      have hSubIoi : B = Subtype.val '' (Subtype.val ⁻¹' B : Set (Set.Ioi β₀)) := by
        ext α
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun h ↦ ⟨h.1, h⟩, fun ⟨_, h⟩ ↦ h⟩
      rw [hSubIoi]
      exact (isClopen_Ioi_omegaOne β₀).1.isClosedEmbedding_subtypeVal.isClosedMap _ hPreClosed
    have hDisjAB : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro α ⟨_, h1, hIn⟩ ⟨_, h2, hOut⟩
      exact hOut hIn
    rcases omegaOne_disjoint_closed_bdd hAc hBc hDisjAB with ⟨γ, hγA⟩ | ⟨γ, hγB⟩
    · right
      refine ⟨max β₀ γ, fun p hp htEq hpU ↦ ?_⟩
      have hβp : β₀ < p.1.1 := lt_of_le_of_lt (le_max_left _ _) hp
      have hγp : γ < p.1.1 := lt_of_le_of_lt (le_max_right _ _) hp
      have hpA : p.1.1 ∈ A := by
        refine ⟨hβp, hβ₀ p.1.1 hβp, ?_⟩
        have hEq : (⟨(p.1.1, t), hβ₀ p.1.1 hβp⟩ : ↥DowkerSubset) = p :=
          Subtype.ext (Prod.ext rfl htEq.symm)
        rwa [hEq]
      exact not_lt_of_ge (hγA p.1.1 hpA) hγp
    · left
      refine ⟨max β₀ γ, fun p hp htEq ↦ ?_⟩
      by_contra hpNotU
      have hβp : β₀ < p.1.1 := lt_of_le_of_lt (le_max_left _ _) hp
      have hγp : γ < p.1.1 := lt_of_le_of_lt (le_max_right _ _) hp
      have hpB : p.1.1 ∈ B := by
        refine ⟨hβp, hβ₀ p.1.1 hβp, ?_⟩
        have hEq : (⟨(p.1.1, t), hβ₀ p.1.1 hβp⟩ : ↥DowkerSubset) = p :=
          Subtype.ext (Prod.ext rfl htEq.symm)
        rwa [hEq]
      exact not_lt_of_ge (hγB p.1.1 hpB) hγp
  -- Define `S = { t | vertical fiber at t is eventually in U }`:
  let S : Set unitInterval :=
    { t | ∃ γ : OmegaOne, ∀ p : ↥DowkerSubset, γ < p.1.1 → p.1.2 = t → p ∈ U }
  -- Helper: if `W` is open in `DowkerSubset` and `∀ p, γ < p.1.1 → p.1.2 = t → p ∈ W`,
  -- then for some `N : ℕ`, every `s ∈ ball t (1/(N+1))` has unboundedly many `α` with `(α, s) ∈ W`:
  have hOpenProp (W : Set ↥DowkerSubset) (hWo : IsOpen W) (t : unitInterval)
      (γ : OmegaOne) (hTail : ∀ p : ↥DowkerSubset, γ < p.1.1 → p.1.2 = t → p ∈ W) :
      ∃ N : ℕ, ∀ s : unitInterval, dist s t < 1 / ((N : ℝ) + 1) →
        ∀ δ : OmegaOne, ∃ p ∈ W, δ < p.1.1 ∧ p.1.2 = s := by
    obtain ⟨β₀, hβ₀⟩ := exists_tail_mem_dowkerSubset t
    let γ₀ : OmegaOne := max γ β₀
    have hRadius (α : Set.Ioi γ₀) :
        ∃ n : ℕ, ∀ s : unitInterval, dist s t < 1 / ((n : ℝ) + 1) →
          ∀ h : (α.1, s) ∈ DowkerSubset, (⟨(α.1, s), h⟩ : ↥DowkerSubset) ∈ W := by
      have hαMem : (α.1, t) ∈ DowkerSubset := hβ₀ α.1 (lt_of_le_of_lt (le_max_right _ _) α.2)
      have hInW : (⟨(α.1, t), hαMem⟩ : ↥DowkerSubset) ∈ W :=
        hTail ⟨(α.1, t), hαMem⟩ (lt_of_le_of_lt (le_max_left _ _) α.2) rfl
      obtain ⟨O, hOo, hOEq⟩ := isOpen_induced_iff.mp hWo
      have hInO : (α.1, t) ∈ O := by
        have h' : (⟨(α.1, t), hαMem⟩ : ↥DowkerSubset) ∈ Subtype.val ⁻¹' O := hOEq.symm ▸ hInW
        exact h'
      obtain ⟨U₁, U₂, _, hU₂o, hαU₁, htU₂, hProdSub⟩ := isOpen_prod_iff.mp hOo _ _ hInO
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hU₂o t htU₂
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨n, fun s hs hMem ↦ ?_⟩
      rw [← hOEq]
      exact hProdSub ⟨hαU₁, hBall (Metric.mem_ball.mpr (lt_trans hs hn))⟩
    choose rad hrad using hRadius
    -- Pigeonhole on `ℕ`: some `N : ℕ` has unboundedly many `α > γ₀` with `rad α = N`!
    have hUnbN : ∃ N : ℕ, ∀ δ : OmegaOne, ∃ α : Set.Ioi γ₀, δ < α.1 ∧ rad α = N := by
      by_contra hAllBdd
      push Not at hAllBdd
      choose bd hbd using hAllBdd
      let δStar : OmegaOne := omegaOneSup bd
      let αBig : Set.Ioi γ₀ := ⟨omegaOne_succ (max γ₀ δStar),
        lt_of_le_of_lt (le_max_left _ _) (lt_omegaOne_succ _)⟩
      have hGt : bd (rad αBig) < αBig.1 :=
        lt_of_le_of_lt ((le_omegaOneSup bd (rad αBig)).trans (le_max_right _ _)) (lt_omegaOne_succ _)
      exact hbd (rad αBig) αBig hGt rfl
    obtain ⟨N, hN⟩ := hUnbN
    refine ⟨N, fun s hs δ ↦ ?_⟩
    obtain ⟨βs, hβs⟩ := exists_tail_mem_dowkerSubset s
    obtain ⟨α, hαGt, hαRad⟩ := hN (max δ βs)
    have hMemS : (α.1, s) ∈ DowkerSubset := hβs α.1 (lt_of_le_of_lt (le_max_right _ _) hαGt)
    exact ⟨⟨(α.1, s), hMemS⟩, hrad α s (hαRad ▸ hs) hMemS,
      lt_of_le_of_lt (le_max_left _ _) hαGt, rfl⟩
  have hSOpen : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro t ⟨γ, hγ⟩
    obtain ⟨N, hN⟩ := hOpenProp U hUo t γ hγ
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun s hs ↦ ?_⟩
    rcases hFiberDichot s with hInS | ⟨δ, hδOut⟩
    · exact hInS
    · obtain ⟨p, hpU, hδp, hps⟩ := hN s (Metric.mem_ball.mp hs) δ
      exact (hδOut p hδp hps hpU).elim
  have hSComplOpen : IsOpen Sᶜ := by
    rw [Metric.isOpen_iff]
    intro t htNotS
    have htOut : ∃ γ : OmegaOne, ∀ p : ↥DowkerSubset, γ < p.1.1 → p.1.2 = t → p ∈ Uᶜ :=
      (hFiberDichot t).resolve_left htNotS
    obtain ⟨γ, hγ⟩ := htOut
    obtain ⟨N, hN⟩ := hOpenProp Uᶜ hUClopen.1.isOpen_compl t γ hγ
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun s hs ⟨δ, hδIn⟩ ↦ ?_⟩
    obtain ⟨p, hpNotU, hδp, hps⟩ := hN s (Metric.mem_ball.mp hs) δ
    exact hpNotU (hδIn p hδp hps)
  have hSClopen : IsClopen S := ⟨isOpen_compl_iff.mp hSComplOpen, hSOpen⟩
  have h0InS : (0 : unitInterval) ∈ S :=
    ⟨omegaOneZero, fun p _ hp0 ↦ hK0U hp0⟩
  have h1NotS : (1 : unitInterval) ∉ S := by
    rintro ⟨γ, hγ⟩
    let α1 : OmegaOne := omegaOne_succ γ
    have hpU : (⟨(α1, 1), mem_dowkerSubset_one α1⟩ : ↥DowkerSubset) ∈ U :=
      hγ ⟨(α1, 1), mem_dowkerSubset_one α1⟩ (lt_omegaOne_succ γ) rfl
    exact hUK1 hpU rfl
  rcases isClopen_iff.mp hSClopen with hE | hUniv
  · rw [hE] at h0InS; exact h0InS
  · rw [hUniv] at h1NotS; exact h1NotS trivial

theorem not_hasFiniteCoveringDimLE_zero_dowkerSpace :
    ¬ HasFiniteCoveringDimLE DowkerSpace 0 := by
  rw [hasFiniteCoveringDimLE_zero_iff_hasLargeInductiveDimLE_zero]
  exact not_hasLargeInductiveDimLE_zero_dowkerSpace

theorem not_hasCoveringDimLE_zero_dowkerSpace :
    ¬ HasCoveringDimLE DowkerSpace 0 :=
  fun h ↦ not_hasFiniteCoveringDimLE_zero_dowkerSpace h.toFinite

/-- Every open tail `Set.Ioi γ` of `OmegaOne` has `HasLargeInductiveDimLE _ 0`. -/
private theorem hasLargeInductiveDimLE_zero_Ioi_omegaOne (γ : OmegaOne) :
    HasLargeInductiveDimLE (Set.Ioi γ) 0 := by
  intro K U hKc hUo hKU
  have hIoiClopen := isClopen_Ioi_omegaOne γ
  let KX : Set OmegaOne := Subtype.val '' K
  let BX : Set OmegaOne := Subtype.val '' Uᶜ
  have hKXc : IsClosed KX := hIoiClopen.1.isClosedEmbedding_subtypeVal.isClosedMap _ hKc
  have hBXc : IsClosed BX := hIoiClopen.1.isClosedEmbedding_subtypeVal.isClosedMap _ hUo.isClosed_compl
  have hDisj : Disjoint KX BX := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, haK, rfl⟩ ⟨b, hbU, hEq⟩
    have hab : a = b := Subtype.ext hEq.symm
    exact hbU (hKU (hab ▸ haK))
  -- At least one of `KX`, `BX` is bounded above by some `η : OmegaOne`:
  have hSep (η : OmegaOne) (A B : Set (Set.Ioi γ)) (hAc : IsClosed A) (hBc : IsClosed B)
      (hAB : Disjoint A B) (hBdd : ∀ a ∈ A, a.1 ≤ η) :
      ∃ V : Set (Set.Ioi γ), IsClopen V ∧ A ⊆ V ∧ Disjoint V B := by
    let S : Set (Set.Ioi γ) := { x | x.1 ≤ η }
    have hSClopen : IsClopen S :=
      (isClopen_Iic_omegaOne η).preimage continuous_subtype_val
    have : SecondCountableTopology (Set.Iic η) := secondCountableTopology_Iic_omegaOne η
    let emb : S → Set.Iic η := fun x ↦ ⟨x.1.1, x.2⟩
    have hEmb : Topology.IsEmbedding emb := by
      have hSub : Topology.IsEmbedding (Subtype.val : Set.Iic η → OmegaOne) :=
        Topology.IsEmbedding.subtypeVal
      have hComp : Topology.IsEmbedding ((Subtype.val : Set.Iic η → OmegaOne) ∘ emb) :=
        (Topology.IsEmbedding.subtypeVal (p := fun x : OmegaOne ↦ γ < x)).comp
          (Topology.IsEmbedding.subtypeVal (p := fun x : Set.Ioi γ ↦ x.1 ≤ η))
      exact hSub.of_comp_iff.mp hComp
    have : SecondCountableTopology S := hEmb.secondCountableTopology
    have : T3Space S := inferInstance
    have hSmallS : HasSmallInductiveDimLE S 0 := by
      intro x O hOo hxO
      obtain ⟨W, hWo, hWEq⟩ := isOpen_induced_iff.mp hOo
      obtain ⟨W0, hW0o, hW0Eq⟩ := isOpen_induced_iff.mp hWo
      have hxW0 : x.1.1 ∈ W0 := by
        have h1 : x ∈ Subtype.val ⁻¹' W := hWEq.symm ▸ hxO
        have h2 : x.1 ∈ Subtype.val ⁻¹' W0 := hW0Eq.symm ▸ h1
        exact h2
      have hPos : omegaOneZero < x.1.1 := lt_of_le_of_lt (omegaOneZero_le γ) x.1.2
      obtain ⟨a, hax, hIoc⟩ := exists_Ioc_subset_of_mem_open_omegaOne hPos hW0o hxW0
      let C : Set S := { y | y.1.1 ∈ Set.Ioc a x.1.1 }
      have hCClopen : IsClopen C :=
        (isClopen_Ioc_omegaOne a x.1.1).preimage (continuous_subtype_val.comp continuous_subtype_val)
      refine ⟨C, hCClopen.2, ⟨hax, le_rfl⟩, fun y hy ↦ ?_, ?_⟩
      · rw [← hWEq]
        change y.1 ∈ W
        rw [← hW0Eq]
        exact hIoc hy
      · exact hCClopen.frontier_eq
    have hLargeS : HasLargeInductiveDimLE S 0 :=
      (hasSmallInductiveDimLE_zero_iff_hasLargeInductiveDimLE_zero_of_lindelof S).mp hSmallS
    let AS : Set S := Subtype.val ⁻¹' A
    let BS : Set S := Subtype.val ⁻¹' B
    obtain ⟨VS, hVSo, hAVS, hVBS, hFrVS⟩ := hLargeS AS BSᶜ
      (hAc.preimage continuous_subtype_val) (hBc.preimage continuous_subtype_val).isOpen_compl
      (Set.disjoint_left.mp (hAB.preimage Subtype.val))
    have hVSClopen : IsClopen VS := isClopen_iff_frontier_eq_empty.mpr hFrVS
    let V : Set (Set.Ioi γ) := Subtype.val '' VS
    have hVClopen : IsClopen V :=
      ⟨hSClopen.1.isClosedEmbedding_subtypeVal.isClosedMap _ hVSClopen.1,
       hSClopen.2.isOpenEmbedding_subtypeVal.isOpenMap _ hVSClopen.2⟩
    refine ⟨V, hVClopen, fun a haA ↦ ⟨⟨a, hBdd a haA⟩, hAVS haA, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxV, rfl⟩ hxB
    exact hVBS hxV hxB
  rcases omegaOne_disjoint_closed_bdd hKXc hBXc hDisj with ⟨η, hη⟩ | ⟨η, hη⟩
  · obtain ⟨V, hVClopen, hKV, hVB⟩ := hSep η K Uᶜ hKc hUo.isClosed_compl
      (Set.disjoint_left.mpr fun _ hx hNot ↦ hNot (hKU hx))
      (fun a haK ↦ hη a.1 ⟨a, haK, rfl⟩)
    exact ⟨V, hVClopen.2, hKV, fun x hxV ↦ by by_contra hNotU; exact Set.disjoint_left.mp hVB hxV hNotU,
      hVClopen.frontier_eq⟩
  · obtain ⟨V, hVClopen, hUV, hVK⟩ := hSep η Uᶜ K hUo.isClosed_compl hKc
      (Set.disjoint_left.mpr fun _ hNot hx ↦ hNot (hKU hx))
      (fun b hbU ↦ hη b.1 ⟨b, hbU, rfl⟩)
    refine ⟨Vᶜ, hVClopen.compl.2, fun x hxK hxV ↦ Set.disjoint_left.mp hVK hxV hxK,
      fun x hxCompl ↦ by by_contra hNotU; exact hxCompl (hUV hNotU), hVClopen.compl.frontier_eq⟩

/-- Any two disjoint closed sets in `unitInterval` can be separated by an open set with finite
frontier. -/
private theorem exists_isOpen_finite_frontier_unitInterval {A B : Set unitInterval}
    (hAc : IsClosed A) (hBc : IsClosed B) (hDisj : Disjoint A B) :
    ∃ G : Set unitInterval, IsOpen G ∧ A ⊆ G ∧ Disjoint (closure G) B ∧ (frontier G).Finite := by
  have hEach (x : unitInterval) (hx : x ∈ A) :
      ∃ J : Set unitInterval, IsOpen J ∧ x ∈ J ∧ Disjoint (closure J) B ∧ (frontier J).Finite := by
    have hxB : x ∈ Bᶜ := Set.disjoint_left.mp hDisj hx
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hBc.isOpen_compl x hxB
    let a : ℝ := (x : ℝ) - ε / 2
    let b : ℝ := (x : ℝ) + ε / 2
    let J : Set unitInterval := { t | a < (t : ℝ) ∧ (t : ℝ) < b }
    have hJo : IsOpen J := isOpen_Ioo.preimage continuous_subtype_val
    have hxJ : x ∈ J := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hClSub : closure J ⊆ { t : unitInterval | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b } :=
      closure_minimal (fun t ht ↦ ⟨ht.1.le, ht.2.le⟩) (isClosed_Icc.preimage continuous_subtype_val)
    have hDisjCl : Disjoint (closure J) B := by
      rw [Set.disjoint_left]
      intro t htCl htB
      have htIcc := hClSub htCl
      have hDist : dist t x < ε := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by dsimp [a] at htIcc; linarith, by dsimp [b] at htIcc; linarith⟩
      exact hBall (Metric.mem_ball.mpr hDist) htB
    have hFrSub : frontier J ⊆ { t : unitInterval | (t : ℝ) = a ∨ (t : ℝ) = b } := by
      intro t htFr
      have htIcc := hClSub htFr.1
      have htNotJ : t ∉ J := ((hJo.frontier_eq ▸ htFr) : t ∈ closure J \ J).2
      rcases eq_or_lt_of_le htIcc.1 with hEq | hLt1
      · exact Or.inl hEq.symm
      · rcases eq_or_lt_of_le htIcc.2 with hEq | hLt2
        · exact Or.inr hEq
        · exact (htNotJ ⟨hLt1, hLt2⟩).elim
    have hFin : (frontier J).Finite := by
      have h2 : ({ t : unitInterval | (t : ℝ) = a ∨ (t : ℝ) = b }).Finite := by
        have hSub : { t : unitInterval | (t : ℝ) = a ∨ (t : ℝ) = b } ⊆
            (Subtype.val : unitInterval → ℝ) ⁻¹' {a, b} := fun t ht ↦ ht
        exact (((Set.finite_singleton b).insert a).preimage Subtype.val_injective.injOn).subset hSub
      exact h2.subset hFrSub
    exact ⟨J, hJo, hxJ, hDisjCl, hFin⟩
  classical
  let J' (x : unitInterval) : Set unitInterval :=
    if hx : x ∈ A then (hEach x hx).choose else ∅
  obtain ⟨F, hFA, hFFin, hFCov⟩ := hAc.isCompact.elim_finite_subcover_image
    (c := J') (fun x hx ↦ by dsimp only [J']; split_ifs; exact (hEach x hx).choose_spec.1)
    (fun x hx ↦ Set.mem_biUnion hx (by dsimp only [J']; split_ifs; exact (hEach x hx).choose_spec.2.1))
  let G : Set unitInterval := ⋃ x ∈ F, J' x
  have hGo : IsOpen G := isOpen_biUnion fun x hx ↦ by
    have hxA := hFA hx
    dsimp only [J']; split_ifs; exact (hEach x hxA).choose_spec.1
  have hClG : closure G = ⋃ x ∈ F, closure (J' x) := hFFin.closure_biUnion J'
  have hDisjG : Disjoint (closure G) B := by
    rw [hClG, Set.disjoint_iUnion₂_left]
    intro x hx
    have hxA := hFA hx
    dsimp only [J']; split_ifs; exact (hEach x hxA).choose_spec.2.2.1
  have hFrSub : frontier G ⊆ ⋃ x ∈ F, frontier (J' x) := by
    intro t htFr
    have htCl : t ∈ closure G := htFr.1
    rw [hClG] at htCl
    obtain ⟨x, hxF, htx⟩ := Set.mem_iUnion₂.mp htCl
    have htNotG : t ∉ G := ((hGo.frontier_eq ▸ htFr) : t ∈ closure G \ G).2
    have htNotJx : t ∉ J' x := fun hIn ↦ htNotG (Set.mem_iUnion₂.mpr ⟨x, hxF, hIn⟩)
    exact Set.mem_iUnion₂.mpr ⟨x, hxF, htx, fun hInt ↦ htNotJx (interior_subset hInt)⟩
  have hFrFin : (frontier G).Finite :=
    (hFFin.biUnion fun x hx ↦ by
      have hxA := hFA hx
      dsimp only [J']; split_ifs; exact (hEach x hxA).choose_spec.2.2.2).subset hFrSub
  exact ⟨G, hGo, hFCov, hDisjG, hFrFin⟩

/-- **Exact large inductive dimension bound `Ind M ≤ 1` for Dowker's space `M`.** -/
theorem hasLargeInductiveDimLE_one_dowkerSpace : HasLargeInductiveDimLE DowkerSpace 1 := by
  intro K U hKc hUo hKU
  let B : Set ↥DowkerSubset := Uᶜ
  have hBc : IsClosed B := hUo.isClosed_compl
  have hDisj : Disjoint K B := Set.disjoint_left.mpr fun _ hx hNot ↦ hNot (hKU hx)
  have hClDisj := disjoint_dowkerCluster hKc hBc hDisj
  obtain ⟨G, hGo, hKG, hDisjClG, hFrGFin⟩ :=
    exists_isOpen_finite_frontier_unitInterval (isClosed_dowkerCluster K) (isClosed_dowkerCluster B)
      hClDisj
  have hBH : dowkerCluster B ⊆ (closure G)ᶜ :=
    fun t htB htCl ↦ Set.disjoint_left.mp hDisjClG htCl htB
  obtain ⟨γK, hγK⟩ := exists_bound_of_dowkerCluster_subset hGo hKG
  obtain ⟨γB, hγB⟩ := exists_bound_of_dowkerCluster_subset isClosed_closure.isOpen_compl hBH
  let γ : OmegaOne := max γK γB
  -- On the clopen initial slice `M_{\le γ}`, `M_{\le γ}` is second-countable `T3` with `ind = 0`,
  -- so `Ind = 0`: separate `K ∩ M_{\le γ}` and `B ∩ M_{\le γ}` by a clopen set `V1`!
  let Mle : Set ↥DowkerSubset := { p | p.1.1 ≤ γ }
  have hMleClopen : IsClopen Mle :=
    (isClopen_Iic_omegaOne γ).preimage (continuous_fst.comp continuous_subtype_val)
  let emb : Mle → Set.Iic γ × unitInterval := fun p ↦ (⟨p.1.1.1, p.2⟩, p.1.1.2)
  have hEmb : Topology.IsEmbedding emb := by
    have hSubProd : Topology.IsEmbedding (fun q : Set.Iic γ × unitInterval ↦ (q.1.1, q.2)) :=
      Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id
    exact hSubProd.of_comp_iff.mp (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
  have : SecondCountableTopology (Set.Iic γ) := secondCountableTopology_Iic_omegaOne γ
  have : SecondCountableTopology Mle := hEmb.secondCountableTopology
  have : T3Space Mle := inferInstance
  have hSmallMle : HasSmallInductiveDimLE Mle 0 :=
    (show HasSmallInductiveDimLE ↥DowkerSubset 0 from hasSmallInductiveDimLE_zero_dowkerSpace).of_subtype Mle
  have hLargeMle : HasLargeInductiveDimLE Mle 0 :=
    (hasSmallInductiveDimLE_zero_iff_hasLargeInductiveDimLE_zero_of_lindelof Mle).mp hSmallMle
  obtain ⟨V1', hV1'o, hKV1', hV1'U, hFrV1'⟩ := hLargeMle (Subtype.val ⁻¹' K) (Subtype.val ⁻¹' U)
    (hKc.preimage continuous_subtype_val) (hUo.preimage continuous_subtype_val) (Set.preimage_mono hKU)
  have hV1'Clopen : IsClopen V1' := isClopen_iff_frontier_eq_empty.mpr hFrV1'
  let V1 : Set ↥DowkerSubset := Subtype.val '' V1'
  have hV1Clopen : IsClopen V1 :=
    ⟨hMleClopen.1.isClosedEmbedding_subtypeVal.isClosedMap _ hV1'Clopen.1,
     hMleClopen.2.isOpenEmbedding_subtypeVal.isOpenMap _ hV1'Clopen.2⟩
  -- On the tail `M_{> γ}`, take `V2 = { p | γ < p.1.1 ∧ p.1.2 ∈ G }`:
  let V2 : Set ↥DowkerSubset := { p | γ < p.1.1 ∧ p.1.2 ∈ G }
  have hV2o : IsOpen V2 :=
    (isOpen_Ioi.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (hGo.preimage (continuous_snd.comp continuous_subtype_val))
  let V : Set ↥DowkerSubset := V1 ∪ V2
  have hVo : IsOpen V := hV1Clopen.2.union hV2o
  refine ⟨V, hVo, ?_, ?_, ?_⟩
  · intro p hpK
    by_cases hpLe : p.1.1 ≤ γ
    · exact Or.inl ⟨⟨p, hpLe⟩, hKV1' hpK, rfl⟩
    · exact Or.inr ⟨lt_of_not_ge hpLe, hγK p hpK (lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hpLe))⟩
  · rintro p (⟨q, hqV, rfl⟩ | hpV2)
    · exact hV1'U hqV
    · by_contra hpNotU
      have hpNotCl := hγB p hpNotU (lt_of_le_of_lt (le_max_right _ _) hpV2.1)
      exact hpNotCl (subset_closure hpV2.2)
  · -- Show `frontier V` is contained in a finite union of closed `Ind = 0` vertical tails:
    let F : Finset unitInterval := hFrGFin.toFinset
    let L (t : unitInterval) : Set ↥DowkerSubset := { p | γ < p.1.1 ∧ p.1.2 = t }
    have hLc (t : unitInterval) : IsClosed (L t) :=
      ((isClopen_Ioi_omegaOne γ).1.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val))
    have hFrSub : frontier V ⊆ ⋃ t ∈ F, L t := by
      intro p hpFr
      have hClV : p ∈ closure V1 ∪ closure V2 := by
        have hpCl : p ∈ closure (V1 ∪ V2) := hpFr.1
        rwa [closure_union] at hpCl
      have hNotV : p ∉ V := ((hVo.frontier_eq ▸ hpFr) : p ∈ closure V \ V).2
      have hNotV1 : p ∉ V1 := fun h ↦ hNotV (Or.inl h)
      have hNotV2 : p ∉ V2 := fun h ↦ hNotV (Or.inr h)
      have hpClV2 : p ∈ closure V2 := hClV.resolve_left (by rwa [hV1Clopen.1.closure_eq])
      have hGtγ : γ < p.1.1 := by
        have hSubIoi : V2 ⊆ { q : ↥DowkerSubset | γ < q.1.1 } := fun q hq ↦ hq.1
        have hClIoi : IsClosed { q : ↥DowkerSubset | γ < q.1.1 } :=
          (isClopen_Ioi_omegaOne γ).1.preimage (continuous_fst.comp continuous_subtype_val)
        exact closure_minimal hSubIoi hClIoi hpClV2
      have hpClG : p.1.2 ∈ closure G := by
        have hCont : Continuous (fun q : ↥DowkerSubset ↦ q.1.2) :=
          continuous_snd.comp continuous_subtype_val
        have hSub : V2 ⊆ (fun q : ↥DowkerSubset ↦ q.1.2) ⁻¹' G := fun q hq ↦ hq.2
        exact hCont.closure_preimage_subset G (closure_mono hSub hpClV2)
      have hpNotG : p.1.2 ∉ G := fun hInG ↦ hNotV2 ⟨hGtγ, hInG⟩
      have hpFrG : p.1.2 ∈ frontier G := ⟨hpClG, fun hInt ↦ hpNotG (interior_subset hInt)⟩
      exact Set.mem_iUnion₂.mpr ⟨p.1.2, hFrGFin.mem_toFinset.mpr hpFrG, hGtγ, rfl⟩
    -- Each vertical line `L t` has `HasFiniteCoveringDimLE (L t) 0`:
    have hLDim (t : unitInterval) : HasFiniteCoveringDimLE (L t) 0 := by
      have : NormalSpace (L t) := (hLc t).isClosedEmbedding_subtypeVal.normalSpace
      rw [hasFiniteCoveringDimLE_zero_iff_hasLargeInductiveDimLE_zero]
      -- `L t` is homeomorphic to a closed (in fact clopen) tail of `Set.Ioi γ`:
      let S : Set (Set.Ioi γ) := { α | (α.1, t) ∈ DowkerSubset }
      have hSc : IsClosed S := by
        by_cases hEx : ∃ β : OmegaOne, t ∈ InductiveDimensionSeparation.dowkerBand β
        · obtain ⟨β₀, hβ₀⟩ := hEx
          have hEq : S = { α : Set.Ioi γ | β₀ < α.1 } := by
            ext α
            simp only [S, DowkerSubset, Set.mem_ofPred_eq]
            constructor
            · intro h
              by_contra hLe
              exact h β₀ (le_of_not_gt hLe) hβ₀
            · intro hLt β hαβ htβ
              have hEq := dowkerBand_pairwise_disjoint hβ₀ htβ
              exact not_lt_of_ge (hEq ▸ hαβ) hLt
          rw [hEq]
          exact (isClopen_Ioi_omegaOne β₀).1.preimage continuous_subtype_val
        · push Not at hEx
          have hEq : S = Set.univ := Set.eq_univ_of_forall fun α β _ ↦ hEx β
          rw [hEq]; exact isClosed_univ
      let e : L t ≃ₜ S :=
        { toFun := fun p ↦ ⟨⟨p.1.1.1, p.2.1⟩, by
            rcases p with ⟨⟨⟨a, b⟩, hMem⟩, _, rfl⟩
            exact hMem⟩
          invFun := fun α ↦ ⟨⟨(α.1.1, t), α.2⟩, α.1.2, rfl⟩
          left_inv := fun p ↦ by
            rcases p with ⟨⟨⟨a, b⟩, hMem⟩, hGt, rfl⟩; rfl
          right_inv := fun α ↦ rfl
          continuous_toFun :=
            ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
              (fun p ↦ p.2.1)).subtype_mk (fun p ↦ by
                rcases p with ⟨⟨⟨a, b⟩, hMem⟩, _, rfl⟩
                exact hMem)
          continuous_invFun :=
            (((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const).subtype_mk
              (fun α ↦ α.2)).subtype_mk (fun α ↦ ⟨α.1.2, rfl⟩) }
      exact ((hasLargeInductiveDimLE_zero_Ioi_omegaOne γ).of_isClosed hSc).of_homeomorph e.symm
    have hUnionDim : HasFiniteCoveringDimLE (⋃ t ∈ F, L t) 0 :=
      HasFiniteCoveringDimLE.iUnion_finset_isClosed F L (fun t _ ↦ hLc t) (fun t _ ↦ hLDim t)
    -- `frontier V` is a closed subspace of `⋃ t ∈ F, L t`:
    let T : Set (⋃ t ∈ F, L t) := Subtype.val ⁻¹' frontier V
    have hTc : IsClosed T := isClosed_frontier.preimage continuous_subtype_val
    let eFr : frontier V ≃ₜ T :=
      { toFun := fun p ↦ ⟨⟨p.1, hFrSub p.2⟩, p.2⟩
        invFun := fun q ↦ ⟨q.1.1, q.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    have hFrDim : HasFiniteCoveringDimLE (frontier V) 0 :=
      (hUnionDim.of_isClosed hTc).of_homeomorph eFr.symm
    have : NormalSpace (frontier V) := isClosed_frontier.isClosedEmbedding_subtypeVal.normalSpace
    exact (hasFiniteCoveringDimLE_zero_iff_hasLargeInductiveDimLE_zero _).mp hFrDim

theorem largeInductiveDim_dowkerSpace :
    largeInductiveDim DowkerSpace = ((1 : ℕ∞) : WithBot ℕ∞) := by
  have : Nonempty DowkerSpace := ⟨⟨(omegaOneZero, 0), mem_dowkerSubset_zero omegaOneZero⟩⟩
  apply le_antisymm
  · exact (largeInductiveDim_le_nat_iff _ 1).mpr hasLargeInductiveDimLE_one_dowkerSpace
  · by_contra hLt
    have hLe0 : largeInductiveDim DowkerSpace ≤ ((0 : ℕ∞) : WithBot ℕ∞) := by
      cases h : largeInductiveDim DowkerSpace with
      | bot =>
        have hE := (largeInductiveDim_eq_bot_iff _).mp h
        exact hE.elim (Classical.arbitrary _)
      | coe d =>
        cases d with
        | top =>
          rw [h] at hLt
          exact (hLt (WithBot.coe_le_coe.mpr le_top)).elim
        | coe k =>
          rw [h] at hLt
          have hk : k < 1 := by
            by_contra hGe
            exact hLt (WithBot.coe_le_coe.mpr (by exact_mod_cast Nat.le_of_not_lt hGe))
          have hk0 : k = 0 := by omega
          subst hk0; rfl
    exact not_hasLargeInductiveDimLE_zero_dowkerSpace ((largeInductiveDim_le_nat_iff _ 0).mp hLe0)

theorem hasFiniteCoveringDimLE_one_dowkerSpace :
    HasFiniteCoveringDimLE DowkerSpace 1 :=
  hasLargeInductiveDimLE_one_dowkerSpace.hasFiniteCoveringDimLE

/-- **Stone–Čech formal property contrast (HTT Remarks 7.2.3.2 & 7.2.3.4).**
While covering dimension is invariant under Stone–Čech compactification for every normal space
(`hasFiniteCoveringDimLE_iff_coveringDim_stoneCech`), giving `coveringDim (StoneCech DowkerSpace) = 1`,
small inductive dimension fails Stone–Čech invariance on the normal Hausdorff space `DowkerSpace`:
`smallInductiveDim DowkerSpace = 0` yet `¬ HasSmallInductiveDimLE (StoneCech DowkerSpace) 0` and
`smallInductiveDim DowkerSpace < smallInductiveDim (StoneCech DowkerSpace)`. -/
theorem coveringDim_stoneCech_dowkerSpace :
    coveringDim (StoneCech DowkerSpace) = ((1 : ℕ∞) : WithBot ℕ∞) := by
  have : Nonempty DowkerSpace := ⟨⟨(omegaOneZero, 0), mem_dowkerSubset_zero omegaOneZero⟩⟩
  have : Nonempty (StoneCech DowkerSpace) := ⟨stoneCechUnit (Classical.arbitrary _)⟩
  have h1 : HasCoveringDimLE (StoneCech DowkerSpace) 1 :=
    (hasFiniteCoveringDimLE_iff_coveringDim_stoneCech (X := DowkerSpace) (n := 1)).mp
      hasFiniteCoveringDimLE_one_dowkerSpace
  have hNot0 : ¬ HasCoveringDimLE (StoneCech DowkerSpace) 0 := fun h0 ↦
    not_hasFiniteCoveringDimLE_zero_dowkerSpace
      ((hasFiniteCoveringDimLE_iff_coveringDim_stoneCech (X := DowkerSpace) (n := 0)).mpr h0)
  apply le_antisymm
  · exact (coveringDim_le_nat_iff _ 1).mpr h1
  · by_contra hLt
    have hLe0 : coveringDim (StoneCech DowkerSpace) ≤ ((0 : ℕ∞) : WithBot ℕ∞) := by
      cases h : coveringDim (StoneCech DowkerSpace) with
      | bot =>
        have hE := (coveringDim_eq_bot_iff _).mp h
        exact hE.elim (Classical.arbitrary _)
      | coe d =>
        cases d with
        | top =>
          rw [h] at hLt
          exact (hLt (WithBot.coe_le_coe.mpr le_top)).elim
        | coe k =>
          rw [h] at hLt
          have hk : k < 1 := by
            by_contra hGe
            exact hLt (WithBot.coe_le_coe.mpr (by exact_mod_cast Nat.le_of_not_lt hGe))
          have hk0 : k = 0 := by omega
          subst hk0; rfl
    exact hNot0 ((coveringDim_le_nat_iff _ 0).mp hLe0)

theorem not_hasSmallInductiveDimLE_zero_stoneCech_dowkerSpace :
    ¬ HasSmallInductiveDimLE (StoneCech DowkerSpace) 0 := by
  intro hSmall0
  have hDim0 : HasCoveringDimLE (StoneCech DowkerSpace) 0 :=
    ((hasCoveringDimLE_zero_tfae_compact_t2 (StoneCech DowkerSpace)).out 2 1).mp hSmall0
  exact not_hasFiniteCoveringDimLE_zero_dowkerSpace
    ((hasFiniteCoveringDimLE_iff_coveringDim_stoneCech (X := DowkerSpace) (n := 0)).mpr hDim0)

theorem smallInductiveDim_dowkerSpace_lt_stoneCech :
    smallInductiveDim DowkerSpace < smallInductiveDim (StoneCech DowkerSpace) := by
  rw [smallInductiveDim_dowkerSpace]
  have : Nonempty DowkerSpace := ⟨⟨(omegaOneZero, 0), mem_dowkerSubset_zero omegaOneZero⟩⟩
  have : Nonempty (StoneCech DowkerSpace) := ⟨stoneCechUnit (Classical.arbitrary _)⟩
  by_contra hNotLt
  have hLe0 : smallInductiveDim (StoneCech DowkerSpace) ≤ ((0 : ℕ∞) : WithBot ℕ∞) :=
    le_of_not_gt hNotLt
  exact not_hasSmallInductiveDimLE_zero_stoneCech_dowkerSpace
    ((smallInductiveDim_le_nat_iff _ 0).mp hLe0)

/-! ### Section 4: Concrete Separable Metrizable Dimension Evaluations (`[0, 1]` and `ℝ`) -/

theorem smallInductiveDim_unitInterval :
    smallInductiveDim unitInterval = ((1 : ℕ∞) : WithBot ℕ∞) := by
  have h := three_dimensions_of_separable_metrizable unitInterval
  rw [← h.1, coveringDim_unitInterval]

theorem largeInductiveDim_unitInterval :
    largeInductiveDim unitInterval = ((1 : ℕ∞) : WithBot ℕ∞) := by
  have h := three_dimensions_of_separable_metrizable unitInterval
  rw [← h.2, ← h.1, coveringDim_unitInterval]

theorem smallInductiveDim_real :
    smallInductiveDim ℝ = ((1 : ℕ∞) : WithBot ℕ∞) := by
  have h := three_dimensions_of_separable_metrizable ℝ
  rw [← h.1, coveringDim_real]

theorem largeInductiveDim_real :
    largeInductiveDim ℝ = ((1 : ℕ∞) : WithBot ℕ∞) := by
  have h := three_dimensions_of_separable_metrizable ℝ
  rw [← h.2, ← h.1, coveringDim_real]

end

end HigherToposTheory
