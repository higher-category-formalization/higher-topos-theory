module

public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter3.QuasicategoryRelativeNerveClassification
public import HigherToposTheory.Chapter4.ChainComplexMappingComposition
public import HigherToposTheory.Chapter4.OrdinaryNerveJoinCones
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter6.EssentialImageClosure
public import HigherToposTheory.Chapter6.FilteredToposCartesianSections.ToposExactness
public import HigherToposTheory.Chapter6.GroupoidResolutionReflectivity
public import HigherToposTheory.Chapter6.HypercoverDescent
public import HigherToposTheory.Chapter6.HypercoveringHypercompletion
public import HigherToposTheory.Chapter6.Hypercoverings
public import HigherToposTheory.Chapter6.HypercoverRealization
public import HigherToposTheory.Chapter6.OrdinaryEffectiveEpimorphisms
public import HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids
public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
public import HigherToposTheory.Chapter6.SheafifiedChartExtensions
public import HigherToposTheory.Chapter6.SheafifiedChartMatching
public import HigherToposTheory.Chapter6.SpacesVsSetSheaves
public import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
public import HigherToposTheory.Chapter6.ZeroToposTheorem
public import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
public import HigherToposTheory.Chapter7.ModuleSheafCohomologyComparison
public import HigherToposTheory.Chapter7.OpenExtensionByZeroBoundary
public import HigherToposTheory.Chapter7.ReflectiveTopos
public import HigherToposTheory.Chapter7.ResolutionGlobalSectionCohomology
public import HigherToposTheory.Chapter7.SheafTopos
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.UnitInterval

/-!
# Hilbert-cube chart hypercover, compact-support vanishing, and Borel–Moore counterexample (Toward HTT 6.5.4.8)

Partial formalization toward
[HTT Counterexample 6.5.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=704) and the
preceding Borel–Moore homology convention
([HTT §6.5.4 (4)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=703), April 9, 2017 PDF,
printed pp. 685–686).

## Mathematical overview

In HTT Counterexample 6.5.4.8, Lurie sketches a counterexample showing that the `∞`-topos `Shv(Q)`
of sheaves of spaces on the Hilbert cube `Q = [0, 1]^ℕ` is not hypercomplete, using an open basis
of charts homeomorphic to `Q × [0, 1)`, a chart hypercovering `U_•` of `Q`, and Borel–Moore
homology over a field `k`. This module proves five unconditional components of that construction:

1. **Hilbert-cube chart basis (`ChartData`, `ChartData.openSetHomeomorph`)**: An explicit open basis of `Q`
   consisting of basic open boxes `W ⊆ Q` homeomorphic to `Q × [0, 1)`, with compact contractible
   closure `B = closure W ≃ₜ Q` and compact contractible boundary `A = B \ W`.
2. **Compact-support cohomology vanishing (`closedSupportIso`, `subsingleton_moduleH_chartOpen`,
   `moduleH_hilbertCube_zero_equiv`)**: Exactness and cohomology comparison for closed pushforwards,
   the closed-support extension-by-zero isomorphism `closedSupportIso` (discharging Hub `#3837`),
   soft-sheaf acyclicity, homotopy invariance of locally constant sheaf cohomology on compact
   Hausdorff spaces, unconditional vanishing `Subsingleton (moduleH (OpenExtensionByZero.sheaf R c.openOpens) n)`
   for every `ChartData`, every `CommRing R`, and every `n : ℕ`, contrasted with
   `moduleH_hilbertCube_zero_equiv : moduleH (OpenExtensionByZero.sheaf R ⊤) 0 ≃+ R`.
3. **Functorial Godement Borel–Moore complex (`godementResolution`, `dualChainComplexHomologyEquiv`,
   `borelMooreComplex`, `borelMooreComplex_chart_acyclic`,
   `nontrivial_borelMooreComplex_hilbertCube_zero`)**: Over any field `k`, a functorial Godement
   injective resolution of `k`-module sheaves yields the contravariant Borel–Moore chain complex
   `H_BM(U) = Γ(Q, I^•(j_! k_U))^*` with exact all-degree field-dual homology comparison
   `H_n(C^*) ≃ (H^n(C))^*`. On every chart `c`, `H_BM(c.openOpens)` is acyclic in all integer
   degrees, while `H_0(H_BM(⊤))` is nontrivial.
4. **Cosimplicial Borel–Moore limit vs. coaugmentation failure in `Mod(k)`
   (`isLimitDiagram_borelMooreHypercoverZeroCone`,
   `not_isLimitDiagram_borelMooreHypercoverCoaugCone`)**: In the `∞`-category `ModCat k` (coherent
   nerve of `ChainComplex (ModuleCat k) ℤ`), every term of the chart hypercover Borel–Moore
   cosimplicial diagram is acyclic and hence final; the zero cone is a limit diagram, whereas the
   coaugmented cone with summit `H_BM(Q)` is not a limit diagram.
5. **Genuine Hilbert-cube hypercovering in `Shv(ULift Q)` (`hilbertCubeOrdHypercover_isColimit`,
   `hilbertCubeHypercover`, `isHypercovering_hilbertCubeHypercover`,
   `isNConnectiveObject_realization_hilbertCubeHypercover`,
   `not_isLimitDiagram_of_eq_borelMooreHypercoverCoaugCone`)**: Using `HCFMatching.atlas` on the
   Hilbert-cube chart basis and transport along `QSpace ≃ₜ HilbertCube`, we build the simplicial
   object `hilbertCubeHypercover` in `Shv(QSpace)`, prove it is a literal `IsHypercovering` whose
   geometric realization is `∞`-connective (`IsNConnectiveObject ⊤`), and provide the conditional
   non-hyperdescent bridge to `borelMooreHypercoverCoaugCone k`.

## Scope and open gap

This module does **not** yet construct a colimit-preserving sheaf extension
`φ : Shv(QSpace) ⟶ (ModCat k).op` extending `U ↦ H_BM(U)` on opens and carrying an augmented cone
on `hilbertCubeHypercover` to the opposite of `borelMooreHypercoverCoaugCone k`. Consequently,
the full printed claim of HTT Counterexample 6.5.4.8 (that `Shv(Q)` is not hypercomplete via this
Borel–Moore functor) remains open, and `docs/ledger.csv` row `6.5.4.8` remains `planned`.

## Attribution

The architecture of this module builds on mathematical sketches and analysis contributed by
`@Yonoha` (Keima Akasaka) on Hub `#3644` and `#3837`:
- Compact-pair `(B, A = B \ W)` reduction, closed-pushforward exactness, `closedSupportIso`, and
  extension-by-zero long exact sequence (Sections 1–2): adapted from the `#3644` issue description,
  [Hub `#3644#issuecomment-7979945494`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-7979945494),
  and [Hub `#3837`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3837).
- Higher-topos chart hypercovering receiver via `HCFMatching.atlas`, degreewise coproduct legs,
  coskeleton unit, and `∞`-connective realization (Section 5 below): adapted from
  [Hub `#3644#issuecomment-8021392264`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8021392264).
- Functorial Godement injective resolution over a field `k`, Borel–Moore complex construction,
  and all-degree field-dual homology comparison (Sections 3–4 below): adapted from
  [Hub `#3644#issuecomment-8026802206`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8026802206),
  [Hub `#3644#issuecomment-8030555986`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8030555986),
  and [Hub `#3644#issuecomment-8044109973`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8044109973).
-/

@[expose] public section

universe u

namespace HigherToposTheory.BorelMooreHypercoverCounterexample

noncomputable section

section ChartGeometryAndCompactSupport

open Set TopologicalSpace Topology
open scoped unitInterval

/-! ### Section 1: Hilbert-cube good open basis (`W ≃ₜ Q × [0, 1)` and compact pair `(B, A)`) -/

/-- The unit interval `[0, 1]` lifted to universe `u`. -/
abbrev LiftedInterval : Type u := ULift.{u} I

/-- The Hilbert cube `Q = [0, 1]^ℕ` in universe `u` (definitionally equal to
`RelativeSingularNotHypercomplete.HilbertCube.{u}`). -/
abbrev HilbertCube : Type u := ℕ → LiftedInterval.{u}

/-- The canonical homeomorphism `LiftedInterval.{u} ≃ₜ I`. -/
abbrev uliftInterval : LiftedInterval.{u} ≃ₜ I := Homeomorph.ulift

instance : CompactSpace LiftedInterval.{u} :=
  uliftInterval.symm.compactSpace

instance : T2Space LiftedInterval.{u} :=
  uliftInterval.symm.t2Space

instance : ConnectedSpace LiftedInterval.{u} :=
  uliftInterval.symm.surjective.connectedSpace uliftInterval.symm.continuous

/-- Helper to build `ContractibleSpace X` from an explicit contraction homotopy `H : I × X → X`
from `id` to a constant `p₀`. -/
theorem contractibleSpaceOfHomotopy {X : Type*} [TopologicalSpace X] (p₀ : X)
    (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X p₀)) :
    ContractibleSpace X :=
  ⟨⟨{ toFun := ContinuousMap.const X ()
      invFun := ContinuousMap.const Unit p₀
      left_inv := ⟨H.symm⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

/-- Transfer `ContractibleSpace` along a homeomorphism `e : X ≃ₜ Y`. -/
theorem contractibleSpaceOfHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] (e : X ≃ₜ Y) : ContractibleSpace Y := by
  let hX : ContinuousMap.HomotopyEquiv X Unit := Classical.choice (ContractibleSpace.hequiv_unit X)
  exact ⟨⟨e.symm.toHomotopyEquiv.trans hX⟩⟩

instance : ContractibleSpace I :=
  contractibleSpaceOfHomotopy 0
    { toFun := fun ⟨t, x⟩ ↦ ⟨(1 - (t : ℝ)) * (x : ℝ),
        by nlinarith [t.2.1, t.2.2, x.2.1], by nlinarith [t.2.1, t.2.2, x.2.1, x.2.2]⟩
      continuous_toFun := Continuous.subtype_mk
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd)) _
      map_zero_left := fun x ↦ by apply Subtype.ext; change (1 - (0 : ℝ)) * (x : ℝ) = (x : ℝ); ring
      map_one_left := fun x ↦ by apply Subtype.ext; change (1 - (1 : ℝ)) * (x : ℝ) = 0; ring }

instance : ContractibleSpace LiftedInterval.{u} :=
  contractibleSpaceOfHomeomorph uliftInterval.symm

instance : CompactSpace HilbertCube.{u} := Pi.compactSpace
instance : T2Space HilbertCube.{u} := Pi.t2Space
instance : Nonempty HilbertCube.{u} := ⟨fun _ ↦ ULift.up 0⟩

/-- Standard half-open interval `[0, 1) ⊆ ℝ`. -/
abbrev HalfOpenInterval : Type := Set.Ico (0 : ℝ) 1

/-- Standard open interval `(0, 1) ⊆ ℝ`. -/
abbrev OpenUnitInterval : Type := Set.Ioo (0 : ℝ) 1

/-- Standard non-negative half-line `[0, ∞) ⊆ ℝ`. -/
abbrev NonnegRay : Type := Set.Ici (0 : ℝ)

/-- Symmetric closed interval `[-1, 1] ⊆ ℝ`. -/
abbrev SymmUnitInterval : Type := Set.Icc (-1 : ℝ) 1

/-- Explicit algebraic homeomorphism `[0, 1) ≃ₜ [0, ∞)` via `t ↦ t / (1 - t)`. -/
def halfOpenHomeomorphNonnegRay : HalfOpenInterval ≃ₜ NonnegRay where
  toFun t := ⟨t.1 / (1 - t.1), div_nonneg t.2.1 (sub_pos.mpr t.2.2).le⟩
  invFun s :=
    have hs : (0 : ℝ) ≤ s.1 := s.2
    ⟨s.1 / (1 + s.1),
      div_nonneg hs (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩
  left_inv t := by
    apply Subtype.ext
    have h1 : (1 : ℝ) - t.1 ≠ 0 := (sub_pos.mpr t.2.2).ne'
    dsimp only
    field_simp [h1]
    ring
  right_inv s := by
    apply Subtype.ext
    have hs : (0 : ℝ) ≤ s.1 := s.2
    have h1 : (1 : ℝ) + s.1 ≠ 0 := by linarith
    dsimp only
    field_simp [h1]
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.div (continuous_const.sub continuous_subtype_val)
      (fun t ↦ (sub_pos.mpr t.2.2).ne')
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.div (continuous_const.add continuous_subtype_val)
      (fun s ↦ by have hs : (0 : ℝ) ≤ s.1 := s.2; linarith)

/-- Explicit algebraic homeomorphism `(0, 1) ≃ₜ ℝ` via `t ↦ (2t - 1) / (1 - |2t - 1|)`. -/
def openUnitHomeomorphReal : OpenUnitInterval ≃ₜ ℝ where
  toFun t := (2 * t.1 - 1) / (1 - |2 * t.1 - 1|)
  invFun u := ⟨(1 + u / (1 + |u|)) / 2, by
    have hpos : (0 : ℝ) < 1 + |u| := by linarith [abs_nonneg u]
    have habs : |u / (1 + |u|)| < 1 := by
      rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
      linarith
    rcases abs_lt.mp habs with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩⟩
  left_inv t := by
    apply Subtype.ext
    dsimp only
    have hlt : |2 * t.1 - 1| < 1 := abs_lt.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have hpos : (0 : ℝ) < 1 - |2 * t.1 - 1| := sub_pos.mpr hlt
    have habs : |(2 * t.1 - 1) / (1 - |2 * t.1 - 1|)| = |2 * t.1 - 1| / (1 - |2 * t.1 - 1|) := by
      rw [abs_div, abs_of_pos hpos]
    rw [habs]
    have h1 : 1 + |2 * t.1 - 1| / (1 - |2 * t.1 - 1|) = 1 / (1 - |2 * t.1 - 1|) := by
      field_simp [hpos.ne']
      ring
    rw [h1]
    field_simp [hpos.ne']
    ring
  right_inv u := by
    dsimp only
    have hpos : (0 : ℝ) < 1 + |u| := by linarith [abs_nonneg u]
    have h2 : 2 * ((1 + u / (1 + |u|)) / 2) - 1 = u / (1 + |u|) := by ring
    rw [h2, abs_div, abs_of_pos hpos]
    have h1 : 1 - |u| / (1 + |u|) = 1 / (1 + |u|) := by
      field_simp [hpos.ne']
      ring
    rw [h1]
    field_simp [hpos.ne']
  continuous_toFun := by
    refine (continuous_const.mul continuous_subtype_val |>.sub continuous_const).div ?_ ?_
    · exact continuous_const.sub
        ((continuous_const.mul continuous_subtype_val |>.sub continuous_const).abs)
    · intro t
      have hlt : |2 * t.1 - 1| < 1 := abs_lt.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      linarith
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_const.add ?_).div_const 2
    exact continuous_id.div (continuous_const.add continuous_abs)
      (fun u ↦ by linarith [abs_nonneg u])

/-- Explicit affine homeomorphism `[0, 1] ≃ₜ [-1, 1]` via `t ↦ 2t - 1`. -/
def unitIntervalHomeomorphSymm : I ≃ₜ SymmUnitInterval where
  toFun t := ⟨2 * t.1 - 1, by linarith [t.2.1], by linarith [t.2.2]⟩
  invFun s := ⟨(s.1 + 1) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
  left_inv t := by apply Subtype.ext; dsimp only; ring
  right_inv s := by apply Subtype.ext; dsimp only; ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul continuous_subtype_val).sub continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.add continuous_const).div_const 2

/-- Explicit algebraic homeomorphism `[0, ∞) × [0, ∞) ≃ₜ ℝ × [0, ∞)` via complex squaring
`(x, y) ↦ (x^2 - y^2, 2xy)`. -/
def quadrantHomeomorphHalfPlane : (NonnegRay × NonnegRay) ≃ₜ (ℝ × NonnegRay) where
  toFun p :=
    (p.1.1 ^ 2 - p.2.1 ^ 2,
      ⟨2 * p.1.1 * p.2.1, mul_nonneg (mul_nonneg (by norm_num) p.1.2) p.2.2⟩)
  invFun q :=
    let r := Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2)
    (⟨Real.sqrt ((r + q.1) / 2), Real.sqrt_nonneg _⟩,
     ⟨Real.sqrt ((r - q.1) / 2), Real.sqrt_nonneg _⟩)
  left_inv p := by
    have hp1 : (0 : ℝ) ≤ p.1.1 := p.1.2
    have hp2 : (0 : ℝ) ≤ p.2.1 := p.2.2
    ext : 1
    · apply Subtype.ext
      have hsq : (p.1.1 ^ 2 - p.2.1 ^ 2) ^ 2 + (2 * p.1.1 * p.2.1) ^ 2 =
          (p.1.1 ^ 2 + p.2.1 ^ 2) ^ 2 := by ring
      have hr : Real.sqrt ((p.1.1 ^ 2 - p.2.1 ^ 2) ^ 2 + (2 * p.1.1 * p.2.1) ^ 2) =
          p.1.1 ^ 2 + p.2.1 ^ 2 := by
        rw [hsq, Real.sqrt_sq (by nlinarith)]
      dsimp only
      rw [hr]
      have h1 : (p.1.1 ^ 2 + p.2.1 ^ 2 + (p.1.1 ^ 2 - p.2.1 ^ 2)) / 2 = p.1.1 ^ 2 := by ring
      rw [h1, Real.sqrt_sq hp1]
    · apply Subtype.ext
      have hsq : (p.1.1 ^ 2 - p.2.1 ^ 2) ^ 2 + (2 * p.1.1 * p.2.1) ^ 2 =
          (p.1.1 ^ 2 + p.2.1 ^ 2) ^ 2 := by ring
      have hr : Real.sqrt ((p.1.1 ^ 2 - p.2.1 ^ 2) ^ 2 + (2 * p.1.1 * p.2.1) ^ 2) =
          p.1.1 ^ 2 + p.2.1 ^ 2 := by
        rw [hsq, Real.sqrt_sq (by nlinarith)]
      dsimp only
      rw [hr]
      have h2 : (p.1.1 ^ 2 + p.2.1 ^ 2 - (p.1.1 ^ 2 - p.2.1 ^ 2)) / 2 = p.2.1 ^ 2 := by ring
      rw [h2, Real.sqrt_sq hp2]
  right_inv q := by
    have hq2 : (0 : ℝ) ≤ q.2.1 := q.2.2
    have hr_ge : |q.1| ≤ Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hplus : 0 ≤ (Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2) + q.1) / 2 := by
      linarith [neg_abs_le q.1]
    have hminus : 0 ≤ (Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2) - q.1) / 2 := by
      linarith [le_abs_self q.1]
    ext : 1
    · dsimp only
      rw [Real.sq_sqrt hplus, Real.sq_sqrt hminus]
      ring
    · apply Subtype.ext
      dsimp only
      rw [mul_assoc, ← Real.sqrt_mul hplus]
      have hprod : (Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2) + q.1) / 2 *
          ((Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2) - q.1) / 2) = (q.2.1 / 2) ^ 2 := by
        have hsq : Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2) ^ 2 = q.1 ^ 2 + q.2.1 ^ 2 :=
          Real.sq_sqrt (by nlinarith)
        nlinarith
      rw [hprod, Real.sqrt_sq (by linarith)]
      ring
  continuous_toFun := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
    · exact ((continuous_subtype_val.comp continuous_fst).pow 2).sub
        ((continuous_subtype_val.comp continuous_snd).pow 2)
    · exact (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    have hr : Continuous fun q : ℝ × NonnegRay ↦ Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2) :=
      ((continuous_fst.pow 2).add ((continuous_subtype_val.comp continuous_snd).pow 2)).sqrt
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.subtype_mk (((hr.add continuous_fst).div_const 2).sqrt) _
    · exact Continuous.subtype_mk (((hr.sub continuous_fst).div_const 2).sqrt) _

/-- Explicit piecewise-algebraic homeomorphism `[-1, 1] × [0, ∞) ≃ₜ ℝ × [0, ∞)` via
`(x, y) ↦ (x (1 + y), y - max 0 (|x|(1 + y) - 1))`. -/
def stripHomeomorphHalfPlane : (SymmUnitInterval × NonnegRay) ≃ₜ (ℝ × NonnegRay) where
  toFun p :=
    (p.1.1 * (1 + p.2.1),
     ⟨p.2.1 - max 0 (|p.1.1| * (1 + p.2.1) - 1), by
       have hx : |p.1.1| ≤ 1 := abs_le.mpr p.1.2
       have hy : (0 : ℝ) ≤ p.2.1 := p.2.2
       have h1 : |p.1.1| * (1 + p.2.1) ≤ 1 * (1 + p.2.1) :=
         mul_le_mul_of_nonneg_right hx (by linarith)
       have h2 : max 0 (|p.1.1| * (1 + p.2.1) - 1) ≤ p.2.1 :=
         max_le hy (by linarith)
       exact sub_nonneg.mpr h2⟩)
  invFun q :=
    let v := q.2.1 + max 0 (|q.1| - 1)
    (⟨q.1 / (1 + v), by
       have hq2 : (0 : ℝ) ≤ q.2.1 := q.2.2
       have hv : 0 ≤ v := add_nonneg hq2 (le_max_left _ _)
       have hden : 0 < 1 + v := by linarith
       have hle : |q.1| ≤ 1 + v := by
         have hm : |q.1| - 1 ≤ max 0 (|q.1| - 1) := le_max_right _ _
         change |q.1| ≤ 1 + (q.2.1 + max 0 (|q.1| - 1))
         linarith
       have habs : |q.1 / (1 + v)| ≤ 1 := by
         rw [abs_div, abs_of_pos hden, div_le_one hden]
         exact hle
       exact abs_le.mp habs⟩,
     ⟨v, add_nonneg q.2.2 (le_max_left _ _)⟩)
  left_inv p := by
    have hp2 : (0 : ℝ) ≤ p.2.1 := p.2.2
    have hpos : (0 : ℝ) < 1 + p.2.1 := by linarith
    have habs : |p.1.1 * (1 + p.2.1)| = |p.1.1| * (1 + p.2.1) := by
      rw [abs_mul, abs_of_pos hpos]
    ext : 1
    · apply Subtype.ext
      dsimp only
      rw [habs]
      have hv : p.2.1 - max 0 (|p.1.1| * (1 + p.2.1) - 1) +
          max 0 (|p.1.1| * (1 + p.2.1) - 1) = p.2.1 := sub_add_cancel _ _
      rw [hv]
      exact mul_div_cancel_right₀ p.1.1 hpos.ne'
    · apply Subtype.ext
      dsimp only
      rw [habs]
      exact sub_add_cancel _ _
  right_inv q := by
    let v := q.2.1 + max 0 (|q.1| - 1)
    have hq2 : (0 : ℝ) ≤ q.2.1 := q.2.2
    have hv : 0 ≤ v := add_nonneg hq2 (le_max_left _ _)
    have hpos : (0 : ℝ) < 1 + v := by linarith
    ext : 1
    · dsimp only
      exact div_mul_cancel₀ q.1 hpos.ne'
    · apply Subtype.ext
      dsimp only
      rw [abs_div, abs_of_pos hpos, div_mul_cancel₀ |q.1| hpos.ne']
      exact add_sub_cancel_right _ _
  continuous_toFun := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
    · exact (continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.add (continuous_subtype_val.comp continuous_snd))
    · exact (continuous_subtype_val.comp continuous_snd).sub
        (continuous_const.max
          (((continuous_subtype_val.comp continuous_fst).abs.mul
            (continuous_const.add (continuous_subtype_val.comp continuous_snd))).sub
            continuous_const))
  continuous_invFun := by
    have hv : Continuous fun q : ℝ × NonnegRay ↦ q.2.1 + max 0 (|q.1| - 1) :=
      (continuous_subtype_val.comp continuous_snd).add
        (continuous_const.max (continuous_fst.abs.sub continuous_const))
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk hv _)
    exact continuous_fst.div (continuous_const.add hv) fun q ↦ by
      have hq2 : (0 : ℝ) ≤ q.2.1 := q.2.2
      have : 0 ≤ q.2.1 + max 0 (|q.1| - 1) := add_nonneg hq2 (le_max_left _ _)
      linarith

/-- Elementary homeomorphism `[0, 1) × [0, 1) ≃ₜ [0, 1] × [0, 1)`. -/
def halfOpenProdHomeomorph : (HalfOpenInterval × HalfOpenInterval) ≃ₜ (I × HalfOpenInterval) :=
  (halfOpenHomeomorphNonnegRay.prodCongr halfOpenHomeomorphNonnegRay).trans <|
    quadrantHomeomorphHalfPlane.trans <|
      stripHomeomorphHalfPlane.symm.trans <|
        unitIntervalHomeomorphSymm.symm.prodCongr halfOpenHomeomorphNonnegRay.symm

/-- Elementary homeomorphism `(0, 1) × [0, 1) ≃ₜ [0, 1] × [0, 1)`. -/
def openHalfOpenProdHomeomorph : (OpenUnitInterval × HalfOpenInterval) ≃ₜ (I × HalfOpenInterval) :=
  (openUnitHomeomorphReal.prodCongr halfOpenHomeomorphNonnegRay).trans <|
    stripHomeomorphHalfPlane.symm.trans <|
      unitIntervalHomeomorphSymm.symm.prodCongr halfOpenHomeomorphNonnegRay.symm

/-- Affine homeomorphism `[a, b) ≃ₜ [0, 1)` for `a < b`. -/
def icoHomeomorphHalfOpen {a b : ℝ} (hab : a < b) : Set.Ico a b ≃ₜ HalfOpenInterval where
  toFun t := ⟨(t.1 - a) / (b - a),
    div_nonneg (sub_nonneg.mpr t.2.1) (sub_pos.mpr hab).le,
    (div_lt_one (sub_pos.mpr hab)).mpr (sub_lt_sub_right t.2.2 a)⟩
  invFun s := ⟨a + s.1 * (b - a),
    by nlinarith [s.2.1, sub_pos.mpr hab],
    by nlinarith [s.2.2, sub_pos.mpr hab]⟩
  left_inv t := by
    apply Subtype.ext; dsimp only
    have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [h]; ring
  right_inv s := by
    apply Subtype.ext; dsimp only
    have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [h]; ring
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div_const (b - a)) _
  continuous_invFun :=
    Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.mul continuous_const)) _

/-- Affine homeomorphism `(a, b] ≃ₜ [0, 1)` for `a < b`. -/
def iocHomeomorphHalfOpen {a b : ℝ} (hab : a < b) : Set.Ioc a b ≃ₜ HalfOpenInterval where
  toFun t := ⟨(b - t.1) / (b - a),
    div_nonneg (sub_nonneg.mpr t.2.2) (sub_pos.mpr hab).le,
    (div_lt_one (sub_pos.mpr hab)).mpr (sub_lt_sub_left t.2.1 b)⟩
  invFun s := ⟨b - s.1 * (b - a),
    by nlinarith [s.2.2, sub_pos.mpr hab],
    by nlinarith [s.2.1, sub_pos.mpr hab]⟩
  left_inv t := by
    apply Subtype.ext; dsimp only
    have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [h]; ring
  right_inv s := by
    apply Subtype.ext; dsimp only
    have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [h]; ring
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_const.sub continuous_subtype_val).div_const (b - a)) _
  continuous_invFun :=
    Continuous.subtype_mk (continuous_const.sub (continuous_subtype_val.mul continuous_const)) _

/-- Affine homeomorphism `(a, b) ≃ₜ (0, 1)` for `a < b`. -/
def iooHomeomorphOpenUnit {a b : ℝ} (hab : a < b) : Set.Ioo a b ≃ₜ OpenUnitInterval where
  toFun t := ⟨(t.1 - a) / (b - a),
    div_pos (sub_pos.mpr t.2.1) (sub_pos.mpr hab),
    (div_lt_one (sub_pos.mpr hab)).mpr (sub_lt_sub_right t.2.2 a)⟩
  invFun s := ⟨a + s.1 * (b - a),
    by nlinarith [s.2.1, sub_pos.mpr hab],
    by nlinarith [s.2.2, sub_pos.mpr hab]⟩
  left_inv t := by
    apply Subtype.ext; dsimp only
    have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [h]; ring
  right_inv s := by
    apply Subtype.ext; dsimp only
    have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [h]; ring
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div_const (b - a)) _
  continuous_invFun :=
    Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.mul continuous_const)) _

/-- Affine homeomorphism `[a, b] ≃ₜ [0, 1]` for `a < b`. -/
def iccHomeomorphUnitInterval {a b : ℝ} (hab : a < b) : Set.Icc a b ≃ₜ I where
  toFun t := ⟨(t.1 - a) / (b - a),
    div_nonneg (sub_nonneg.mpr t.2.1) (sub_pos.mpr hab).le,
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right t.2.2 a)⟩
  invFun s := ⟨a + s.1 * (b - a),
    by nlinarith [s.2.1, sub_pos.mpr hab],
    by nlinarith [s.2.2, sub_pos.mpr hab]⟩
  left_inv t := by
    apply Subtype.ext; dsimp only
    have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [h]; ring
  right_inv s := by
    apply Subtype.ext; dsimp only
    have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [h]; ring
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div_const (b - a)) _
  continuous_invFun :=
    Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.mul continuous_const)) _

/-- A rational basic open interval in the unit interval `[0, 1]`. -/
inductive CoordInterval : Type
  | leftHalf (q : ℚ) (h0 : (0 : ℚ) < q) (h1 : q < 1)
  | rightHalf (p : ℚ) (h0 : (0 : ℚ) < p) (h1 : p < 1)
  | openMid (p q : ℚ) (h0 : (0 : ℚ) < p) (hpq : p < q) (h1 : q < 1)

namespace CoordInterval

/-- The underlying open subset of `I = [0, 1]`. -/
def openSet : CoordInterval → Set I
  | leftHalf q _ _ => {t : I | (t : ℝ) < (q : ℝ)}
  | rightHalf p _ _ => {t : I | (p : ℝ) < (t : ℝ)}
  | openMid p q _ _ _ => {t : I | (p : ℝ) < (t : ℝ) ∧ (t : ℝ) < (q : ℝ)}

/-- The closed interval `closure openSet ⊆ I`. -/
def closedSet : CoordInterval → Set I
  | leftHalf q _ _ => {t : I | (t : ℝ) ≤ (q : ℝ)}
  | rightHalf p _ _ => {t : I | (p : ℝ) ≤ (t : ℝ)}
  | openMid p q _ _ _ => {t : I | (p : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (q : ℝ)}

/-- Lower real endpoint of a coordinate interval. -/
def lo : CoordInterval → ℝ
  | leftHalf _ _ _ => 0
  | rightHalf p _ _ => (p : ℝ)
  | openMid p _ _ _ _ => (p : ℝ)

/-- Upper real endpoint of a coordinate interval. -/
def hi : CoordInterval → ℝ
  | leftHalf q _ _ => (q : ℝ)
  | rightHalf _ _ _ => 1
  | openMid _ q _ _ _ => (q : ℝ)

theorem lo_nonneg (c : CoordInterval) : 0 ≤ c.lo := by
  cases c with
  | leftHalf _ _ _ => exact le_rfl
  | rightHalf p h0 _ => change (0 : ℝ) ≤ (p : ℝ); exact_mod_cast h0.le
  | openMid p _ h0 _ _ => change (0 : ℝ) ≤ (p : ℝ); exact_mod_cast h0.le

theorem hi_le_one (c : CoordInterval) : c.hi ≤ 1 := by
  cases c with
  | leftHalf q _ h1 => change (q : ℝ) ≤ 1; exact_mod_cast h1.le
  | rightHalf _ _ _ => exact le_rfl
  | openMid _ q _ _ h1 => change (q : ℝ) ≤ 1; exact_mod_cast h1.le

theorem lo_lt_hi (c : CoordInterval) : c.lo < c.hi := by
  cases c with
  | leftHalf q h0 _ => change (0 : ℝ) < (q : ℝ); exact_mod_cast h0
  | rightHalf p _ h1 => change (p : ℝ) < 1; exact_mod_cast h1
  | openMid p q _ hpq _ => change (p : ℝ) < (q : ℝ); exact_mod_cast hpq

/-- An interior midpoint inside `c.openSet ⊆ c.closedSet`. -/
def midpoint (c : CoordInterval) : I :=
  ⟨(c.lo + c.hi) / 2, by linarith [c.lo_nonneg, c.lo_lt_hi], by linarith [c.hi_le_one, c.lo_lt_hi]⟩

theorem isOpen_openSet (c : CoordInterval) : IsOpen c.openSet := by
  cases c with
  | leftHalf q _ _ => exact isOpen_lt continuous_subtype_val continuous_const
  | rightHalf p _ _ => exact isOpen_lt continuous_const continuous_subtype_val
  | openMid p q _ _ _ =>
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)

theorem isClosed_closedSet (c : CoordInterval) : IsClosed c.closedSet := by
  cases c with
  | leftHalf q _ _ => exact isClosed_le continuous_subtype_val continuous_const
  | rightHalf p _ _ => exact isClosed_le continuous_const continuous_subtype_val
  | openMid p q _ _ _ =>
    exact (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)

theorem openSet_subset_closedSet (c : CoordInterval) : c.openSet ⊆ c.closedSet := by
  cases c with
  | leftHalf _ _ _ => intro t ht; exact le_of_lt (show (t : ℝ) < _ from ht)
  | rightHalf _ _ _ => intro t ht; exact le_of_lt (show _ < (t : ℝ) from ht)
  | openMid _ _ _ _ _ => intro t ht; exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩

theorem midpoint_mem_closedSet (c : CoordInterval) : c.midpoint ∈ c.closedSet := by
  cases c with
  | leftHalf q h0 _ =>
    show (0 + (q : ℝ)) / 2 ≤ (q : ℝ)
    have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h0
    linarith
  | rightHalf p _ h1 =>
    show (p : ℝ) ≤ ((p : ℝ) + 1) / 2
    have hp : (p : ℝ) < 1 := by exact_mod_cast h1
    linarith
  | openMid p q _ hpq _ =>
    have hpq' : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
    exact ⟨by show (p : ℝ) ≤ ((p : ℝ) + (q : ℝ)) / 2; linarith,
           by show ((p : ℝ) + (q : ℝ)) / 2 ≤ (q : ℝ); linarith⟩

theorem mem_closedSet_iff (c : CoordInterval) (t : I) :
    t ∈ c.closedSet ↔ (t : ℝ) ∈ Set.Icc c.lo c.hi := by
  cases c with
  | leftHalf q _ _ => simp [closedSet, lo, hi, t.2.1]
  | rightHalf p _ _ => simp [closedSet, lo, hi, t.2.2]
  | openMid p q _ _ _ => simp [closedSet, lo, hi]

theorem closure_openSet (c : CoordInterval) : closure c.openSet = c.closedSet := by
  apply subset_antisymm
  · exact closure_minimal c.openSet_subset_closedSet c.isClosed_closedSet
  · intro t ht
    rw [mem_closure_iff]
    intro O hO htO
    rw [Metric.isOpen_iff] at hO
    obtain ⟨ε, hε, hball⟩ := hO t htO
    set δ : ℝ := min (1 / 2) (ε / 2)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let x : I := ⟨(1 - δ) * (t : ℝ) + δ * (c.midpoint : ℝ), by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have hm0 : 0 ≤ (c.midpoint : ℝ) := c.midpoint.2.1
      nlinarith, by
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hm1 : (c.midpoint : ℝ) ≤ 1 := c.midpoint.2.2
      nlinarith⟩
    refine ⟨x, hball ?_, ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hdiff : |(1 - δ) * (t : ℝ) + δ * (c.midpoint : ℝ) - (t : ℝ)| =
          δ * |(c.midpoint : ℝ) - (t : ℝ)| := by
        have : (1 - δ) * (t : ℝ) + δ * (c.midpoint : ℝ) - (t : ℝ) =
            δ * ((c.midpoint : ℝ) - (t : ℝ)) := by ring
        rw [this, abs_mul, abs_of_pos hδ0]
      rw [hdiff]
      have hbd : |(c.midpoint : ℝ) - (t : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [c.midpoint.2.1, t.2.2], by linarith [c.midpoint.2.2, t.2.1]⟩
      have hδe : δ ≤ ε / 2 := min_le_right _ _
      nlinarith
    · have ht' := (c.mem_closedSet_iff t).mp ht
      cases c with
      | leftHalf q h0 _ =>
        change (1 - δ) * (t : ℝ) + δ * ((0 + (q : ℝ)) / 2) < (q : ℝ)
        have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h0
        have ht2 : (t : ℝ) ≤ (q : ℝ) := ht'.2
        nlinarith
      | rightHalf p _ h1 =>
        change (p : ℝ) < (1 - δ) * (t : ℝ) + δ * (((p : ℝ) + 1) / 2)
        have hp : (p : ℝ) < 1 := by exact_mod_cast h1
        have ht1 : (p : ℝ) ≤ (t : ℝ) := ht'.1
        nlinarith
      | openMid p q _ hpq _ =>
        have hpq' : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
        have ht1 : (p : ℝ) ≤ (t : ℝ) := ht'.1
        have ht2 : (t : ℝ) ≤ (q : ℝ) := ht'.2
        exact ⟨by change (p : ℝ) < (1 - δ) * (t : ℝ) + δ * (((p : ℝ) + (q : ℝ)) / 2); nlinarith,
               by change (1 - δ) * (t : ℝ) + δ * (((p : ℝ) + (q : ℝ)) / 2) < (q : ℝ); nlinarith⟩

/-- Every `c.openSet × [0, 1)` is homeomorphic to `[0, 1] × [0, 1)`. -/
def openSetProdHalfOpenHomeomorph (c : CoordInterval) :
    (c.openSet × HalfOpenInterval) ≃ₜ (I × HalfOpenInterval) := by
  cases c with
  | leftHalf q h0 h1 =>
    have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h0
    have hq1 : (q : ℝ) < 1 := by exact_mod_cast h1
    let e : {t : I // (t : ℝ) < (q : ℝ)} ≃ₜ Set.Ico (0 : ℝ) (q : ℝ) :=
      { toFun t := ⟨t.1.1, t.1.2.1, t.2⟩
        invFun s := ⟨⟨s.1, s.2.1, le_of_lt (lt_trans s.2.2 hq1)⟩, s.2.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
    exact ((e.trans (icoHomeomorphHalfOpen hq)).prodCongr (Homeomorph.refl _)).trans
      halfOpenProdHomeomorph
  | rightHalf p h0 h1 =>
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast h0
    have hp1 : (p : ℝ) < 1 := by exact_mod_cast h1
    let e : {t : I // (p : ℝ) < (t : ℝ)} ≃ₜ Set.Ioc (p : ℝ) 1 :=
      { toFun t := ⟨t.1.1, t.2, t.1.2.2⟩
        invFun s := ⟨⟨s.1, le_of_lt (lt_trans hp0 s.2.1), s.2.2⟩, s.2.1⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
    exact ((e.trans (iocHomeomorphHalfOpen hp1)).prodCongr (Homeomorph.refl _)).trans
      halfOpenProdHomeomorph
  | openMid p q h0 hpq h1 =>
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast h0
    have hpq' : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
    have hq1 : (q : ℝ) < 1 := by exact_mod_cast h1
    let e : {t : I // (p : ℝ) < (t : ℝ) ∧ (t : ℝ) < (q : ℝ)} ≃ₜ Set.Ioo (p : ℝ) (q : ℝ) :=
      { toFun t := ⟨t.1.1, t.2.1, t.2.2⟩
        invFun s := ⟨⟨s.1, le_of_lt (lt_trans hp0 s.2.1), le_of_lt (lt_trans s.2.2 hq1)⟩, s.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
    exact ((e.trans (iooHomeomorphOpenUnit hpq')).prodCongr (Homeomorph.refl _)).trans
      openHalfOpenProdHomeomorph

/-- Every `c.closedSet` is homeomorphic to `[0, 1]`. -/
def closedSetHomeomorph (c : CoordInterval) : c.closedSet ≃ₜ I :=
  let e : c.closedSet ≃ₜ Set.Icc c.lo c.hi :=
    { toFun t := ⟨t.1.1, (c.mem_closedSet_iff t.1).mp t.2⟩
      invFun s := ⟨⟨s.1, le_trans c.lo_nonneg s.2.1, le_trans s.2.2 c.hi_le_one⟩,
        (c.mem_closedSet_iff _).mpr s.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  e.trans (iccHomeomorphUnitInterval c.lo_lt_hi)

theorem exists_subset_of_mem_open {t : I} {U : Set I} (ht : t ∈ U) (hU : IsOpen U) :
    ∃ c : CoordInterval, t ∈ c.openSet ∧ c.openSet ⊆ U := by
  rw [Metric.isOpen_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU t ht
  by_cases h0 : (t : ℝ) = 0
  · obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (lt_min (show (0 : ℝ) < 1 by norm_num) hε)
    refine ⟨CoordInterval.leftHalf q (by exact_mod_cast hq0)
      (by exact_mod_cast (lt_of_lt_of_le hq1 (min_le_left _ _))), ?_, ?_⟩
    · show (t : ℝ) < (q : ℝ); rw [h0]; exact hq0
    · intro s hs
      have hs' : (s : ℝ) < (q : ℝ) := hs
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, h0, sub_zero, abs_of_nonneg s.2.1]
      exact lt_of_lt_of_le hs' (le_trans hq1.le (min_le_right _ _))
  · by_cases h1 : (t : ℝ) = 1
    · obtain ⟨p, hp0, hp1⟩ :=
        exists_rat_btwn (max_lt (show (0 : ℝ) < 1 by norm_num) (sub_lt_self (1 : ℝ) hε))
      refine ⟨CoordInterval.rightHalf p
        (by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hp0))
        (by exact_mod_cast hp1), ?_, ?_⟩
      · show (p : ℝ) < (t : ℝ); rw [h1]; exact hp1
      · intro s hs
        have hs' : (p : ℝ) < (s : ℝ) := hs
        apply hball
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, h1, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr s.2.2)]
        have hp_gt : 1 - ε < (p : ℝ) := lt_of_le_of_lt (le_max_right _ _) hp0
        linarith
    · have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0)
      have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 h1
      obtain ⟨p, hp_lo, hp_hi⟩ := exists_rat_btwn (max_lt ht0 (sub_lt_self (t : ℝ) hε))
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_min ht1 (lt_add_of_pos_right (t : ℝ) hε))
      have hp0' : (0 : ℚ) < p := by
        have : (0 : ℝ) < (p : ℝ) := lt_of_le_of_lt (le_max_left _ _) hp_lo
        exact_mod_cast this
      have hpq' : p < q := by
        have : (p : ℝ) < (q : ℝ) := lt_trans hp_hi hq_lo
        exact_mod_cast this
      have hq1' : q < 1 := by
        have : (q : ℝ) < 1 := lt_of_lt_of_le hq_hi (min_le_left _ _)
        exact_mod_cast this
      refine ⟨CoordInterval.openMid p q hp0' hpq' hq1', ⟨hp_hi, hq_lo⟩, ?_⟩
      intro s hs
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hp_gt : (t : ℝ) - ε < (p : ℝ) := lt_of_le_of_lt (le_max_right _ _) hp_lo
      have hq_lt : (q : ℝ) < (t : ℝ) + ε := lt_of_lt_of_le hq_hi (min_le_right _ _)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

end CoordInterval

/-- Countable index for our good open basis of the Hilbert cube `Q = [0, 1]^ℕ`:
finitely many rational coordinate intervals `box` on `coords`, plus one disjoint half-open
coordinate `extra` oriented either as `[0, 1)` (`extraDir = true`) or `(0, 1]` (`extraDir = false`). -/
structure ChartData : Type where
  coords : Finset ℕ
  box : (i : ℕ) → i ∈ coords → CoordInterval
  extra : ℕ
  extra_notMem : extra ∉ coords
  extraDir : Bool

namespace ChartData

/-- Endpoint of the half-open extra coordinate that is omitted from `openSet`. -/
def omittedEndpoint (b : Bool) : I :=
  if b then 1 else 0

/-- Membership predicate on the extra coordinate `[0, 1)` or `(0, 1]`. -/
def extraOpenSet (b : Bool) : Set I :=
  if b then {t : I | (t : ℝ) < 1} else {t : I | (0 : ℝ) < (t : ℝ)}

theorem isOpen_extraOpenSet (b : Bool) : IsOpen (extraOpenSet b) := by
  cases b
  · exact isOpen_lt continuous_const continuous_subtype_val
  · exact isOpen_lt continuous_subtype_val continuous_const

theorem closure_extraOpenSet (b : Bool) : closure (extraOpenSet b) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  rw [mem_closure_iff]
  intro O hO htO
  rw [Metric.isOpen_iff] at hO
  obtain ⟨ε, hε, hball⟩ := hO t htO
  set δ : ℝ := min (1 / 2) (ε / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  let x : I := ⟨(1 - δ) * (t : ℝ) + δ * (1 / 2), by nlinarith, by nlinarith⟩
  refine ⟨x, hball ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hdiff : |(1 - δ) * (t : ℝ) + δ * (1 / 2) - (t : ℝ)| = δ * |(1 / 2 : ℝ) - (t : ℝ)| := by
      have : (1 - δ) * (t : ℝ) + δ * (1 / 2) - (t : ℝ) = δ * ((1 / 2 : ℝ) - (t : ℝ)) := by ring
      rw [this, abs_mul, abs_of_pos hδ0]
    rw [hdiff]
    have hbd : |(1 / 2 : ℝ) - (t : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hδe : δ ≤ ε / 2 := min_le_right _ _
    nlinarith
  · cases b
    · show (0 : ℝ) < (1 - δ) * (t : ℝ) + δ * (1 / 2); nlinarith
    · show (1 - δ) * (t : ℝ) + δ * (1 / 2) < 1; nlinarith

/-- Homeomorphism of `extraOpenSet b` with `[0, 1)`. -/
def extraOpenSetHomeomorph (b : Bool) : extraOpenSet b ≃ₜ HalfOpenInterval := by
  cases b
  · exact
      { toFun t :=
          have ht : (0 : ℝ) < (t.1 : ℝ) := t.2
          ⟨1 - t.1.1, by linarith [t.1.2.2], by linarith⟩
        invFun s := ⟨⟨1 - s.1, by linarith [s.2.2], by linarith [s.2.1]⟩, by
          show (0 : ℝ) < 1 - s.1; linarith [s.2.2]⟩
        left_inv t := by apply Subtype.ext; apply Subtype.ext; dsimp only; ring
        right_inv s := by apply Subtype.ext; dsimp only; ring
        continuous_toFun := Continuous.subtype_mk
          (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val)) _
        continuous_invFun :=
          ((continuous_const.sub (continuous_subtype_val : Continuous fun s : HalfOpenInterval ↦ s.1)).subtype_mk
            (fun s ↦ show 0 ≤ 1 - s.1 ∧ 1 - s.1 ≤ 1 from ⟨by linarith [s.2.2], by linarith [s.2.1]⟩)).subtype_mk
            (fun s ↦ by show (0 : ℝ) < 1 - s.1; linarith [s.2.2]) }
  · exact
      { toFun t := ⟨t.1.1, t.1.2.1, t.2⟩
        invFun s := ⟨⟨s.1, s.2.1, le_of_lt s.2.2⟩, s.2.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtype_val _) _ }

/-- The basic open subset `W(c) ⊆ Q = HilbertCube.{u}` determined by `c : ChartData`. -/
def openSet (c : ChartData) : Set HilbertCube.{u} :=
  {x | (∀ i (hi : i ∈ c.coords), (x i).down ∈ (c.box i hi).openSet) ∧
       (x c.extra).down ∈ extraOpenSet c.extraDir}

/-- The closed box `B(c) = closure (W(c)) ⊆ Q`. -/
def closedSet (c : ChartData) : Set HilbertCube.{u} :=
  {x | ∀ i (hi : i ∈ c.coords), (x i).down ∈ (c.box i hi).closedSet}

/-- The compact boundary `A(c) = B(c) \ W(c) ⊆ B(c)`. -/
def boundarySet (c : ChartData) : Set HilbertCube.{u} :=
  c.closedSet \ c.openSet

theorem isOpen_openSet (c : ChartData) : IsOpen (c.openSet : Set HilbertCube.{u}) := by
  classical
  have heq : (c.openSet : Set HilbertCube.{u}) =
      (⋂ i ∈ c.coords, (fun x : HilbertCube.{u} ↦ (x i).down) ⁻¹'
        (if hi : i ∈ c.coords then (c.box i hi).openSet else Set.univ)) ∩
      ((fun x : HilbertCube.{u} ↦ (x c.extra).down) ⁻¹' extraOpenSet c.extraDir) := by
    ext x
    simp only [openSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi ↦ by rw [dite_eq_left hi]; exact h1 i hi, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi ↦ by have := h1 i hi; rwa [dite_eq_left hi] at this, h2⟩
  rw [heq]
  refine (isOpen_biInter_finset fun i hi ↦ ?_).inter ?_
  · rw [dite_eq_left hi]
    exact (c.box i hi).isOpen_openSet.preimage
      (uliftInterval.continuous.comp (continuous_apply i))
  · exact (isOpen_extraOpenSet c.extraDir).preimage
      (uliftInterval.continuous.comp (continuous_apply c.extra))

theorem isClosed_closedSet (c : ChartData) : IsClosed (c.closedSet : Set HilbertCube.{u}) := by
  classical
  have heq : (c.closedSet : Set HilbertCube.{u}) =
      ⋂ i ∈ c.coords, (fun x : HilbertCube.{u} ↦ (x i).down) ⁻¹'
        (if hi : i ∈ c.coords then (c.box i hi).closedSet else Set.univ) := by
    ext x
    simp only [closedSet, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h i hi; rw [dite_eq_left hi]; exact h i hi
    · intro h i hi; have := h i hi; rwa [dite_eq_left hi] at this
  rw [heq]
  exact isClosed_biInter fun i hi ↦ by
    have hi' : i ∈ c.coords := hi
    rw [dite_eq_left hi']
    exact (c.box i hi').isClosed_closedSet.preimage
      (uliftInterval.continuous.comp (continuous_apply i))

theorem openSet_subset_closedSet (c : ChartData) :
    (c.openSet : Set HilbertCube.{u}) ⊆ c.closedSet :=
  fun _ hx i hi ↦ (c.box i hi).openSet_subset_closedSet (hx.1 i hi)

theorem closure_openSet (c : ChartData) :
    closure (c.openSet : Set HilbertCube.{u}) = c.closedSet := by
  classical
  let s : ℕ → Set LiftedInterval.{u} := fun i ↦
    if hi : i ∈ c.coords then uliftInterval ⁻¹' (c.box i hi).openSet
    else if i = c.extra then uliftInterval ⁻¹' extraOpenSet c.extraDir
    else Set.univ
  have hpi : (c.openSet : Set HilbertCube.{u}) = Set.univ.pi s := by
    ext x
    simp only [openSet, Set.mem_ofPred_eq, Set.mem_univ_pi, s]
    constructor
    · intro hx i
      by_cases hi : i ∈ c.coords
      · rw [dite_eq_left hi]; exact hx.1 i hi
      · rw [dite_eq_right hi]
        by_cases he : i = c.extra
        · subst he; rw [ite_eq_left rfl]; exact hx.2
        · rw [ite_eq_right he]; trivial
    · intro hx
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · have h := hx i; rw [dite_eq_left hi] at h; exact h
      · have h := hx c.extra; rw [dite_eq_right c.extra_notMem, ite_eq_left rfl] at h; exact h
  rw [hpi, closure_pi_set]
  ext x
  simp only [Set.mem_univ_pi, closedSet, Set.mem_ofPred_eq]
  constructor
  · intro hx i hi
    have h := hx i
    dsimp only [s] at h
    rw [dite_eq_left hi, ← uliftInterval.preimage_closure, (c.box i hi).closure_openSet] at h
    exact h
  · intro hx i
    dsimp only [s]
    by_cases hi : i ∈ c.coords
    · rw [dite_eq_left hi, ← uliftInterval.preimage_closure, (c.box i hi).closure_openSet]
      exact hx i hi
    · rw [dite_eq_right hi]
      by_cases he : i = c.extra
      · subst he
        rw [ite_eq_left rfl, ← uliftInterval.preimage_closure, closure_extraOpenSet]
        trivial
      · rw [ite_eq_right he, closure_univ]; trivial

/-- The family `{W(c) | c : ChartData}` is a topological basis of the Hilbert cube `Q`. -/
theorem isTopologicalBasis_openSet :
    IsTopologicalBasis (Set.range (openSet.{u})) := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ ⟨c, hc⟩ ↦ hc ▸ c.isOpen_openSet) ?_
  intro x U hx hU
  have hmem : U ∈ 𝓝 x := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at hmem
  obtain ⟨S, T, hT, hsub⟩ := hmem
  have hchoose : ∀ i : ℕ, i ∈ S →
      ∃ b : CoordInterval, (x i).down ∈ b.openSet ∧ ULift.down ⁻¹' b.openSet ⊆ T i := by
    intro i _
    obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp (hT i)
    have hVopen' : IsOpen (ULift.up ⁻¹' V) :=
      hVopen.preimage uliftInterval.symm.continuous
    obtain ⟨b, hxb, hbV⟩ := CoordInterval.exists_subset_of_mem_open (t := (x i).down)
      (by simpa using hxV) hVopen'
    refine ⟨b, hxb, fun y hy ↦ hVsub ?_⟩
    have := hbV hy
    simpa using this
  choose box hbox_mem hbox_sub using hchoose
  let m : ℕ := S.sup id + 1
  have hm : m ∉ S := fun hmem ↦ by
    have hle : m ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  let dir : Bool := decide (((x m).down : ℝ) < 1)
  let c : ChartData := ⟨S, box, m, hm, dir⟩
  refine ⟨c.openSet, ⟨c, rfl⟩, ⟨fun i hi ↦ hbox_mem i hi, ?_⟩, ?_⟩
  · dsimp only [c, extraOpenSet, dir]
    by_cases hlt : ((x m).down : ℝ) < 1
    · rw [decide_eq_true hlt, ite_eq_left rfl]; exact hlt
    · rw [decide_eq_false hlt, ite_eq_right Bool.false_ne_true]
      show (0 : ℝ) < ((x m).down : ℝ)
      have hge : 1 ≤ ((x m).down : ℝ) := not_lt.mp hlt
      linarith
  · intro y hy
    apply hsub
    intro i hi
    exact hbox_sub i hi (hy.1 i hi)

/-- Equivalence removing one element from `ℕ`. -/
def natComplEquiv (m : ℕ) : {j : ℕ // j ≠ m} ≃ ℕ where
  toFun j := if j.1 < m then j.1 else j.1 - 1
  invFun n := if h : n < m then ⟨n, Nat.ne_of_lt h⟩ else ⟨n + 1, by omega⟩
  left_inv j := by
    rcases j with ⟨k, hk⟩
    apply Subtype.ext
    dsimp only
    by_cases h1 : k < m
    · simp [h1]
    · simp only [ite_eq_right h1]
      have h2 : ¬ (k - 1 < m) := by omega
      simp only [dite_eq_right h2]
      omega
  right_inv n := by
    dsimp only
    by_cases h1 : n < m
    · simp [h1]
    · simp only [dite_eq_right h1]
      have h2 : ¬ (n + 1 < m) := by omega
      simp only [ite_eq_right h2]
      omega

theorem continuous_cast_eq.{v} {α β : Type v} [tα : TopologicalSpace α]
    [tβ : TopologicalSpace β] (h : α = β) (ht : HEq tα tβ) : Continuous (cast h) := by
  subst h
  cases eq_of_heq ht
  exact continuous_id

/-- Reindexing homeomorphism on constant-codomain product spaces. -/
def piConstCongr {ι ι' : Type*} {Y : Type*} [TopologicalSpace Y] (e : ι ≃ ι') :
    (ι → Y) ≃ₜ (ι' → Y) where
  toFun f j := f (e.symm j)
  invFun g i := g (e i)
  left_inv f := by funext i; simp
  right_inv g := by funext j; simp
  continuous_toFun := continuous_pi fun j ↦ continuous_apply (e.symm j)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (e i)

/-- Reindexing homeomorphism on dependent product spaces. -/
def piDepCongr {ι ι' : Type*} (P : ι → Type*) [t : ∀ i, TopologicalSpace (P i)] (e : ι ≃ ι') :
    (∀ i, P i) ≃ₜ (∀ j, P (e.symm j)) where
  toFun f j := f (e.symm j)
  invFun g i := cast (congrArg P (e.symm_apply_apply i)) (g (e i))
  left_inv f := by
    funext i
    dsimp only
    rw [cast_eq_iff_heq]
    exact congr_arg_heq f (e.symm_apply_apply i)
  right_inv g := by
    funext j
    dsimp only
    have h : e (e.symm j) = j := e.apply_symm_apply j
    rw [cast_eq_iff_heq]
    exact congr_arg_heq g h
  continuous_toFun := continuous_pi fun j ↦ continuous_apply (e.symm j)
  continuous_invFun := continuous_pi fun i ↦
    (continuous_cast_eq (congrArg P (e.symm_apply_apply i))
      (congr_arg_heq t (e.symm_apply_apply i))).comp (continuous_apply (e i))

/-- Induction helper on `Fin n`: absorbing `n` coordinate intervals into `[0, 1)`. -/
def finOpenProdHomeomorph :
    ∀ (n : ℕ) (f : Fin n → CoordInterval),
      ((∀ i : Fin n, (f i).openSet) × HalfOpenInterval) ≃ₜ
        ((Fin n → LiftedInterval.{u}) × HalfOpenInterval)
  | 0, _ =>
    { toFun p := (fun i ↦ i.elim0, p.2)
      invFun q := (fun i ↦ i.elim0, q.2)
      left_inv p := by ext i : 2; exact i.elim0; rfl
      right_inv q := by ext i : 2; exact i.elim0; rfl
      continuous_toFun := Continuous.prodMk (continuous_pi fun i ↦ i.elim0) continuous_snd
      continuous_invFun := Continuous.prodMk (continuous_pi fun i ↦ i.elim0) continuous_snd }
  | n + 1, f =>
    let f' : Fin n → CoordInterval := fun i ↦ f i.succ
    let splitDom : (∀ i : Fin (n + 1), (f i).openSet) ≃ₜ
        (f 0).openSet × (∀ i : Fin n, (f' i).openSet) :=
      { toFun g := (g 0, fun i ↦ g i.succ)
        invFun p := Fin.cases p.1 p.2
        left_inv g := by funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv _ := rfl
        continuous_toFun :=
          (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
        continuous_invFun := continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i }
    let splitCod : (Fin (n + 1) → LiftedInterval.{u}) ≃ₜ
        LiftedInterval.{u} × (Fin n → LiftedInterval.{u}) :=
      { toFun g := (g 0, fun i ↦ g i.succ)
        invFun p := Fin.cases p.1 p.2
        left_inv g := by funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv _ := rfl
        continuous_toFun :=
          (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
        continuous_invFun := continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i }
    (splitDom.prodCongr (Homeomorph.refl _)).trans <|
      (Homeomorph.prodAssoc _ _ _).trans <|
        ((Homeomorph.refl _).prodCongr (finOpenProdHomeomorph n f')).trans <|
          (Homeomorph.prodAssoc _ _ _).symm.trans <|
            ((Homeomorph.prodComm _ _).prodCongr (Homeomorph.refl _)).trans <|
              (Homeomorph.prodAssoc _ _ _).trans <|
                ((Homeomorph.refl _).prodCongr
                  ((f 0).openSetProdHalfOpenHomeomorph.trans
                    (uliftInterval.symm.prodCongr (Homeomorph.refl _)))).trans <|
                  (Homeomorph.prodAssoc _ _ _).symm.trans <|
                    ((Homeomorph.prodComm _ _).trans splitCod.symm).prodCongr (Homeomorph.refl _)

/-- Absorbing a `Finset`-indexed product of `CoordInterval.openSet` into `[0, 1)`. -/
def finsetOpenProdHomeomorph (S : Finset ℕ) (f : (i : ℕ) → i ∈ S → CoordInterval) :
    ((∀ i : S, (f i.1 i.2).openSet) × HalfOpenInterval) ≃ₜ
      ((S → LiftedInterval.{u}) × HalfOpenInterval) := by
  classical
  let e : S ≃ Fin S.card := S.equivFin
  let f' : Fin S.card → CoordInterval := fun k ↦ f (e.symm k).1 (e.symm k).2
  let domEquiv : (∀ i : S, (f i.1 i.2).openSet) ≃ₜ (∀ k : Fin S.card, (f' k).openSet) :=
    piDepCongr (fun i : S ↦ (f i.1 i.2).openSet) e
  let codEquiv : (Fin S.card → LiftedInterval.{u}) ≃ₜ (S → LiftedInterval.{u}) :=
    piConstCongr e.symm
  exact (domEquiv.prodCongr (Homeomorph.refl _)).trans <|
    (finOpenProdHomeomorph S.card f').trans (codEquiv.prodCongr (Homeomorph.refl _))

/-- Every chart `W(c)` in our basis is literally homeomorphic to `Q × [0, 1)`. -/
def openSetHomeomorph (c : ChartData) :
    (c.openSet : Set HilbertCube.{u}) ≃ₜ (HilbertCube.{u} × HalfOpenInterval) := by
  classical
  let rest := {j : ℕ // j ≠ c.extra ∧ j ∉ c.coords}
  let splitOpen : (c.openSet : Set HilbertCube.{u}) ≃ₜ
      ((∀ i : c.coords, (c.box i.1 i.2).openSet) × extraOpenSet c.extraDir) ×
        (rest → LiftedInterval.{u}) :=
    { toFun x := ((fun i ↦ ⟨(x.1 i.1).down, x.2.1 i.1 i.2⟩, ⟨(x.1 c.extra).down, x.2.2⟩),
                  fun j ↦ x.1 j.1)
      invFun p := ⟨fun k ↦
        if hk : k ∈ c.coords then ULift.up (p.1.1 ⟨k, hk⟩).1
        else if hke : k = c.extra then ULift.up p.1.2.1
        else p.2 ⟨k, hke, hk⟩,
        ⟨fun i hi ↦ by dsimp only; rw [dite_eq_left hi]; exact (p.1.1 ⟨i, hi⟩).2,
         by dsimp only; rw [dite_eq_right c.extra_notMem, dite_eq_left rfl]; exact p.1.2.2⟩⟩
      left_inv x := by
        apply Subtype.ext; funext k; dsimp only
        by_cases hk : k ∈ c.coords
        · rw [dite_eq_left hk]
        · rw [dite_eq_right hk]
          by_cases hke : k = c.extra
          · subst hke; rw [dite_eq_left rfl]
          · rw [dite_eq_right hke]
      right_inv p := by
        ext : 1
        · ext : 1
          · funext i; apply Subtype.ext; dsimp only; rw [dite_eq_left i.2]
          · apply Subtype.ext; dsimp only; rw [dite_eq_right c.extra_notMem, dite_eq_left rfl]
        · funext j; dsimp only; rw [dite_eq_right j.2.2, dite_eq_right j.2.1]
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · refine Continuous.prodMk ?_ ?_
          · exact continuous_pi fun i ↦ Continuous.subtype_mk
              (uliftInterval.continuous.comp
                ((continuous_apply i.1).comp continuous_subtype_val)) _
          · exact Continuous.subtype_mk
              (uliftInterval.continuous.comp
                ((continuous_apply c.extra).comp continuous_subtype_val)) _
        · exact continuous_pi fun j ↦ (continuous_apply j.1).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
        by_cases hk : k ∈ c.coords
        · simp only [dite_eq_left hk]
          exact uliftInterval.symm.continuous.comp
            (continuous_subtype_val.comp ((continuous_apply (⟨k, hk⟩ : c.coords)).comp
              (continuous_fst.comp continuous_fst)))
        · by_cases hke : k = c.extra
          · simp only [dite_eq_right hk, dite_eq_left hke]
            exact uliftInterval.symm.continuous.comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
          · simp only [dite_eq_right hk, dite_eq_right hke]
            exact (continuous_apply (⟨k, hke, hk⟩ : rest)).comp continuous_snd }
  let recombine : (c.coords → LiftedInterval.{u}) × (rest → LiftedInterval.{u}) ≃ₜ
      ({j : ℕ // j ≠ c.extra} → LiftedInterval.{u}) :=
    { toFun p j := if hj : j.1 ∈ c.coords then p.1 ⟨j.1, hj⟩ else p.2 ⟨j.1, j.2, hj⟩
      invFun g := (fun i ↦ g ⟨i.1, fun h ↦ c.extra_notMem (h ▸ i.2)⟩, fun j ↦ g ⟨j.1, j.2.1⟩)
      left_inv p := by
        ext : 1
        · funext i; dsimp only; rw [dite_eq_left i.2]
        · funext j; dsimp only; rw [dite_eq_right j.2.2]
      right_inv g := by
        funext j; dsimp only
        by_cases hj : j.1 ∈ c.coords
        · rw [dite_eq_left hj]
        · rw [dite_eq_right hj]
      continuous_toFun := by
        refine continuous_pi fun j ↦ ?_
        by_cases hj : j.1 ∈ c.coords
        · simp only [dite_eq_left hj]
          exact (continuous_apply (⟨j.1, hj⟩ : c.coords)).comp continuous_fst
        · simp only [dite_eq_right hj]
          exact (continuous_apply (⟨j.1, j.2, hj⟩ : rest)).comp continuous_snd
      continuous_invFun :=
        (continuous_pi fun i ↦
          continuous_apply (⟨i.1, fun h ↦ c.extra_notMem (h ▸ i.2)⟩ : {j : ℕ // j ≠ c.extra})).prodMk
          (continuous_pi fun j ↦
            continuous_apply (⟨j.1, j.2.1⟩ : {j : ℕ // j ≠ c.extra})) }
  let toCube : ({j : ℕ // j ≠ c.extra} → LiftedInterval.{u}) ≃ₜ HilbertCube.{u} :=
    piConstCongr (natComplEquiv c.extra)
  exact splitOpen.trans <|
    ((((Homeomorph.refl _).prodCongr (extraOpenSetHomeomorph c.extraDir)).trans
      (finsetOpenProdHomeomorph c.coords c.box)).prodCongr (Homeomorph.refl _)).trans <|
      (Homeomorph.prodAssoc _ _ _).trans <|
        ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _)).trans <|
          (Homeomorph.prodAssoc _ _ _).symm.trans <|
            ((recombine.trans toCube).prodCongr (Homeomorph.refl _))

/-- Every point of the Hilbert cube `Q` has arbitrarily small open neighborhoods homeomorphic
to `Q × [0, 1)`. -/
theorem exists_nbhd_homeomorph_hilbertCube_prod_halfOpen (x : HilbertCube.{u})
    {U : Set HilbertCube.{u}} (hx : x ∈ U) (hU : IsOpen U) :
    ∃ (W : Set HilbertCube.{u}), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      Nonempty (W ≃ₜ HilbertCube.{u} × HalfOpenInterval) := by
  obtain ⟨W, ⟨c, rfl⟩, hxW, hWU⟩ := isTopologicalBasis_openSet.exists_subset_of_mem_open hx hU
  exact ⟨c.openSet, c.isOpen_openSet, hxW, hWU, ⟨c.openSetHomeomorph⟩⟩

/-- The closure `B(c)` is homeomorphic to `Q` (and hence compact Hausdorff and contractible). -/
def closedSetHomeomorphHilbertCube (c : ChartData) :
    (c.closedSet : Set HilbertCube.{u}) ≃ₜ HilbertCube.{u} := by
  classical
  exact
    { toFun x i :=
        if hi : i ∈ c.coords then
          ULift.up ((c.box i hi).closedSetHomeomorph ⟨(x.1 i).down, x.2 i hi⟩)
        else
          x.1 i
      invFun y := ⟨fun i ↦
        if hi : i ∈ c.coords then
          ULift.up ((c.box i hi).closedSetHomeomorph.symm (y i).down).1
        else
          y i,
        fun i hi ↦ by dsimp only; rw [dite_eq_left hi]; exact ((c.box i hi).closedSetHomeomorph.symm (y i).down).2⟩
      left_inv x := by
        apply Subtype.ext; funext i; dsimp only
        by_cases hi : i ∈ c.coords
        · simp only [dite_eq_left hi, Homeomorph.symm_apply_apply]
        · simp only [dite_eq_right hi]
      right_inv y := by
        funext i; dsimp only
        by_cases hi : i ∈ c.coords
        · simp only [dite_eq_left hi]
          apply ULift.ext
          exact (c.box i hi).closedSetHomeomorph.apply_symm_apply (y i).down
        · simp only [dite_eq_right hi]
      continuous_toFun := by
        refine continuous_pi fun i ↦ ?_
        by_cases hi : i ∈ c.coords
        · simp only [dite_eq_left hi]
          exact uliftInterval.symm.continuous.comp
            ((c.box i hi).closedSetHomeomorph.continuous.comp
              (Continuous.subtype_mk
                (uliftInterval.continuous.comp
                  ((continuous_apply i).comp continuous_subtype_val)) _))
        · simp only [dite_eq_right hi]
          exact (continuous_apply i).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
        by_cases hi : i ∈ c.coords
        · simp only [dite_eq_left hi]
          exact uliftInterval.symm.continuous.comp
            (continuous_subtype_val.comp
              ((c.box i hi).closedSetHomeomorph.symm.continuous.comp
                (uliftInterval.continuous.comp (continuous_apply i))))
        · simp only [dite_eq_right hi]
          exact continuous_apply i }

instance contractibleSpace_hilbertCube : ContractibleSpace HilbertCube.{u} :=
  contractibleSpaceOfHomotopy (fun _ ↦ ULift.up 0)
    { toFun := fun ⟨t, x⟩ i ↦ ULift.up ⟨(1 - (t : ℝ)) * ((x i).down : ℝ),
        by nlinarith [t.2.1, t.2.2, (x i).down.2.1],
        by nlinarith [t.2.1, t.2.2, (x i).down.2.1, (x i).down.2.2]⟩
      continuous_toFun := continuous_pi fun i ↦ uliftInterval.symm.continuous.comp <|
        Continuous.subtype_mk
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_subtype_val.comp (uliftInterval.continuous.comp
              ((continuous_apply i).comp continuous_snd)))) _
      map_zero_left := fun x ↦ by
        funext i; apply ULift.ext; apply Subtype.ext
        change (1 - (0 : ℝ)) * ((x i).down : ℝ) = ((x i).down : ℝ); ring
      map_one_left := fun x ↦ by
        funext i; apply ULift.ext; apply Subtype.ext
        change (1 - (1 : ℝ)) * ((x i).down : ℝ) = (0 : ℝ); ring }

instance contractibleSpace_closedSet (c : ChartData) :
    ContractibleSpace (c.closedSet : Set HilbertCube.{u}) :=
  contractibleSpaceOfHomeomorph c.closedSetHomeomorphHilbertCube.symm

instance compactSpace_closedSet (c : ChartData) :
    CompactSpace (c.closedSet : Set HilbertCube.{u}) :=
  isCompact_iff_compactSpace.mp c.isClosed_closedSet.isCompact

theorem isClosed_boundarySet (c : ChartData) : IsClosed (c.boundarySet : Set HilbertCube.{u}) :=
  c.isClosed_closedSet.sdiff c.isOpen_openSet

instance compactSpace_boundarySet (c : ChartData) :
    CompactSpace (c.boundarySet : Set HilbertCube.{u}) :=
  isCompact_iff_compactSpace.mp c.isClosed_boundarySet.isCompact

/-- Basepoint in `A(c) = B(c) \ W(c)`: midpoint on `coords`, omitted endpoint on `extra`, `0` elsewhere. -/
def boundaryBasepoint (c : ChartData) : (c.boundarySet : Set HilbertCube.{u}) := by
  classical
  refine ⟨fun i ↦
    if hi : i ∈ c.coords then ULift.up (c.box i hi).midpoint
    else if i = c.extra then ULift.up (omittedEndpoint c.extraDir)
    else ULift.up 0, ?_⟩
  refine ⟨fun i hi ↦ ?_, fun hopen ↦ ?_⟩
  · dsimp only; rw [dite_eq_left hi]; exact (c.box i hi).midpoint_mem_closedSet
  · have he := hopen.2
    dsimp only at he
    rw [dite_eq_right c.extra_notMem, ite_eq_left rfl] at he
    cases hdir : c.extraDir <;> simp [hdir, omittedEndpoint, extraOpenSet] at he

/-- The compact boundary `A(c) = B(c) \ W(c)` is contractible via a 2-stage linear deformation:
first push the `extra` coordinate to `omittedEndpoint`, then contract all other coordinates
linearly to `boundaryBasepoint` while holding `extra` fixed at `omittedEndpoint`. -/
instance contractibleSpace_boundarySet (c : ChartData) :
    ContractibleSpace (c.boundarySet : Set HilbertCube.{u}) := by
  classical
  let p₀ := c.boundaryBasepoint
  let s₁ : I → ℝ := fun t ↦ min 1 (2 * (t : ℝ))
  let s₂ : I → ℝ := fun t ↦ max 0 (2 * (t : ℝ) - 1)
  have hs₁_01 : ∀ t : I, 0 ≤ s₁ t ∧ s₁ t ≤ 1 := fun t ↦
    ⟨le_min (by norm_num) (by linarith [t.2.1]), min_le_left _ _⟩
  have hs₂_01 : ∀ t : I, 0 ≤ s₂ t ∧ s₂ t ≤ 1 := fun t ↦
    ⟨le_max_left _ _, max_le (by norm_num) (by linarith [t.2.2])⟩
  have hmem : ∀ (t : I) (x : (c.boundarySet : Set HilbertCube.{u})),
      (fun i ↦
        if i = c.extra then
          ULift.up ⟨(1 - s₁ t) * ((x.1 i).down : ℝ) + s₁ t * ((omittedEndpoint c.extraDir : I) : ℝ),
            by nlinarith [(hs₁_01 t).1, (hs₁_01 t).2, (x.1 i).down.2.1, (omittedEndpoint c.extraDir).2.1],
            by nlinarith [(hs₁_01 t).1, (hs₁_01 t).2, (x.1 i).down.2.2, (omittedEndpoint c.extraDir).2.2]⟩
        else
          ULift.up ⟨(1 - s₂ t) * ((x.1 i).down : ℝ) + s₂ t * ((p₀.1 i).down : ℝ),
            by nlinarith [(hs₂_01 t).1, (hs₂_01 t).2, (x.1 i).down.2.1, (p₀.1 i).down.2.1],
            by nlinarith [(hs₂_01 t).1, (hs₂_01 t).2, (x.1 i).down.2.2, (p₀.1 i).down.2.2]⟩) ∈
        (c.boundarySet : Set HilbertCube.{u}) := by
    intro t x
    refine ⟨fun i hi ↦ ?_, fun hopen ↦ ?_⟩
    · have hne : i ≠ c.extra := fun h ↦ c.extra_notMem (h ▸ hi)
      dsimp only
      rw [ite_eq_right hne, (c.box i hi).mem_closedSet_iff]
      have hx := ((c.box i hi).mem_closedSet_iff _).mp (x.2.1 i hi)
      have hp := ((c.box i hi).mem_closedSet_iff _).mp (p₀.2.1 i hi)
      exact ⟨by nlinarith [(hs₂_01 t).1, (hs₂_01 t).2, hx.1, hp.1],
             by nlinarith [(hs₂_01 t).1, (hs₂_01 t).2, hx.2, hp.2]⟩
    · by_cases ht : (t : ℝ) ≤ 1 / 2
      · have hs2 : s₂ t = 0 := max_eq_left (by linarith)
        apply x.2.2
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · have hne : i ≠ c.extra := fun h ↦ c.extra_notMem (h ▸ hi)
          have h := hopen.1 i hi
          dsimp only at h
          rw [ite_eq_right hne] at h
          simp only [hs2, sub_zero, one_mul, zero_mul, add_zero] at h
          exact h
        · have h := hopen.2
          dsimp only at h
          rw [ite_eq_left rfl] at h
          cases hdir : c.extraDir
          · simp only [hdir, extraOpenSet, omittedEndpoint, Bool.false_eq_true, ↓reduceIte,
              Set.mem_ofPred_eq, Set.Icc.coe_zero, mul_zero, add_zero] at h ⊢
            by_contra hle
            have hx0 : ((x.1 c.extra).down : ℝ) = 0 :=
              le_antisymm (not_lt.mp hle) (x.1 c.extra).down.2.1
            rw [hx0, mul_zero] at h
            exact lt_irrefl 0 h
          · simp only [hdir, extraOpenSet, omittedEndpoint, ↓reduceIte, Set.mem_ofPred_eq,
              Set.Icc.coe_one, mul_one] at h ⊢
            by_contra hge
            have hx1 : ((x.1 c.extra).down : ℝ) = 1 :=
              le_antisymm (x.1 c.extra).down.2.2 (not_lt.mp hge)
            rw [hx1, mul_one, sub_add_cancel] at h
            exact lt_irrefl 1 h
      · have hs1 : s₁ t = 1 := min_eq_left (by linarith)
        have h := hopen.2
        dsimp only at h
        rw [ite_eq_left rfl] at h
        simp only [hs1, sub_self, zero_mul, zero_add, one_mul] at h
        cases hdir : c.extraDir <;> simp [hdir, omittedEndpoint, extraOpenSet] at h
  exact contractibleSpaceOfHomotopy p₀
    { toFun := fun ⟨t, x⟩ ↦ ⟨_, hmem t x⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
        have hs₁_cont : Continuous fun p : I × (c.boundarySet : Set HilbertCube.{u}) ↦ s₁ p.1 :=
          continuous_const.min (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
        have hs₂_cont : Continuous fun p : I × (c.boundarySet : Set HilbertCube.{u}) ↦ s₂ p.1 :=
          continuous_const.max ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
            continuous_const)
        have hx_cont : Continuous fun p : I × (c.boundarySet : Set HilbertCube.{u}) ↦
            ((p.2.1 i).down : ℝ) :=
          continuous_subtype_val.comp (uliftInterval.continuous.comp
            ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
        by_cases hi : i = c.extra
        · simp only [ite_eq_left hi]
          exact uliftInterval.symm.continuous.comp <|
            Continuous.subtype_mk
              (((continuous_const.sub hs₁_cont).mul hx_cont).add (hs₁_cont.mul continuous_const)) _
        · simp only [ite_eq_right hi]
          exact uliftInterval.symm.continuous.comp <|
            Continuous.subtype_mk
              (((continuous_const.sub hs₂_cont).mul hx_cont).add (hs₂_cont.mul continuous_const)) _
      map_zero_left := fun x ↦ by
        apply Subtype.ext; funext i
        have hs1 : s₁ 0 = 0 := by simp [s₁]
        have hs2 : s₂ 0 = 0 := by simp [s₂]
        by_cases hi : i = c.extra
        · simp only [ite_eq_left hi, hs1, sub_zero, one_mul, zero_mul, add_zero]
          apply ULift.ext; apply Subtype.ext; rfl
        · simp only [ite_eq_right hi, hs2, sub_zero, one_mul, zero_mul, add_zero]
          apply ULift.ext; apply Subtype.ext; rfl
      map_one_left := fun x ↦ by
        apply Subtype.ext; funext i
        have hs1 : s₁ 1 = 1 := by simp [s₁]
        have hs2 : s₂ 1 = 1 := by simp [s₂]; norm_num
        by_cases hi : i = c.extra
        · subst hi
          simp only [ite_true, hs1, sub_self, zero_mul, zero_add, one_mul]
          apply ULift.ext; apply Subtype.ext
          change ((omittedEndpoint c.extraDir : I) : ℝ) = ((p₀.1 c.extra).down : ℝ)
          simp only [p₀, boundaryBasepoint, dite_eq_right c.extra_notMem, ite_true]
        · simp only [ite_eq_right hi, hs2, sub_self, zero_mul, zero_add, one_mul]
          apply ULift.ext; apply Subtype.ext; rfl }

end ChartData

/-! ### Section 2A: Exactness of sheaf pullback and closed pushforward, and closed-subspace transport -/

section PullbackAndClosedPushforward

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopCat
open HigherToposTheory.FlasqueCohomology HigherToposTheory.OpenExtensionByZero

/-- Helper: a bijective morphism in `AddCommGrpCat` is an isomorphism. -/
theorem addCommGrpCat_isIso_of_bijective {A B : AddCommGrpCat.{u}} (f : A ⟶ B)
    (hf : Function.Bijective f.hom) : IsIso f := by
  let e : A ≅ B := (AddEquiv.ofBijective f.hom hf).toAddCommGrpIso
  have he : e.hom = f := by ext x; rfl
  rw [← he]
  infer_instance

/-- Stalk of `TopCat.Sheaf.pullback` at `x : X` is canonically isomorphic to the stalk at `f x`. -/
def sheafPullbackStalkIso {X Y : TopCat.{u}} (f : X ⟶ Y) (F : Y.Sheaf AddCommGrpCat.{u}) (x : X) :
    TopCat.Presheaf.stalk F.1 (f x) ≅
      TopCat.Presheaf.stalk ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).1 x :=
  (TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{u} f F.1 x) ≪≫
    @asIso _ _ _ _
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
          ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj F.1)))
      (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (C := AddCommGrpCat.{u})
        (𝓕 := (TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj F.1) x) ≪≫
    ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
      ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app F).symm)

set_option backward.isDefEq.respectTransparency false in
theorem sheafPullbackStalkIso_natural {X Y : TopCat.{u}} (f : X ⟶ Y)
    {F G : Y.Sheaf AddCommGrpCat.{u}} (α : F ⟶ G) (x : X) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map α.1 ≫
        (sheafPullbackStalkIso f G x).hom =
      (sheafPullbackStalkIso f F x).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).map α).1 := by
  dsimp only [sheafPullbackStalkIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom]
  have h1 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map α.1 ≫
      (TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{u} f G.1 x).hom =
      (TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{u} f F.1 x).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).map α.1) := by
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map α.1 ≫
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
          ((TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app G.1) ≫
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f
          ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj G.1) x) =
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
          ((TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F.1) ≫
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f
          ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj F.1) x) ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).map α.1)
    have hnat := (TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.naturality α.1
    have hstalk := congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map hnat
    simp only [Functor.comp_map, Functor.id_map, Functor.map_comp] at hstalk
    have hpf : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
          ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map
            ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).map α.1)) ≫
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f
          ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj G.1) x =
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f
          ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj F.1) x ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).map α.1) := by
      apply TopCat.Presheaf.stalk_hom_ext
      intro V hxV
      simp [TopCat.Presheaf.stalkPushforward_germ, TopCat.Presheaf.stalkFunctor_map_germ_assoc]
    calc _ = ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map α.1 ≫
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
              ((TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app G.1)) ≫
          TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f
            ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj G.1) x := (Category.assoc _ _ _).symm
      _ = ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
              ((TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F.1) ≫
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
              ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map
                ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).map α.1))) ≫
          TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f
            ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj G.1) x := by rw [hstalk]
      _ = _ := by rw [Category.assoc, hpf, Category.assoc]
  have h2 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).map α.1) ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
          ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj G.1)) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
          ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj F.1)) ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
          ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).map α.1)).1 := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact (CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology X)
      AddCommGrpCat.{u}).unit.naturality ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).map α.1)
  have h3 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
          ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).map α.1)).1 ≫
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app G).inv =
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app F).inv ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).map α).1 := by
    have := congrArg (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).inv.naturality α)
    simp only [Functor.comp_map, Functor.map_comp] at this
    exact this
  calc _ = ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map α.1 ≫
            (TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{u} f G.1 x).hom) ≫
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
              (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
                ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj G.1)) ≫
            (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
              TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
              ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app G).inv) := by
          simp only [Category.assoc]
    _ = (TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{u} f F.1 x).hom ≫
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
              ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).map α.1) ≫
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
              (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
                ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj G.1))) ≫
          (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
            TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
            ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app G).inv := by
          rw [h1]; simp only [Category.assoc]
    _ = (TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{u} f F.1 x).hom ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
            (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
              ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj F.1)) ≫
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
              ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
                ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).map α.1)).1 ≫
            (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
              TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
              ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app G).inv) := by
          rw [h2]; simp only [Category.assoc]
    _ = _ := by rw [h3]; simp only [Category.assoc]

/-- Natural isomorphism identifying `pullback f ⋙ stalk x` with `stalk (f x)`. -/
def sheafPullbackStalkNatIso {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    (TopCat.Sheaf.forget AddCommGrpCat.{u} Y ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)) ≅
    (TopCat.Sheaf.pullback AddCommGrpCat.{u} f ⋙
      TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) :=
  NatIso.ofComponents (fun F ↦ sheafPullbackStalkIso f F x)
    (fun α ↦ sheafPullbackStalkIso_natural f α x)

instance additive_sheafPushforward {B X : TopCat.{u}} (f : B ⟶ X) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive :=
  Functor.additive_of_preserves_binary_products _

instance additive_sheafPullback {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).Additive :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).left_adjoint_additive

/-- Sheaf pullback along any continuous map preserves finite limits (exactness via stalks). -/
instance preservesFiniteLimits_sheafPullback {X Y : TopCat.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) := by
  have h : PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) ∧
      CategoryTheory.Limits.PreservesFiniteColimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) :=
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).exact_tfae.out 4 2).mpr fun S hS ↦ by
      rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
      intro x
      have hx : (S.map (TopCat.Sheaf.forget AddCommGrpCat.{u} Y ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x))).Exact :=
        (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS (f x)
      exact ShortComplex.exact_of_iso
        (ShortComplex.mapNatIso S (sheafPullbackStalkNatIso f x)) hx
  exact h.1

/-- For a closed embedding `i : B ⟶ X` and `x ∉ Set.range i`, the stalk of `i_* F` at `x` is zero. -/
theorem isZero_stalk_pushforward_of_notMem_range {B X : TopCat.{u}} {i : B ⟶ X}
    (hi : Topology.IsClosedEmbedding i) (F : B.Sheaf AddCommGrpCat.{u}) {x : X}
    (hx : x ∉ Set.range i) :
    IsZero (TopCat.Presheaf.stalk ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj F).1 x) := by
  rw [IsZero.iff_id_eq_zero]
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hxU
  let V : Opens X := ⟨U.1 ∩ (Set.range i)ᶜ, U.2.inter hi.isClosed_range.isOpen_compl⟩
  have hxV : x ∈ V := ⟨hxU, hx⟩
  have hVU : V ≤ U := Set.inter_subset_left
  have hpre : (Opens.map i).obj V = ⊥ := by
    ext b
    simp only [Opens.map_coe, Set.mem_preimage, Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hb
    exact hb.2 ⟨b, rfl⟩
  have hzero : IsZero (F.1.obj (op ((Opens.map i).obj V))) := by
    rw [hpre]
    exact F.isTerminalOfEmpty.isZero
  rw [Category.comp_id, Limits.comp_zero, ← TopCat.Presheaf.germ_res _ (homOfLE hVU) x hxV]
  have hmap0 : ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj F).1.map (homOfLE hVU).op = 0 :=
    hzero.eq_of_tgt _ _
  rw [hmap0, Limits.zero_comp]

/-- For a closed embedding `i : B ⟶ X` and `b : B`, `stalkPushforward` is an isomorphism
`(i_* F)_{i b} ≅ F_b`. -/
theorem isIso_stalkPushforward_of_isClosedEmbedding {B X : TopCat.{u}} {i : B ⟶ X}
    (hi : Topology.IsClosedEmbedding i) (F : B.Sheaf AddCommGrpCat.{u}) (b : B) :
    IsIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i F.1 b) := by
  let pf := (TopCat.Presheaf.pushforward AddCommGrpCat.{u} i).obj F.1
  apply addCommGrpCat_isIso_of_bijective
  constructor
  · intro s₁ s₂ hs
    obtain ⟨U₁, hx₁, t₁, rfl⟩ := TopCat.Presheaf.exists_germ_eq (F := pf) (x := i b) s₁
    obtain ⟨U₂, hx₂, t₂, rfl⟩ := TopCat.Presheaf.exists_germ_eq (F := pf) (x := i b) s₂
    change (TopCat.Presheaf.germ pf U₁ (i b) hx₁ ≫
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i F.1 b) t₁ =
      (TopCat.Presheaf.germ pf U₂ (i b) hx₂ ≫
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i F.1 b) t₂ at hs
    rw [TopCat.Presheaf.stalkPushforward_germ, TopCat.Presheaf.stalkPushforward_germ] at hs
    obtain ⟨W, hbW, hW₁, hW₂, heq⟩ := TopCat.Presheaf.germ_eq F.1 _ _ _ _ _ hs
    obtain ⟨O, hOopen, hOW⟩ := hi.isInducing.isOpen_iff.mp W.2
    let V : Opens X := ⟨U₁.1 ∩ U₂.1 ∩ O, (U₁.2.inter U₂.2).inter hOopen⟩
    have hbO : i b ∈ O := by
      have : b ∈ i ⁻¹' O := hOW.symm ▸ hbW
      exact this
    have hxV : i b ∈ V := ⟨⟨hx₁, hx₂⟩, hbO⟩
    have hV₁ : V ≤ U₁ := fun _ h ↦ h.1.1
    have hV₂ : V ≤ U₂ := fun _ h ↦ h.1.2
    have hpreW : (Opens.map i).obj V ≤ W := by
      intro c hc
      have hcO : c ∈ i ⁻¹' O := hc.2
      rw [hOW] at hcO
      exact hcO
    rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hV₁) (i b) hxV,
      ← TopCat.Presheaf.germ_res_apply _ (homOfLE hV₂) (i b) hxV]
    congr 1
    have h1 : F.1.map (homOfLE hpreW).op (F.1.map hW₁.op t₁) =
        F.1.map ((Opens.map i).map (homOfLE hV₁)).op t₁ := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    have h2 : F.1.map (homOfLE hpreW).op (F.1.map hW₂.op t₂) =
        F.1.map ((Opens.map i).map (homOfLE hV₂)).op t₂ := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    change F.1.map ((Opens.map i).map (homOfLE hV₁)).op t₁ =
      F.1.map ((Opens.map i).map (homOfLE hV₂)).op t₂
    rw [← h1, ← h2, heq]
  · intro s
    obtain ⟨W, hbW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (F := F.1) (x := b) s
    obtain ⟨O, hOopen, hOW⟩ := hi.isInducing.isOpen_iff.mp W.2
    let V : Opens X := ⟨O, hOopen⟩
    have hxV : i b ∈ V := by
      have : b ∈ i ⁻¹' O := hOW.symm ▸ hbW
      exact this
    have hpre : (Opens.map i).obj V = W := Opens.ext hOW
    let t' : pf.obj (op V) := F.1.map (eqToHom hpre).op t
    refine ⟨TopCat.Presheaf.germ pf V (i b) hxV t', ?_⟩
    change (TopCat.Presheaf.germ pf V (i b) hxV ≫
      TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i F.1 b) t' = _
    rw [TopCat.Presheaf.stalkPushforward_germ]
    change TopCat.Presheaf.germ F.1 ((Opens.map i).obj V) b hxV (F.1.map (eqToHom hpre).op t) =
      TopCat.Presheaf.germ F.1 W b hbW t
    have h := TopCat.Presheaf.germ_res_apply F.1 (eqToHom hpre) b hxV t
    simpa [hpre] using h

set_option backward.isDefEq.respectTransparency false in
/-- Closed pushforward `i_*` on abelian sheaves is exact (preserves finite colimits as well as
finite limits). -/
theorem preservesFiniteColimits_closedPushforward {B X : TopCat.{u}} {i : B ⟶ X}
    (hi : Topology.IsClosedEmbedding i) :
    CategoryTheory.Limits.PreservesFiniteColimits (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i) := by
  have h : PreservesFiniteLimits (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i) ∧
      CategoryTheory.Limits.PreservesFiniteColimits (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i) :=
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).exact_tfae.out 4 2).mpr fun S hS ↦ by
      rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
      intro x
      by_cases hx : x ∈ Set.range i
      · obtain ⟨b, rfl⟩ := hx
        have h1 := isIso_stalkPushforward_of_isClosedEmbedding hi S.X₁ b
        have h2 := isIso_stalkPushforward_of_isClosedEmbedding hi S.X₂ b
        have h3 := isIso_stalkPushforward_of_isClosedEmbedding hi S.X₃ b
        have hnat : ∀ {F G : B.Sheaf AddCommGrpCat.{u}} (α : F ⟶ G),
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (i b)).map
              ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).map α).1 ≫
              TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i G.1 b =
            TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i F.1 b ≫
              (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} b).map α.1 := by
          intro F G α
          apply TopCat.Presheaf.stalk_hom_ext
          intro U hxU
          have hL := TopCat.Presheaf.stalkFunctor_map_germ_assoc
            (F := (TopCat.Presheaf.pushforward AddCommGrpCat.{u} i).obj F.1) U (i b) hxU
            ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} i).map α.1)
            (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i G.1 b)
          have hG := TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u} i G.1 U b hxU
          have hF := TopCat.Presheaf.stalkPushforward_germ_assoc AddCommGrpCat.{u} i F.1 U b hxU
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} b).map α.1)
          have hR := TopCat.Presheaf.stalkFunctor_map_germ (F := F.1) ((Opens.map i).obj U) b hxU α.1
          calc _ = α.1.app (op ((Opens.map i).obj U)) ≫
                (TopCat.Presheaf.germ ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} i).obj G.1)
                  U (i b) hxU ≫ TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i G.1 b) := hL
            _ = α.1.app (op ((Opens.map i).obj U)) ≫
                TopCat.Presheaf.germ G.1 ((Opens.map i).obj U) b hxU := by rw [hG]
            _ = TopCat.Presheaf.germ F.1 ((Opens.map i).obj U) b hxU ≫
                (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} b).map α.1 := hR.symm
            _ = _ := hF.symm
        let e : (S.map (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i ⋙
            TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
            TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (i b))) ≅
            (S.map (TopCat.Sheaf.forget AddCommGrpCat.{u} B ⋙
            TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} b)) :=
          ShortComplex.isoMk
            (@asIso _ _ _ _ (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i S.X₁.1 b) h1)
            (@asIso _ _ _ _ (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i S.X₂.1 b) h2)
            (@asIso _ _ _ _ (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i S.X₃.1 b) h3)
            (hnat S.f).symm (hnat S.g).symm
        exact ShortComplex.exact_of_iso e.symm
          ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS b)
      · exact ShortComplex.exact_of_isZero_X₂ _
          (isZero_stalk_pushforward_of_notMem_range hi S.X₂ hx)
  exact h.2

/-- Pushforward along any continuous map preserves flasqueness of sheaves. -/
theorem pushforward_isFlasque {B X : TopCat.{u}} (f : B ⟶ X)
    (F : B.Sheaf AddCommGrpCat.{u}) [TopCat.Sheaf.IsFlasque F] :
    TopCat.Sheaf.IsFlasque ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F) :=
  ⟨fun {_ _} hle ↦ TopCat.Presheaf.IsFlasque.epi (F := F.1) ((Opens.map f).map hle.unop).op⟩

/-- Canonical coefficient map `ℤ_X ⟶ i_* ℤ_B` for any continuous map `i : B ⟶ X`. -/
def constantCoefficientPushforwardMap {B X : TopCat.{u}} (i : B ⟶ X) :
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift ℤ)) ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj
        ((constantSheaf (Opens.grothendieckTopology B) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift ℤ))) :=
  ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
      (Limits.isTerminalTop (α := Opens X))).homEquiv _ _).symm
    (((constantSheafAdj (Opens.grothendieckTopology B) AddCommGrpCat.{u}
        (Limits.isTerminalTop (α := Opens B))).homEquiv _ _) (𝟙 _))

/-- For a closed embedding `i : B ⟶ X`, sheaf cohomology of `i_* F` on `X` agrees canonically
with sheaf cohomology of `F` on `B` in all degrees, via `extComparison` and flasque acyclicity. -/
def closedPushforwardCohomologyMap {B X : TopCat.{u}} {i : B ⟶ X}
    (hi : Topology.IsClosedEmbedding i) (F : B.Sheaf AddCommGrpCat.{u}) (n : ℕ) :
    CategoryTheory.Sheaf.H F n →+
      CategoryTheory.Sheaf.H ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj F) n :=
  haveI := preservesFiniteColimits_closedPushforward hi
  extComparison (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i)
    (constantCoefficientPushforwardMap i) F n

theorem closedPushforwardCohomologyMap_bijective {B X : TopCat.{u}} {i : B ⟶ X}
    (hi : Topology.IsClosedEmbedding i) (F : B.Sheaf AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective (closedPushforwardCohomologyMap hi F n) := by
  have := preservesFiniteColimits_closedPushforward hi
  apply extComparison_bijective (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i)
    (constantCoefficientPushforwardMap i)
  · intro G
    let adjX := constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
      (Limits.isTerminalTop (α := Opens X))
    let adjB := constantSheafAdj (Opens.grothendieckTopology B) AddCommGrpCat.{u}
      (Limits.isTerminalTop (α := Opens B))
    have hcomp : ∀ f : (constantSheaf (Opens.grothendieckTopology B) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift ℤ)) ⟶ G,
        adjX.homEquiv _ _ (constantCoefficientPushforwardMap i ≫
          (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).map f) =
        adjB.homEquiv _ _ f := by
      intro f
      rw [adjX.homEquiv_naturality_right]
      have hunit : adjX.homEquiv _ _ (constantCoefficientPushforwardMap i) =
          adjB.homEquiv _ _ (𝟙 _) := Equiv.apply_symm_apply _ _
      rw [hunit]
      have := (adjB.homEquiv_naturality_right (𝟙 _) f).symm
      simpa using this
    have heq : (fun f : (constantSheaf (Opens.grothendieckTopology B) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift ℤ)) ⟶ G ↦
        constantCoefficientPushforwardMap i ≫
          (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).map f) =
        (adjX.homEquiv _ ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj G)).symm ∘
          (adjB.homEquiv _ G) := by
      funext f
      exact (adjX.homEquiv _ _).injective ((hcomp f).trans (Equiv.apply_symm_apply _ _).symm)
    rw [heq]
    exact (adjX.homEquiv _ _).symm.bijective.comp (adjB.homEquiv _ _).bijective
  · intro J hJ m
    let : Injective J := hJ
    let : TopCat.Sheaf.IsFlasque J := abelianInjective_isFlasque J
    let : TopCat.Sheaf.IsFlasque ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj J) :=
      pushforward_isFlasque i J
    exact abelianFlasque_acyclic _ m

/-- Additive isomorphism `H^n(B, F) ≃+ H^n(X, i_* F)` for a closed embedding `i : B ⟶ X`. -/
def closedPushforwardCohomologyEquiv {B X : TopCat.{u}} {i : B ⟶ X}
    (hi : Topology.IsClosedEmbedding i) (F : B.Sheaf AddCommGrpCat.{u}) (n : ℕ) :
    CategoryTheory.Sheaf.H F n ≃+
      CategoryTheory.Sheaf.H ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj F) n :=
  AddEquiv.ofBijective (closedPushforwardCohomologyMap hi F n)
    (closedPushforwardCohomologyMap_bijective hi F n)

/-! ### Section 2B: Closed-subspace transport of `OpenExtensionByZero` (Hub `#3837`) -/

section ClosedSupportTransport

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

/-- For a closed subset `B ⊆ X` (`i : TopCat.of B ⟶ X`) and an open `W : Opens X` contained in `B`,
the ambient open-extension-by-zero sheaf `j_! R_W` is canonically isomorphic to `i_* (j'_! R_{i⁻¹ W})`
via literal restriction to `B` and extension by zero off `B` (Hub `#3837`). -/
def closedSupportIso {B : Set X} (hB : IsClosed B) (W : Opens X) (hWB : (W : Set X) ⊆ B) :
    OpenExtensionByZero.sheaf R W ≅
      (TopCat.Sheaf.pushforward (ModuleCat.{u} R)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of B ⟶ X)).obj
        (OpenExtensionByZero.sheaf R
          ((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of B ⟶ X)).obj W)) := by
  classical
  let i : TopCat.of B ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let W' : Opens (TopCat.of B) := (Opens.map i).obj W
  let toLinear (U : Opens X) :
      supported R W U →ₗ[R] supported R W' ((Opens.map i).obj U) :=
    { toFun s := ⟨fun y ↦ s.val ⟨y.1.1, y.2⟩,
        ⟨fun y ↦ by
          obtain ⟨O, hO, hyO, he⟩ := s.property.1 ⟨y.1.1, y.2⟩
          exact ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtype_val, hyO,
            fun z hz ↦ he ⟨z.1.1, z.2⟩ hz⟩,
         fun y hy ↦ s.property.2 ⟨y.1.1, y.2⟩ hy⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hinv_prop : ∀ (U : Opens X) (s : supported R W' ((Opens.map i).obj U)),
      (fun x : U ↦ if hx : (x : X) ∈ B then s.val ⟨⟨x.1, hx⟩, x.2⟩ else (0 : R)) ∈
        supported R W U := by
    intro U s
    refine ⟨fun x ↦ ?_, fun x hxW ↦ ?_⟩
    · by_cases hx : (x : X) ∈ B
      · obtain ⟨O', hO'open, hxO', he⟩ := s.property.1 ⟨⟨x.1, hx⟩, x.2⟩
        obtain ⟨O, hOopen, hOO'⟩ := isOpen_induced_iff.mp hO'open
        have hxO : (x : X) ∈ O := by
          change (⟨x.1, hx⟩ : B) ∈ Subtype.val ⁻¹' O
          rwa [hOO']
        by_cases hval : s.val ⟨⟨x.1, hx⟩, x.2⟩ = 0
        · refine ⟨O, hOopen, hxO, fun y hyO ↦ ?_⟩
          dsimp only
          by_cases hyB : (y : X) ∈ B
          · rw [dite_eq_left hyB, dite_eq_left hx]
            have hyO' : (⟨y.1, hyB⟩ : B) ∈ O' := by rw [← hOO']; exact hyO
            exact he ⟨⟨y.1, hyB⟩, y.2⟩ hyO'
          · rw [dite_eq_right hyB, dite_eq_left hx, hval]
        · have hxW : (x : X) ∈ W := by
            by_contra hnot
            exact hval (s.property.2 ⟨⟨x.1, hx⟩, x.2⟩ hnot)
          refine ⟨O ∩ W.1, hOopen.inter W.2, ⟨hxO, hxW⟩, fun y hy ↦ ?_⟩
          dsimp only
          have hyB : (y : X) ∈ B := hWB hy.2
          rw [dite_eq_left hyB, dite_eq_left hx]
          have hyO' : (⟨y.1, hyB⟩ : B) ∈ O' := by rw [← hOO']; exact hy.1
          exact he ⟨⟨y.1, hyB⟩, y.2⟩ hyO'
      · refine ⟨Bᶜ, hB.isOpen_compl, hx, fun y hy ↦ ?_⟩
        dsimp only
        rw [dite_eq_right hy, dite_eq_right hx]
    · dsimp only
      by_cases hx : (x : X) ∈ B
      · rw [dite_eq_left hx]
        exact s.property.2 ⟨⟨x.1, hx⟩, x.2⟩ hxW
      · rw [dite_eq_right hx]
  let invLinear (U : Opens X) :
      supported R W' ((Opens.map i).obj U) →ₗ[R] supported R W U :=
    { toFun s := ⟨fun x ↦ if hx : (x : X) ∈ B then s.val ⟨⟨x.1, hx⟩, x.2⟩ else 0, hinv_prop U s⟩
      map_add' s t := by
        apply Subtype.ext; funext x
        change (if hx : (x : X) ∈ B then s.val ⟨⟨x.1, hx⟩, x.2⟩ + t.val ⟨⟨x.1, hx⟩, x.2⟩ else (0 : R)) =
          (if hx : (x : X) ∈ B then s.val ⟨⟨x.1, hx⟩, x.2⟩ else (0 : R)) +
          (if hx : (x : X) ∈ B then t.val ⟨⟨x.1, hx⟩, x.2⟩ else (0 : R))
        by_cases hx : (x : X) ∈ B
        · rw [dite_eq_left hx, dite_eq_left hx, dite_eq_left hx]
        · rw [dite_eq_right hx, dite_eq_right hx, dite_eq_right hx, add_zero]
      map_smul' r s := by
        apply Subtype.ext; funext x
        change (if hx : (x : X) ∈ B then r • s.val ⟨⟨x.1, hx⟩, x.2⟩ else (0 : R)) =
          r • (if hx : (x : X) ∈ B then s.val ⟨⟨x.1, hx⟩, x.2⟩ else (0 : R))
        by_cases hx : (x : X) ∈ B
        · rw [dite_eq_left hx, dite_eq_left hx]
        · rw [dite_eq_right hx, dite_eq_right hx, smul_zero] }
  refine
    { hom := ObjectProperty.homMk
        { app U := ModuleCat.ofHom (toLinear U.unop)
          naturality _ _ _ := by ext s; rfl }
      inv := ObjectProperty.homMk
        { app U := ModuleCat.ofHom (invLinear U.unop)
          naturality _ _ _ := by ext s; apply Subtype.ext; funext x; rfl }
      hom_inv_id := by
        apply ObjectProperty.hom_ext; ext U s
        apply Subtype.ext; funext x
        change (if hx : (x : X) ∈ B then s.val ⟨x.1, x.2⟩ else (0 : R)) = s.val x
        by_cases hx : (x : X) ∈ B
        · rw [dite_eq_left hx]
        · rw [dite_eq_right hx]
          exact (s.property.2 x fun hxW ↦ hx (hWB hxW)).symm
      inv_hom_id := by
        apply ObjectProperty.hom_ext; ext U s
        apply Subtype.ext; funext y
        change (if hx : (y.1.1 : X) ∈ B then s.val ⟨⟨y.1.1, hx⟩, y.2⟩ else (0 : R)) = s.val y
        rw [dite_eq_left y.1.2] }

end ClosedSupportTransport

end PullbackAndClosedPushforward

/-! ### Section 2C: Compact-soft sheaves, acyclicity, and closed-set tautness -/

section CompactSoftSheaves

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopCat
open HigherToposTheory.FlasqueCohomology

/-- An abelian sheaf `F` on `X` is *soft* (`IsSoft`) if every section on an open neighborhood `U`
of a closed subset `C ⊆ X` agrees on some smaller open neighborhood `W ⊇ C` (`W ≤ U`) with a
global section of `F`. -/
def IsSoft {X : TopCat.{u}} (F : X.Sheaf AddCommGrpCat.{u}) : Prop :=
  ∀ (C : Set X), IsClosed C → ∀ (U : Opens X), C ⊆ (U : Set X) →
    ∀ s : F.1.obj (op U), ∃ (W : Opens X) (hWU : W ≤ U), C ⊆ (W : Set X) ∧
      ∃ t : F.1.obj (op ⊤),
        F.1.map (homOfLE (le_top : W ≤ ⊤)).op t = F.1.map (homOfLE hWU).op s

/-- Every flasque sheaf of abelian groups is soft. -/
theorem isSoft_of_isFlasque {X : TopCat.{u}} (F : X.Sheaf AddCommGrpCat.{u})
    [TopCat.Sheaf.IsFlasque F] : IsSoft F := by
  intro C _ U hCU s
  have hepi : Epi (F.1.map (homOfLE (le_top : U ≤ ⊤)).op) :=
    TopCat.Presheaf.IsFlasque.epi (F := F.1) (homOfLE (le_top : U ≤ ⊤)).op
  obtain ⟨t, ht⟩ := (AddCommGrpCat.epi_iff_surjective _).mp hepi s
  exact ⟨U, le_rfl, hCU, t, by simpa using ht⟩

/-- In a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0` of abelian sheaves, `S.f` is
sectionwise injective and exact at `S.X₂` on every open `U`. -/
theorem shortExact_section_exact {X : TopCat.{u}}
    {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hS : S.ShortExact) (U : Opens X)
    (y : S.X₂.1.obj (op U)) (hy : S.g.1.app (op U) y = 0) :
    ∃ x : S.X₁.1.obj (op U), S.f.1.app (op U) x = y := by
  have hf_inj : ∀ (V : Opens X) (a b : S.X₁.1.obj (op V)),
      S.f.1.app (op V) a = S.f.1.app (op V) b → a = b := by
    intro V a b hab
    apply TopCat.Presheaf.IsSheaf.section_ext S.X₁.2
    intro p hp
    have hmono : Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p).map S.f.1) := by
      have := hS.mono_f
      exact Functor.map_mono (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p) S.f
    have hinj := (AddCommGrpCat.mono_iff_injective _).mp hmono
    have hgerm : TopCat.Presheaf.germ S.X₁.1 V p hp a = TopCat.Presheaf.germ S.X₁.1 V p hp b := by
      apply hinj
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply,
        hab]
    obtain ⟨W, hpW, hWV, _, heq⟩ := TopCat.Presheaf.germ_eq S.X₁.1 _ _ _ _ _ hgerm
    exact ⟨W, leOfHom hWV, hpW, heq⟩
  have hloc : ∀ p : U, ∃ (V : Opens X) (hVU : V ≤ U), (p : X) ∈ V ∧
      ∃ w : S.X₁.1.obj (op V), S.f.1.app (op V) w = S.X₂.1.map (homOfLE hVU).op y := by
    intro p
    have hex : (S.map (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p.1)).Exact :=
      (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS.exact p.1
    have hgy : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p.1).map S.g.1
        (TopCat.Presheaf.germ S.X₂.1 U p.1 p.2 y) = 0 := by
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hy]
      exact map_zero _
    obtain ⟨ξ, hξ⟩ := (ShortComplex.ab_exact_iff _).mp hex
      (TopCat.Presheaf.germ S.X₂.1 U p.1 p.2 y) hgy
    obtain ⟨W, hpW, w, rfl⟩ := TopCat.Presheaf.exists_germ_eq (F := S.X₁.1) (x := p.1) ξ
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p.1).map S.f.1
        (TopCat.Presheaf.germ S.X₁.1 W p.1 hpW w) =
      TopCat.Presheaf.germ S.X₂.1 U p.1 p.2 y at hξ
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hξ
    obtain ⟨V, hpV, hVW, hVU, heq⟩ := TopCat.Presheaf.germ_eq S.X₂.1 _ _ _ _ _ hξ
    refine ⟨V, leOfHom hVU, hpV, S.X₁.1.map hVW.op w, ?_⟩
    have hnat := ConcreteCategory.congr_hom (S.f.1.naturality hVW.op) w
    simp only [ConcreteCategory.comp_apply] at hnat
    exact hnat.trans heq
  choose Vp hVpU hpVp wp hwp using hloc
  have hcov : U ≤ iSup Vp := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hpVp ⟨x, hx⟩⟩
  have hcompat : TopCat.Presheaf.IsCompatible S.X₁.1 Vp wp := by
    intro p q
    apply hf_inj (Vp p ⊓ Vp q)
    have h1 := ConcreteCategory.congr_hom (S.f.1.naturality ((Vp p).infLELeft (Vp q)).op) (wp p)
    have h2 := ConcreteCategory.congr_hom (S.f.1.naturality ((Vp p).infLERight (Vp q)).op) (wp q)
    simp only [ConcreteCategory.comp_apply] at h1 h2
    rw [h1, h2, hwp p, hwp q, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  obtain ⟨w, hw, _⟩ := S.X₁.existsUnique_gluing' Vp U (fun p ↦ homOfLE (hVpU p)) hcov wp hcompat
  refine ⟨w, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext S.X₂.2
  intro p hp
  refine ⟨Vp ⟨p, hp⟩, hVpU ⟨p, hp⟩, hpVp ⟨p, hp⟩, ?_⟩
  have hnat := ConcreteCategory.congr_hom (S.f.1.naturality (homOfLE (hVpU ⟨p, hp⟩)).op) w
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [← hnat, hw ⟨p, hp⟩, hwp ⟨p, hp⟩]

/-- In a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0` of abelian sheaves, `S.g` is locally
surjective on sections. -/
theorem shortExact_local_lift {X : TopCat.{u}}
    {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hS : S.ShortExact) (U : Opens X)
    (s : S.X₃.1.obj (op U)) (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (hVU : V ≤ U), x ∈ V ∧
      ∃ t : S.X₂.1.obj (op V), S.g.1.app (op V) t = S.X₃.1.map (homOfLE hVU).op s := by
  have hstalk : (S.map (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS.exact x
    · have := hS.mono_f
      exact Functor.map_mono (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) S.f
    · have := hS.epi_g
      exact Functor.map_epi (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) S.g
  have hsurj : Function.Surjective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map S.g.1).hom :=
    (AddCommGrpCat.epi_iff_surjective _).mp hstalk.epi_g
  obtain ⟨ξ, hξ⟩ := hsurj (TopCat.Presheaf.germ S.X₃.1 U x hx s)
  obtain ⟨W, hxW, w, rfl⟩ := TopCat.Presheaf.exists_germ_eq (F := S.X₂.1) (x := x) ξ
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hξ
  obtain ⟨V, hxV, hVW, hVU, heq⟩ := TopCat.Presheaf.germ_eq S.X₃.1 _ _ _ _ _ hξ
  refine ⟨V, leOfHom hVU, hxV, S.X₂.1.map hVW.op w, ?_⟩
  have hnat := ConcreteCategory.congr_hom (S.g.1.naturality hVW.op) w
  simp only [ConcreteCategory.comp_apply] at hnat
  exact hnat.trans heq

/-- Gluing two sections on open sets `W₁, W₂` that agree on `W₁ ⊓ W₂` in an abelian sheaf. -/
theorem exists_glue_two {X : TopCat.{u}} (F : X.Sheaf AddCommGrpCat.{u})
    (W₁ W₂ : Opens X) (s₁ : F.1.obj (op W₁)) (s₂ : F.1.obj (op W₂))
    (hagree : F.1.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op s₁ =
      F.1.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op s₂) :
    ∃ t : F.1.obj (op (W₁ ⊔ W₂)),
      F.1.map (homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂)).op t = s₁ ∧
      F.1.map (homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂)).op t = s₂ := by
  let U : Bool → Opens X := fun b ↦ if b then W₁ else W₂
  let sf : ∀ b : Bool, F.1.obj (op (U b)) := fun b ↦
    match b with
    | true => s₁
    | false => s₂
  have hcov : W₁ ⊔ W₂ ≤ iSup U := by
    intro x hx
    rw [Opens.mem_iSup]
    rcases hx with hx1 | hx2
    · exact ⟨true, hx1⟩
    · exact ⟨false, hx2⟩
  have hcompat : TopCat.Presheaf.IsCompatible F.1 U sf := by
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · rfl
    · change F.1.map (homOfLE (inf_le_left : W₂ ⊓ W₁ ≤ W₂)).op s₂ =
        F.1.map (homOfLE (inf_le_right : W₂ ⊓ W₁ ≤ W₁)).op s₁
      have h := congrArg (F.1.map (homOfLE (le_of_eq (inf_comm W₂ W₁) : W₂ ⊓ W₁ ≤ W₁ ⊓ W₂)).op) hagree.symm
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h
      exact h
    · exact hagree
    · rfl
  obtain ⟨t, ht, _⟩ := F.existsUnique_gluing' U (W₁ ⊔ W₂)
    (fun b ↦ match b with | true => homOfLE le_sup_left | false => homOfLE le_sup_right)
    hcov sf hcompat
  exact ⟨t, ht true, ht false⟩

/-- Core finite-gluing lemma for soft sheaves on a compact Hausdorff space: if `S.X₁` is soft,
then any section of `S.X₃` over an open neighborhood `U` of a closed subset `C ⊆ X` lifts to a
section of `S.X₂` over some open neighborhood `W ≤ U` of `C`. -/
theorem isSoft_lift_closed_of_shortExact {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hS : S.ShortExact) (h1 : IsSoft S.X₁)
    {C : Set X} (hC : IsClosed C) (U : Opens X) (hCU : C ⊆ (U : Set X))
    (s : S.X₃.1.obj (op U)) :
    ∃ (W : Opens X) (hWU : W ≤ U), C ⊆ (W : Set X) ∧
      ∃ t : S.X₂.1.obj (op W), S.g.1.app (op W) t = S.X₃.1.map (homOfLE hWU).op s := by
  classical
  have hloc : ∀ x : C, ∃ (V : Opens X) (hVU : V ≤ U), (x : X) ∈ V ∧
      ∃ t : S.X₂.1.obj (op V), S.g.1.app (op V) t = S.X₃.1.map (homOfLE hVU).op s :=
    fun x ↦ shortExact_local_lift hS U s x.1 (hCU x.2)
  choose Vx hVxU hxVx tx htx using hloc
  have hcovC : C ⊆ ⋃ x : C, (Vx x : Set X) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxVx ⟨x, hx⟩⟩
  obtain ⟨Ffin, hFfin⟩ := hC.isCompact.elim_finite_subcover (fun x : C ↦ (Vx x : Set X))
    (fun x ↦ (Vx x).2) hcovC
  let m : ℕ := Ffin.card
  let e : Ffin ≃ Fin m := Ffin.equivFin
  let Ui : Fin m → Opens X := fun i ↦ Vx (e.symm i).1
  have hUiU : ∀ i : Fin m, Ui i ≤ U := fun i ↦ hVxU (e.symm i).1
  let ti : ∀ i : Fin m, S.X₂.1.obj (op (Ui i)) := fun i ↦ tx (e.symm i).1
  have hti : ∀ i : Fin m, S.g.1.app (op (Ui i)) (ti i) = S.X₃.1.map (homOfLE (hUiU i)).op s :=
    fun i ↦ htx (e.symm i).1
  have hcovFin : C ⊆ ⋃ i : Fin m, (Ui i : Set X) := by
    intro x hx
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hFfin hx)
    refine Set.mem_iUnion.mpr ⟨e ⟨y, hyF⟩, ?_⟩
    simpa [Ui] using hxy
  obtain ⟨Vi, hCsubVi, hViOpen, hViClos⟩ := exists_subset_iUnion_closure_subset hC
    (fun i : Fin m ↦ (Ui i).2) (fun _ _ ↦ Set.toFinite _) hcovFin
  -- Inductively glue lifts over `K k = ⋃_{j < k} closure (Vi j)`.
  have hstep : ∀ k : ℕ, k ≤ m →
      ∃ (Wk : Opens X) (hWkU : Wk ≤ U),
        (⋃ (j : Fin m) (_ : j.1 < k), closure (Vi j)) ⊆ (Wk : Set X) ∧
        ∃ tk : S.X₂.1.obj (op Wk), S.g.1.app (op Wk) tk = S.X₃.1.map (homOfLE hWkU).op s := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⊥, bot_le, by simp, 0, ?_⟩
      have hz : ∀ a : S.X₃.1.obj (op ⊥), a = 0 := fun a ↦ by
        have := ConcreteCategory.congr_hom (S.X₃.isTerminalOfEmpty.isZero.eq_of_tgt (𝟙 _) 0) a
        simpa using this
      exact (hz _).trans (hz _).symm
    | succ k ih =>
      intro hkm
      obtain ⟨Wk, hWkU, hKk, tk, htk⟩ := ih (Nat.le_of_succ_le hkm)
      let i : Fin m := ⟨k, hkm⟩
      let Kk : Set X := ⋃ (j : Fin m) (_ : j.1 < k), closure (Vi j)
      have hKkClosed : IsClosed Kk := by
        have h : IsClosed (⋃ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), closure (Vi j)) :=
          isClosed_biUnion_finset (fun _ _ ↦ isClosed_closure)
        convert h using 1
        ext x
        simp [Kk]
      let Wint : Opens X := Wk ⊓ Ui i
      let diff : S.X₂.1.obj (op Wint) :=
        S.X₂.1.map (homOfLE inf_le_left).op tk - S.X₂.1.map (homOfLE inf_le_right).op (ti i)
      have hdiff0 : S.g.1.app (op Wint) diff = 0 := by
        rw [map_sub]
        have hL : S.g.1.app (op Wint) (S.X₂.1.map (homOfLE (inf_le_left : Wint ≤ Wk)).op tk) =
            S.X₃.1.map (homOfLE ((inf_le_left : Wint ≤ Wk).trans hWkU)).op s := by
          have hn := ConcreteCategory.congr_hom (S.g.1.naturality (homOfLE (inf_le_left : Wint ≤ Wk)).op) tk
          simp only [ConcreteCategory.comp_apply] at hn
          rw [hn, htk, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
        have hR : S.g.1.app (op Wint) (S.X₂.1.map (homOfLE (inf_le_right : Wint ≤ Ui i)).op (ti i)) =
            S.X₃.1.map (homOfLE ((inf_le_right : Wint ≤ Ui i).trans (hUiU i))).op s := by
          have hn := ConcreteCategory.congr_hom (S.g.1.naturality (homOfLE (inf_le_right : Wint ≤ Ui i)).op) (ti i)
          simp only [ConcreteCategory.comp_apply] at hn
          rw [hn, hti i, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
        rw [hL, hR, sub_self]
      obtain ⟨r, hr⟩ := shortExact_section_exact hS Wint diff hdiff0
      let D : Set X := Kk ∩ closure (Vi i)
      have hDClosed : IsClosed D := hKkClosed.inter isClosed_closure
      have hDWint : D ⊆ (Wint : Set X) := fun x hx ↦ ⟨hKk hx.1, hViClos i hx.2⟩
      obtain ⟨O, hOWint, hDO, rGlob, hrGlob⟩ := h1 D hDClosed Wint hDWint r
      let ti' : S.X₂.1.obj (op (Ui i)) :=
        ti i + S.f.1.app (op (Ui i)) (S.X₁.1.map (homOfLE le_top).op rGlob)
      have hti' : S.g.1.app (op (Ui i)) ti' = S.X₃.1.map (homOfLE (hUiU i)).op s := by
        rw [map_add, hti i]
        have hfg : S.g.1.app (op (Ui i)) (S.f.1.app (op (Ui i))
            (S.X₁.1.map (homOfLE (le_top : Ui i ≤ ⊤)).op rGlob)) = 0 := by
          rw [← ConcreteCategory.comp_apply]
          change (S.f ≫ S.g).1.app (op (Ui i)) (S.X₁.1.map (homOfLE (le_top : Ui i ≤ ⊤)).op rGlob) = 0
          rw [S.zero]
          rfl
        rw [hfg, add_zero]
      have hOWk : O ≤ Wk := hOWint.trans inf_le_left
      have hOUi : O ≤ Ui i := hOWint.trans inf_le_right
      have hagreeO : S.X₂.1.map (homOfLE hOWk).op tk = S.X₂.1.map (homOfLE hOUi).op ti' := by
        have h1 : S.X₂.1.map (homOfLE hOWint).op diff =
            S.X₂.1.map (homOfLE hOWk).op tk - S.X₂.1.map (homOfLE hOUi).op (ti i) := by
          rw [map_sub, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
            ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
        have h2 : S.X₂.1.map (homOfLE hOUi).op ti' =
            S.X₂.1.map (homOfLE hOUi).op (ti i) + S.X₂.1.map (homOfLE hOWint).op diff := by
          rw [map_add]
          congr 1
          have hn1 := ConcreteCategory.congr_hom (S.f.1.naturality (homOfLE hOUi).op)
            (S.X₁.1.map (homOfLE (le_top : Ui i ≤ ⊤)).op rGlob)
          have hn2 := ConcreteCategory.congr_hom (S.f.1.naturality (homOfLE hOWint).op) r
          simp only [ConcreteCategory.comp_apply] at hn1 hn2
          rw [← hn1, ← hr, ← hn2]
          congr 1
          rw [← hrGlob, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
        rw [h2, h1, add_sub_cancel]
      -- Separate the disjoint closed sets `Kk \ O` and `closure (Vi i) \ O` using normality.
      have hdisj : Disjoint (Kk \ (O : Set X)) (closure (Vi i) \ (O : Set X)) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ hx1.2 (hDO ⟨hx1.1, hx2.1⟩)
      obtain ⟨A, B, hAopen, hBopen, hKkA, hViB, hAB⟩ :=
        normal_separation (hKkClosed.sdiff O.2) (isClosed_closure.sdiff O.2) hdisj
      let W1 : Opens X := (Wk ⊓ ⟨A, hAopen⟩) ⊔ O
      let W2 : Opens X := (Ui i ⊓ ⟨B, hBopen⟩) ⊔ O
      have hW1le : W1 ≤ Wk := sup_le inf_le_left hOWk
      have hW2le : W2 ≤ Ui i := sup_le inf_le_left hOUi
      have hW12 : W1 ⊓ W2 = O := by
        apply le_antisymm
        · intro x ⟨hx1, hx2⟩
          rcases hx1 with ⟨_, hxA⟩ | hxO
          · rcases hx2 with ⟨_, hxB⟩ | hxO
            · exact (Set.disjoint_left.mp hAB hxA hxB).elim
            · exact hxO
          · exact hxO
        · exact le_inf le_sup_right le_sup_right
      have hagree12 : S.X₂.1.map (homOfLE (inf_le_left : W1 ⊓ W2 ≤ W1)).op
            (S.X₂.1.map (homOfLE hW1le).op tk) =
          S.X₂.1.map (homOfLE (inf_le_right : W1 ⊓ W2 ≤ W2)).op
            (S.X₂.1.map (homOfLE hW2le).op ti') := by
        have hL : S.X₂.1.map (homOfLE (inf_le_left : W1 ⊓ W2 ≤ W1)).op
              (S.X₂.1.map (homOfLE hW1le).op tk) =
            S.X₂.1.map (homOfLE hW12.le).op (S.X₂.1.map (homOfLE hOWk).op tk) := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
            ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
        have hR : S.X₂.1.map (homOfLE (inf_le_right : W1 ⊓ W2 ≤ W2)).op
              (S.X₂.1.map (homOfLE hW2le).op ti') =
            S.X₂.1.map (homOfLE hW12.le).op (S.X₂.1.map (homOfLE hOUi).op ti') := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
            ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
        rw [hL, hR, hagreeO]
      obtain ⟨tnew, ht1, ht2⟩ := exists_glue_two S.X₂ W1 W2
        (S.X₂.1.map (homOfLE hW1le).op tk) (S.X₂.1.map (homOfLE hW2le).op ti') hagree12
      refine ⟨W1 ⊔ W2, sup_le (hW1le.trans hWkU) (hW2le.trans (hUiU i)), ?_, tnew, ?_⟩
      · intro x hx
        obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
        by_cases hjk : j.1 < k
        · left
          by_cases hxO : x ∈ O
          · exact Or.inr hxO
          · exact Or.inl ⟨hKk (Set.mem_iUnion₂.mpr ⟨j, hjk, hxj⟩),
              hKkA ⟨Set.mem_iUnion₂.mpr ⟨j, hjk, hxj⟩, hxO⟩⟩
        · have hji : j = i := Fin.ext (show j.1 = k by omega)
          subst hji
          right
          by_cases hxO : x ∈ O
          · exact Or.inr hxO
          · exact Or.inl ⟨hViClos i hxj, hViB ⟨hxj, hxO⟩⟩
      · apply TopCat.Presheaf.IsSheaf.section_ext S.X₃.2
        intro x hx
        rcases hx with hx1 | hx2
        · refine ⟨W1, le_sup_left, hx1, ?_⟩
          have hn := ConcreteCategory.congr_hom (S.g.1.naturality (homOfLE (le_sup_left : W1 ≤ W1 ⊔ W2)).op) tnew
          have hn2 := ConcreteCategory.congr_hom (S.g.1.naturality (homOfLE hW1le).op) tk
          simp only [ConcreteCategory.comp_apply] at hn hn2
          rw [← hn, ht1, hn2, htk, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
            ← ConcreteCategory.comp_apply, ← Functor.map_comp]
          rfl
        · refine ⟨W2, le_sup_right, hx2, ?_⟩
          have hn := ConcreteCategory.congr_hom (S.g.1.naturality (homOfLE (le_sup_right : W2 ≤ W1 ⊔ W2)).op) tnew
          have hn2 := ConcreteCategory.congr_hom (S.g.1.naturality (homOfLE hW2le).op) ti'
          simp only [ConcreteCategory.comp_apply] at hn hn2
          rw [← hn, ht2, hn2, hti', ← ConcreteCategory.comp_apply, ← Functor.map_comp,
            ← ConcreteCategory.comp_apply, ← Functor.map_comp]
          rfl
  obtain ⟨W, hWU, hKm, t, ht⟩ := hstep m le_rfl
  refine ⟨W, hWU, ?_, t, ht⟩
  intro x hx
  obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hCsubVi hx)
  exact hKm (Set.mem_iUnion₂.mpr ⟨j, j.2, subset_closure hxj⟩)

/-- For a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0` on a compact Hausdorff space with
`S.X₁` soft, the map on global sections `S.X₂(⊤) → S.X₃(⊤)` is surjective (`Epi`). -/
theorem isSoft_epi_of_shortExact {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hS : S.ShortExact) (h1 : IsSoft S.X₁) :
    Epi (S.g.1.app (op (⊤ : Opens X))) := by
  rw [AddCommGrpCat.epi_iff_surjective]
  intro s
  obtain ⟨W, _, hWuniv, t, ht⟩ :=
    isSoft_lift_closed_of_shortExact hS h1 isClosed_univ ⊤ (fun _ _ ↦ trivial) s
  have hWtop : W = ⊤ := Opens.ext (Set.eq_univ_of_univ_subset hWuniv)
  subst hWtop
  exact ⟨t, by simpa using ht⟩

/-- In a short exact sequence on a compact Hausdorff space, if the first two sheaves are soft,
then the third sheaf is also soft. -/
theorem isSoft_of_shortExact_of_isSoft₁₂ {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hS : S.ShortExact)
    (h1 : IsSoft S.X₁) (h2 : IsSoft S.X₂) : IsSoft S.X₃ := by
  intro C hC U hCU s
  obtain ⟨W, hWU, hCW, t, ht⟩ := isSoft_lift_closed_of_shortExact hS h1 hC U hCU s
  obtain ⟨W', hW'W, hCW', tGlob, htGlob⟩ := h2 C hC W hCW t
  refine ⟨W', hW'W.trans hWU, hCW', S.g.1.app (op ⊤) tGlob, ?_⟩
  have hn1 := ConcreteCategory.congr_hom (S.g.1.naturality (homOfLE (le_top : W' ≤ ⊤)).op) tGlob
  have hn2 := ConcreteCategory.congr_hom (S.g.1.naturality (homOfLE hW'W).op) t
  simp only [ConcreteCategory.comp_apply] at hn1 hn2
  rw [← hn1, htGlob, hn2, ht, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Every soft sheaf of abelian groups on a compact Hausdorff space is acyclic in all positive
cohomological degrees. -/
theorem isSoft_acyclic {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    (F : X.Sheaf AddCommGrpCat.{u}) (hF : IsSoft F) (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H F (n + 1)) := by
  induction n generalizing F with
  | zero =>
    let S := ShortComplex.mk (Injective.ι F) _ (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel S.f }
    let : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    apply _root_.subsingleton_of_forall_eq 0
    intro a
    have ha : CategoryTheory.Sheaf.H.map S.f 1 a = 0 := Subsingleton.elim _ _
    obtain ⟨b, hb⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁ hS a ha (n₀ := 0) rfl
    have epiG : Epi (S.g.hom.app (op (⊤ : Opens X))) := isSoft_epi_of_shortExact hS hF
    let terminal : IsTerminal (⊤ : Opens X) := Limits.isTerminalTop
    obtain ⟨s, hs⟩ := (AddCommGrpCat.epi_iff_surjective _).mp epiG
      (CategoryTheory.Sheaf.H.equiv₀ S.X₃ terminal b)
    let a₀ := (CategoryTheory.Sheaf.H.equiv₀ S.X₂ terminal).symm s
    have hab : CategoryTheory.Sheaf.H.map S.g 0 a₀ = b := by
      apply (CategoryTheory.Sheaf.H.equiv₀ S.X₃ terminal).injective
      rw [← CategoryTheory.Sheaf.H.equiv₀_naturality]
      simpa [a₀] using hs
    rw [← hb, ← hab]
    exact Function.Exact.apply_apply_eq_zero
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (CategoryTheory.Sheaf.H.longSequence_exact₃' hS 0 1 rfl)) a₀
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι F) _ (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel S.f }
    let : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    let : TopCat.Sheaf.IsFlasque S.X₂ := abelianInjective_isFlasque _
    have hSoft2 : IsSoft S.X₂ := isSoft_of_isFlasque S.X₂
    have hSoft3 : IsSoft S.X₃ := isSoft_of_shortExact_of_isSoft₁₂ hS hF hSoft2
    have : Subsingleton (CategoryTheory.Sheaf.H S.X₃ (n + 1)) := ih S.X₃ hSoft3
    apply _root_.subsingleton_of_forall_eq 0
    intro a
    have ha : CategoryTheory.Sheaf.H.map S.f (n + 1 + 1) a = 0 := Subsingleton.elim _ _
    obtain ⟨b, hb⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁ hS a ha (n₀ := n + 1) rfl
    rw [← hb, show b = 0 from Subsingleton.elim _ _, map_zero]

end CompactSoftSheaves

/-! ### Section 2D: Pullback on sheaf cohomology, Godement lifting, and closed-set tautness -/

section PullbackCohomologyAndTautness

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopCat
open HigherToposTheory.FlasqueCohomology

/-- Canonical isomorphism `ℤ_Y ≅ f⁻¹ ℤ_X` for any continuous map `f : Y ⟶ X`. -/
def constantPullbackIso {Y X : TopCat.{u}} (f : Y ⟶ X) :
    (constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift ℤ)) ≅
      (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift ℤ))) := by
  let adjY := constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat.{u}
    (Limits.isTerminalTop (α := Opens Y))
  let adjX := constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
    (Limits.isTerminalTop (α := Opens X))
  let adjf := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  let cX := (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift ℤ))
  let cY := (constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift ℤ))
  let hom : cY ⟶ (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj cX :=
    (adjY.homEquiv _ _).symm (adjX.homEquiv _ _ (adjf.unit.app cX))
  let inv : (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj cX ⟶ cY :=
    (adjf.homEquiv _ _).symm (constantCoefficientPushforwardMap f)
  refine ⟨hom, inv, ?_, ?_⟩
  · apply (adjY.homEquiv _ _).injective
    rw [adjY.homEquiv_naturality_right]
    have hhom : adjY.homEquiv _ _ hom = adjX.homEquiv _ _ (adjf.unit.app cX) :=
      Equiv.apply_symm_apply _ _
    have hinv : adjf.unit.app cX ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map inv =
        constantCoefficientPushforwardMap f :=
      (adjf.homEquiv _ _).apply_symm_apply _
    have h1 := adjX.homEquiv_naturality_right (adjf.unit.app cX)
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map inv)
    rw [hinv] at h1
    have h2 : adjX.homEquiv _ _ (constantCoefficientPushforwardMap f) = adjY.homEquiv _ _ (𝟙 cY) :=
      Equiv.apply_symm_apply _ _
    rw [h2] at h1
    ext z
    have hz1 := ConcreteCategory.congr_hom hhom z
    have hz2 := ConcreteCategory.congr_hom h1 z
    exact (congrArg (inv.1.app (op ⊤)) hz1).trans hz2.symm
  · apply (adjf.homEquiv _ _).injective
    rw [adjf.homEquiv_naturality_right]
    apply (adjX.homEquiv _ _).injective
    rw [adjX.homEquiv_naturality_right]
    have hinv : adjf.homEquiv _ _ inv = constantCoefficientPushforwardMap f :=
      Equiv.apply_symm_apply _ _
    rw [hinv]
    have hc : adjX.homEquiv _ _ (constantCoefficientPushforwardMap f) =
        adjY.homEquiv _ _ (𝟙 cY) := Equiv.apply_symm_apply _ _
    have h3 : adjY.homEquiv _ _ (𝟙 cY ≫ hom) = adjY.homEquiv _ _ (𝟙 cY) ≫ hom.1.app (op ⊤) :=
      adjY.homEquiv_naturality_right _ _
    rw [Category.id_comp] at h3
    have h4 : adjY.homEquiv _ _ hom = adjX.homEquiv _ _ (adjf.unit.app cX) :=
      Equiv.apply_symm_apply _ _
    have h5 : adjf.homEquiv _ _ (𝟙 ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj cX)) =
        adjf.unit.app cX := by
      rw [adjf.homEquiv_unit]
      simp
    rw [h5]
    ext z
    have hzc := ConcreteCategory.congr_hom hc z
    have hz3 := ConcreteCategory.congr_hom h3 z
    have hz4 := ConcreteCategory.congr_hom h4 z
    exact ((congrArg (hom.1.app (op ⊤)) hzc).trans hz3.symm).trans hz4

/-- Pullback homomorphism on sheaf cohomology `f^* : H^n(X, F) →+ H^n(Y, f⁻¹ F)` induced by
any continuous map `f : Y ⟶ X`. -/
def pullbackCohomology {Y X : TopCat.{u}} (f : Y ⟶ X) (F : X.Sheaf AddCommGrpCat.{u}) (n : ℕ) :
    CategoryTheory.Sheaf.H F n →+
      CategoryTheory.Sheaf.H ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F) n :=
  extComparison (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) (constantPullbackIso f).hom F n

theorem pullbackCohomology_natural {Y X : TopCat.{u}} (f : Y ⟶ X)
    {F G : X.Sheaf AddCommGrpCat.{u}} (α : F ⟶ G) (n : ℕ) (x : CategoryTheory.Sheaf.H F n) :
    pullbackCohomology f G n (CategoryTheory.Sheaf.H.map α n x) =
      CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).map α) n
        (pullbackCohomology f F n x) := by
  change extComparison (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) (constantPullbackIso f).hom G n
      (x.comp (Ext.mk₀ α) (add_zero n)) =
    (extComparison (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) (constantPullbackIso f).hom F n x).comp
      (Ext.mk₀ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).map α)) (add_zero n)
  rw [extComparison_comp, Ext.mapExactFunctor_mk₀]

theorem pullbackCohomology_delta {Y X : TopCat.{u}} (f : Y ⟶ X)
    {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hS : S.ShortExact) (n : ℕ)
    (x : CategoryTheory.Sheaf.H S.X₃ n) :
    pullbackCohomology f S.X₁ (n + 1) (CategoryTheory.Sheaf.H.δ hS n (n + 1) rfl x) =
      CategoryTheory.Sheaf.H.δ (hS.map_of_exact (TopCat.Sheaf.pullback AddCommGrpCat.{u} f))
        n (n + 1) rfl (pullbackCohomology f S.X₃ n x) := by
  change extComparison (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) (constantPullbackIso f).hom
      S.X₁ (n + 1) (x.comp hS.extClass rfl) =
    (extComparison (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) (constantPullbackIso f).hom
      S.X₃ n x).comp (hS.map_of_exact (TopCat.Sheaf.pullback AddCommGrpCat.{u} f)).extClass rfl
  rw [extComparison_comp, Ext.mapExactFunctor_extClass]

/-- In degree `0`, `pullbackCohomology f F 0` agrees under `H.equiv₀` with the pullback-pushforward
adjunction unit `η_F(⊤) : F(⊤) ⟶ (f⁻¹ F)(⊤)`. -/
theorem pullbackCohomology_zero_equiv {Y X : TopCat.{u}} (f : Y ⟶ X)
    (F : X.Sheaf AddCommGrpCat.{u}) (x : CategoryTheory.Sheaf.H F 0) :
    CategoryTheory.Sheaf.H.equiv₀ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F)
        (Limits.isTerminalTop (α := Opens Y)) (pullbackCohomology f F 0 x) =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F).1.app (op ⊤)
        (CategoryTheory.Sheaf.H.equiv₀ F (Limits.isTerminalTop (α := Opens X)) x) := by
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ F).surjective x
  rw [pullbackCohomology, extComparison_mk₀]
  let adjY := constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat.{u}
    (Limits.isTerminalTop (α := Opens Y))
  let adjX := constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
    (Limits.isTerminalTop (α := Opens X))
  let adjf := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  have hEq : ∀ {Z : TopCat.{u}} (G : Z.Sheaf AddCommGrpCat.{u})
      (h : (constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift ℤ)) ⟶ G),
      CategoryTheory.Sheaf.H.equiv₀ G (Limits.isTerminalTop (α := Opens Z)) (Ext.mk₀ h) =
        ((constantSheafAdj (Opens.grothendieckTopology Z) AddCommGrpCat.{u}
          (Limits.isTerminalTop (α := Opens Z))).homEquiv _ G h) (ULift.up 1) := by
    intro Z G h
    simp only [CategoryTheory.Sheaf.H.equiv₀, AddEquiv.trans_apply]
    have h0 : Ext.addEquiv₀ (Ext.mk₀ h) = h := by
      apply (Ext.mk₀_bijective _ G).injective
      simp [Ext.addEquiv₀]
    rw [h0]
    rfl
  rw [hEq, hEq]
  change (adjY.homEquiv _ _ ((constantPullbackIso f).hom ≫
      (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).map g)) (ULift.up 1) =
    (adjf.unit.app F).1.app (op ⊤) ((adjX.homEquiv _ _ g) (ULift.up 1))
  rw [adjY.homEquiv_naturality_right]
  let cX := (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift ℤ))
  have hhom : adjY.homEquiv _ _ (constantPullbackIso f).hom =
      adjX.homEquiv _ _ (adjf.unit.app cX) := Equiv.apply_symm_apply _ _
  have h1 : adjX.homEquiv _ _ (adjf.unit.app cX ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).map g)) =
      adjX.homEquiv _ _ (adjf.unit.app cX) ≫
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).map g).1.app (op ⊤) :=
    adjX.homEquiv_naturality_right _ _
  have hnat : adjf.unit.app cX ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).map g) = g ≫ adjf.unit.app F :=
    (adjf.unit.naturality g).symm
  have h2 : adjX.homEquiv _ _ (g ≫ adjf.unit.app F) =
      adjX.homEquiv _ _ g ≫ (adjf.unit.app F).1.app (op ⊤) :=
    adjX.homEquiv_naturality_right _ _
  have h12 : adjX.homEquiv _ _ (adjf.unit.app cX) ≫
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).map g).1.app (op ⊤) =
      adjX.homEquiv _ _ g ≫ (adjf.unit.app F).1.app (op ⊤) :=
    h1.symm.trans ((congrArg (adjX.homEquiv _ _) hnat).trans h2)
  have hz := ConcreteCategory.congr_hom hhom (ULift.up 1)
  have hz12 := ConcreteCategory.congr_hom h12 (ULift.up 1)
  exact (congrArg (((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).map g).1.app (op ⊤)) hz).trans hz12

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the pullback-pushforward unit `η_F` with `sheafPullbackStalkIso`: taking
the germ at `b` of `η_F(U)(s)` agrees with applying `(sheafPullbackStalkIso f F b).hom` to
`germ_{f b}(s)`. -/
theorem germ_pullbackUnit_eq {Y X : TopCat.{u}} (f : Y ⟶ X) (F : X.Sheaf AddCommGrpCat.{u})
    (U : Opens X) (b : Y) (hb : f b ∈ U) (s : F.1.obj (op U)) :
    TopCat.Presheaf.germ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).1
        ((Opens.map f).obj U) b hb
        (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F).1.app (op U) s) =
      (sheafPullbackStalkIso f F b).hom (TopCat.Presheaf.germ F.1 U (f b) hb s) := by
  let adjf := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  let adjC := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f)
    AddCommGrpCat.{u} (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  let pf : TopCat.Presheaf AddCommGrpCat.{u} Y :=
    (TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj F.1
  have hunit1 : adjf.unit.app F ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map
        ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app F).hom =
      adjC.unit.app F :=
    NatTrans.congr_app (Adjunction.unit_leftAdjointUniq_hom adjf adjC) F
  have hunitC : (adjC.unit.app F).1 =
      (TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F.1 ≫
        (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) pf) :=
    rfl
  have hunit : (adjf.unit.app F).1 =
      (TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F.1 ≫
        (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) pf) ≫
        (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map
          ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app F).inv.1 := by
    have hinv : adjf.unit.app F = adjC.unit.app F ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map
          ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app F).inv := by
      rw [← hunit1, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
    have hinv1 := congrArg (fun α : F ⟶ _ ↦ α.1) hinv
    rw [hinv1]
    change (adjC.unit.app F).1 ≫
      (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map
        ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app F).inv.1 = _
    rw [hunitC, Category.assoc]
  have hgoal : TopCat.Presheaf.germ F.1 U (f b) hb ≫ (sheafPullbackStalkIso f F b).hom =
      (adjf.unit.app F).1.app (op U) ≫
        TopCat.Presheaf.germ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).1
          ((Opens.map f).obj U) b hb := by
    have hstep1 : TopCat.Presheaf.germ F.1 U (f b) hb ≫
        (TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{u} f F.1 b).hom =
        ((TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F.1).app (op U) ≫
          TopCat.Presheaf.germ pf ((Opens.map f).obj U) b hb :=
      TopCat.Presheaf.germ_stalkPullbackHom AddCommGrpCat.{u} f F.1 b U hb
    have hstep2 : TopCat.Presheaf.germ pf ((Opens.map f).obj U) b hb ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} b).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) pf) =
        (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) pf).app (op ((Opens.map f).obj U)) ≫
          TopCat.Presheaf.germ (CategoryTheory.sheafify (Opens.grothendieckTopology Y) pf)
            ((Opens.map f).obj U) b hb :=
      TopCat.Presheaf.stalkFunctor_map_germ (F := pf) ((Opens.map f).obj U) b hb _
    have hstep3 : TopCat.Presheaf.germ (CategoryTheory.sheafify (Opens.grothendieckTopology Y) pf)
          ((Opens.map f).obj U) b hb ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} b).map
          ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app F).inv.1 =
        (((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app F).inv.1).app (op ((Opens.map f).obj U)) ≫
          TopCat.Presheaf.germ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).1
            ((Opens.map f).obj U) b hb :=
      TopCat.Presheaf.stalkFunctor_map_germ
        (F := CategoryTheory.sheafify (Opens.grothendieckTopology Y) pf) ((Opens.map f).obj U) b hb _
    rw [hunit]
    calc TopCat.Presheaf.germ F.1 U (f b) hb ≫ (sheafPullbackStalkIso f F b).hom
        = ((TopCat.Presheaf.germ F.1 U (f b) hb ≫
            (TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{u} f F.1 b).hom) ≫
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} b).map
              (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) pf)) ≫
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} b).map
              ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app F).inv.1 := by
          dsimp only [sheafPullbackStalkIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom]
          simp only [Category.assoc]
          rfl
      _ = ((TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F.1).app (op U) ≫
            ((TopCat.Presheaf.germ pf ((Opens.map f).obj U) b hb ≫
              (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} b).map
                (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) pf)) ≫
              (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} b).map
                ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app F).inv.1) := by
          rw [hstep1]; simp only [Category.assoc]
      _ = ((TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F.1).app (op U) ≫
            ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y) pf).app (op ((Opens.map f).obj U)) ≫
              (TopCat.Presheaf.germ (CategoryTheory.sheafify (Opens.grothendieckTopology Y) pf)
                ((Opens.map f).obj U) b hb ≫
                (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} b).map
                  ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).app F).inv.1)) := by
          rw [hstep2]; simp only [Category.assoc]
      _ = _ := by
          rw [hstep3]
          rfl
  exact (ConcreteCategory.congr_hom hgoal s).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Godement II.3.3.1 (closed-subset section lifting)**: For a closed embedding `i : B ⟶ X` into a
compact Hausdorff space `X`, any abelian sheaf `F` on `X`, any closed subset `C ⊆ B`, and any
section `t ∈ (i⁻¹ F)(U)` on an open `U ⊇ C`, there exists an open `W ⊆ X` with `i '' C ⊆ W` and
`i⁻¹ W ⊆ U` and a section `s ∈ F(W)` whose pullback under `η_F` agrees with `t|_{i⁻¹ W}`. -/
theorem exists_open_lift_of_closedPullback_subset {B X : TopCat.{u}} [CompactSpace X] [T2Space X]
    {i : B ⟶ X} (hi : Topology.IsClosedEmbedding i) (F : X.Sheaf AddCommGrpCat.{u})
    {C : Set B} (hC : IsClosed C) {U : Opens B} (hCU : C ⊆ (U : Set B))
    (t : ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1.obj (op U)) :
    ∃ (W : Opens X) (_hW : i '' C ⊆ (W : Set X)) (hWU : (Opens.map i).obj W ≤ U)
      (s : F.1.obj (op W)),
      ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app F).1.app (op W) s =
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1.map (homOfLE hWU).op t := by
  classical
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i
  have hClosedC : IsClosed (i '' C) := hi.isClosedMap C hC
  have hloc : ∀ c : C, ∃ (O : Opens X) (hcO : i c.1 ∈ O) (hOU : (Opens.map i).obj O ≤ U)
      (s : F.1.obj (op O)),
      (adj.unit.app F).1.app (op O) s =
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1.map (homOfLE hOU).op t := by
    intro c
    let ξ : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.1 (i c.1) :=
      (sheafPullbackStalkIso i F c.1).inv
        (TopCat.Presheaf.germ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1 U c.1
          (hCU c.2) t)
    obtain ⟨U₀, hcU₀, s₀, hs₀⟩ := TopCat.Presheaf.exists_germ_eq (F := F.1) (x := i c.1) ξ
    have hgerm : TopCat.Presheaf.germ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1
          ((Opens.map i).obj U₀) c.1 hcU₀ ((adj.unit.app F).1.app (op U₀) s₀) =
        TopCat.Presheaf.germ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1 U c.1
          (hCU c.2) t := by
      rw [germ_pullbackUnit_eq i F U₀ c.1 hcU₀ s₀, hs₀]
      simp [ξ]
    obtain ⟨V, hcV, hVU₀, hVU, heq⟩ := TopCat.Presheaf.germ_eq
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1 _ _ _ _ _ hgerm
    obtain ⟨O₀, hO₀open, hO₀V⟩ := hi.isInducing.isOpen_iff.mp V.2
    let O : Opens X := ⟨U₀.1 ∩ O₀, U₀.2.inter hO₀open⟩
    have hcO₀ : i c.1 ∈ O₀ := by
      change c.1 ∈ i ⁻¹' O₀; rw [hO₀V]; exact hcV
    have hcO : i c.1 ∈ O := ⟨hcU₀, hcO₀⟩
    have hOU₀ : O ≤ U₀ := Set.inter_subset_left
    have hpreOV : (Opens.map i).obj O ≤ V := by
      intro d hd; have : d ∈ i ⁻¹' O₀ := hd.2; rwa [hO₀V] at this
    have hOU : (Opens.map i).obj O ≤ U := hpreOV.trans (leOfHom hVU)
    refine ⟨O, hcO, hOU, F.1.map (homOfLE hOU₀).op s₀, ?_⟩
    have hnat := ConcreteCategory.congr_hom ((adj.unit.app F).1.naturality (homOfLE hOU₀).op) s₀
    simp only [ConcreteCategory.comp_apply, Functor.id_obj, Functor.comp_obj] at hnat
    refine hnat.trans ?_
    have h1 : ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1.map
          ((Opens.map i).map (homOfLE hOU₀)).op ((adj.unit.app F).1.app (op U₀) s₀) =
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1.map (homOfLE hpreOV).op
          (((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1.map hVU₀.op
            ((adj.unit.app F).1.app (op U₀) s₀)) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    exact h1.trans (by rw [heq, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl)
  choose Oc hcOc hOcU sc hsc using hloc
  have hcov : i '' C ⊆ ⋃ c : C, (Oc c : Set X) := by
    rintro _ ⟨c, hc, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hcOc ⟨c, hc⟩⟩
  obtain ⟨Ffin, hFfin⟩ := hClosedC.isCompact.elim_finite_subcover
    (fun c : C ↦ (Oc c : Set X)) (fun c ↦ (Oc c).2) hcov
  let m : ℕ := Ffin.card
  let e : Ffin ≃ Fin m := Ffin.equivFin
  let Oj : Fin m → Opens X := fun j ↦ Oc (e.symm j).1
  let hOjU : ∀ j : Fin m, (Opens.map i).obj (Oj j) ≤ U := fun j ↦ hOcU (e.symm j).1
  let sj : ∀ j : Fin m, F.1.obj (op (Oj j)) := fun j ↦ sc (e.symm j).1
  have hsj : ∀ j : Fin m, (adj.unit.app F).1.app (op (Oj j)) (sj j) =
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1.map (homOfLE (hOjU j)).op t :=
    fun j ↦ hsc (e.symm j).1
  have hcovFin : i '' C ⊆ ⋃ j : Fin m, (Oj j : Set X) := by
    intro x hx
    obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp (hFfin hx)
    exact Set.mem_iUnion.mpr ⟨e ⟨c, hcF⟩, by simpa [Oj] using hxc⟩
  obtain ⟨Vj, hSubVj, hVjOpen, hVjClos⟩ := exists_subset_iUnion_closure_subset hClosedC
    (fun j : Fin m ↦ (Oj j).2) (fun _ _ ↦ Set.toFinite _) hcovFin
  let Wset : Set X := {y ∈ ⋃ j : Fin m, Vj j |
    ∀ (j k : Fin m) (hj : y ∈ closure (Vj j)) (hk : y ∈ closure (Vj k)),
      TopCat.Presheaf.germ F.1 (Oj j) y (hVjClos j hj) (sj j) =
        TopCat.Presheaf.germ F.1 (Oj k) y (hVjClos k hk) (sj k)}
  have hWopen : IsOpen Wset := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyU, hyAgree⟩
    have hpair : ∀ (j k : Fin m), ∃ N : Set X, IsOpen N ∧ y ∈ N ∧
        (∀ z ∈ N, ∀ (hj : z ∈ closure (Vj j)) (hk : z ∈ closure (Vj k)),
          TopCat.Presheaf.germ F.1 (Oj j) z (hVjClos j hj) (sj j) =
            TopCat.Presheaf.germ F.1 (Oj k) z (hVjClos k hk) (sj k)) := by
      intro j k
      by_cases hj : y ∈ closure (Vj j)
      · by_cases hk : y ∈ closure (Vj k)
        · obtain ⟨N, hyN, hNj, hNk, heq⟩ :=
            TopCat.Presheaf.germ_eq F.1 _ _ _ _ _ (hyAgree j k hj hk)
          refine ⟨N.1, N.2, hyN, fun z hzN hzj hzk ↦ ?_⟩
          rw [← TopCat.Presheaf.germ_res_apply F.1 hNj z hzN (sj j),
            ← TopCat.Presheaf.germ_res_apply F.1 hNk z hzN (sj k), heq]
        · exact ⟨(closure (Vj k))ᶜ, isClosed_closure.isOpen_compl, hk,
            fun _ hz _ hzk ↦ (hz hzk).elim⟩
      · exact ⟨(closure (Vj j))ᶜ, isClosed_closure.isOpen_compl, hj,
          fun _ hz hzj _ ↦ (hz hzj).elim⟩
    choose Njk hNjkOpen hyNjk hNjkAgree using hpair
    let N : Set X := (⋃ j : Fin m, Vj j) ∩ ⋂ (j : Fin m) (k : Fin m), Njk j k
    have hNopen : IsOpen N :=
      (isOpen_iUnion hVjOpen).inter
        (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun k ↦ hNjkOpen j k)
    have hyN : y ∈ N := ⟨hyU, Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mpr fun k ↦ hyNjk j k⟩
    refine Filter.mem_of_superset (hNopen.mem_nhds hyN) fun z hz ↦ ⟨hz.1, fun j k hzj hzk ↦ ?_⟩
    exact hNjkAgree j k z (Set.mem_iInter.mp (Set.mem_iInter.mp hz.2 j) k) hzj hzk
  let W : Opens X := ⟨Wset, hWopen⟩
  have hSubW : i '' C ⊆ (W : Set X) := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨hSubVj ⟨c, hc, rfl⟩, fun j k hj hk ↦ ?_⟩
    have hbij : Function.Bijective (sheafPullbackStalkIso i F c).hom :=
      (ConcreteCategory.bijective_of_isIso (sheafPullbackStalkIso i F c).hom)
    apply hbij.1
    rw [← germ_pullbackUnit_eq i F (Oj j) c (hVjClos j hj) (sj j),
      ← germ_pullbackUnit_eq i F (Oj k) c (hVjClos k hk) (sj k),
      hsj j, hsj k,
      TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  have hWU : (Opens.map i).obj W ≤ U := by
    intro b hb
    obtain ⟨j, hbj⟩ := Set.mem_iUnion.mp hb.1
    exact hOjU j (hVjClos j (subset_closure hbj))
  let Uj : Fin m → Opens X := fun j ↦ W ⊓ ⟨Vj j, hVjOpen j⟩
  have hUjOj : ∀ j : Fin m, Uj j ≤ Oj j := fun j _ hx ↦ hVjClos j (subset_closure hx.2)
  have hUjW : ∀ j : Fin m, Uj j ≤ W := fun _ ↦ inf_le_left
  let tj : ∀ j : Fin m, F.1.obj (op (Uj j)) := fun j ↦ F.1.map (homOfLE (hUjOj j)).op (sj j)
  have hcovW : W ≤ iSup Uj := by
    intro y hy
    obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy.1
    exact Opens.mem_iSup.mpr ⟨j, hy, hyj⟩
  have hcompat : TopCat.Presheaf.IsCompatible F.1 Uj tj := by
    intro j k
    apply TopCat.Presheaf.IsSheaf.section_ext F.2
    intro y hy
    have hgerm : TopCat.Presheaf.germ F.1 (Oj j) y (hVjClos j (subset_closure hy.1.2)) (sj j) =
        TopCat.Presheaf.germ F.1 (Oj k) y (hVjClos k (subset_closure hy.2.2)) (sj k) :=
      hy.1.1.2 j k (subset_closure hy.1.2) (subset_closure hy.2.2)
    obtain ⟨M, hyM, hMj, hMk, heq⟩ := TopCat.Presheaf.germ_eq F.1 _ _ _ _ _ hgerm
    refine ⟨(Uj j ⊓ Uj k) ⊓ M, inf_le_left, ⟨hy, hyM⟩, ?_⟩
    have h1 : F.1.map (homOfLE (inf_le_left : (Uj j ⊓ Uj k) ⊓ M ≤ Uj j ⊓ Uj k)).op
          (F.1.map ((Uj j).infLELeft (Uj k)).op (tj j)) =
        F.1.map (homOfLE (inf_le_right : (Uj j ⊓ Uj k) ⊓ M ≤ M)).op (F.1.map hMj.op (sj j)) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    have h2 : F.1.map (homOfLE (inf_le_left : (Uj j ⊓ Uj k) ⊓ M ≤ Uj j ⊓ Uj k)).op
          (F.1.map ((Uj j).infLERight (Uj k)).op (tj k)) =
        F.1.map (homOfLE (inf_le_right : (Uj j ⊓ Uj k) ⊓ M ≤ M)).op (F.1.map hMk.op (sj k)) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    rw [h1, h2, heq]
  obtain ⟨s, hs, _⟩ := F.existsUnique_gluing' Uj W (fun j ↦ homOfLE (hUjW j)) hcovW tj hcompat
  refine ⟨W, hSubW, hWU, s, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).2
  intro b hb
  obtain ⟨j, hbj⟩ := Set.mem_iUnion.mp hb.1
  have hbUj : i b ∈ Uj j := ⟨hb, hbj⟩
  have hgerm : TopCat.Presheaf.germ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1
        ((Opens.map i).obj W) b hb ((adj.unit.app F).1.app (op W) s) =
      TopCat.Presheaf.germ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1
        ((Opens.map i).obj W) b hb
        (((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1.map (homOfLE hWU).op t) := by
    rw [germ_pullbackUnit_eq i F W b hb s,
      ← TopCat.Presheaf.germ_res_apply F.1 (homOfLE (hUjW j)) (i b) hbUj s, hs j,
      TopCat.Presheaf.germ_res_apply F.1 (homOfLE (hUjOj j)) (i b) hbUj (sj j),
      ← germ_pullbackUnit_eq i F (Oj j) b (hUjOj j hbUj) (sj j), hsj j,
      TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  obtain ⟨M, hbM, hMW, _, heq⟩ := TopCat.Presheaf.germ_eq
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1 _ _ _ _ _ hgerm
  exact ⟨M, leOfHom hMW, hbM, heq⟩

/-- **Godement II.3.3.1 (closed-set section lifting)**: For a closed embedding `i : B ⟶ X` into a
compact Hausdorff space `X` and any abelian sheaf `F` on `X`, every global section `t` of `i⁻¹ F`
lifts to a section `s ∈ F(W)` on an open neighborhood `W ⊇ Set.range i`. -/
theorem exists_open_lift_of_closedPullback {B X : TopCat.{u}} [CompactSpace X] [T2Space X]
    {i : B ⟶ X} (hi : Topology.IsClosedEmbedding i) (F : X.Sheaf AddCommGrpCat.{u})
    (t : ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1.obj (op ⊤)) :
    ∃ (W : Opens X), Set.range i ⊆ (W : Set X) ∧ ∃ (s : F.1.obj (op W)),
      ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app F).1.app (op W) s =
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1.map
          (homOfLE (le_top : (Opens.map i).obj W ≤ ⊤)).op t := by
  obtain ⟨W, hW, _, s, hs⟩ := exists_open_lift_of_closedPullback_subset hi F isClosed_univ
    (fun _ _ ↦ True.intro) t
  exact ⟨W, by simpa [Set.image_univ] using hW, s, hs⟩

/-- Closed pullback `i⁻¹` preserves softness on a compact Hausdorff space `X`. -/
theorem isSoft_pullback_of_isClosedEmbedding {B X : TopCat.{u}} [CompactSpace X] [T2Space X]
    {i : B ⟶ X} (hi : Topology.IsClosedEmbedding i) (F : X.Sheaf AddCommGrpCat.{u})
    (hF : IsSoft F) : IsSoft ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i
  intro C hC U hCU t
  obtain ⟨W, hW, hWU, s, hs⟩ := exists_open_lift_of_closedPullback_subset hi F hC hCU t
  obtain ⟨V, hVW, hCV, sExt, hsExt⟩ := hF (i '' C) (hi.isClosedMap C hC) W hW s
  let V' : Opens B := (Opens.map i).obj V
  have hCV' : C ⊆ (V' : Set B) := fun c hc ↦ hCV ⟨c, hc, rfl⟩
  have hV'U : V' ≤ U := le_trans (fun _ hb ↦ hVW hb) hWU
  let tExt : ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1.obj (op ⊤) :=
    (adj.unit.app F).1.app (op ⊤) sExt
  refine ⟨V', hV'U, hCV', tExt, ?_⟩
  have hnat1 := ConcreteCategory.congr_hom
    ((adj.unit.app F).1.naturality (homOfLE (le_top : V ≤ ⊤)).op) sExt
  have hnat2 := ConcreteCategory.congr_hom
    ((adj.unit.app F).1.naturality (homOfLE hVW).op) s
  simp only [ConcreteCategory.comp_apply, Functor.id_obj, Functor.comp_obj] at hnat1 hnat2
  have h1 : ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1.map
      (homOfLE (le_top : V' ≤ ⊤)).op tExt =
      (adj.unit.app F).1.app (op V) (F.1.map (homOfLE (le_top : V ≤ ⊤)).op sExt) := hnat1.symm
  have h2 : (adj.unit.app F).1.app (op V) (F.1.map (homOfLE hVW).op s) =
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F).1.map
        ((Opens.map i).map (homOfLE hVW)).op ((adj.unit.app F).1.app (op W) s) := hnat2
  rw [h1, hsExt, h2, hs, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Inclusion of an open subset `W : Opens X` as a morphism `TopCat.of W ⟶ X`. -/
def openInclusion {X : TopCat.{u}} (W : Opens X) : TopCat.of W ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private theorem presheaf_map_cancel {Y : TopCat.{u}}
    (P : TopCat.Presheaf AddCommGrpCat.{u} Y) {U V : Opens Y}
    (r : op V ⟶ op U) (rInv : op U ⟶ op V) (x : P.obj (op V)) :
    P.map rInv (P.map r x) = x := by
  have hcomp : r ≫ rInv = 𝟙 (op V) := Subsingleton.elim _ _
  rw [← ConcreteCategory.comp_apply, ← P.map_comp, hcomp, P.map_id]
  rfl

private theorem pullbackCohomology_openInclusion_zero_eq_zero {X : TopCat.{u}}
    (W : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) (α : CategoryTheory.Sheaf.H F 0)
    (hsW0 : F.1.map (homOfLE (le_top : W ≤ ⊤)).op
      (CategoryTheory.Sheaf.H.equiv₀ F (Limits.isTerminalTop (α := Opens X)) α) = 0) :
    pullbackCohomology (openInclusion W) F 0 α = 0 := by
  let incl := openInclusion W
  let adjW := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} incl
  let s := CategoryTheory.Sheaf.H.equiv₀ F (Limits.isTerminalTop (α := Opens X)) α
  let r : op ((Opens.map incl).obj ⊤) ⟶ op ((Opens.map incl).obj W) :=
    ((Opens.map incl).map (homOfLE (le_top : W ≤ ⊤))).op
  let rInv : op ((Opens.map incl).obj W) ⟶ op ((Opens.map incl).obj ⊤) :=
    (homOfLE (show (Opens.map incl).obj ⊤ ≤ (Opens.map incl).obj W from fun x _ ↦ x.2)).op
  have hnat := ConcreteCategory.congr_hom
    ((adjW.unit.app F).1.naturality (homOfLE (le_top : W ≤ ⊤)).op) s
  simp only [ConcreteCategory.comp_apply] at hnat
  have hres : ((TopCat.Sheaf.pullback AddCommGrpCat.{u} incl).obj F).1.map r
      ((adjW.unit.app F).1.app (op ⊤) s) = 0 :=
    hnat.symm.trans ((congrArg ((adjW.unit.app F).1.app (op W)) hsW0).trans (map_zero _))
  have htop0 : (adjW.unit.app F).1.app (op ⊤) s = 0 :=
    (presheaf_map_cancel ((TopCat.Sheaf.pullback AddCommGrpCat.{u} incl).obj F).1 r rInv _).symm.trans
      ((congrArg (((TopCat.Sheaf.pullback AddCommGrpCat.{u} incl).obj F).1.map rInv) hres).trans
        (map_zero _))
  apply (CategoryTheory.Sheaf.H.equiv₀ _ (Limits.isTerminalTop (α := Opens (TopCat.of W)))).injective
  rw [map_zero, pullbackCohomology_zero_equiv]
  exact htop0

private theorem pullbackCohomology_openInclusion_one_eq_zero {X : TopCat.{u}}
    (W : Opens X) {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hS : S.ShortExact)
    (q : CategoryTheory.Sheaf.H S.X₃ 0) (sW : S.X₂.1.obj (op W))
    (hsgW : S.g.1.app (op W) sW = S.X₃.1.map (homOfLE (le_top : W ≤ ⊤)).op
      (CategoryTheory.Sheaf.H.equiv₀ S.X₃ (Limits.isTerminalTop (α := Opens X)) q)) :
    pullbackCohomology (openInclusion W) S.X₁ 1 (CategoryTheory.Sheaf.H.δ hS 0 1 rfl q) = 0 := by
  let incl := openInclusion W
  let adjW := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} incl
  let q0 := CategoryTheory.Sheaf.H.equiv₀ S.X₃ (Limits.isTerminalTop (α := Opens X)) q
  let r : op ((Opens.map incl).obj ⊤) ⟶ op ((Opens.map incl).obj W) :=
    ((Opens.map incl).map (homOfLE (le_top : W ≤ ⊤))).op
  let rInv : op ((Opens.map incl).obj W) ⟶ op ((Opens.map incl).obj ⊤) :=
    (homOfLE (show (Opens.map incl).obj ⊤ ≤ (Opens.map incl).obj W from fun x _ ↦ x.2)).op
  let tW : ((TopCat.Sheaf.pullback AddCommGrpCat.{u} incl).obj S.X₂).1.obj (op ⊤) :=
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} incl).obj S.X₂).1.map rInv
      ((adjW.unit.app S.X₂).1.app (op W) sW)
  let tW0 := (CategoryTheory.Sheaf.H.equiv₀
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} incl).obj S.X₂)
    (Limits.isTerminalTop (α := Opens (TopCat.of W)))).symm tW
  have hlift : CategoryTheory.Sheaf.H.map
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} incl).map S.g) 0 tW0 =
      pullbackCohomology incl S.X₃ 0 q := by
    have hnat1 := ConcreteCategory.congr_hom
      (((TopCat.Sheaf.pullback AddCommGrpCat.{u} incl).map S.g).1.naturality rInv)
      ((adjW.unit.app S.X₂).1.app (op W) sW)
    have hnat2 : ((TopCat.Sheaf.pullback AddCommGrpCat.{u} incl).map S.g).1.app
          (op ((Opens.map incl).obj W)) ((adjW.unit.app S.X₂).1.app (op W) sW) =
        (adjW.unit.app S.X₃).1.app (op W) (S.g.1.app (op W) sW) :=
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun α : S.X₂ ⟶ _ ↦ α.1) (adjW.unit.naturality S.g)) (op W))
        sW).symm
    have hnat3 := ConcreteCategory.congr_hom
      ((adjW.unit.app S.X₃).1.naturality (homOfLE (le_top : W ≤ ⊤)).op) q0
    simp only [ConcreteCategory.comp_apply] at hnat1 hnat3
    have hcancel := presheaf_map_cancel
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} incl).obj S.X₃).1 r rInv
      ((adjW.unit.app S.X₃).1.app (op ⊤) q0)
    have hchain : ((TopCat.Sheaf.pullback AddCommGrpCat.{u} incl).map S.g).1.app (op ⊤) tW =
        (adjW.unit.app S.X₃).1.app (op ⊤) q0 :=
      hnat1.trans ((congrArg
        (((TopCat.Sheaf.pullback AddCommGrpCat.{u} incl).obj S.X₃).1.map rInv)
        (hnat2.trans ((congrArg ((adjW.unit.app S.X₃).1.app (op W)) hsgW).trans hnat3))).trans
        hcancel)
    apply (CategoryTheory.Sheaf.H.equiv₀ _ (Limits.isTerminalTop (α := Opens (TopCat.of W)))).injective
    rw [← CategoryTheory.Sheaf.H.equiv₀_naturality, AddEquiv.apply_symm_apply,
      pullbackCohomology_zero_equiv]
    exact hchain
  let : (TopCat.Sheaf.pullback AddCommGrpCat.{u} incl).Additive := additive_sheafPullback incl
  let : PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} incl) :=
    preservesFiniteLimits_sheafPullback incl
  let : (TopCat.Sheaf.pullback AddCommGrpCat.{u} incl).IsLeftAdjoint := adjW.isLeftAdjoint
  rw [pullbackCohomology_delta incl hS 0 q, ← hlift]
  exact Function.Exact.apply_apply_eq_zero
    ((ShortComplex.ab_exact_iff_function_exact _).mp
      (CategoryTheory.Sheaf.H.longSequence_exact₃'
        (hS.map_of_exact (TopCat.Sheaf.pullback AddCommGrpCat.{u} incl)) 0 1 rfl)) tW0

private theorem exists_open_vanish_of_closedPullback_zero_deg0 {B X : TopCat.{u}} [CompactSpace X]
    [T2Space X] {i : B ⟶ X} (F : X.Sheaf AddCommGrpCat.{u})
    (α : CategoryTheory.Sheaf.H F 0) (hα : pullbackCohomology i F 0 α = 0) :
    ∃ (W : Opens X), Set.range i ⊆ (W : Set X) ∧
      pullbackCohomology (openInclusion W) F 0 α = 0 := by
  classical
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i
  let s : F.1.obj (op ⊤) := CategoryTheory.Sheaf.H.equiv₀ F (Limits.isTerminalTop (α := Opens X)) α
  have hs0 : (adj.unit.app F).1.app (op ⊤) s = 0 := by
    have h0 := pullbackCohomology_zero_equiv i F α
    rw [hα, map_zero] at h0
    exact h0.symm
  have hloc : ∀ b : B, ∃ (U : Opens X), i b ∈ U ∧
      F.1.map (homOfLE (le_top : U ≤ ⊤)).op s = 0 := by
    intro b
    have hgerm : TopCat.Presheaf.germ F.1 ⊤ (i b) True.intro s = 0 := by
      have hbij := ConcreteCategory.bijective_of_isIso (sheafPullbackStalkIso i F b).hom
      apply hbij.1
      rw [map_zero, ← germ_pullbackUnit_eq i F ⊤ b True.intro s, hs0, map_zero]
    have hgerm0 : TopCat.Presheaf.germ F.1 ⊤ (i b) True.intro s =
        TopCat.Presheaf.germ F.1 ⊤ (i b) True.intro 0 := by rw [hgerm, map_zero]
    obtain ⟨U, hbU, hUtop, _, heq⟩ := TopCat.Presheaf.germ_eq F.1 _ _ _ _ _ hgerm0
    refine ⟨U, hbU, ?_⟩
    have hEqU : hUtop = homOfLE (le_top : U ≤ ⊤) := Subsingleton.elim _ _
    rw [hEqU] at heq
    simpa using heq
  choose Ub hbUb hUb0 using hloc
  let W : Opens X := iSup Ub
  have hRangeW : Set.range i ⊆ (W : Set X) := by
    rintro _ ⟨b, rfl⟩
    exact Opens.mem_iSup.mpr ⟨b, hbUb b⟩
  have hsW0 : F.1.map (homOfLE (le_top : W ≤ ⊤)).op s = 0 := by
    apply TopCat.Presheaf.IsSheaf.section_ext F.2
    intro x hx
    obtain ⟨b, hxb⟩ := Opens.mem_iSup.mp hx
    refine ⟨Ub b, le_iSup Ub b, hxb, ?_⟩
    rw [map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact hUb0 b
  exact ⟨W, hRangeW, pullbackCohomology_openInclusion_zero_eq_zero W F α hsW0⟩

private theorem exists_open_vanish_of_closedPullback_zero_deg1 {B X : TopCat.{u}} [CompactSpace X]
    [T2Space X] {i : B ⟶ X} (hi : Topology.IsClosedEmbedding i) (F : X.Sheaf AddCommGrpCat.{u})
    (α : CategoryTheory.Sheaf.H F 1) (hα : pullbackCohomology i F 1 α = 0) :
    ∃ (W : Opens X), Set.range i ⊆ (W : Set X) ∧
      pullbackCohomology (openInclusion W) F 1 α = 0 := by
  classical
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i
  let S := ShortComplex.mk (Injective.ι F) _ (cokernel.condition (Injective.ι F))
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel S.f }
  let : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
  have hα2 : CategoryTheory.Sheaf.H.map S.f 1 α = 0 := Subsingleton.elim _ _
  obtain ⟨q, hq⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁ hS α hα2 (n₀ := 0) rfl
  have hδ0 : CategoryTheory.Sheaf.H.δ
      (hS.map_of_exact (TopCat.Sheaf.pullback AddCommGrpCat.{u} i)) 0 1 rfl
      (pullbackCohomology i S.X₃ 0 q) = 0 := by
    rw [← pullbackCohomology_delta i hS 0 q, hq, hα]
  obtain ⟨t0, ht0⟩ := CategoryTheory.Sheaf.H.longSequence_exact₃
    (hS.map_of_exact (TopCat.Sheaf.pullback AddCommGrpCat.{u} i))
    (pullbackCohomology i S.X₃ 0 q) (n₀ := 0) (n₁ := 1) rfl hδ0
  let t := CategoryTheory.Sheaf.H.equiv₀ _ (Limits.isTerminalTop (α := Opens B)) t0
  let q0 := CategoryTheory.Sheaf.H.equiv₀ _ (Limits.isTerminalTop (α := Opens X)) q
  have hgt : ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).map S.g).1.app (op ⊤) t =
      (adj.unit.app S.X₃).1.app (op ⊤) q0 :=
    (CategoryTheory.Sheaf.H.equiv₀_naturality (hT := Limits.isTerminalTop (α := Opens B))
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).map S.g) t0).trans
      ((congrArg (CategoryTheory.Sheaf.H.equiv₀ _ (Limits.isTerminalTop (α := Opens B))) ht0).trans
        (pullbackCohomology_zero_equiv i S.X₃ q))
  obtain ⟨W₀, hRangeW₀, s, hs⟩ := exists_open_lift_of_closedPullback hi S.X₂ t
  let d : S.X₃.1.obj (op W₀) :=
    S.g.1.app (op W₀) s - S.X₃.1.map (homOfLE (le_top : W₀ ≤ ⊤)).op q0
  have hloc : ∀ b : B, ∃ (U : Opens X) (hUW₀ : U ≤ W₀), i b ∈ U ∧
      S.X₃.1.map (homOfLE hUW₀).op d = 0 := by
    intro b
    have hbW₀ : i b ∈ W₀ := hRangeW₀ ⟨b, rfl⟩
    have hgerm : TopCat.Presheaf.germ S.X₃.1 W₀ (i b) hbW₀ d = 0 := by
      have hbij := ConcreteCategory.bijective_of_isIso (sheafPullbackStalkIso i S.X₃ b).hom
      apply hbij.1
      rw [map_zero, ← germ_pullbackUnit_eq i S.X₃ W₀ b hbW₀ d]
      have hηd : (adj.unit.app S.X₃).1.app (op W₀) d = 0 := by
        rw [map_sub]
        have hnatg := ConcreteCategory.congr_hom
          (NatTrans.congr_app (congrArg (fun α : S.X₂ ⟶ _ ↦ α.1) (adj.unit.naturality S.g)) (op W₀)) s
        have hnatq := ConcreteCategory.congr_hom
          ((adj.unit.app S.X₃).1.naturality (homOfLE (le_top : W₀ ≤ ⊤)).op) q0
        have hnatgt := ConcreteCategory.congr_hom
          (((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).map S.g).1.naturality
            (homOfLE (le_top : (Opens.map i).obj W₀ ≤ ⊤)).op) t
        simp only [ConcreteCategory.comp_apply] at hnatg hnatq hnatgt
        have hL : (adj.unit.app S.X₃).1.app (op W₀) (S.g.1.app (op W₀) s) =
            ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj S.X₃).1.map
              (homOfLE (le_top : (Opens.map i).obj W₀ ≤ ⊤)).op
              ((adj.unit.app S.X₃).1.app (op ⊤) q0) :=
          hnatg.trans ((congrArg (((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).map S.g).1.app
            (op ((Opens.map i).obj W₀))) hs).trans (hnatgt.trans (congrArg _ hgt)))
        have hR : (adj.unit.app S.X₃).1.app (op W₀) (S.X₃.1.map (homOfLE (le_top : W₀ ≤ ⊤)).op q0) =
            ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj S.X₃).1.map
              (homOfLE (le_top : (Opens.map i).obj W₀ ≤ ⊤)).op
              ((adj.unit.app S.X₃).1.app (op ⊤) q0) := hnatq
        exact sub_eq_zero.mpr (hL.trans hR.symm)
      rw [hηd, map_zero]
    have hgerm0 : TopCat.Presheaf.germ S.X₃.1 W₀ (i b) hbW₀ d =
        TopCat.Presheaf.germ S.X₃.1 W₀ (i b) hbW₀ 0 := by rw [hgerm, map_zero]
    obtain ⟨U, hbU, hUW₀, _, heq⟩ := TopCat.Presheaf.germ_eq S.X₃.1 _ _ _ _ _ hgerm0
    refine ⟨U, leOfHom hUW₀, hbU, ?_⟩
    rw [show hUW₀ = homOfLE (leOfHom hUW₀) from Subsingleton.elim _ _] at heq
    simpa using heq
  choose Ub hUbW₀ hbUb hUbd using hloc
  let W : Opens X := iSup Ub
  have hWW₀ : W ≤ W₀ := iSup_le hUbW₀
  have hRangeW : Set.range i ⊆ (W : Set X) := by
    rintro _ ⟨b, rfl⟩
    exact Opens.mem_iSup.mpr ⟨b, hbUb b⟩
  have hdW : S.X₃.1.map (homOfLE hWW₀).op d = 0 := by
    apply TopCat.Presheaf.IsSheaf.section_ext S.X₃.2
    intro x hx
    obtain ⟨b, hxb⟩ := Opens.mem_iSup.mp hx
    refine ⟨Ub b, le_iSup Ub b, hxb, ?_⟩
    rw [map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact hUbd b
  have hsgW : S.g.1.app (op W) (S.X₂.1.map (homOfLE hWW₀).op s) =
      S.X₃.1.map (homOfLE (le_top : W ≤ ⊤)).op q0 := by
    have hnat := ConcreteCategory.congr_hom (S.g.1.naturality (homOfLE hWW₀).op) s
    simp only [ConcreteCategory.comp_apply] at hnat
    have hcomp : S.X₃.1.map (homOfLE hWW₀).op (S.X₃.1.map (homOfLE (le_top : W₀ ≤ ⊤)).op q0) =
        S.X₃.1.map (homOfLE (le_top : W ≤ ⊤)).op q0 := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    have hsub : S.X₃.1.map (homOfLE hWW₀).op (S.g.1.app (op W₀) s) -
        S.X₃.1.map (homOfLE (le_top : W ≤ ⊤)).op q0 = 0 := by
      rw [← hcomp, ← map_sub]
      exact hdW
    exact sub_eq_zero.mp (hnat.symm ▸ hsub)
  refine ⟨W, hRangeW, ?_⟩
  rw [← hq]
  exact pullbackCohomology_openInclusion_one_eq_zero W hS q
    (S.X₂.1.map (homOfLE hWW₀).op s) hsgW

/-- **Closed-set tautness (vanishing on an open neighborhood)**: If a cohomology class
`α ∈ H^n(X, F)` on a compact Hausdorff space `X` vanishes after pullback along a closed embedding
`i : B ⟶ X`, then `α` vanishes after pullback to some open neighborhood `W ⊇ Set.range i`. -/
theorem exists_open_vanish_of_closedPullback_zero {B X : TopCat.{u}} [CompactSpace X] [T2Space X]
    {i : B ⟶ X} (hi : Topology.IsClosedEmbedding i) :
    ∀ (n : ℕ) (F : X.Sheaf AddCommGrpCat.{u}) (α : CategoryTheory.Sheaf.H F n),
      pullbackCohomology i F n α = 0 →
      ∃ (W : Opens X), Set.range i ⊆ (W : Set X) ∧
        pullbackCohomology (openInclusion W) F n α = 0 := by
  have : CompactSpace B := by
    rw [← isCompact_univ_iff]
    exact hi.isInducing.isCompact_iff.mpr (by simpa [Set.image_univ] using hi.isClosed_range.isCompact)
  have : T2Space B := hi.isEmbedding.t2Space
  intro n
  induction n with
  | zero => exact exists_open_vanish_of_closedPullback_zero_deg0
  | succ n ih =>
    cases n with
    | zero => exact exists_open_vanish_of_closedPullback_zero_deg1 hi
    | succ m =>
      intro F α hα
      let S := ShortComplex.mk (Injective.ι F) _ (cokernel.condition (Injective.ι F))
      have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel S.f }
      let : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
      have hα2 : CategoryTheory.Sheaf.H.map S.f (m + 2) α = 0 := Subsingleton.elim _ _
      obtain ⟨β, hβ⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁ hS α hα2 (n₀ := m + 1) rfl
      have hδ0 : CategoryTheory.Sheaf.H.δ
          (hS.map_of_exact (TopCat.Sheaf.pullback AddCommGrpCat.{u} i)) (m + 1) (m + 2) rfl
          (pullbackCohomology i S.X₃ (m + 1) β) = 0 := by
        rw [← pullbackCohomology_delta i hS (m + 1) β, hβ, hα]
      obtain ⟨t, ht⟩ := CategoryTheory.Sheaf.H.longSequence_exact₃
        (hS.map_of_exact (TopCat.Sheaf.pullback AddCommGrpCat.{u} i))
        (pullbackCohomology i S.X₃ (m + 1) β) (n₀ := m + 1) (n₁ := m + 2) rfl hδ0
      let : TopCat.Sheaf.IsFlasque S.X₂ := abelianInjective_isFlasque S.X₂
      have hSoftJ : IsSoft ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj S.X₂) :=
        isSoft_pullback_of_isClosedEmbedding hi S.X₂ (isSoft_of_isFlasque S.X₂)
      have hβ0 : pullbackCohomology i S.X₃ (m + 1) β = 0 := by
        rw [← ht, @Subsingleton.elim _ (isSoft_acyclic _ hSoftJ m) t 0, map_zero]
      obtain ⟨W, hRangeW, hWβ⟩ := ih S.X₃ β hβ0
      refine ⟨W, hRangeW, ?_⟩
      rw [← hβ, pullbackCohomology_delta (openInclusion W) hS (m + 1) β, hWβ, map_zero]

/-! ### Functoriality of pullback cohomology and closed pushforward compatibility -/

/-- Canonical isomorphism `(g ≫ f)⁻¹ ≅ f⁻¹ ⋙ g⁻¹` via uniqueness of left adjoints. -/
def pullbackCompIso {Z Y X : TopCat.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) :
    TopCat.Sheaf.pullback AddCommGrpCat.{u} (g ≫ f) ≅
      TopCat.Sheaf.pullback AddCommGrpCat.{u} f ⋙ TopCat.Sheaf.pullback AddCommGrpCat.{u} g :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (g ≫ f)).leftAdjointUniq
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g))

/-- Canonical isomorphism `(𝟙 X)⁻¹ ≅ 𝟭 _` via uniqueness of left adjoints. -/
def pullbackIdIso (X : TopCat.{u}) :
    TopCat.Sheaf.pullback AddCommGrpCat.{u} (𝟙 X) ≅ 𝟭 (X.Sheaf AddCommGrpCat.{u}) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (𝟙 X)).leftAdjointUniq
    Adjunction.id

/-- Functoriality of `pullbackCohomology` under composition `g ≫ f`. -/
theorem pullbackCohomology_comp {Z Y X : TopCat.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) :
    ∀ (n : ℕ) (F : X.Sheaf AddCommGrpCat.{u}) (x : CategoryTheory.Sheaf.H F n),
      CategoryTheory.Sheaf.H.map ((pullbackCompIso g f).app F).hom n
          (pullbackCohomology (g ≫ f) F n x) =
        pullbackCohomology g ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F) n
          (pullbackCohomology f F n x) := by
  intro n
  induction n with
  | zero =>
    intro F x
    apply (CategoryTheory.Sheaf.H.equiv₀ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} g).obj
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F))
      (Limits.isTerminalTop (α := Opens Z))).injective
    have hL := (CategoryTheory.Sheaf.H.equiv₀_naturality
      (hT := Limits.isTerminalTop (α := Opens Z))
      ((pullbackCompIso g f).app F).hom (pullbackCohomology (g ≫ f) F 0 x)).symm
    have hL2 : ((pullbackCompIso g f).app F).hom.1.app (op ⊤)
        (CategoryTheory.Sheaf.H.equiv₀ _ (Limits.isTerminalTop (α := Opens Z))
          (pullbackCohomology (g ≫ f) F 0 x)) =
        ((pullbackCompIso g f).app F).hom.1.app (op ⊤)
          (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (g ≫ f)).unit.app F).1.app (op ⊤)
            (CategoryTheory.Sheaf.H.equiv₀ F (Limits.isTerminalTop (α := Opens X)) x)) :=
      congrArg _ (pullbackCohomology_zero_equiv (g ≫ f) F x)
    have hR : CategoryTheory.Sheaf.H.equiv₀ _ (Limits.isTerminalTop (α := Opens Z))
        (pullbackCohomology g ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F) 0
          (pullbackCohomology f F 0 x)) =
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g).unit.app
            ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F)).1.app (op ⊤)
          (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F).1.app (op ⊤)
            (CategoryTheory.Sheaf.H.equiv₀ F (Limits.isTerminalTop (α := Opens X)) x)) :=
      (pullbackCohomology_zero_equiv g _ _).trans (congrArg _ (pullbackCohomology_zero_equiv f F x))
    have hunit := NatTrans.congr_app
      (Adjunction.unit_leftAdjointUniq_hom
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (g ≫ f))
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).comp
          (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g))) F
    have htop := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun α : F ⟶ _ ↦ α.1) hunit) (op ⊤))
      (CategoryTheory.Sheaf.H.equiv₀ F (Limits.isTerminalTop (α := Opens X)) x)
    exact (hL.trans hL2).trans (htop.trans hR.symm)
  | succ n ih =>
    intro F x
    let S := ShortComplex.mk (Injective.ι F) _ (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel S.f }
    let : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    have hx2 : CategoryTheory.Sheaf.H.map S.f (n + 1) x = 0 := Subsingleton.elim _ _
    obtain ⟨y, hy⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁ hS x hx2 (n₀ := n) rfl
    rw [← hy, pullbackCohomology_delta (g ≫ f) hS n y, pullbackCohomology_delta f hS n y]
    have hR := pullbackCohomology_delta g (hS.map_of_exact (TopCat.Sheaf.pullback AddCommGrpCat.{u} f))
      n (pullbackCohomology f S.X₃ n y)
    have hδnat := CategoryTheory.Sheaf.H.δ_naturality n (n + 1) rfl
      (hS.map_of_exact (TopCat.Sheaf.pullback AddCommGrpCat.{u} (g ≫ f)))
      ((hS.map_of_exact (TopCat.Sheaf.pullback AddCommGrpCat.{u} f)).map_of_exact
        (TopCat.Sheaf.pullback AddCommGrpCat.{u} g))
      (ShortComplex.homMk ((pullbackCompIso g f).app S.X₁).hom
        ((pullbackCompIso g f).app S.X₂).hom ((pullbackCompIso g f).app S.X₃).hom
        ((pullbackCompIso g f).hom.naturality S.f).symm
        ((pullbackCompIso g f).hom.naturality S.g).symm)
      (pullbackCohomology (g ≫ f) S.X₃ n y)
    exact (hδnat.symm.trans (congrArg _ (ih S.X₃ y))).trans hR.symm

/-- Functoriality of `pullbackCohomology` on identity `𝟙 X`. -/
theorem pullbackCohomology_id (X : TopCat.{u}) :
    ∀ (n : ℕ) (F : X.Sheaf AddCommGrpCat.{u}) (x : CategoryTheory.Sheaf.H F n),
      CategoryTheory.Sheaf.H.map ((pullbackIdIso X).app F).hom n
          (pullbackCohomology (𝟙 X) F n x) = x := by
  intro n
  induction n with
  | zero =>
    intro F x
    apply (CategoryTheory.Sheaf.H.equiv₀ F (Limits.isTerminalTop (α := Opens X))).injective
    have hL := (CategoryTheory.Sheaf.H.equiv₀_naturality
      (hT := Limits.isTerminalTop (α := Opens X))
      ((pullbackIdIso X).app F).hom (pullbackCohomology (𝟙 X) F 0 x)).symm
    have hL2 := congrArg (((pullbackIdIso X).app F).hom.1.app (op ⊤))
      (pullbackCohomology_zero_equiv (𝟙 X) F x)
    have hunit := NatTrans.congr_app
      (Adjunction.unit_leftAdjointUniq_hom
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (𝟙 X))
        Adjunction.id) F
    have htop := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun α : F ⟶ _ ↦ α.1) hunit) (op ⊤))
      (CategoryTheory.Sheaf.H.equiv₀ F (Limits.isTerminalTop (α := Opens X)) x)
    exact (hL.trans hL2).trans htop
  | succ n ih =>
    intro F x
    let S := ShortComplex.mk (Injective.ι F) _ (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel S.f }
    let : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    have hx2 : CategoryTheory.Sheaf.H.map S.f (n + 1) x = 0 := Subsingleton.elim _ _
    obtain ⟨y, hy⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁ hS x hx2 (n₀ := n) rfl
    rw [← hy, pullbackCohomology_delta (𝟙 X) hS n y]
    have hδnat := CategoryTheory.Sheaf.H.δ_naturality n (n + 1) rfl
      (hS.map_of_exact (TopCat.Sheaf.pullback AddCommGrpCat.{u} (𝟙 X))) hS
      (ShortComplex.homMk ((pullbackIdIso X).app S.X₁).hom
        ((pullbackIdIso X).app S.X₂).hom ((pullbackIdIso X).app S.X₃).hom
        ((pullbackIdIso X).hom.naturality S.f).symm
        ((pullbackIdIso X).hom.naturality S.g).symm)
      (pullbackCohomology (𝟙 X) S.X₃ n y)
    exact hδnat.symm.trans (congrArg _ (ih S.X₃ y))

/-- Compatibility of `closedPushforwardCohomologyMap` with `pullbackCohomology` via the
pullback-pushforward unit `η_F : F ⟶ i_* (i⁻¹ F)`. -/
theorem closedPushforwardCohomologyMap_pullbackCohomology {B X : TopCat.{u}} {i : B ⟶ X}
    (hi : Topology.IsClosedEmbedding i) :
    ∀ (n : ℕ) (F : X.Sheaf AddCommGrpCat.{u}) (x : CategoryTheory.Sheaf.H F n),
      closedPushforwardCohomologyMap hi ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj F) n
          (pullbackCohomology i F n x) =
        CategoryTheory.Sheaf.H.map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app F) n x := by
  have := preservesFiniteColimits_closedPushforward hi
  intro n
  induction n with
  | zero =>
    intro F x
    apply (CategoryTheory.Sheaf.H.equiv₀ _ (Limits.isTerminalTop (α := Opens X))).injective
    have hR := (CategoryTheory.Sheaf.H.equiv₀_naturality
      (hT := Limits.isTerminalTop (α := Opens X))
      ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app F) x).symm
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ F).surjective x
    refine Eq.trans ?_ hR.symm
    rw [pullbackCohomology, closedPushforwardCohomologyMap, extComparison_mk₀, extComparison_mk₀]
    let adjX := constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
      (Limits.isTerminalTop (α := Opens X))
    let adjB := constantSheafAdj (Opens.grothendieckTopology B) AddCommGrpCat.{u}
      (Limits.isTerminalTop (α := Opens B))
    let adji := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i
    let cX := (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift ℤ))
    have hEq : ∀ {Z : TopCat.{u}} (G : Z.Sheaf AddCommGrpCat.{u})
        (h : (constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift ℤ)) ⟶ G),
        CategoryTheory.Sheaf.H.equiv₀ G (Limits.isTerminalTop (α := Opens Z)) (Ext.mk₀ h) =
          ((constantSheafAdj (Opens.grothendieckTopology Z) AddCommGrpCat.{u}
            (Limits.isTerminalTop (α := Opens Z))).homEquiv _ G h) (ULift.up 1) := by
      intro Z G h
      simp only [CategoryTheory.Sheaf.H.equiv₀, AddEquiv.trans_apply]
      have h0 : Ext.addEquiv₀ (Ext.mk₀ h) = h := by
        apply (Ext.mk₀_bijective _ G).injective
        simp [Ext.addEquiv₀]
      rw [h0]; rfl
    rw [hEq, hEq]
    change (adjX.homEquiv _ _ (constantCoefficientPushforwardMap i ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).map
          ((constantPullbackIso i).hom ≫ (TopCat.Sheaf.pullback AddCommGrpCat.{u} i).map g)))
        (ULift.up 1) =
      (adji.unit.app F).1.app (op ⊤) ((adjX.homEquiv _ _ g) (ULift.up 1))
    rw [adjX.homEquiv_naturality_right]
    have hc : adjX.homEquiv _ _ (constantCoefficientPushforwardMap i) =
        adjB.homEquiv _ _ (𝟙 _) := Equiv.apply_symm_apply _ _
    have h1 := adjB.homEquiv_naturality_right (𝟙 _)
      ((constantPullbackIso i).hom ≫ (TopCat.Sheaf.pullback AddCommGrpCat.{u} i).map g)
    rw [Category.id_comp, adjB.homEquiv_naturality_right] at h1
    have hhom : adjB.homEquiv _ _ (constantPullbackIso i).hom =
        adjX.homEquiv _ _ (adji.unit.app cX) := Equiv.apply_symm_apply _ _
    have h2 := adjX.homEquiv_naturality_right (adji.unit.app cX)
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).map
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).map g))
    have hnat : adji.unit.app cX ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).map
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).map g) = g ≫ adji.unit.app F :=
      (adji.unit.naturality g).symm
    have h3 := adjX.homEquiv_naturality_right g (adji.unit.app F)
    have h23 : adjX.homEquiv _ _ (adji.unit.app cX) ≫
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).map g).1.app (op ⊤) =
        adjX.homEquiv _ _ g ≫ (adji.unit.app F).1.app (op ⊤) :=
      h2.symm.trans ((congrArg (adjX.homEquiv _ _) hnat).trans h3)
    have hzc := ConcreteCategory.congr_hom hc (ULift.up 1)
    have hz1 := ConcreteCategory.congr_hom h1 (ULift.up 1)
    have hzhom := ConcreteCategory.congr_hom hhom (ULift.up 1)
    have hz23 := ConcreteCategory.congr_hom h23 (ULift.up 1)
    exact ((congrArg (((constantPullbackIso i).hom ≫
        (TopCat.Sheaf.pullback AddCommGrpCat.{u} i).map g).1.app (op ⊤)) hzc).trans
      hz1.symm).trans
      ((congrArg (((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).map g).1.app (op ⊤)) hzhom).trans
        hz23)
  | succ n ih =>
    intro F x
    let S := ShortComplex.mk (Injective.ι F) _ (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel S.f }
    let : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    have hx2 : CategoryTheory.Sheaf.H.map S.f (n + 1) x = 0 := Subsingleton.elim _ _
    obtain ⟨y, hy⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁ hS x hx2 (n₀ := n) rfl
    rw [← hy, pullbackCohomology_delta i hS n y]
    have hδpush : closedPushforwardCohomologyMap hi
          ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj S.X₁) (n + 1)
          (CategoryTheory.Sheaf.H.δ
            (hS.map_of_exact (TopCat.Sheaf.pullback AddCommGrpCat.{u} i)) n (n + 1) rfl
            (pullbackCohomology i S.X₃ n y)) =
        CategoryTheory.Sheaf.H.δ
          ((hS.map_of_exact (TopCat.Sheaf.pullback AddCommGrpCat.{u} i)).map_of_exact
            (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i)) n (n + 1) rfl
          (closedPushforwardCohomologyMap hi
            ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj S.X₃) n
            (pullbackCohomology i S.X₃ n y)) := by
      change extComparison (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i)
          (constantCoefficientPushforwardMap i) _ (n + 1)
          ((pullbackCohomology i S.X₃ n y).comp _ rfl) = _
      rw [extComparison_comp, Ext.mapExactFunctor_extClass]
      rfl
    rw [hδpush, ih S.X₃ y]
    let adji := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i
    exact CategoryTheory.Sheaf.H.δ_naturality n (n + 1) rfl hS
      ((hS.map_of_exact (TopCat.Sheaf.pullback AddCommGrpCat.{u} i)).map_of_exact
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i))
      (ShortComplex.homMk (adji.unit.app S.X₁) (adji.unit.app S.X₂) (adji.unit.app S.X₃)
        (adji.unit.naturality S.f).symm (adji.unit.naturality S.g).symm) y

/-! ### Section 2E: Locally constant sheaf, homotopy invariance, and chart compact-support vanishing -/

/-- The underlying abelian sheaf of locally constant `R`-valued functions on `X`. -/
abbrev lcSheaf (X : TopCat.{u}) (R : Type u) [CommRing R] : X.Sheaf AddCommGrpCat.{u} :=
  (forgetScalars X R).obj (OpenExtensionByZero.sheaf R (⊤ : Opens X))

/-- Pullback of locally constant functions `s ↦ s ∘ f`, as a morphism `lcSheaf X R ⟶ f_* (lcSheaf Y R)`. -/
def lcPushforwardMor {Y X : TopCat.{u}} (f : Y ⟶ X) (R : Type u) [CommRing R] :
    lcSheaf X R ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj (lcSheaf Y R) :=
  ObjectProperty.homMk {
    app U := AddCommGrpCat.ofHom
      { toFun s := ⟨fun y ↦ s.val ⟨f y.1, y.2⟩,
          ⟨fun y ↦ by
            obtain ⟨O, hO, hyO, he⟩ := s.property.1 ⟨f y.1, y.2⟩
            exact ⟨f ⁻¹' O, hO.preimage f.hom.continuous, hyO,
              fun z hz ↦ he ⟨f z.1, z.2⟩ hz⟩,
           fun _ h ↦ (h True.intro).elim⟩⟩
        map_zero' := rfl
        map_add' _ _ := rfl }
    naturality _ _ _ := by ext s; rfl }

/-- Adjunction mate `f⁻¹ (lcSheaf X R) ⟶ lcSheaf Y R`. -/
def lcPullbackMor {Y X : TopCat.{u}} (f : Y ⟶ X) (R : Type u) [CommRing R] :
    (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj (lcSheaf X R) ⟶ lcSheaf Y R :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).homEquiv _ _).symm
    (lcPushforwardMor f R)

/-- Evaluation at `x` identifies the stalk `(lcSheaf X R)_x` with `R`. -/
def lcStalkIso {X : TopCat.{u}} (x : X) (R : Type u) [CommRing R] :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (lcSheaf X R).1 ≅
      AddCommGrpCat.of R := by
  let coc : Cocone ((OpenNhds.inclusion x).op ⋙ (lcSheaf X R).1) :=
    Cocone.mk (AddCommGrpCat.of R)
      { app U := AddCommGrpCat.ofHom
          { toFun s := s.val ⟨x, U.unop.2⟩
            map_zero' := rfl
            map_add' _ _ := rfl }
        naturality _ _ _ := by ext s; rfl }
  let hom : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (lcSheaf X R).1 ⟶
      AddCommGrpCat.of R :=
    colimit.desc ((OpenNhds.inclusion x).op ⋙ (lcSheaf X R).1) coc
  let inv : AddCommGrpCat.of R ⟶
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (lcSheaf X R).1 :=
    AddCommGrpCat.ofHom
      { toFun r := TopCat.Presheaf.germ (lcSheaf X R).1 ⊤ x True.intro
          (OpenExtensionByZero.constantSection R ⊤ r)
        map_zero' := by
          have : OpenExtensionByZero.constantSection R (⊤ : Opens X) (0 : R) = 0 := rfl
          rw [this, map_zero]
        map_add' r s := by
          have : OpenExtensionByZero.constantSection R (⊤ : Opens X) (r + s) =
            OpenExtensionByZero.constantSection R ⊤ r +
              OpenExtensionByZero.constantSection R ⊤ s := rfl
          rw [this, map_add] }
  refine ⟨hom, inv, ?_, ?_⟩
  · apply TopCat.Presheaf.stalk_hom_ext
    intro U hxU
    ext s
    simp only [ConcreteCategory.comp_apply]
    have h1 : hom (TopCat.Presheaf.germ (lcSheaf X R).1 U x hxU s) = s.val ⟨x, hxU⟩ :=
      ConcreteCategory.congr_hom (colimit.ι_desc coc (op ⟨U, hxU⟩)) s
    refine (congrArg inv h1).trans ?_
    obtain ⟨O, hOopen, hxO, hconst⟩ := s.property.1 ⟨x, hxU⟩
    let V : Opens X := ⟨U.1 ∩ O, U.2.inter hOopen⟩
    have hxV : x ∈ V := ⟨hxU, hxO⟩
    have hVU : V ≤ U := Set.inter_subset_left
    change TopCat.Presheaf.germ (lcSheaf X R).1 ⊤ x True.intro
        (OpenExtensionByZero.constantSection R ⊤ (s.val ⟨x, hxU⟩)) =
      TopCat.Presheaf.germ (lcSheaf X R).1 U x hxU s
    rw [← TopCat.Presheaf.germ_res_apply (lcSheaf X R).1 (homOfLE (le_top : V ≤ ⊤)) x hxV,
      ← TopCat.Presheaf.germ_res_apply (lcSheaf X R).1 (homOfLE hVU) x hxV]
    congr 1
    apply Subtype.ext
    funext y
    exact (hconst ⟨y.1, y.2.1⟩ y.2.2).symm
  · ext r
    exact ConcreteCategory.congr_hom
      (colimit.ι_desc coc (op ⟨⊤, True.intro⟩))
      (OpenExtensionByZero.constantSection R ⊤ r)

/-- Action of `(lcStalkIso x R).hom` on a germ of a section `s` over `U ∋ x`. -/
theorem lcStalkIso_hom_germ {X : TopCat.{u}} (x : X) (R : Type u) [CommRing R]
    (U : Opens X) (hxU : x ∈ U) (s : (lcSheaf X R).1.obj (op U)) :
    (lcStalkIso x R).hom (TopCat.Presheaf.germ (lcSheaf X R).1 U x hxU s) = s.val ⟨x, hxU⟩ := by
  let coc : Cocone ((OpenNhds.inclusion x).op ⋙ (lcSheaf X R).1) :=
    Cocone.mk (AddCommGrpCat.of R)
      { app V := AddCommGrpCat.ofHom
          { toFun := fun (t : (lcSheaf X R).1.obj (op V.unop.1)) ↦ t.val ⟨x, V.unop.2⟩
            map_zero' := rfl
            map_add' _ _ := rfl }
        naturality _ _ _ := by ext t; rfl }
  exact ConcreteCategory.congr_hom (colimit.ι_desc coc (op ⟨U, hxU⟩)) s

/-- `lcPullbackMor f R : f⁻¹ (lcSheaf X R) ⟶ lcSheaf Y R` is an isomorphism for every continuous
map `f : Y ⟶ X`. -/
instance isIso_lcPullbackMor {Y X : TopCat.{u}} (f : Y ⟶ X) (R : Type u) [CommRing R] :
    IsIso (lcPullbackMor f R) := by
  have hstalk : ∀ y : Y, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
      (lcPullbackMor f R).1) := by
    intro y
    have htri : (sheafPullbackStalkIso f (lcSheaf X R) y).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map (lcPullbackMor f R).1 ≫
        (lcStalkIso y R).hom = (lcStalkIso (f y) R).hom := by
      apply TopCat.Presheaf.stalk_hom_ext
      intro U hyU
      ext s
      simp only [ConcreteCategory.comp_apply]
      rw [← germ_pullbackUnit_eq f (lcSheaf X R) U y hyU s]
      have hyU' : y ∈ (Opens.map f).obj U := hyU
      have h1 := ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkFunctor_map_germ (F := ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj
          (lcSheaf X R)).1) ((Opens.map f).obj U) y hyU' (lcPullbackMor f R).1)
        (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app
          (lcSheaf X R)).1.app (op U) s)
      simp only [ConcreteCategory.comp_apply] at h1
      have hstep : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map (lcPullbackMor f R).1)
          (TopCat.Presheaf.germ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj (lcSheaf X R)).1
            ((Opens.map f).obj U) y hyU'
            (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app
              (lcSheaf X R)).1.app (op U) s)) =
          TopCat.Presheaf.germ (lcSheaf Y R).1 ((Opens.map f).obj U) y hyU'
            ((lcPullbackMor f R).1.app (op ((Opens.map f).obj U))
              (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app
                (lcSheaf X R)).1.app (op U) s)) := h1
      have hadj : ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app
            (lcSheaf X R)) ≫
          (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map (lcPullbackMor f R) =
          lcPushforwardMor f R :=
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).homEquiv _ _).apply_symm_apply _
      have happ := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun α : lcSheaf X R ⟶ _ ↦ α.1) hadj) (op U)) s
      have hsec : (lcPullbackMor f R).1.app (op ((Opens.map f).obj U))
          (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app
            (lcSheaf X R)).1.app (op U) s) = (lcPushforwardMor f R).1.app (op U) s := happ
      have hL : (lcStalkIso y R).hom
          (TopCat.Presheaf.germ (lcSheaf Y R).1 ((Opens.map f).obj U) y hyU'
            ((lcPushforwardMor f R).1.app (op U) s)) =
          ((lcPushforwardMor f R).1.app (op U) s).val ⟨y, hyU'⟩ :=
        lcStalkIso_hom_germ y R ((Opens.map f).obj U) hyU' _
      have hR : (lcStalkIso (f y) R).hom
          (TopCat.Presheaf.germ (lcSheaf X R).1 U (f y) hyU s) = s.val ⟨f y, hyU⟩ :=
        lcStalkIso_hom_germ (f y) R U hyU s
      exact (congrArg (lcStalkIso y R).hom (hstep.trans (congrArg _ hsec))).trans (hL.trans hR.symm)
    have hcomp : IsIso ((sheafPullbackStalkIso f (lcSheaf X R) y).hom ≫
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map (lcPullbackMor f R).1 ≫
        (lcStalkIso y R).hom)) := by
      rw [htri]; infer_instance
    have : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map (lcPullbackMor f R).1 ≫
        (lcStalkIso y R).hom) :=
      IsIso.of_isIso_comp_left (sheafPullbackStalkIso f (lcSheaf X R) y).hom _
    exact IsIso.of_isIso_comp_right _ (lcStalkIso y R).hom
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (lcPullbackMor f R)

/-- Canonical isomorphism `f⁻¹ (lcSheaf X R) ≅ lcSheaf Y R`. -/
def lcPullbackIso {Y X : TopCat.{u}} (f : Y ⟶ X) (R : Type u) [CommRing R] :
    (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj (lcSheaf X R) ≅ lcSheaf Y R :=
  asIso (lcPullbackMor f R)

/-- Functorial pullback homomorphism `f^* : H^n(X, R_X) →+ H^n(Y, R_Y)` on cohomology of locally
constant `R`-valued sheaves. -/
def lcCohomologyMap {Y X : TopCat.{u}} (f : Y ⟶ X) (R : Type u) [CommRing R] (n : ℕ) :
    CategoryTheory.Sheaf.H (lcSheaf X R) n →+ CategoryTheory.Sheaf.H (lcSheaf Y R) n :=
  (CategoryTheory.Sheaf.H.map (lcPullbackIso f R).hom n).comp (pullbackCohomology f (lcSheaf X R) n)

theorem lcCohomologyMap_id (X : TopCat.{u}) (R : Type u) [CommRing R] (n : ℕ)
    (x : CategoryTheory.Sheaf.H (lcSheaf X R) n) :
    lcCohomologyMap (𝟙 X) R n x = x := by
  have hmor : (lcPullbackIso (𝟙 X) R).hom = ((pullbackIdIso X).app (lcSheaf X R)).hom := by
    apply ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (𝟙 X)).homEquiv _ _).injective
    have h1 : (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (𝟙 X)).homEquiv _ _
        (lcPullbackMor (𝟙 X) R) = lcPushforwardMor (𝟙 X) R :=
      Equiv.apply_symm_apply _ _
    have h2 : (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (𝟙 X)).homEquiv _ _
        ((pullbackIdIso X).app (lcSheaf X R)).hom = 𝟙 (lcSheaf X R) :=
      NatTrans.congr_app
        (Adjunction.unit_leftAdjointUniq_hom
          (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (𝟙 X))
          Adjunction.id) (lcSheaf X R)
    dsimp only [Functor.id_obj] at h2
    change (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (𝟙 X)).homEquiv _ _
      (lcPullbackMor (𝟙 X) R) = _
    rw [h1, h2]
    apply ObjectProperty.hom_ext; ext U s; rfl
  simp only [lcCohomologyMap, AddMonoidHom.comp_apply, hmor]
  exact pullbackCohomology_id X n (lcSheaf X R) x

theorem lcCohomologyMap_comp {Z Y X : TopCat.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (R : Type u) [CommRing R] (n : ℕ) (x : CategoryTheory.Sheaf.H (lcSheaf X R) n) :
    lcCohomologyMap (g ≫ f) R n x = lcCohomologyMap g R n (lcCohomologyMap f R n x) := by
  have hmor : (lcPullbackIso (g ≫ f) R).hom =
      ((pullbackCompIso g f).app (lcSheaf X R)).hom ≫
        (TopCat.Sheaf.pullback AddCommGrpCat.{u} g).map (lcPullbackIso f R).hom ≫
        (lcPullbackIso g R).hom := by
    let adjgf := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (g ≫ f)
    let adjf := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
    let adjg := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g
    apply (adjgf.homEquiv _ _).injective
    have hL : adjgf.homEquiv _ _ (lcPullbackIso (g ≫ f) R).hom = lcPushforwardMor (g ≫ f) R :=
      Equiv.apply_symm_apply _ _
    have hunit : adjgf.unit.app (lcSheaf X R) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (g ≫ f)).map
          ((pullbackCompIso g f).app (lcSheaf X R)).hom =
        (adjf.comp adjg).unit.app (lcSheaf X R) :=
      NatTrans.congr_app (Adjunction.unit_leftAdjointUniq_hom adjgf (adjf.comp adjg)) (lcSheaf X R)
    have hnatg : adjg.unit.app ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj (lcSheaf X R)) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} g).map
          ((TopCat.Sheaf.pullback AddCommGrpCat.{u} g).map (lcPullbackMor f R)) =
        lcPullbackMor f R ≫ adjg.unit.app (lcSheaf Y R) :=
      (adjg.unit.naturality (lcPullbackMor f R)).symm
    have hg : adjg.unit.app (lcSheaf Y R) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} g).map (lcPullbackMor g R) =
        lcPushforwardMor g R := (adjg.homEquiv _ _).apply_symm_apply _
    have hf : adjf.unit.app (lcSheaf X R) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map (lcPullbackMor f R) =
        lcPushforwardMor f R := (adjf.homEquiv _ _).apply_symm_apply _
    rw [hL]
    change lcPushforwardMor (g ≫ f) R =
      adjgf.unit.app (lcSheaf X R) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (g ≫ f)).map
          (((pullbackCompIso g f).app (lcSheaf X R)).hom ≫
            (TopCat.Sheaf.pullback AddCommGrpCat.{u} g).map (lcPullbackMor f R) ≫
            lcPullbackMor g R)
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc, hunit]
    have hRHS : (adjf.comp adjg).unit.app (lcSheaf X R) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (g ≫ f)).map
          ((TopCat.Sheaf.pullback AddCommGrpCat.{u} g).map (lcPullbackMor f R)) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (g ≫ f)).map (lcPullbackMor g R) =
        lcPushforwardMor f R ≫
          (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map (lcPushforwardMor g R) := by
      change (adjf.unit.app (lcSheaf X R) ≫
          (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map
            (adjg.unit.app ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj (lcSheaf X R)))) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} g).map
            ((TopCat.Sheaf.pullback AddCommGrpCat.{u} g).map (lcPullbackMor f R))) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} g).map (lcPullbackMor g R)) = _
      rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, hnatg,
        Category.assoc, hg, Functor.map_comp, ← Category.assoc, hf]
    rw [Category.assoc, hRHS]
    apply ObjectProperty.hom_ext; ext U s; rfl
  simp only [lcCohomologyMap, AddMonoidHom.comp_apply, hmor, CategoryTheory.Sheaf.H.map_comp_apply,
    pullbackCohomology_comp, pullbackCohomology_natural]
  rfl

theorem closedPushforwardCohomologyMap_lcCohomologyMap {B X : TopCat.{u}} {i : B ⟶ X}
    (hi : Topology.IsClosedEmbedding i) (R : Type u) [CommRing R] (n : ℕ)
    (x : CategoryTheory.Sheaf.H (lcSheaf X R) n) :
    closedPushforwardCohomologyMap hi (lcSheaf B R) n (lcCohomologyMap i R n x) =
      CategoryTheory.Sheaf.H.map (lcPushforwardMor i R) n x := by
  have := preservesFiniteColimits_closedPushforward hi
  have hnat : closedPushforwardCohomologyMap hi (lcSheaf B R) n
      (CategoryTheory.Sheaf.H.map (lcPullbackIso i R).hom n (pullbackCohomology i (lcSheaf X R) n x)) =
      CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).map
        (lcPullbackIso i R).hom) n
        (closedPushforwardCohomologyMap hi _ n (pullbackCohomology i (lcSheaf X R) n x)) := by
    change extComparison (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i)
        (constantCoefficientPushforwardMap i) _ n
        ((pullbackCohomology i (lcSheaf X R) n x).comp (Ext.mk₀ _) (add_zero n)) = _
    rw [extComparison_comp, Ext.mapExactFunctor_mk₀]
    rfl
  simp only [lcCohomologyMap, AddMonoidHom.comp_apply, hnat,
    closedPushforwardCohomologyMap_pullbackCohomology]
  have hadj : (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app (lcSheaf X R) ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).map (lcPullbackIso i R).hom =
      lcPushforwardMor i R :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).homEquiv _ _).apply_symm_apply _
  rw [← hadj, CategoryTheory.Sheaf.H.map_comp_apply]
  rfl

/-- **Homotopy invariance of sheaf cohomology of locally constant `R`-valued sheaves on compact
Hausdorff spaces**: homotopic continuous maps `f₀, f₁ : Y ⟶ X` (with `Y` compact Hausdorff)
induce the exact same map `H^n(X, R_X) →+ H^n(Y, R_Y)` in every degree `n`. -/
theorem lcCohomologyMap_homotopy_eq {Y X : TopCat.{u}} [CompactSpace Y] [T2Space Y]
    {f₀ f₁ : Y ⟶ X} (H : ContinuousMap (Y × unitInterval) X)
    (h0 : ∀ y : Y, H (y, 0) = f₀ y) (h1 : ∀ y : Y, H (y, 1) = f₁ y)
    (R : Type u) [CommRing R] (n : ℕ) (α : CategoryTheory.Sheaf.H (lcSheaf X R) n) :
    lcCohomologyMap f₀ R n α = lcCohomologyMap f₁ R n α := by
  let YI : TopCat.{u} := TopCat.of (Y × LiftedInterval.{u})
  let slice (t : LiftedInterval.{u}) : Y ⟶ YI :=
    TopCat.ofHom ⟨fun y ↦ (y, t), continuous_id.prodMk continuous_const⟩
  let proj : YI ⟶ Y := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let H' : YI ⟶ X := TopCat.ofHom
    ⟨fun p ↦ H (p.1, uliftInterval p.2),
      H.continuous.comp (continuous_fst.prodMk (uliftInterval.continuous.comp continuous_snd))⟩
  let β : CategoryTheory.Sheaf.H (lcSheaf YI R) n := lcCohomologyMap H' R n α
  let g : LiftedInterval.{u} → CategoryTheory.Sheaf.H (lcSheaf Y R) n :=
    fun t ↦ lcCohomologyMap (slice t) R n β
  have hSliceClosed : ∀ t : LiftedInterval.{u}, Topology.IsClosedEmbedding (slice t) := by
    intro t
    refine ⟨⟨?_, fun y₁ y₂ h ↦ congrArg Prod.fst h⟩, ?_⟩
    · exact Topology.IsInducing.of_comp (slice t).hom.continuous continuous_fst
        (show Topology.IsInducing (Prod.fst ∘ (slice t).hom) from Topology.IsInducing.id)
    · have hrange : Set.range (slice t) = Set.univ ×ˢ ({t} : Set LiftedInterval.{u}) := by
        ext ⟨y, s⟩
        constructor
        · rintro ⟨y₁, hy₁⟩
          have hy : y₁ = y := congrArg Prod.fst hy₁
          have hs : t = s := congrArg Prod.snd hy₁
          exact ⟨True.intro, hs.symm⟩
        · rintro ⟨_, rfl⟩
          exact ⟨y, rfl⟩
      rw [hrange]
      exact isClosed_univ.prod isClosed_singleton
  have hgLC : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    let γ : CategoryTheory.Sheaf.H (lcSheaf YI R) n := β - lcCohomologyMap proj R n (g t₀)
    have hγ0 : lcCohomologyMap (slice t₀) R n γ = 0 := by
      have hsp : slice t₀ ≫ proj = 𝟙 Y := by apply TopCat.hom_ext; ext y; rfl
      dsimp only [γ]
      rw [map_sub, ← lcCohomologyMap_comp (slice t₀) proj, hsp, lcCohomologyMap_id, sub_self]
    have hγpb0 : pullbackCohomology (slice t₀) (lcSheaf YI R) n γ = 0 := by
      have hbij : Function.Bijective (CategoryTheory.Sheaf.H.map (lcPullbackIso (slice t₀) R).hom n) := by
        refine ⟨fun a b hab ↦ ?_, fun b ↦ ⟨CategoryTheory.Sheaf.H.map (lcPullbackIso (slice t₀) R).inv n b, ?_⟩⟩
        · have := congrArg (CategoryTheory.Sheaf.H.map (lcPullbackIso (slice t₀) R).inv n) hab
          simpa [← CategoryTheory.Sheaf.H.map_comp_apply] using this
        · simp [← CategoryTheory.Sheaf.H.map_comp_apply]
      exact hbij.1 (by simpa [lcCohomologyMap] using hγ0)
    obtain ⟨W, hRangeW, hWγ⟩ := exists_open_vanish_of_closedPullback_zero (hSliceClosed t₀) n
      (lcSheaf YI R) γ hγpb0
    have hTube : (Set.univ : Set Y) ×ˢ ({t₀} : Set LiftedInterval.{u}) ⊆ (W : Set (Y × LiftedInterval.{u})) := by
      rintro ⟨y, s⟩ ⟨_, rfl⟩
      exact hRangeW ⟨y, rfl⟩
    obtain ⟨U, V, _, hVopen, hSubU, ht₀V, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton W.2 hTube
    refine Filter.mem_of_superset (hVopen.mem_nhds (ht₀V rfl)) fun t htV ↦ ?_
    have hFactor : ∀ y : Y, (y, t) ∈ W := fun y ↦ hUV ⟨hSubU True.intro, htV⟩
    let j : Y ⟶ TopCat.of W :=
      TopCat.ofHom ⟨fun y ↦ ⟨(y, t), hFactor y⟩,
        (continuous_id.prodMk continuous_const).subtype_mk hFactor⟩
    have hjcomp : j ≫ openInclusion W = slice t := by
      apply TopCat.hom_ext; ext y <;> rfl
    have hgt : lcCohomologyMap (slice t) R n γ = 0 := by
      rw [← hjcomp, lcCohomologyMap_comp]
      change lcCohomologyMap j R n (CategoryTheory.Sheaf.H.map (lcPullbackIso (openInclusion W) R).hom n
        (pullbackCohomology (openInclusion W) (lcSheaf YI R) n γ)) = 0
      rw [hWγ, map_zero, map_zero]
    have hsp : slice t ≫ proj = 𝟙 Y := by apply TopCat.hom_ext; ext y; rfl
    dsimp only [γ] at hgt
    rw [map_sub, ← lcCohomologyMap_comp (slice t) proj, hsp, lcCohomologyMap_id] at hgt
    exact sub_eq_zero.mp hgt
  have : PreconnectedSpace LiftedInterval.{u} :=
    ⟨by
      have hpc : _root_.IsPreconnected (uliftInterval.symm '' (Set.univ : Set unitInterval)) :=
        isPreconnected_univ.image uliftInterval.symm uliftInterval.symm.continuous.continuousOn
      rwa [Set.image_univ, uliftInterval.symm.surjective.range_eq] at hpc⟩
  have hEq01 : g (uliftInterval.symm 0) = g (uliftInterval.symm 1) :=
    congrFun (hgLC.eq_const (uliftInterval.symm 1)) (uliftInterval.symm 0)
  have hf0 : slice (uliftInterval.symm 0) ≫ H' = f₀ := by
    apply TopCat.hom_ext; ext y; exact h0 y
  have hf1 : slice (uliftInterval.symm 1) ≫ H' = f₁ := by
    apply TopCat.hom_ext; ext y; exact h1 y
  have hL : lcCohomologyMap f₀ R n α = g (uliftInterval.symm 0) := by
    rw [← hf0, lcCohomologyMap_comp]
  have hR : lcCohomologyMap f₁ R n α = g (uliftInterval.symm 1) := by
    rw [← hf1, lcCohomologyMap_comp]
  rw [hL, hR, hEq01]

/-- Every abelian sheaf on the one-point space `TopCat.of PUnit.{u + 1}` is flasque. -/
theorem isFlasque_of_punit (F : (TopCat.of PUnit.{u + 1}).Sheaf AddCommGrpCat.{u}) :
    TopCat.Sheaf.IsFlasque F := by
  refine ⟨fun {U V} hle ↦ ?_⟩
  rw [AddCommGrpCat.epi_iff_surjective]
  by_cases hV : PUnit.unit ∈ V.unop
  · have hVtop : V.unop = ⊤ := Opens.ext (Set.eq_univ_iff_forall.mpr fun x ↦ by cases x; exact hV)
    have hUtop : U.unop = ⊤ := Opens.ext (Set.eq_univ_iff_forall.mpr fun x ↦ by
      cases x; exact leOfHom hle.unop hV)
    have heq : U = V := congrArg op (hUtop.trans hVtop.symm)
    subst heq
    have hid : hle = 𝟙 U := Subsingleton.elim _ _
    rw [hid, F.1.map_id]
    exact fun y ↦ ⟨y, rfl⟩
  · have hVbot : V.unop = ⊥ := Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      cases x; exact hV hx)
    have : Subsingleton (F.1.obj V) := by
      have huniq := F.existsUnique_gluing' (ι := PEmpty.{u + 1}) (fun i ↦ i.elim) V.unop
        (fun i ↦ i.elim) (by rw [hVbot]; exact bot_le) (fun i ↦ i.elim) (fun i ↦ i.elim)
      obtain ⟨s₀, _, hsuniq⟩ := huniq
      exact subsingleton_of_forall_eq s₀ fun s ↦ hsuniq s (fun i ↦ i.elim)
    intro y
    exact ⟨0, Subsingleton.elim _ _⟩

/-- **Contractible vanishing**: For any compact Hausdorff contractible space `X`, any commutative
ring `R`, and any `n : ℕ`, positive-degree sheaf cohomology `H^{n+1}(X, R_X)` vanishes. -/
theorem subsingleton_sheafH_lcSheaf_succ_of_contractible {X : TopCat.{u}}
    [CompactSpace X] [T2Space X] [ContractibleSpace X]
    (R : Type u) [CommRing R] (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H (lcSheaf X R) (n + 1)) := by
  obtain ⟨x₁, ⟨H⟩⟩ := id_nullhomotopic X
  let pt : TopCat.{u} := TopCat.of PUnit.{u + 1}
  let toPt : X ⟶ pt := TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  let fromPt : pt ⟶ X := TopCat.ofHom ⟨fun _ ↦ x₁, continuous_const⟩
  have hIdConst : ∀ α : CategoryTheory.Sheaf.H (lcSheaf X R) (n + 1),
      α = lcCohomologyMap (toPt ≫ fromPt) R (n + 1) α := fun α ↦
    (lcCohomologyMap_id X R (n + 1) α).symm.trans <|
      lcCohomologyMap_homotopy_eq (f₀ := 𝟙 X) (f₁ := toPt ≫ fromPt)
        ⟨fun p ↦ H (p.2, p.1), H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
        (fun y ↦ H.map_zero_left y) (fun y ↦ H.map_one_left y) R (n + 1) α
  let : TopCat.Sheaf.IsFlasque (lcSheaf pt R) := isFlasque_of_punit (lcSheaf pt R)
  have : Subsingleton (CategoryTheory.Sheaf.H (lcSheaf pt R) (n + 1)) :=
    abelianFlasque_acyclic (lcSheaf pt R) n
  apply _root_.subsingleton_of_forall_eq 0
  intro α
  rw [hIdConst α, lcCohomologyMap_comp,
    show lcCohomologyMap fromPt R (n + 1) α = 0 from Subsingleton.elim _ _, map_zero]

/-- On a nonempty preconnected space `X`, global sections of `lcSheaf X R` are canonically
isomorphic to `R`. -/
def lcGlobalSectionsEquiv {X : TopCat.{u}} [Nonempty X] [PreconnectedSpace X]
    (R : Type u) [CommRing R] :
    (lcSheaf X R).1.obj (op ⊤) ≃+ R := by
  let x₀ : X := Classical.arbitrary X
  refine
    { toFun s := s.val ⟨x₀, True.intro⟩
      invFun r := OpenExtensionByZero.constantSection R ⊤ r
      left_inv s := by
        apply Subtype.ext
        funext x
        have hlc : IsLocallyConstant (fun y : X ↦ s.val ⟨y, True.intro⟩) := by
          rw [IsLocallyConstant.iff_exists_open]
          intro y
          obtain ⟨O, hO, hyO, he⟩ := s.property.1 ⟨y, True.intro⟩
          exact ⟨O, hO, hyO, fun z hz ↦ he ⟨z, True.intro⟩ hz⟩
        exact (congrFun (hlc.eq_const x₀) x.1).symm
      right_inv _ := rfl
      map_add' _ _ := rfl }

/-- The open subset `c.openSet` bundled as `Opens (TopCat.of HilbertCube.{u})`. -/
abbrev ChartData.openOpens (c : ChartData) : Opens (TopCat.of HilbertCube.{u}) :=
  ⟨c.openSet, c.isOpen_openSet⟩

/-- **Unconditional compact-support cohomology vanishing for Hilbert-cube charts**:
For every chart `c : ChartData`, every commutative ring `R` (of any characteristic), and every
degree `n : ℕ`, the scalar-linear Ext cohomology `moduleH (OpenExtensionByZero.sheaf R c.openOpens) n`
vanishes. -/
theorem subsingleton_moduleH_chartOpen (c : ChartData) (R : Type u) [CommRing R] (n : ℕ) :
    Subsingleton (moduleH (X := TopCat.of HilbertCube.{u})
      (OpenExtensionByZero.sheaf R c.openOpens) n) := by
  let Q : TopCat.{u} := TopCat.of HilbertCube.{u}
  let B : TopCat.{u} := TopCat.of (c.closedSet : Set HilbertCube.{u})
  let iB : B ⟶ Q := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hiB : Topology.IsClosedEmbedding iB := c.isClosed_closedSet.isClosedEmbedding_subtypeVal
  let W' : Opens B := (Opens.map iB).obj c.openOpens
  have hIso : (forgetScalars Q R).obj (OpenExtensionByZero.sheaf R c.openOpens) ≅
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} iB).obj
        ((forgetScalars B R).obj (OpenExtensionByZero.sheaf R W')) :=
    (forgetScalars Q R).mapIso (closedSupportIso c.isClosed_closedSet c.openOpens c.openSet_subset_closedSet)
  suffices hB : Subsingleton (CategoryTheory.Sheaf.H
      ((forgetScalars B R).obj (OpenExtensionByZero.sheaf R W')) n) by
    have e1 := cohomologyComparison (X := Q) (OpenExtensionByZero.sheaf R c.openOpens) n
    have e2 := ((CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology Q) n).mapIso hIso).addCommGroupIsoToAddEquiv
    have e3 := (closedPushforwardCohomologyEquiv hiB
      ((forgetScalars B R).obj (OpenExtensionByZero.sheaf R W')) n).symm
    exact (e1.trans (e2.trans e3)).toEquiv.subsingleton
  have : CompactSpace B := inferInstanceAs (CompactSpace (c.closedSet : Set HilbertCube.{u}))
  have : T2Space B := inferInstance
  have : ContractibleSpace B := inferInstanceAs (ContractibleSpace (c.closedSet : Set HilbertCube.{u}))
  have : Nonempty B := inferInstance
  have : PreconnectedSpace B := inferInstance
  let A : TopCat.{u} := OpenExtensionByZero.boundarySpace W'
  let iA : A ⟶ B := OpenExtensionByZero.boundaryInclusion W'
  have hiA : Topology.IsClosedEmbedding iA := W'.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal
  have hHomeoA : (A : Type u) ≃ₜ (c.boundarySet : Set HilbertCube.{u}) :=
    { toFun a := ⟨a.1.1, ⟨a.1.2, a.2⟩⟩
      invFun b := ⟨⟨b.1, b.2.1⟩, b.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have : CompactSpace A := hHomeoA.symm.compactSpace
  have : T2Space A := inferInstance
  have : ContractibleSpace A := contractibleSpaceOfHomeomorph hHomeoA.symm
  have : Nonempty A := inferInstance
  have : PreconnectedSpace A := inferInstance
  let Smod := OpenExtensionByZero.boundaryShortComplex R W'
  have hSmod : Smod.ShortExact := OpenExtensionByZero.boundaryShortComplex_shortExact R W'
  have := FlasqueCohomology.forgetScalars_preservesFiniteLimits B R
  have := FlasqueCohomology.forgetScalars_preservesFiniteColimits B R
  let S := Smod.map (forgetScalars B R)
  have hS : S.ShortExact := hSmod.map_of_exact (forgetScalars B R)
  have hA_zero : ∀ m : ℕ, Subsingleton (CategoryTheory.Sheaf.H S.X₃ (m + 1)) := by
    intro m
    have : Subsingleton (CategoryTheory.Sheaf.H (lcSheaf A R) (m + 1)) :=
      subsingleton_sheafH_lcSheaf_succ_of_contractible R m
    exact (closedPushforwardCohomologyEquiv hiA (lcSheaf A R) (m + 1)).symm.toEquiv.subsingleton
  have hB_zero : ∀ m : ℕ, Subsingleton (CategoryTheory.Sheaf.H S.X₂ (m + 1)) :=
    fun m ↦ subsingleton_sheafH_lcSheaf_succ_of_contractible R m
  have hg0_bij : Function.Bijective (CategoryTheory.Sheaf.H.map S.g 0) := by
    let eB0 := (CategoryTheory.Sheaf.H.equiv₀ S.X₂ (Limits.isTerminalTop (α := Opens B))).trans
      (lcGlobalSectionsEquiv (X := B) R)
    let eA0 := (CategoryTheory.Sheaf.H.equiv₀ S.X₃ (Limits.isTerminalTop (α := Opens B))).trans
      (lcGlobalSectionsEquiv (X := A) R)
    have hcomp : ∀ x : CategoryTheory.Sheaf.H S.X₂ 0,
        eA0 (CategoryTheory.Sheaf.H.map S.g 0 x) = eB0 x := by
      intro x
      dsimp only [eA0, eB0, AddEquiv.trans_apply]
      rw [← CategoryTheory.Sheaf.H.equiv₀_naturality]
      let s := CategoryTheory.Sheaf.H.equiv₀ S.X₂ (Limits.isTerminalTop (α := Opens B)) x
      have hlc : IsLocallyConstant (fun y : B ↦ s.val ⟨y, True.intro⟩) := by
        rw [IsLocallyConstant.iff_exists_open]
        intro y
        obtain ⟨O, hO, hyO, he⟩ := s.property.1 ⟨y, True.intro⟩
        exact ⟨O, hO, hyO, fun z hz ↦ he ⟨z, True.intro⟩ hz⟩
      exact congrFun (hlc.eq_const _) _
    have hfun : (CategoryTheory.Sheaf.H.map S.g 0 : _ → _) = eA0.symm ∘ eB0 := by
      funext x
      exact eA0.injective ((hcomp x).trans (eA0.apply_symm_apply _).symm)
    rw [hfun]
    exact eA0.symm.bijective.comp eB0.bijective
  cases n with
  | zero =>
    apply _root_.subsingleton_of_forall_eq 0
    intro x
    have hf0 : CategoryTheory.Sheaf.H.map S.f 0 x = 0 := by
      apply hg0_bij.1
      rw [map_zero]
      exact Function.Exact.apply_apply_eq_zero
        ((ShortComplex.ab_exact_iff_function_exact _).mp
          (CategoryTheory.Sheaf.H.longSequence_exact₂' hS 0)) x
    have hMono : Function.Injective (CategoryTheory.Sheaf.H.map S.f 0) := by
      intro a b hab
      apply (CategoryTheory.Sheaf.H.equiv₀ S.X₁ (Limits.isTerminalTop (α := Opens B))).injective
      have hnat := congrArg (CategoryTheory.Sheaf.H.equiv₀ S.X₂ (Limits.isTerminalTop (α := Opens B))) hab
      rw [← CategoryTheory.Sheaf.H.equiv₀_naturality, ← CategoryTheory.Sheaf.H.equiv₀_naturality] at hnat
      exact OpenExtensionByZero.includeSupportLinear_injective R W' ⊤ hnat
    exact hMono (by simpa using hf0)
  | succ m =>
    cases m with
    | zero =>
      apply _root_.subsingleton_of_forall_eq 0
      intro x
      have := hB_zero 0
      have hx2 : CategoryTheory.Sheaf.H.map S.f 1 x = 0 := Subsingleton.elim _ _
      obtain ⟨y, hy⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁ hS x hx2 (n₀ := 0) rfl
      obtain ⟨z, hz⟩ := hg0_bij.2 y
      rw [← hy, ← hz]
      exact Function.Exact.apply_apply_eq_zero
        ((ShortComplex.ab_exact_iff_function_exact _).mp
          (CategoryTheory.Sheaf.H.longSequence_exact₃' hS 0 1 rfl)) z
    | succ k =>
      apply _root_.subsingleton_of_forall_eq 0
      intro x
      have := hB_zero (k + 1)
      have := hA_zero k
      have hx2 : CategoryTheory.Sheaf.H.map S.f (k + 2) x = 0 := Subsingleton.elim _ _
      obtain ⟨y, hy⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁ hS x hx2 (n₀ := k + 1) rfl
      rw [← hy, show y = 0 from Subsingleton.elim _ _, map_zero]

/-- On the Hilbert cube `Q`, degree-`0` cohomology of the constant coefficient `R_Q` is
canonically isomorphic to `R` (in particular nontrivial whenever `Nontrivial R`). -/
def moduleH_hilbertCube_zero_equiv (R : Type u) [CommRing R] :
    moduleH (X := TopCat.of HilbertCube.{u})
      (OpenExtensionByZero.sheaf R (⊤ : Opens (TopCat.of HilbertCube.{u}))) 0 ≃+ R := by
  exact (cohomologyComparison (X := TopCat.of HilbertCube.{u})
    (OpenExtensionByZero.sheaf R ⊤) 0).trans
    ((CategoryTheory.Sheaf.H.equiv₀ _ (Limits.isTerminalTop (α := Opens (TopCat.of HilbertCube.{u})))).trans
      (lcGlobalSectionsEquiv (X := TopCat.of HilbertCube.{u}) R))

end PullbackCohomologyAndTautness

end ChartGeometryAndCompactSupport

section BorelMooreAndModCat

open CategoryTheory Limits Opposite TopologicalSpace SSet MonoidalCategory
open HigherToposTheory.FlasqueCohomology
open scoped Simplicial CategoryTheory.Prod ZeroObject Classical

/-! ### Section 4: Functorial Godement Injective Resolution & Borel–Moore Complex `H_BM(U)` -/

section FieldInjectives

/-- Over a field `k`, every `k`-module is injective in `ModuleCat.{u} k` (since every subspace
admits a complementary subspace by `Submodule.exists_isCompl`). -/
instance injective_moduleCat_of_field (k : Type u) [Field k] (M : ModuleCat.{u} k) :
    Injective M where
  factors {X Y} f g hg := by
    have hginj : Function.Injective g.hom := (ModuleCat.mono_iff_injective g).mp hg
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range g.hom)
    let e : X ≃ₗ[k] LinearMap.range g.hom := LinearEquiv.ofInjective g.hom hginj
    let proj : Y →ₗ[k] LinearMap.range g.hom := Submodule.projectionOnto _ _ hC
    let extMap : Y →ₗ[k] M := (f.hom.comp e.symm.toLinearMap).comp proj
    refine ⟨ModuleCat.ofHom extMap, ?_⟩
    ext x
    change f.hom (e.symm (proj (g.hom x))) = f.hom x
    have hmem : g.hom x ∈ LinearMap.range g.hom := ⟨x, rfl⟩
    have hproj : proj (g.hom x) = ⟨g.hom x, hmem⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨g.hom x, hmem⟩
    rw [hproj]
    have he : e.symm ⟨g.hom x, hmem⟩ = x := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [he]

end FieldInjectives

section GodementResolution

variable {X : TopCat.{u}} (k : Type u) [Field k]

/-- Component functor `F ↦ x_* (F_x)` for the Godement resolution. -/
abbrev godementComponent (X : TopCat.{u}) (k : Type u) [Field k] (x : X) :
    X.Sheaf (ModuleCat.{u} k) ⥤ X.Sheaf (ModuleCat.{u} k) :=
  (TopCat.Sheaf.forget (ModuleCat.{u} k) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x) ⋙
    skyscraperSheafFunctor (C := ModuleCat.{u} k) x

/-- One-step Godement functor `G(F) = ∏_{x : X} (x_* (F_x))` on `k`-module sheaves over `X`. -/
def godementFunctor (X : TopCat.{u}) (k : Type u) [Field k] :
    X.Sheaf (ModuleCat.{u} k) ⥤ X.Sheaf (ModuleCat.{u} k) where
  obj F := ∏ᶜ fun x : X ↦ (godementComponent X k x).obj F
  map {F G} φ := Limits.Pi.map fun x : X ↦ (godementComponent X k x).map φ
  map_id F := by
    apply Limits.Pi.hom_ext
    intro x
    rw [Limits.Pi.map_π, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp {F G H} φ ψ := by
    apply Limits.Pi.hom_ext
    intro x
    rw [Limits.Pi.map_π, CategoryTheory.Functor.map_comp, Category.assoc,
      Limits.Pi.map_π, Limits.Pi.map_π_assoc]

/-- Canonical unit natural transformation `η : 𝟭 ⟶ godementFunctor X k`. -/
def godementUnit (X : TopCat.{u}) (k : Type u) [Field k] :
    𝟭 (X.Sheaf (ModuleCat.{u} k)) ⟶ godementFunctor X k where
  app F := Limits.Pi.lift fun x : X ↦
    (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x).unit.app F
  naturality {F G} φ := by
    apply Limits.Pi.hom_ext
    intro x
    dsimp only [godementFunctor]
    rw [Category.assoc, Limits.Pi.lift_comp_π, Category.assoc, Limits.Pi.map_π, ← Category.assoc,
      Limits.Pi.lift_comp_π]
    exact (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x).unit.naturality φ

/-- Every skyscraper sheaf of `k`-vector spaces is injective in `X.Sheaf (ModuleCat.{u} k)` because
`stalkSkyscraperSheafAdjunction x` is right adjoint to the exact stalk functor. -/
instance injective_skyscraperSheaf_field (x : X) [∀ U : Opens X, Decidable (x ∈ U)]
    (M : ModuleCat.{u} k) :
    Injective ((skyscraperSheafFunctor (C := ModuleCat.{u} k) x).obj M) := by
  let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x
  have : (TopCat.Sheaf.forget (ModuleCat.{u} k) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).PreservesMonomorphisms := by
    constructor
    intro F G f hf
    have hsc : (ShortComplex.mk (0 : (0 : X.Sheaf (ModuleCat.{u} k)) ⟶ F) f (by simp)).Exact := by
      rw [ShortComplex.exact_iff_mono _ (by simp)]
      exact hf
    have hex := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp hsc x
    exact (ShortComplex.exact_iff_mono _ (by simp [ShortComplex.map]; rfl)).mp hex
  exact adj.map_injective M inferInstance

/-- Every Godement sheaf `G(F)` is injective in `X.Sheaf (ModuleCat.{u} k)`. -/
instance injective_godementObj (F : X.Sheaf (ModuleCat.{u} k)) :
    Injective ((godementFunctor X k).obj F) := by
  dsimp only [godementFunctor]
  let _ (x : X) : Injective ((godementComponent X k x).obj F) :=
    injective_skyscraperSheaf_field k x _
  infer_instance

/-- The Godement unit `η_F : F ⟶ G(F)` is a monomorphism in `X.Sheaf (ModuleCat.{u} k)`. -/
instance mono_godementUnit (F : X.Sheaf (ModuleCat.{u} k)) :
    Mono ((godementUnit X k).app F) := by
  have hsc : (ShortComplex.mk (0 : (0 : X.Sheaf (ModuleCat.{u} k)) ⟶ F)
      ((godementUnit X k).app F) (by simp)).Exact := by
    rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    rw [ShortComplex.exact_iff_mono _ (by simp [ShortComplex.map]; rfl)]
    change Mono ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map ((godementUnit X k).app F).1)
    let πx : (godementFunctor X k).obj F ⟶ (godementComponent X k x).obj F :=
      Limits.Pi.π (fun y : X ↦ (godementComponent X k y).obj F) x
    have hcomp : (godementUnit X k).app F ≫ πx =
        (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x).unit.app F :=
      Limits.Pi.lift_comp_π _ x
    have hstalk := congrArg (fun α : F ⟶ _ ↦
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map α.1) hcomp
    rw [show (((godementUnit X k).app F ≫ πx).1) =
        ((godementUnit X k).app F).1 ≫ πx.1 from rfl, Functor.map_comp] at hstalk
    have htri : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
        (((stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x).unit.app F).1) ≫
        (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x).counit.app
          ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).obj F.1) =
        𝟙 ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).obj F.1) :=
      (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x).left_triangle_components F
    have hfac : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map ((godementUnit X k).app F).1 ≫
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map πx.1 ≫
          (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x).counit.app
            ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).obj F.1)) =
        𝟙 ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).obj F.1) := by
      erw [← Category.assoc, hstalk, htri]
    exact mono_of_mono_fac hfac
  exact (ShortComplex.exact_iff_mono _ (by simp)).mp hsc

/-- Recursive cokernel functors `Q^0 = Id`, `Q^{n+1}(F) = coker(η_{Q^n F})`. -/
def godementCokernelFunctor (X : TopCat.{u}) (k : Type u) [Field k] (n : ℕ) :
    X.Sheaf (ModuleCat.{u} k) ⥤ X.Sheaf (ModuleCat.{u} k) :=
  match n with
  | 0 => 𝟭 _
  | n + 1 =>
    { obj := fun F ↦ cokernel ((godementUnit X k).app ((godementCokernelFunctor X k n).obj F))
      map := fun {F G} φ ↦ cokernel.map
        ((godementUnit X k).app ((godementCokernelFunctor X k n).obj F))
        ((godementUnit X k).app ((godementCokernelFunctor X k n).obj G))
        ((godementCokernelFunctor X k n).map φ)
        ((godementFunctor X k).map ((godementCokernelFunctor X k n).map φ))
        ((godementUnit X k).naturality ((godementCokernelFunctor X k n).map φ)).symm
      map_id := fun F ↦ by
        apply (cancel_epi (cokernel.π _)).mp
        simp
      map_comp := fun {F G H} φ ψ ↦ by
        apply (cancel_epi (cokernel.π _)).mp
        simp }

/-- Natural projection `π_n : G(Q^n F) ⟶ Q^{n+1} F`. -/
def godementCokernelPi (X : TopCat.{u}) (k : Type u) [Field k] (n : ℕ) :
    godementCokernelFunctor X k n ⋙ godementFunctor X k ⟶ godementCokernelFunctor X k (n + 1) where
  app F := cokernel.π ((godementUnit X k).app ((godementCokernelFunctor X k n).obj F))
  naturality {F G} φ := by
    dsimp only [Functor.comp_obj, Functor.comp_map, godementCokernelFunctor]
    exact (cokernel.π_desc _ _ _).symm

/-- Degree-`n` differential `d^n : G(Q^n F) ⟶ G(Q^{n+1} F)` of the Godement resolution. -/
def godementDiff (X : TopCat.{u}) (k : Type u) [Field k] (n : ℕ) :
    godementCokernelFunctor X k n ⋙ godementFunctor X k ⟶
      godementCokernelFunctor X k (n + 1) ⋙ godementFunctor X k :=
  godementCokernelPi X k n ≫
    Functor.whiskerLeft (godementCokernelFunctor X k (n + 1)) (godementUnit X k)

/-- Strictly functorial Godement cochain complex `I^•(F)` in `CochainComplex (X.Sheaf (ModuleCat k)) ℕ`. -/
def godementComplexFunctor (X : TopCat.{u}) (k : Type u) [Field k] :
    X.Sheaf (ModuleCat.{u} k) ⥤ CochainComplex (X.Sheaf (ModuleCat.{u} k)) ℕ where
  obj F :=
    CochainComplex.of
      (fun n ↦ (godementFunctor X k).obj ((godementCokernelFunctor X k n).obj F))
      (fun n ↦ (godementDiff X k n).app F)
      (fun n ↦ by
        have h0 : (godementUnit X k).app ((godementCokernelFunctor X k (n + 1)).obj F) ≫
            (godementCokernelPi X k (n + 1)).app F = 0 :=
          cokernel.condition _
        dsimp only [godementDiff, NatTrans.comp_app, Functor.whiskerLeft_app]
        rw [Category.assoc, ← Category.assoc ((godementUnit X k).app _), h0,
          Limits.zero_comp, Limits.comp_zero])
  map {F G} φ :=
    { f := fun n ↦ (godementFunctor X k).map ((godementCokernelFunctor X k n).map φ)
      comm' := fun i j hij ↦ by
        simp only [ComplexShape.up_Rel] at hij
        subst hij
        simp only [CochainComplex.of_d]
        exact (godementDiff X k i).naturality φ }
  map_id F := by
    apply HomologicalComplex.hom_ext
    intro n
    simp
  map_comp {F G H} φ ψ := by
    apply HomologicalComplex.hom_ext
    intro n
    simp

/-- Canonical `InjectiveResolution F` given by the functorial Godement resolution. -/
def godementResolution (F : X.Sheaf (ModuleCat.{u} k)) : InjectiveResolution F where
  cocomplex := (godementComplexFunctor X k).obj F
  ι := (CochainComplex.fromSingle₀Equiv ((godementComplexFunctor X k).obj F) F).symm
    ⟨(godementUnit X k).app F, by
      dsimp only [godementComplexFunctor]
      erw [CochainComplex.of_d]
      dsimp only [godementDiff, godementCokernelPi, NatTrans.comp_app, Functor.whiskerLeft_app]
      have h0 : (godementUnit X k).app F ≫
          cokernel.π ((godementUnit X k).app ((godementCokernelFunctor X k 0).obj F)) = 0 :=
        cokernel.condition _
      erw [← Category.assoc, h0, Limits.zero_comp]; rfl⟩
  injective := fun n ↦ by
    change Injective ((godementFunctor X k).obj ((godementCokernelFunctor X k n).obj F))
    infer_instance
  quasiIso := ⟨fun n ↦ by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · have h1 : (ShortComplex.mk ((godementUnit X k).app F)
            (cokernel.π ((godementUnit X k).app F)) (cokernel.condition _)).Exact :=
          ShortComplex.exact_cokernel _
        let S2 := ShortComplex.mk ((godementUnit X k).app F) ((godementDiff X k 0).app F) (by
          dsimp only [godementDiff, godementCokernelPi, NatTrans.comp_app, Functor.whiskerLeft_app]
          erw [← Category.assoc, cokernel.condition, Limits.zero_comp])
        let α : ShortComplex.mk ((godementUnit X k).app F)
            (cokernel.π ((godementUnit X k).app F)) (cokernel.condition _) ⟶ S2 :=
          { τ₁ := 𝟙 _
            τ₂ := 𝟙 _
            τ₃ := (godementUnit X k).app ((godementCokernelFunctor X k 1).obj F)
            comm₁₂ := by simp [S2]
            comm₂₃ := by
              simp only [S2, godementDiff, godementCokernelPi, NatTrans.comp_app,
                Functor.whiskerLeft_app]
              exact Category.id_comp _ }
        let : Mono α.τ₃ := mono_godementUnit k _
        have h2 : S2.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).1 h1
        refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨h2, by dsimp [S2]; infer_instance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            change 𝟙 F ≫ (godementUnit X k).app F =
              ((((godementComplexFunctor X k).obj F).fromSingle₀Equiv F).symm
                ⟨(godementUnit X k).app F, _⟩).f 0 ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id]
            exact (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
              (C := (godementComplexFunctor X k).obj F) (X := F)
              ((godementUnit X k).app F) _).symm)
          (by
            change 𝟙 _ ≫ (godementDiff X k 0).app F =
              ((godementComplexFunctor X k).obj F).d 0 1 ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id]
            dsimp only [godementComplexFunctor]
            symm
            exact CochainComplex.of_d _ _ 0)
      all_goals rfl
    | succ m =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 2)
          (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)]
        let S1 := ShortComplex.mk ((godementUnit X k).app ((godementCokernelFunctor X k (m + 1)).obj F))
          (cokernel.π ((godementUnit X k).app ((godementCokernelFunctor X k (m + 1)).obj F)))
          (cokernel.condition _)
        have h1 : S1.Exact := ShortComplex.exact_cokernel _
        let S2 := ShortComplex.mk ((godementDiff X k m).app F)
          (cokernel.π ((godementUnit X k).app ((godementCokernelFunctor X k (m + 1)).obj F))) (by
            dsimp only [godementDiff, NatTrans.comp_app, Functor.whiskerLeft_app]
            rw [Category.assoc, cokernel.condition, Limits.comp_zero])
        let S3 := ShortComplex.mk ((godementDiff X k m).app F) ((godementDiff X k (m + 1)).app F) (by
          have h0 : (godementUnit X k).app ((godementCokernelFunctor X k (m + 1)).obj F) ≫
              (godementCokernelPi X k (m + 1)).app F = 0 := cokernel.condition _
          dsimp only [godementDiff, NatTrans.comp_app, Functor.whiskerLeft_app]
          rw [Category.assoc, ← Category.assoc ((godementUnit X k).app _), h0,
            Limits.zero_comp, Limits.comp_zero])
        let α1 : S2 ⟶ S1 :=
          { τ₁ := (godementCokernelPi X k m).app F
            τ₂ := 𝟙 _
            τ₃ := 𝟙 _
            comm₁₂ := by
              simp only [Category.comp_id, S2, S1, godementDiff, NatTrans.comp_app,
                Functor.whiskerLeft_app]
            comm₂₃ := by simp [S2, S1] }
        let α2 : S2 ⟶ S3 :=
          { τ₁ := 𝟙 _
            τ₂ := 𝟙 _
            τ₃ := (godementUnit X k).app ((godementCokernelFunctor X k (m + 2)).obj F)
            comm₁₂ := by simp [S2, S3]
            comm₂₃ := by
              simp only [S2, S3, godementDiff, godementCokernelPi, NatTrans.comp_app,
                Functor.whiskerLeft_app]
              exact Category.id_comp _ }
        let : Epi α1.τ₁ := by
          change Epi (cokernel.π _)
          infer_instance
        let : Mono α2.τ₃ := mono_godementUnit k _
        have h2 : S2.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α1).2 h1
        have h3 : S3.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α2).1 h2
        refine (ShortComplex.exact_iff_of_iso ?_).2 h3
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            change 𝟙 _ ≫ (godementDiff X k m).app F =
              ((godementComplexFunctor X k).obj F).d m (m + 1) ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id]
            dsimp only [godementComplexFunctor]
            symm
            exact CochainComplex.of_d _ _ m)
          (by
            change 𝟙 _ ≫ (godementDiff X k (m + 1)).app F =
              ((godementComplexFunctor X k).obj F).d (m + 1) (m + 2) ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id]
            dsimp only [godementComplexFunctor]
            symm
            exact CochainComplex.of_d _ _ (m + 1))
      · exact CochainComplex.exactAt_succ_single_obj _ _⟩

/-- Strictly functorial morphism of Godement injective resolutions extending `φ : F ⟶ G`. -/
def godementResolutionHom {F G : X.Sheaf (ModuleCat.{u} k)} (φ : F ⟶ G) :
    InjectiveResolution.Hom (godementResolution k F) (godementResolution k G) φ where
  hom := (godementComplexFunctor X k).map φ
  ι_f_zero_comp_hom_f_zero := by
    change (godementUnit X k).app F ≫ (godementFunctor X k).map φ = φ ≫ (godementUnit X k).app G
    exact ((godementUnit X k).naturality φ).symm

end GodementResolution

section DualChainComplex

variable (k : Type u) [Field k]

/-- Degreewise `k`-linear dual turning a `ℕ`-indexed cochain complex of `k`-vector spaces into a
`ℤ`-indexed chain complex (concentrated in degrees `≥ 0`, with `PUnit` in negative degrees). -/
def dualChainComplex (C : CochainComplex (ModuleCat.{u} k) ℕ) :
    ChainComplex (ModuleCat.{u} k) ℤ where
  X
    | Int.ofNat n => ModuleCat.of k (Module.Dual k (C.X n))
    | Int.negSucc _ => ModuleCat.of k PUnit.{u + 1}
  d
    | Int.ofNat (n + 1), Int.ofNat m =>
        if h : m = n then
          ModuleCat.ofHom (LinearMap.dualMap (C.d m (m + 1) ≫ eqToHom (by rw [h])).hom)
        else 0
    | _, _ => 0
  shape i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    cases i with
    | ofNat a =>
      cases a with
      | zero => cases j <;> rfl
      | succ n =>
        cases j with
        | ofNat m =>
          have hne : m ≠ n := by simp only [Int.ofNat_eq_natCast] at hij; omega
          simp [hne]
        | negSucc _ => rfl
    | negSucc _ => rfl
  d_comp_d' i j l hij hjl := by
    simp only [ComplexShape.down_Rel] at hij hjl
    cases i with
    | negSucc _ => simp
    | ofNat a =>
      cases a with
      | zero => simp
      | succ n =>
        cases j with
        | negSucc _ => simp
        | ofNat b =>
          cases b with
          | zero => simp
          | succ m =>
            cases l with
            | negSucc _ => simp
            | ofNat r =>
              simp only [Int.ofNat_eq_natCast] at hij hjl
              have h1 : m + 1 = n := by omega
              have h2 : r = m := by omega
              subst h1; subst h2
              simp only [↓reduceDIte, eqToHom_refl, Category.comp_id]
              ext φ x
              change φ ((C.d (r + 1) (r + 2)).hom ((C.d r (r + 1)).hom x)) = 0
              have hdd := ConcreteCategory.congr_hom (C.d_comp_d r (r + 1) (r + 2)) x
              change (C.d (r + 1) (r + 2)).hom ((C.d r (r + 1)).hom x) = 0 at hdd
              rw [hdd, map_zero]

/-- Strictly contravariant action of `dualChainComplex` on cochain maps. -/
def dualChainComplexMap {C D : CochainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D) :
    dualChainComplex k D ⟶ dualChainComplex k C where
  f
    | Int.ofNat n => ModuleCat.ofHom (LinearMap.dualMap (f.f n).hom)
    | Int.negSucc _ => 0
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    cases i with
    | negSucc r =>
      have hdD : (dualChainComplex k D).d (Int.negSucc r) j = 0 := rfl
      have hdC : (dualChainComplex k C).d (Int.negSucc r) j = 0 := rfl
      rw [hdD, hdC, Limits.comp_zero, Limits.zero_comp]
    | ofNat a =>
      cases a with
      | zero =>
        have hdD : (dualChainComplex k D).d (Int.ofNat 0) j = 0 := rfl
        have hdC : (dualChainComplex k C).d (Int.ofNat 0) j = 0 := rfl
        rw [hdD, hdC, Limits.comp_zero, Limits.zero_comp]
      | succ n =>
        cases j with
        | negSucc s =>
          have hdD : (dualChainComplex k D).d (Int.ofNat (n + 1)) (Int.negSucc s) = 0 := rfl
          have hdC : (dualChainComplex k C).d (Int.ofNat (n + 1)) (Int.negSucc s) = 0 := rfl
          rw [hdD, hdC, Limits.comp_zero, Limits.zero_comp]
        | ofNat m =>
          simp only [Int.ofNat_eq_natCast] at hij
          have hm : m = n := by omega
          subst hm
          simp only [dualChainComplex, ↓reduceDIte, eqToHom_refl, Category.comp_id]
          ext φ x
          change φ ((f.f (m + 1)).hom ((C.d m (m + 1)).hom x)) =
            φ ((D.d m (m + 1)).hom ((f.f m).hom x))
          have hc := ConcreteCategory.congr_hom (f.comm m (m + 1)) x
          exact congrArg φ hc.symm

/-- Strictly contravariant functor `(CochainComplex (ModuleCat k) ℕ)ᵒᵖ ⥤ ChainComplex (ModuleCat k) ℤ`. -/
def dualChainComplexFunctor :
    (CochainComplex (ModuleCat.{u} k) ℕ)ᵒᵖ ⥤ ChainComplex (ModuleCat.{u} k) ℤ where
  obj C := dualChainComplex k C.unop
  map f := dualChainComplexMap k f.unop
  map_id C := by
    apply HomologicalComplex.hom_ext
    intro i
    cases i with
    | ofNat n =>
      apply ModuleCat.hom_ext
      ext φ
      rfl
    | negSucc _ =>
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun _ ↦ rfl
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro i
    cases i with
    | ofNat n =>
      apply ModuleCat.hom_ext
      ext φ
      rfl
    | negSucc _ =>
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun _ ↦ rfl

/-- Over a field `k`, for any `ShortComplex (ModuleCat.{u} k)` `A —f→ B —g→ C`, the dual short
complex `C* —g*→ B* —f*→ A*` has homology linearly equivalent to `Dual k (S.homology)`. -/
def shortComplexDualHomologyEquiv (S : ShortComplex (ModuleCat.{u} k)) :
    let Sdual : ShortComplex (ModuleCat.{u} k) :=
      ShortComplex.mk (ModuleCat.ofHom (LinearMap.dualMap S.g.hom))
        (ModuleCat.ofHom (LinearMap.dualMap S.f.hom))
        (by
          ext φ x
          change φ (S.g.hom (S.f.hom x)) = 0
          have h0 := ConcreteCategory.congr_hom S.zero x
          change S.g.hom (S.f.hom x) = 0 at h0
          rw [h0, map_zero])
    (Sdual.homology : Type u) ≃ₗ[k] Module.Dual k (S.homology : Type u) := by
  intro Sdual
  let eS : (S.homology : Type u) ≃ₗ[k]
      (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    S.moduleCatHomologyIso.toLinearEquiv
  let eD : (Sdual.homology : Type u) ≃ₗ[k]
      (LinearMap.ker Sdual.g.hom ⧸ LinearMap.range Sdual.moduleCatToCycles) :=
    Sdual.moduleCatHomologyIso.toLinearEquiv
  have hmem_ker : ∀ φ : Module.Dual k S.X₂,
      φ ∈ LinearMap.ker Sdual.g.hom ↔ ∀ a : S.X₁, φ (S.f.hom a) = 0 := by
    intro φ
    constructor
    · intro h a
      exact LinearMap.congr_fun h a
    · intro h
      ext a
      exact h a
  let toFunAux : LinearMap.ker Sdual.g.hom →ₗ[k]
      Module.Dual k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    { toFun := fun ⟨φ, hφ⟩ ↦
        Submodule.liftQ (LinearMap.range S.moduleCatToCycles)
          (φ.comp (LinearMap.ker S.g.hom).subtype) (by
            rintro ⟨b, hb⟩ ⟨a, ha⟩
            have hba : S.f.hom a = b := congrArg Subtype.val ha
            change φ b = 0
            rw [← hba]
            exact (hmem_ker φ).mp hφ a)
      map_add' := fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦ by ext ⟨b, hb⟩; rfl
      map_smul' := fun c ⟨φ, hφ⟩ ↦ by ext ⟨b, hb⟩; rfl }
  have hker_toFunAux : LinearMap.ker toFunAux = LinearMap.range Sdual.moduleCatToCycles := by
    ext ⟨φ, hφ⟩
    constructor
    · intro h0
      have hφker : ∀ b ∈ LinearMap.ker S.g.hom, φ b = 0 := by
        intro b hb
        exact LinearMap.congr_fun h0 (Submodule.Quotient.mk ⟨b, hb⟩)
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range S.g.hom)
      let gbar : (S.X₂ ⧸ LinearMap.ker S.g.hom) ≃ₗ[k] LinearMap.range S.g.hom :=
        S.g.hom.quotKerEquivRange
      let φbar : (S.X₂ ⧸ LinearMap.ker S.g.hom) →ₗ[k] k :=
        Submodule.liftQ (LinearMap.ker S.g.hom) φ hφker
      let ψ : Module.Dual k S.X₃ :=
        (φbar.comp gbar.symm.toLinearMap).comp (Submodule.projectionOnto _ _ hC)
      refine ⟨ψ, ?_⟩
      apply Subtype.ext
      ext b
      change ψ (S.g.hom b) = φ b
      have hmem : S.g.hom b ∈ LinearMap.range S.g.hom := ⟨b, rfl⟩
      have hproj : Submodule.projectionOnto _ _ hC (S.g.hom b) = ⟨S.g.hom b, hmem⟩ :=
        Submodule.projectionOnto_apply_left hC ⟨S.g.hom b, hmem⟩
      dsimp only [ψ, LinearMap.comp_apply]
      rw [hproj]
      have hgb : gbar.symm ⟨S.g.hom b, hmem⟩ = Submodule.Quotient.mk b := by
        apply gbar.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      change φbar (gbar.symm ⟨S.g.hom b, hmem⟩) = φ b
      rw [hgb]
      rfl
    · rintro ⟨ψ, hψ⟩
      have hval : φ = LinearMap.dualMap S.g.hom ψ := (congrArg Subtype.val hψ).symm
      ext ⟨b, hb⟩
      change φ b = 0
      rw [hval]
      change ψ (S.g.hom b) = 0
      rw [LinearMap.mem_ker.mp hb, map_zero]
  have hsurj_toFunAux : Function.Surjective toFunAux := by
    intro α
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker S.g.hom)
    let α0 : LinearMap.ker S.g.hom →ₗ[k] k := α.comp (Submodule.mkQ _)
    let φ : Module.Dual k S.X₂ := α0.comp (Submodule.projectionOnto _ _ hC)
    have hφ : φ ∈ LinearMap.ker Sdual.g.hom := by
      rw [hmem_ker]
      intro a
      have ha : S.f.hom a ∈ LinearMap.ker S.g.hom := by
        rw [LinearMap.mem_ker]
        exact ConcreteCategory.congr_hom S.zero a
      have hproj : Submodule.projectionOnto _ _ hC (S.f.hom a) = ⟨S.f.hom a, ha⟩ :=
        Submodule.projectionOnto_apply_left hC ⟨S.f.hom a, ha⟩
      change α0 (Submodule.projectionOnto _ _ hC (S.f.hom a)) = 0
      rw [hproj]
      change α (Submodule.Quotient.mk ⟨S.f.hom a, ha⟩) = 0
      have hmem : (⟨S.f.hom a, ha⟩ : LinearMap.ker S.g.hom) ∈ LinearMap.range S.moduleCatToCycles :=
        ⟨a, rfl⟩
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
    refine ⟨⟨φ, hφ⟩, ?_⟩
    ext ⟨b, hb⟩
    change α0 (Submodule.projectionOnto _ _ hC b) = α (Submodule.Quotient.mk ⟨b, hb⟩)
    rw [Submodule.projectionOnto_apply_left hC ⟨b, hb⟩]
    rfl
  let eQuot : (LinearMap.ker Sdual.g.hom ⧸ LinearMap.range Sdual.moduleCatToCycles) ≃ₗ[k]
      Module.Dual k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    (Submodule.quotEquivOfEq _ _ hker_toFunAux.symm).trans
      (toFunAux.quotKerEquivOfSurjective hsurj_toFunAux)
  let eDualS : Module.Dual k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) ≃ₗ[k]
      Module.Dual k (S.homology : Type u) :=
    eS.dualMap
  exact eD.trans (eQuot.trans eDualS)

theorem upNat_next (n : ℕ) : (ComplexShape.up ℕ).next n = n + 1 :=
  ComplexShape.next_eq' _ (by simp [ComplexShape.up_Rel])

theorem upNat_prev_succ (m : ℕ) : (ComplexShape.up ℕ).prev (m + 1) = m :=
  ComplexShape.prev_eq' _ (by simp [ComplexShape.up_Rel])

theorem downInt_prev (n : ℤ) : (ComplexShape.down ℤ).prev n = n + 1 :=
  ComplexShape.prev_eq' _ (by simp [ComplexShape.down_Rel])

theorem downInt_next (n : ℤ) : (ComplexShape.down ℤ).next n = n - 1 :=
  ComplexShape.next_eq' _ (by simp [ComplexShape.down_Rel])

theorem dualChainComplex_d_eq_left {C : CochainComplex (ModuleCat.{u} k) ℕ}
    {a : ℤ} {n b : ℕ} (ha : a = ((n + 1 : ℕ) : ℤ)) (hb : b = n + 1)
    (hX : (dualChainComplex k C).X a = ModuleCat.of k (Module.Dual k (C.X b))) :
    eqToHom hX ≫ ModuleCat.ofHom (LinearMap.dualMap (C.d n b).hom) =
      (dualChainComplex k C).d a (n : ℤ) := by
  subst ha hb
  change eqToHom (rfl : ModuleCat.of k (Module.Dual k (C.X (n + 1))) = _) ≫ _ =
    (dualChainComplex k C).d (Int.ofNat (n + 1)) (Int.ofNat n)
  dsimp only [dualChainComplex]
  simp

theorem dualChainComplex_d_eq_right {C : CochainComplex (ModuleCat.{u} k) ℕ}
    {a : ℤ} {m b : ℕ} (ha : a = (m : ℤ)) (hb : b = m)
    (hX : (dualChainComplex k C).X a = ModuleCat.of k (Module.Dual k (C.X b))) :
    ModuleCat.ofHom (LinearMap.dualMap (C.d b (m + 1)).hom) =
      (dualChainComplex k C).d ((m + 1 : ℕ) : ℤ) a ≫ eqToHom hX := by
  subst ha hb
  change ModuleCat.ofHom (LinearMap.dualMap (C.d b (b + 1)).hom) =
    (dualChainComplex k C).d (Int.ofNat (b + 1)) (Int.ofNat b) ≫
      eqToHom (rfl : ModuleCat.of k (Module.Dual k (C.X b)) = _)
  dsimp only [dualChainComplex]
  simp

/-- For every `n : ℕ`, `H_n(dualChainComplex k C) ≃ₗ[k] Dual k (H^n(C))`. -/
def dualChainComplexHomologyEquiv (C : CochainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) :
    ((dualChainComplex k C).homology (n : ℤ) : Type u) ≃ₗ[k]
      Module.Dual k (C.homology n : Type u) := by
  cases n with
  | zero =>
    let S0 : ShortComplex (ModuleCat.{u} k) :=
      ShortComplex.mk (0 : ModuleCat.of k PUnit.{u + 1} ⟶ C.X 0) (C.d 0 1) (by simp)
    have hn0C : (ComplexShape.up ℕ).next 0 = 1 := upNat_next 0
    let eH0 : (C.homology 0 : Type u) ≃ₗ[k] (S0.homology : Type u) := by
      let eC := (C.sc 0).moduleCatHomologyIso.toLinearEquiv
      let eS0 := S0.moduleCatHomologyIso.toLinearEquiv
      have hfC : (C.sc 0).f = 0 := C.shape _ _ (by simp [ComplexShape.prev])
      have hker : LinearMap.ker (C.sc 0).g.hom = LinearMap.ker S0.g.hom := by
        change LinearMap.ker (C.d 0 ((ComplexShape.up ℕ).next 0)).hom = LinearMap.ker (C.d 0 1).hom
        ext x
        simp only [LinearMap.mem_ker]
        let f1 : C.X ((ComplexShape.up ℕ).next 0) ⟶ C.X 1 := eqToHom (congrArg C.X hn0C)
        let f2 : C.X 1 ⟶ C.X ((ComplexShape.up ℕ).next 0) := eqToHom (congrArg C.X hn0C.symm)
        constructor <;> intro h
        · have h' := congrArg f1.hom h
          rw [map_zero] at h'
          have hd : C.d 0 ((ComplexShape.up ℕ).next 0) ≫ f1 = C.d 0 1 := by
            dsimp only [f1]; revert hn0C; generalize (ComplexShape.up ℕ).next 0 = a; rintro rfl; simp
          exact (ConcreteCategory.congr_hom hd x).symm.trans h'
        · have hd : C.d 0 1 ≫ f2 = C.d 0 ((ComplexShape.up ℕ).next 0) := by
            dsimp only [f2]; revert hn0C; generalize (ComplexShape.up ℕ).next 0 = a; rintro rfl; simp
          exact (ConcreteCategory.congr_hom hd x).symm.trans
            (by change f2.hom ((C.d 0 1).hom x) = 0; rw [h, map_zero])
      have hrangeC : LinearMap.range (C.sc 0).moduleCatToCycles = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨x, hx⟩ ⟨a, ha⟩
        have hxa : (C.sc 0).f.hom a = x := congrArg Subtype.val ha
        rw [Submodule.mem_bot]
        apply Subtype.ext
        change x = 0
        rw [← hxa, hfC]
        rfl
      have hrangeS0 : LinearMap.range S0.moduleCatToCycles = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨x, hx⟩ ⟨a, ha⟩
        have hxa : S0.f.hom a = x := congrArg Subtype.val ha
        rw [Submodule.mem_bot]
        apply Subtype.ext
        change x = 0
        rw [← hxa]
        rfl
      let eKer : LinearMap.ker (C.sc 0).g.hom ≃ₗ[k] LinearMap.ker S0.g.hom :=
        LinearEquiv.ofEq _ _ hker
      let eQuot : (LinearMap.ker (C.sc 0).g.hom ⧸ LinearMap.range (C.sc 0).moduleCatToCycles) ≃ₗ[k]
          (LinearMap.ker S0.g.hom ⧸ LinearMap.range S0.moduleCatToCycles) :=
        (Submodule.quotEquivOfEq _ _ hrangeC).trans
          ((Submodule.quotEquivOfEqBot _ rfl).trans
            (eKer.trans ((Submodule.quotEquivOfEqBot _ rfl).symm.trans
              (Submodule.quotEquivOfEq _ _ hrangeS0.symm))))
      exact eC.trans (eQuot.trans eS0.symm)
    let S0dual : ShortComplex (ModuleCat.{u} k) :=
      ShortComplex.mk (ModuleCat.ofHom (LinearMap.dualMap S0.g.hom))
        (ModuleCat.ofHom (LinearMap.dualMap S0.f.hom))
        (by ext φ x; simp [S0])
    have hp0 : (ComplexShape.down ℤ).prev (0 : ℤ) = (1 : ℤ) := downInt_prev 0
    have hn0 : (ComplexShape.down ℤ).next (0 : ℤ) = (-1 : ℤ) := downInt_next 0
    have hX1 : ((dualChainComplex k C).sc (0 : ℤ)).X₁ = S0dual.X₁ := by
      change (dualChainComplex k C).X ((ComplexShape.down ℤ).prev 0) =
        ModuleCat.of k (Module.Dual k (C.X 1))
      rw [hp0]; rfl
    have hX3 : ((dualChainComplex k C).sc (0 : ℤ)).X₃ = ModuleCat.of k PUnit.{u + 1} := by
      change (dualChainComplex k C).X ((ComplexShape.down ℤ).next 0) = _
      rw [hn0]; rfl
    let e3 : ((dualChainComplex k C).sc (0 : ℤ)).X₃ ≅ S0dual.X₃ :=
      eqToIso hX3 ≪≫
        { hom := 0
          inv := 0
          hom_inv_id := by apply ModuleCat.hom_ext; exact LinearMap.ext fun _ ↦ rfl
          inv_hom_id := by apply ModuleCat.hom_ext; ext φ x; simp }
    have hiso : (dualChainComplex k C).sc (0 : ℤ) ≅ S0dual :=
      ShortComplex.isoMk (eqToIso hX1) (Iso.refl _) e3
        (by
          change (eqToIso hX1).hom ≫ ModuleCat.ofHom (LinearMap.dualMap (C.d 0 1).hom) =
            (dualChainComplex k C).d ((ComplexShape.down ℤ).prev 0) 0 ≫ 𝟙 _
          rw [Category.comp_id]
          exact dualChainComplex_d_eq_left k (n := 0) (b := 1) hp0 rfl hX1)
        (by
          have h0 : S0dual.g = 0 := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ; apply LinearMap.ext; intro y
            simp [S0dual, S0]
          have he3 : e3.hom = 0 := by simp [e3]
          rw [h0, he3, Limits.comp_zero, Limits.comp_zero])
    exact (ShortComplex.homologyMapIso hiso).toLinearEquiv.trans
      ((shortComplexDualHomologyEquiv k S0).trans eH0.dualMap)
  | succ m =>
    let S := C.sc (m + 1)
    let Sdual : ShortComplex (ModuleCat.{u} k) :=
      ShortComplex.mk (ModuleCat.ofHom (LinearMap.dualMap S.g.hom))
        (ModuleCat.ofHom (LinearMap.dualMap S.f.hom))
        (by
          ext φ x
          change φ (S.g.hom (S.f.hom x)) = 0
          have h0 := ConcreteCategory.congr_hom S.zero x
          change S.g.hom (S.f.hom x) = 0 at h0
          rw [h0, map_zero])
    have hpD : (ComplexShape.down ℤ).prev ((m + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) := by
      rw [downInt_prev]; omega
    have hnD : (ComplexShape.down ℤ).next ((m + 1 : ℕ) : ℤ) = (m : ℤ) := by
      rw [downInt_next]; omega
    have hpC : (ComplexShape.up ℕ).prev (m + 1) = m := upNat_prev_succ m
    have hnC : (ComplexShape.up ℕ).next (m + 1) = m + 2 := upNat_next (m + 1)
    have hX1 : ((dualChainComplex k C).sc ((m + 1 : ℕ) : ℤ)).X₁ = Sdual.X₁ := by
      change (dualChainComplex k C).X ((ComplexShape.down ℤ).prev ((m + 1 : ℕ) : ℤ)) =
        ModuleCat.of k (Module.Dual k (C.X ((ComplexShape.up ℕ).next (m + 1))))
      rw [hpD, hnC]; rfl
    have hX3 : ((dualChainComplex k C).sc ((m + 1 : ℕ) : ℤ)).X₃ = Sdual.X₃ := by
      change (dualChainComplex k C).X ((ComplexShape.down ℤ).next ((m + 1 : ℕ) : ℤ)) =
        ModuleCat.of k (Module.Dual k (C.X ((ComplexShape.up ℕ).prev (m + 1))))
      rw [hnD, hpC]; rfl
    have hiso : (dualChainComplex k C).sc ((m + 1 : ℕ) : ℤ) ≅ Sdual :=
      ShortComplex.isoMk (eqToIso hX1) (Iso.refl _) (eqToIso hX3)
        (by
          change (eqToIso hX1).hom ≫ ModuleCat.ofHom (LinearMap.dualMap (C.d (m + 1) _).hom) =
            (dualChainComplex k C).d _ ((m + 1 : ℕ) : ℤ) ≫ 𝟙 _
          rw [Category.comp_id]
          exact dualChainComplex_d_eq_left k (n := m + 1) hpD hnC hX1)
        (by
          change 𝟙 _ ≫ ModuleCat.ofHom (LinearMap.dualMap (C.d _ (m + 1)).hom) =
            (dualChainComplex k C).d ((m + 1 : ℕ) : ℤ) _ ≫ (eqToIso hX3).hom
          rw [Category.id_comp]
          exact dualChainComplex_d_eq_right k (m := m) hnD hpC hX3)
    exact (ShortComplex.homologyMapIso hiso).toLinearEquiv.trans
      (shortComplexDualHomologyEquiv k S)

/-- In all negative degrees `Int.negSucc m`, `dualChainComplex k C` has `Subsingleton` homology. -/
theorem subsingleton_dualChainComplex_homology_negSucc
    (C : CochainComplex (ModuleCat.{u} k) ℕ) (m : ℕ) :
    Subsingleton ((dualChainComplex k C).homology (Int.negSucc m)) := by
  have hzero : IsZero ((dualChainComplex k C).X (Int.negSucc m)) := by
    change IsZero (ModuleCat.of k PUnit.{u + 1})
    exact ModuleCat.isZero_of_subsingleton _
  have hH : IsZero ((dualChainComplex k C).homology (Int.negSucc m)) :=
    ((dualChainComplex k C).sc (Int.negSucc m)).isZero_homology_of_isZero_X₂ hzero
  refine ⟨fun a b ↦ ?_⟩
  have heq : (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ a)) =
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ b)) :=
    hH.eq_of_tgt _ _
  simpa using ConcreteCategory.congr_hom heq (1 : k)

end DualChainComplex

section BorelMooreComplex

/-- Strictly covariant functor `Opens X ⥤ X.Sheaf (ModuleCat.{u} k)` sending `U ↦ j_! k_U`. -/
def openExtensionByZeroFunctor (X : TopCat.{u}) (k : Type u) [Field k] :
    Opens X ⥤ X.Sheaf (ModuleCat.{u} k) where
  obj U := OpenExtensionByZero.sheaf (X := X) k U
  map {U V} h := OpenExtensionByZero.supportInclusion (X := X) k (leOfHom h)
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply TopCat.Presheaf.ext
    intro W
    apply ModuleCat.hom_ext
    ext s
    rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    apply TopCat.Presheaf.ext
    intro W
    apply ModuleCat.hom_ext
    ext s
    rfl

/-- Global sections functor on `k`-module sheaves over `X` taking values in `ModuleCat.{u} k`. -/
def moduleGlobalSections (X : TopCat.{u}) (k : Type u) [Field k] :
    X.Sheaf (ModuleCat.{u} k) ⥤ ModuleCat.{u} k where
  obj F := F.1.obj (op ⊤)
  map f := f.1.app (op ⊤)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (X : TopCat.{u}) (k : Type u) [Field k] :
    (moduleGlobalSections X k).Additive where
  map_add := rfl

/-- Strictly covariant Godement global-section cochain complex functor
`U ↦ Γ(X, I^•(j_! k_U))` in `CochainComplex (ModuleCat.{u} k) ℕ`. -/
def borelMooreCochainFunctor (X : TopCat.{u}) (k : Type u) [Field k] :
    Opens X ⥤ CochainComplex (ModuleCat.{u} k) ℕ :=
  openExtensionByZeroFunctor X k ⋙
    godementComplexFunctor X k ⋙
    (moduleGlobalSections X k).mapHomologicalComplex (ComplexShape.up ℕ)

/-- **Lurie's Borel–Moore complex** `H_BM(U) := Γ(X, I^•(j_! k_U))^*` (HTT Counterexample 6.5.4.8,
printed p. 685), strictly contravariant in `U : Opens X`. -/
def borelMooreFunctor (X : TopCat.{u}) (k : Type u) [Field k] :
    (Opens X)ᵒᵖ ⥤ ChainComplex (ModuleCat.{u} k) ℤ :=
  (borelMooreCochainFunctor X k).op ⋙ dualChainComplexFunctor k

/-- The Borel–Moore chain complex `H_BM(U) : ChainComplex (ModuleCat.{u} k) ℤ` of an open subset
`U : Opens X`. -/
abbrev borelMooreComplex (X : TopCat.{u}) (k : Type u) [Field k] (U : Opens X) :
    ChainComplex (ModuleCat.{u} k) ℤ :=
  (borelMooreFunctor X k).obj (op U)

/-- Forgetting `k`-scalars identifies the homology of `(borelMooreCochainFunctor X k).obj U`
with `scalarSectionComplex X k (godementResolution k (OpenExtensionByZero.sheaf k U))`, hence with
`moduleH (OpenExtensionByZero.sheaf k U) n`. -/
def borelMooreCochainHomologyEquiv (X : TopCat.{u}) (k : Type u) [Field k] (U : Opens X) (n : ℕ) :
    (((borelMooreCochainFunctor X k).obj U).homology n : Type u) ≃+
      moduleH (X := X) (OpenExtensionByZero.sheaf (X := X) k U) n := by
  let F := OpenExtensionByZero.sheaf (X := X) k U
  let I := godementResolution k F
  let forget : ModuleCat.{u} k ⥤ AddCommGrpCat.{u} := forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}
  let eC : ((forget.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((borelMooreCochainFunctor X k).obj U)) ≅
      ResolutionGlobalSections.scalarSectionComplex X k I :=
    eqToIso (HomologicalComplex.ext rfl (fun i j _ ↦ by
      change ((forget.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((borelMooreCochainFunctor X k).obj U)).d i j ≫ 𝟙 _ =
        𝟙 _ ≫ (ResolutionGlobalSections.scalarSectionComplex X k I).d i j
      rw [Category.comp_id, Category.id_comp]
      rfl))
  let e1 : (((borelMooreCochainFunctor X k).obj U).homology n : Type u) ≃+
      (((forget.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((borelMooreCochainFunctor X k).obj U)).homology n : Type u) :=
    ((((borelMooreCochainFunctor X k).obj U).sc n).mapHomologyIso forget).symm.addCommGroupIsoToAddEquiv
  let e2 : (((forget.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((borelMooreCochainFunctor X k).obj U)).homology n : Type u) ≃+
      ((ResolutionGlobalSections.scalarSectionComplex X k I).homology n : Type u) :=
    ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n).mapIso
      eC).addCommGroupIsoToAddEquiv
  exact e1.trans (e2.trans (ResolutionGlobalSections.scalarResolutionEquiv X k I n).symm)

/-- **Chart Borel–Moore acyclicity (HTT Counterexample 6.5.4.8)**: For every Hilbert-cube chart
`c : ChartData`, every field `k`, and every integer degree `m : ℤ`, the Borel–Moore homology
`H_m(H_BM(c.openOpens))` vanishes (`Subsingleton`). -/
theorem borelMooreComplex_chart_acyclic (k : Type u) [Field k] (c : ChartData) (m : ℤ) :
    Subsingleton ((borelMooreComplex (TopCat.of HilbertCube.{u}) k c.openOpens).homology m) := by
  cases m with
  | ofNat n =>
    have hsubH : Subsingleton (moduleH (X := TopCat.of HilbertCube.{u})
        (OpenExtensionByZero.sheaf k c.openOpens) n) :=
      subsingleton_moduleH_chartOpen c k n
    have hsubC : Subsingleton (((borelMooreCochainFunctor (TopCat.of HilbertCube.{u}) k).obj
        c.openOpens).homology n) :=
      (borelMooreCochainHomologyEquiv (TopCat.of HilbertCube.{u}) k c.openOpens n).injective.subsingleton
    have : Subsingleton (Module.Dual k (((borelMooreCochainFunctor
        (TopCat.of HilbertCube.{u}) k).obj c.openOpens).homology n)) := by
      refine ⟨fun φ ψ ↦ ?_⟩
      ext x
      rw [@Subsingleton.elim _ hsubC x 0, map_zero, map_zero]
    exact (dualChainComplexHomologyEquiv k
      ((borelMooreCochainFunctor (TopCat.of HilbertCube.{u}) k).obj c.openOpens) n).injective.subsingleton
  | negSucc r =>
    exact subsingleton_dualChainComplex_homology_negSucc k _ r

/-- **Global Hilbert-cube Borel–Moore degree-`0` homology is nontrivial** for every field `k`
(arbitrary characteristic, arbitrary universe). -/
theorem nontrivial_borelMooreComplex_hilbertCube_zero (k : Type u) [Field k] :
    Nontrivial ((borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤).homology 0) := by
  let eH : (((borelMooreCochainFunctor (TopCat.of HilbertCube.{u}) k).obj ⊤).homology 0 : Type u) ≃+ k :=
    (borelMooreCochainHomologyEquiv (TopCat.of HilbertCube.{u}) k ⊤ 0).trans
      (moduleH_hilbertCube_zero_equiv k)
  let x₀ := eH.symm (1 : k)
  have hx₀ : x₀ ≠ 0 := fun h ↦ one_ne_zero (α := k) (by simpa [x₀] using congrArg eH h)
  let S : Submodule k _ := Submodule.span k {x₀}
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  let f₀ : S →ₗ[k] k :=
    { toFun := fun v ↦ (Submodule.mem_span_singleton.mp v.2).choose
      map_add' := fun u v ↦ by
        have hu := (Submodule.mem_span_singleton.mp u.2).choose_spec
        have hv := (Submodule.mem_span_singleton.mp v.2).choose_spec
        have huv := (Submodule.mem_span_singleton.mp (u + v).2).choose_spec
        have h : ((Submodule.mem_span_singleton.mp (u + v).2).choose -
            ((Submodule.mem_span_singleton.mp u.2).choose +
              (Submodule.mem_span_singleton.mp v.2).choose)) • x₀ = 0 := by
          rw [sub_smul, add_smul, huv, hu, hv]; simp
        exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hx₀)
      map_smul' := fun c u ↦ by
        have hu := (Submodule.mem_span_singleton.mp u.2).choose_spec
        have hcu := (Submodule.mem_span_singleton.mp (c • u).2).choose_spec
        have h : ((Submodule.mem_span_singleton.mp (c • u).2).choose -
            c * (Submodule.mem_span_singleton.mp u.2).choose) • x₀ = 0 := by
          rw [sub_smul, mul_smul, hcu, hu]; simp
        exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hx₀) }
  let φ : Module.Dual k _ := f₀.comp (Submodule.projectionOnto S C hC)
  have hφ : φ x₀ = 1 := by
    have hmem : x₀ ∈ S := Submodule.subset_span (Set.mem_singleton x₀)
    change f₀ (Submodule.projectionOnto S C hC x₀) = 1
    rw [Submodule.projectionOnto_apply_left hC ⟨x₀, hmem⟩]
    have h1 := (Submodule.mem_span_singleton.mp hmem).choose_spec
    have h : ((Submodule.mem_span_singleton.mp hmem).choose - 1) • x₀ = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hx₀)
  have hφ_ne : φ ≠ 0 := fun h ↦ one_ne_zero (α := k) (by simpa [h] using hφ.symm)
  have : Nontrivial (Module.Dual k (((borelMooreCochainFunctor
      (TopCat.of HilbertCube.{u}) k).obj ⊤).homology 0)) := ⟨⟨φ, 0, hφ_ne⟩⟩
  exact (dualChainComplexHomologyEquiv k
    ((borelMooreCochainFunctor (TopCat.of HilbertCube.{u}) k).obj ⊤) 0).symm.injective.nontrivial

/-- **Chain contractibility over a field**: every acyclic `ℤ`-indexed chain complex of `k`-vector
spaces admits a chain homotopy `Homotopy (𝟙 C) 0`. -/
theorem nonempty_homotopy_id_zero_of_acyclic {k : Type u} [Field k]
    (C : ChainComplex (ModuleCat.{u} k) ℤ) (hC : ∀ m : ℤ, Subsingleton (C.homology m)) :
    Nonempty (Homotopy (𝟙 C) 0) := by
  classical
  let Z (m : ℤ) : Submodule k (C.X m) := LinearMap.ker (C.d m (m - 1)).hom
  have hEx (m : ℤ) : ∀ x ∈ Z m, ∃ y : C.X (m + 1), (C.d (m + 1) m).hom y = x := by
    intro x hx
    have hsub : Subsingleton ((C.sc m).homology) := hC m
    have hprev : (ComplexShape.down ℤ).prev m = m + 1 := downInt_prev m
    have hnext : (ComplexShape.down ℤ).next m = m - 1 := downInt_next m
    have hx' : x ∈ LinearMap.ker (C.sc m).g.hom := by
      change (C.d m ((ComplexShape.down ℤ).next m)).hom x = 0
      let fn : C.X (m - 1) ⟶ C.X ((ComplexShape.down ℤ).next m) := eqToHom (congrArg C.X hnext.symm)
      have hd : C.d m (m - 1) ≫ fn = C.d m ((ComplexShape.down ℤ).next m) := by
        dsimp only [fn]; revert hnext; generalize (ComplexShape.down ℤ).next m = a; rintro rfl; simp
      exact (ConcreteCategory.congr_hom hd x).symm.trans
        (by change fn.hom ((C.d m (m - 1)).hom x) = 0; rw [hx, map_zero])
    let e := (C.sc m).moduleCatHomologyIso.toLinearEquiv
    have : Subsingleton (LinearMap.ker (C.sc m).g.hom ⧸ LinearMap.range (C.sc m).moduleCatToCycles) :=
      e.symm.injective.subsingleton
    have hq0 : (Submodule.Quotient.mk ⟨x, hx'⟩ :
        LinearMap.ker (C.sc m).g.hom ⧸ LinearMap.range (C.sc m).moduleCatToCycles) = 0 :=
      Subsingleton.elim _ _
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq0
    have hyval : (C.d ((ComplexShape.down ℤ).prev m) m).hom y = x := congrArg Subtype.val hy
    let fp : C.X ((ComplexShape.down ℤ).prev m) ⟶ C.X (m + 1) := eqToHom (congrArg C.X hprev)
    refine ⟨fp.hom y, ?_⟩
    have hd : fp ≫ C.d (m + 1) m = C.d ((ComplexShape.down ℤ).prev m) m := by
      dsimp only [fp]; revert hprev; generalize (ComplexShape.down ℤ).prev m = a; rintro rfl; simp
    exact (ConcreteCategory.congr_hom hd y).trans hyval
  choose S hS using fun m : ℤ ↦ Submodule.exists_isCompl (Z m)
  have hsum_proj (m : ℤ) (v : C.X m) :
      (Submodule.projectionOnto (Z m) (S m) (hS m) v : C.X m) +
        (Submodule.projectionOnto (S m) (Z m) (hS m).symm v : C.X m) = v := by
    have h := (Submodule.prodEquivOfIsCompl (Z m) (S m) (hS m)).apply_symm_apply v
    have h1 : (Submodule.projectionOnto (Z m) (S m) (hS m) v) =
        ((Submodule.prodEquivOfIsCompl (Z m) (S m) (hS m)).symm v).1 := rfl
    have h2 : (Submodule.projectionOnto (S m) (Z m) (hS m).symm v) =
        ((Submodule.prodEquivOfIsCompl (Z m) (S m) (hS m)).symm v).2 := by
      have hcomm : (Submodule.prodEquivOfIsCompl (S m) (Z m) (hS m).symm).symm v =
          (((Submodule.prodEquivOfIsCompl (Z m) (S m) (hS m)).symm v).2,
           ((Submodule.prodEquivOfIsCompl (Z m) (S m) (hS m)).symm v).1) := by
        apply (Submodule.prodEquivOfIsCompl (S m) (Z m) (hS m).symm).injective
        rw [LinearEquiv.apply_symm_apply]
        change v = (((Submodule.prodEquivOfIsCompl (Z m) (S m) (hS m)).symm v).2 : C.X m) +
            (((Submodule.prodEquivOfIsCompl (Z m) (S m) (hS m)).symm v).1 : C.X m)
        rw [add_comm]
        exact h.symm
      exact congrArg Prod.fst hcomm
    rw [h1, h2]
    exact h
  let dRestr (m : ℤ) : S (m + 1) →ₗ[k] Z m :=
    { toFun := fun y ↦ ⟨(C.d (m + 1) m).hom y.1, by
        change (C.d m (m - 1)).hom ((C.d (m + 1) m).hom y.1) = 0
        exact ConcreteCategory.congr_hom (C.d_comp_d (m + 1) m (m - 1)) y.1⟩
      map_add' := fun a b ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c a ↦ Subtype.ext (map_smul _ _ _) }
  have hdBij (m : ℤ) : Function.Bijective (dRestr m) := by
    constructor
    · intro a b hab
      have h0 : (a.1 - b.1) ∈ Z (m + 1) := by
        change (C.d (m + 1) (m + 1 - 1)).hom (a.1 - b.1) = 0
        rw [add_sub_cancel_right, map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hab)
      have h1 : (a.1 - b.1) ∈ S (m + 1) := Submodule.sub_mem _ a.2 b.2
      have hbot : (a.1 - b.1) ∈ Z (m + 1) ⊓ S (m + 1) := ⟨h0, h1⟩
      rw [(hS (m + 1)).inf_eq_bot] at hbot
      exact Subtype.ext (sub_eq_zero.mp hbot)
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hEx m x hx
      let yZ : Z (m + 1) := Submodule.projectionOnto (Z (m + 1)) (S (m + 1)) (hS (m + 1)) y
      let yS : S (m + 1) := Submodule.projectionOnto (S (m + 1)) (Z (m + 1)) (hS (m + 1)).symm y
      have hsum : yZ.1 + yS.1 = y := hsum_proj (m + 1) y
      refine ⟨yS, Subtype.ext ?_⟩
      change (C.d (m + 1) m).hom yS.1 = x
      have hyZ0 : (C.d (m + 1) m).hom yZ.1 = 0 := by
        have hz := yZ.2
        change (C.d (m + 1) (m + 1 - 1)).hom yZ.1 = 0 at hz
        rwa [add_sub_cancel_right] at hz
      have hadd := congrArg (C.d (m + 1) m).hom hsum
      rw [map_add, hyZ0, zero_add] at hadd
      exact hadd.trans hy
  let eD (m : ℤ) : S (m + 1) ≃ₗ[k] Z m := LinearEquiv.ofBijective (dRestr m) (hdBij m)
  let hMap (m : ℤ) : C.X m ⟶ C.X (m + 1) :=
    ModuleCat.ofHom (((S (m + 1)).subtype.comp (eD m).symm.toLinearMap).comp
      (Submodule.projectionOnto (Z m) (S m) (hS m)))
  have hterm1_gen (j : ℤ) (v : S (j + 1)) :
      (hMap j).hom ((C.d (j + 1) j).hom v.1) = v.1 := by
    have hmemZ : (C.d (j + 1) j).hom v.1 ∈ Z j := (dRestr j v).2
    change ((eD j).symm (Submodule.projectionOnto (Z j) (S j) (hS j)
      ((C.d (j + 1) j).hom v.1))).1 = v.1
    rw [Submodule.projectionOnto_apply_left (hS j) ⟨(C.d (j + 1) j).hom v.1, hmemZ⟩]
    exact congrArg Subtype.val ((eD j).symm_apply_apply v)
  refine ⟨{
    hom := fun i j ↦ if hij : j = i + 1 then hMap i ≫ eqToHom (by rw [hij]) else 0
    zero := fun i j hij ↦ by
      simp only [ComplexShape.down_Rel] at hij
      have hne : j ≠ i + 1 := by omega
      simp [hne]
    comm := fun i ↦ by
      have hd : dNext i (fun i j ↦ if hij : j = i + 1 then hMap i ≫ eqToHom (by rw [hij]) else 0) =
          C.d i (i - 1) ≫ hMap (i - 1) ≫ eqToHom (by rw [sub_add_cancel]) := by
        rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp [ComplexShape.down_Rel])]
        simp
      have hp : prevD i (fun i j ↦ if hij : j = i + 1 then hMap i ≫ eqToHom (by rw [hij]) else 0) =
          hMap i ≫ C.d (i + 1) i := by
        rw [prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp [ComplexShape.down_Rel])]
        simp
      change 𝟙 (C.X i) = _ + 0
      rw [add_zero, hd, hp]
      ext x
      let xZ : Z i := Submodule.projectionOnto (Z i) (S i) (hS i) x
      let xS : S i := Submodule.projectionOnto (S i) (Z i) (hS i).symm x
      have hsum : xZ.1 + xS.1 = x := hsum_proj i x
      have hterm2 : (C.d (i + 1) i).hom ((hMap i).hom x) = xZ.1 :=
        congrArg Subtype.val ((eD i).apply_symm_apply xZ)
      have hterm1 : (hMap (i - 1) ≫ eqToHom (by rw [sub_add_cancel])).hom
          ((C.d i (i - 1)).hom x) = xS.1 := by
        have hxZ0 : (C.d i (i - 1)).hom xZ.1 = 0 := xZ.2
        have hdx : (C.d i (i - 1)).hom x = (C.d i (i - 1)).hom xS.1 := by
          rw [← hsum, map_add, hxZ0, zero_add]
        rw [hdx]
        have hEqGen : ∀ (a : ℤ) (ha : i - 1 + 1 = a) (v : S a),
            (hMap (i - 1) ≫ eqToHom (congrArg C.X ha)).hom ((C.d a (i - 1)).hom v.1) = v.1 := by
          intro a ha v
          subst ha
          simp only [eqToHom_refl, Category.comp_id]
          exact hterm1_gen (i - 1) v
        exact hEqGen i (sub_add_cancel i 1) xS
      change x = (hMap (i - 1) ≫ eqToHom _).hom ((C.d i (i - 1)).hom x) +
        (C.d (i + 1) i).hom ((hMap i).hom x)
      rw [hterm1, hterm2, add_comm, hsum] }⟩

end BorelMooreComplex

/-! ### Section 5: `Mod(k)` Cosimplicial Limit `lim H_BM(U_•) ≃ 0` & Failure of Hyperdescent -/

section ModCatLimit

open HigherToposTheory.ChainComplexMappingGroups
open HigherToposTheory.ChainComplexMappingComposition
open LeanFormalizations.Quasicategories (IsFinal rightMappingSingular rightMappingAdjunction)

/-- The `∞`-category `Mod(k)` of chain complexes of `k`-vector spaces, realized as the homotopy
coherent nerve of `ChainComplex (ModuleCat.{u} k) ℤ` with its locally Kan Dold–Kan /
Alexander–Whitney simplicial enrichment. -/
abbrev ModCat (k : Type u) [Field k] : SSet.{u + 1} :=
  chainComplexCoherentNerve (ModuleCat.{u} k)

instance quasicategory_modCat (k : Type u) [Field k] : (ModCat k).Quasicategory :=
  quasicategory_chainComplexCoherentNerve (ModuleCat.{u} k)

/-- The zero chain complex `0 : ChainComplex (ModuleCat.{u} k) ℤ` with `PUnit` in every degree. -/
def zeroChainComplex (k : Type u) [Field k] : ChainComplex (ModuleCat.{u} k) ℤ where
  X _ := ModuleCat.of k PUnit.{u + 1}
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- Vertex of `ModCat k` corresponding to a chain complex `C : ChainComplex (ModuleCat.{u} k) ℤ`. -/
abbrev modCatVertex {k : Type u} [Field k] (C : ChainComplex (ModuleCat.{u} k) ℤ) :
    (ModCat k) _⦋0⦌ :=
  letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
  simplicialNerveVertex C

/-- `mappingSimplicialSet C (zeroChainComplex k)` is subsingleton in every degree. -/
theorem subsingleton_mappingSimplicialSet_zero {k : Type u} [Field k]
    (C : ChainComplex (ModuleCat.{u} k) ℤ) (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((mappingSimplicialSet C (zeroChainComplex k)).obj d) := by
  have hTzero : IsZero (truncatedHomChainComplex C (zeroChainComplex k)) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext
    intro p
    ext x
    apply truncatedHomToCochain_injective C (zeroChainComplex k) p
    ext a b h v
    rfl
  let eqv := CategoryTheory.Abelian.DoldKan.equivalence (A := AddCommGrpCat.{u})
  have : eqv.inverse.IsRightAdjoint := eqv.toAdjunction.isRightAdjoint
  have hTterm : IsTerminal (truncatedHomChainComplex C (zeroChainComplex k)) := hTzero.isTerminal
  have hGterm : IsTerminal (mappingSimplicialAbelianGroup C (zeroChainComplex k)) :=
    hTterm.isTerminalObj eqv.inverse
  have hDterm : IsTerminal ((mappingSimplicialAbelianGroup C (zeroChainComplex k)).obj d) :=
    hGterm.isTerminalObj ((evaluation SimplexCategoryᵒᵖ AddCommGrpCat.{u}).obj d)
  refine ⟨fun a b ↦ ?_⟩
  let a' : (mappingSimplicialAbelianGroup C (zeroChainComplex k)).obj d := a
  let b' : (mappingSimplicialAbelianGroup C (zeroChainComplex k)).obj d := b
  let fa : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
      (mappingSimplicialAbelianGroup C (zeroChainComplex k)).obj d :=
    AddCommGrpCat.ofHom
      { toFun := fun n ↦ n.down • a'
        map_zero' := zero_zsmul a'
        map_add' := fun x y ↦ add_zsmul a' x.down y.down }
  let fb : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
      (mappingSimplicialAbelianGroup C (zeroChainComplex k)).obj d :=
    AddCommGrpCat.ofHom
      { toFun := fun n ↦ n.down • b'
        map_zero' := zero_zsmul b'
        map_add' := fun x y ↦ add_zsmul b' x.down y.down }
  have heq : fa = fb := hDterm.hom_ext fa fb
  have h1 : (1 : ℤ) • a' = (1 : ℤ) • b' := ConcreteCategory.congr_hom heq (ULift.up 1)
  rw [one_zsmul, one_zsmul] at h1
  exact h1

/-- The zero chain complex `0` is a final object of `ModCat k` (`IsFinal (ModCat k)`). -/
theorem isFinal_zeroChainComplex (k : Type u) [Field k] :
    IsFinal (ModCat k) (modCatVertex (zeroChainComplex k)) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  rw [isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace]
  intro x
  let C : ChainComplex (ModuleCat.{u} k) ℤ :=
    simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ) x
  have hx : (simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ)).symm C = x :=
    Equiv.symm_apply_apply _ x
  rw [← hx]
  let L := SSet.uliftFunctor.{u + 1, u}
  let sing := rightMappingSingular.{u + 1} coherentRealizationObjectsIso
  let K : SSet.{u} := mappingSimplicialSet C (zeroChainComplex k)
  have hU : ∀ d, Unique (ULift.{u + 1} (K.obj d)) := fun d ↦
    letI : Subsingleton (K.obj d) := subsingleton_mappingSimplicialSet_zero C d
    uniqueOfSubsingleton (ULift.up (0 : (mappingSimplicialAbelianGroup C (zeroChainComplex k)).obj d))
  have hLift : IsTerminal (L.obj K) :=
    IsTerminal.ofUniqueHom
      (fun Y ↦ ({
        app := fun d ↦ ↾fun _ ↦ (hU d).default
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext
          intro _
          exact ((hU _).uniq _).trans ((hU _).uniq _).symm } : Y ⟶ L.obj K))
      (fun Y f ↦ by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        intro _
        exact (hU _).uniq _)
  let e := simplicialNerveRightMappingULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)
    C (zeroChainComplex k)
  let := (rightMappingAdjunction coherentRealizationObjectsIso).isRightAdjoint
  let h := (hLift.isTerminalObj sing).ofIso e.symm
  suffices ∀ (f : rightMappingSpace
      ((simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ)).symm C)
      (modCatVertex (zeroChainComplex k)) ⟶ ⊤_ SSet.{u + 1}),
      IsIso f → trivialKanFibrations f from
    this _ (isIso_of_isTerminal h terminalIsTerminal (terminal.from _))
  intro f _
  exact trivialKanFibrations.of_isIso f

private theorem eHomEquiv_chainComplex_apply {k : Type u} [Field k]
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} (f : C ⟶ D) :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    ((eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit : (mappingSimplicialSet C D) _⦋0⦌) =
      (vertexAddEquivHom C D).symm f := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  change SSet.unitHomEquiv (mappingSimplicialSet C D)
      ((SSet.unitHomEquiv (mappingSimplicialSet C D)).symm ((vertexAddEquivHom C D).symm f)) = _
  exact (SSet.unitHomEquiv (mappingSimplicialSet C D)).apply_symm_apply _

private theorem delta_one_comp_sigma_zero :
    SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
  ext i; fin_cases i; rfl

private theorem delta_zero_comp_sigma_zero :
    SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
  ext i; fin_cases i; rfl

private theorem sset_delta_eq_simplicialObj_delta (A : SimplicialObject AddCommGrpCat.{u})
    {n : ℕ} (i : Fin (n + 2)) (x : ((A ⋙ forget AddCommGrpCat.{u}) : SSet.{u}) _⦋n + 1⦌) :
    CategoryTheory.SimplicialObject.δ (X := (A ⋙ forget AddCommGrpCat.{u} : SSet.{u})) i x =
      (A.δ i).hom x := rfl

private theorem normalizedMooreComplex_arrow_comp_δ₁ (A : SimplicialObject AddCommGrpCat.{u})
    (w : (CategoryTheory.Abelian.DoldKan.N.obj A).X 1) :
    (A.δ (1 : Fin 2)).hom ((AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom w) = 0 := by
  have hkerEq : AlgebraicTopology.NormalizedMooreComplex.objX A 1 =
      kernelSubobject (A.δ (1 : Fin 2)) := by
    dsimp only [AlgebraicTopology.NormalizedMooreComplex.objX]
    have hfin : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    rw [hfin, Finset.inf_singleton]
    rfl
  have hfac : (AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow ≫ A.δ (1 : Fin 2) = 0 := by
    rw [hkerEq]
    exact kernelSubobject_arrow_comp _
  exact ConcreteCategory.congr_hom hfac w

private theorem normalizedMooreComplex_toEdge {A : SimplicialObject AddCommGrpCat.{u}}
    (w : (CategoryTheory.Abelian.DoldKan.N.obj A).X 1) (v₀ : A.obj (op ⦋0⦌)) :
    let x₁ : A.obj (op ⦋1⦌) :=
      (AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom w +
        (A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀
    (A.δ (1 : Fin 2)).hom x₁ = v₀ ∧
      (A.δ (0 : Fin 2)).hom x₁ =
        (A.δ (0 : Fin 2)).hom ((AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom w) + v₀ := by
  intro x₁
  have hσ1 : (A.δ (1 : Fin 2)).hom ((A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀) = v₀ := by
    change (A.map (SimplexCategory.δ (1 : Fin 2)).op).hom
      ((A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀) = _
    rw [← ConcreteCategory.comp_apply, ← A.map_comp, ← op_comp, delta_one_comp_sigma_zero,
      op_id, A.map_id]
    rfl
  have hσ0 : (A.δ (0 : Fin 2)).hom ((A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀) = v₀ := by
    change (A.map (SimplexCategory.δ (0 : Fin 2)).op).hom
      ((A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀) = _
    rw [← ConcreteCategory.comp_apply, ← A.map_comp, ← op_comp, delta_zero_comp_sigma_zero,
      op_id, A.map_id]
    rfl
  refine ⟨?_, ?_⟩
  · dsimp only [x₁]
    rw [map_add, normalizedMooreComplex_arrow_comp_δ₁ A w, zero_add, hσ1]
  · dsimp only [x₁]
    rw [map_add, hσ0]

/-- Two chain homotopic morphisms `f, g : C ⟶ D` define the same morphism in `h(ModCat k)`. -/
theorem homMk_simplicialNerveEdge_eq_of_homotopy {k : Type u} [Field k]
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} {f g : C ⟶ D} (h : Homotopy f g) :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    SSet.HomotopyCategory.homMk (simplicialNerveEdge f) =
      SSet.HomotopyCategory.homMk (simplicialNerveEdge g) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  apply (homMk_simplicialNerveEdge_eq_iff f g).2
  let A := mappingSimplicialAbelianGroup C D
  let w := mooreBoundaryWitnessOfHomotopy h
  let v₀ := (vertexAddEquivHom C D).symm g
  let x₁ : A.obj (op ⦋1⦌) :=
    (AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom w +
      (A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀
  obtain ⟨hd1, hd0_raw⟩ := normalizedMooreComplex_toEdge (A := A) w v₀
  have hw0 : (A.δ (0 : Fin 2)).hom
      ((AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom w) =
      (vertexAddEquivHom C D).symm f - v₀ := by
    have h1 := ConcreteCategory.congr_hom (mooreBoundaryToVertices_eq_δ₀ C D) w
    exact h1.symm.trans (mooreBoundaryToVertices_witnessOfHomotopy h)
  have hd0 : (A.δ (0 : Fin 2)).hom x₁ = (vertexAddEquivHom C D).symm f := by
    rw [hd0_raw, hw0, sub_add_cancel]
  let e : Edge (X := C ⟶[SSet.{u}] D)
      ((eHomEquiv SSet.{u} g).app (op ⦋0⦌) PUnit.unit)
      ((eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit) :=
    Edge.mk (x₁ : (mappingSimplicialSet C D) _⦋1⦌)
      ((sset_delta_eq_simplicialObj_delta A 1 x₁).trans
        (hd1.trans (eHomEquiv_chainComplex_apply g).symm))
      ((sset_delta_eq_simplicialObj_delta A 0 x₁).trans
        (hd0.trans (eHomEquiv_chainComplex_apply f).symm))
  exact (simplicialHomClassFunctor_map_eq_of_edge e).symm

/-- Converse: two morphisms `f, g : C ⟶ D` agreeing in `h(ModCat k)` are chain homotopic. -/
theorem nonempty_homotopy_of_homMk_simplicialNerveEdge_eq {k : Type u} [Field k]
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} {f g : C ⟶ D}
    (h : letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
      SSet.HomotopyCategory.homMk (simplicialNerveEdge f) =
        SSet.HomotopyCategory.homMk (simplicialNerveEdge g)) :
    Nonempty (Homotopy f g) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  have hcomp := (homMk_simplicialNerveEdge_eq_iff f g).1 h
  let A := mappingSimplicialAbelianGroup C D
  let R : A.obj (op ⦋0⦌) → A.obj (op ⦋0⦌) → Prop :=
    fun v₁ v₂ ↦ Nonempty (Homotopy (vertexAddEquivHom C D v₁) (vertexAddEquivHom C D v₂))
  have hR_equiv : Equivalence R :=
    ⟨fun v ↦ ⟨Homotopy.refl _⟩, fun ⟨h⟩ ↦ ⟨h.symm⟩, fun ⟨h₁⟩ ⟨h₂⟩ ↦ ⟨h₁.trans h₂⟩⟩
  have hedge : ∀ (v₁ v₂ : (mappingSimplicialSet C D) _⦋0⦌) (e : Edge v₁ v₂),
      Quotient.mk ⟨R, hR_equiv⟩ v₁ = Quotient.mk ⟨R, hR_equiv⟩ v₂ := by
    intro v₁ v₂ e
    apply Quotient.sound
    change Nonempty (Homotopy (vertexAddEquivHom C D v₁) (vertexAddEquivHom C D v₂))
    let u₁ : A.obj (op ⦋0⦌) := v₁
    let u₂ : A.obj (op ⦋0⦌) := v₂
    let e₁ : A.obj (op ⦋1⦌) := e.edge
    let z : A.obj (op ⦋1⦌) := e₁ - (A.map (SimplexCategory.σ (0 : Fin 1)).op).hom u₁
    have hz1 : (A.δ (1 : Fin 2)).hom z = 0 := by
      dsimp only [z]
      rw [map_sub]
      have he1 : (A.δ (1 : Fin 2)).hom e₁ = u₁ := e.src_eq
      have hσ1 : (A.δ (1 : Fin 2)).hom
          ((A.map (SimplexCategory.σ (0 : Fin 1)).op).hom u₁) = u₁ := by
        change (A.map (SimplexCategory.δ (1 : Fin 2)).op).hom
          ((A.map (SimplexCategory.σ (0 : Fin 1)).op).hom u₁) = _
        rw [← ConcreteCategory.comp_apply, ← A.map_comp, ← op_comp, delta_one_comp_sigma_zero,
          op_id, A.map_id]
        rfl
      rw [he1, hσ1, sub_self]
    have hz0 : (A.δ (0 : Fin 2)).hom z = u₂ - u₁ := by
      dsimp only [z]
      rw [map_sub]
      have he0 : (A.δ (0 : Fin 2)).hom e₁ = u₂ := e.tgt_eq
      have hσ0 : (A.δ (0 : Fin 2)).hom
          ((A.map (SimplexCategory.σ (0 : Fin 1)).op).hom u₁) = u₁ := by
        change (A.map (SimplexCategory.δ (0 : Fin 2)).op).hom
          ((A.map (SimplexCategory.σ (0 : Fin 1)).op).hom u₁) = _
        rw [← ConcreteCategory.comp_apply, ← A.map_comp, ← op_comp, delta_zero_comp_sigma_zero,
          op_id, A.map_id]
        rfl
      rw [he0, hσ0]
    have hmem : u₂ - u₁ ∈ (mooreBoundaryToVertices C D).hom.range := by
      have hkerEq : AlgebraicTopology.NormalizedMooreComplex.objX A 1 =
          kernelSubobject (A.δ (1 : Fin 2)) := by
        dsimp only [AlgebraicTopology.NormalizedMooreComplex.objX]
        have hfin : (Finset.univ : Finset (Fin 1)) = {0} := by decide
        rw [hfin, Finset.inf_singleton]
        rfl
      let zMap : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A.obj (op ⦋1⦌) :=
        AddCommGrpCat.ofHom
          { toFun := fun n ↦ n.down • z
            map_zero' := zero_zsmul z
            map_add' := fun a b ↦ add_zsmul z a.down b.down }
      let lz : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
          (AlgebraicTopology.NormalizedMooreComplex.objX A 1 : AddCommGrpCat.{u}) :=
        kernel.lift (A.δ (1 : Fin 2)) zMap (by
          ext n
          change (A.δ (1 : Fin 2)).hom (n.down • z) = 0
          rw [map_zsmul, hz1, smul_zero]) ≫
          (kernelSubobjectIso (A.δ (1 : Fin 2))).inv ≫
          Subobject.ofLE _ _ (le_of_eq hkerEq.symm)
      refine ⟨lz.hom (ULift.up 1), ?_⟩
      rw [mooreBoundaryToVertices_eq_δ₀]
      have hlz_arrow : lz ≫ (AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow = zMap := by
        dsimp only [lz]
        rw [Category.assoc, Category.assoc, Subobject.ofLE_arrow,
          kernelSubobject_arrow', kernel.lift_ι]
      have hval : (AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom (lz.hom (ULift.up 1)) = z := by
        have h1 := ConcreteCategory.congr_hom hlz_arrow (ULift.up 1)
        change (AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom (lz.hom (ULift.up 1)) =
          (1 : ℤ) • z at h1
        rw [one_zsmul] at h1
        exact h1
      change (A.δ (0 : Fin 2)).hom
        ((AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom (lz.hom (ULift.up 1))) = u₂ - u₁
      rw [hval, hz0]
    obtain ⟨h21⟩ := (sub_mem_range_mooreBoundaryToVertices_iff_homotopy C D u₂ u₁).1 hmem
    exact ⟨h21.symm⟩
  have hQ := congrArg (SSet.π₀.lift (X := mappingSimplicialSet C D)
    (fun v ↦ Quotient.mk ⟨R, hR_equiv⟩ v) hedge) hcomp
  have hrel : R ((eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit)
      ((eHomEquiv SSet.{u} g).app (op ⦋0⦌) PUnit.unit) :=
    Quotient.exact hQ
  rw [eHomEquiv_chainComplex_apply f, eHomEquiv_chainComplex_apply g] at hrel
  simpa [R] using hrel

/-- Every chain-contractible complex `C` (`Nonempty (Homotopy (𝟙 C) 0)`) is final in `ModCat k`. -/
theorem isFinal_of_homotopy_id_zero {k : Type u} [Field k]
    {C : ChainComplex (ModuleCat.{u} k) ℤ} (h : Nonempty (Homotopy (𝟙 C) 0)) :
    IsFinal (ModCat k) (modCatVertex C) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  have : (SimplicialNerve (ChainComplex (ModuleCat.{u} k) ℤ)).Quasicategory :=
    quasicategory_chainComplexCoherentNerve (ModuleCat.{u} k)
  obtain ⟨hc⟩ := h
  have hIso : SSet.HomotopyCategory.mk (simplicialNerveVertex C) ≅
      SSet.HomotopyCategory.mk (simplicialNerveVertex (zeroChainComplex k)) :=
    { hom := SSet.HomotopyCategory.homMk (simplicialNerveEdge (0 : C ⟶ zeroChainComplex k))
      inv := SSet.HomotopyCategory.homMk (simplicialNerveEdge (0 : zeroChainComplex k ⟶ C))
      hom_inv_id := by
        rw [homMk_simplicialNerveEdge_comp (0 : C ⟶ zeroChainComplex k)
          (0 : zeroChainComplex k ⟶ C), Limits.zero_comp]
        exact (homMk_simplicialNerveEdge_eq_of_homotopy hc).symm.trans
          (by rw [simplicialNerveEdge_id, SSet.HomotopyCategory.homMk_id])
      inv_hom_id := by
        rw [homMk_simplicialNerveEdge_comp (0 : zeroChainComplex k ⟶ C)
          (0 : C ⟶ zeroChainComplex k), Limits.zero_comp]
        have h0 : (0 : zeroChainComplex k ⟶ zeroChainComplex k) = 𝟙 (zeroChainComplex k) := by
          apply HomologicalComplex.hom_ext; intro i; apply ModuleCat.hom_ext; exact LinearMap.ext fun _ ↦ rfl
        rw [h0, simplicialNerveEdge_id, SSet.HomotopyCategory.homMk_id] }
  exact (isTruncatedObject_neg_two_iff_isFinal _).1
    ((isTruncatedObject_iff_of_iso hIso (-2)).2
      ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_zeroChainComplex k)))

/-- Every acyclic chain complex over a field `k` is final in `ModCat k`. -/
theorem isFinal_of_acyclic {k : Type u} [Field k]
    (C : ChainComplex (ModuleCat.{u} k) ℤ) (hC : ∀ m : ℤ, Subsingleton (C.homology m)) :
    IsFinal (ModCat k) (modCatVertex C) :=
  isFinal_of_homotopy_id_zero (nonempty_homotopy_id_zero_of_acyclic C hC)

/-- **Chart basis on `HilbertCube.{u}`** indexed by `ULift.{u} ChartData`. -/
def hilbertCubeChartBasis : ULift.{u} ChartData → Set HilbertCube.{u} :=
  fun c ↦ c.down.openSet

theorem isTopologicalBasis_hilbertCubeChartBasis :
    IsTopologicalBasis (Set.range hilbertCubeChartBasis.{u}) := by
  have hrange : Set.range hilbertCubeChartBasis.{u} = Set.range (fun c : ChartData ↦ c.openSet) := by
    ext s
    constructor
    · rintro ⟨⟨c⟩, rfl⟩; exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨⟨c⟩, rfl⟩
  rw [hrange]
  exact ChartData.isTopologicalBasis_openSet

/-- The `HCFMatching.atlas` on `HilbertCube.{u}` associated to the chart basis `hilbertCubeChartBasis`. -/
def hilbertCubeAtlas : HCFMatching.Charts (HCFMatching.labelSet hilbertCubeChartBasis.{u})
    HilbertCube.{u} :=
  HCFMatching.atlas hilbertCubeChartBasis.{u}
    (HCFMatching.chart_open _ isTopologicalBasis_hilbertCubeChartBasis.{u})

/-- For every simplex `a` of `HCFMatching.labelSet hilbertCubeChartBasis`, its associated
`ChartData` is `a.value (allFace _)`, whose open set equals `hilbertCubeAtlas.dom d a`. -/
def chartOfSimplex (d : SimplexCategoryᵒᵖ)
    (a : (HCFMatching.labelSet hilbertCubeChartBasis.{u}).obj d) : ChartData :=
  (a.value (HCFMatching.allFace d)).down

theorem hilbertCubeAtlas_dom_eq (d : SimplexCategoryᵒᵖ)
    (a : (HCFMatching.labelSet hilbertCubeChartBasis.{u}).obj d) :
    hilbertCubeAtlas.{u}.dom d a = (chartOfSimplex d a).openSet := rfl

/-- Explicit product of a family of `ℤ`-indexed chain complexes of `k`-vector spaces:
`(piChainComplex F).X i = (a : α) → (F a).X i`. -/
def piChainComplex {k : Type u} [Field k] {α : Type u}
    (F : α → ChainComplex (ModuleCat.{u} k) ℤ) : ChainComplex (ModuleCat.{u} k) ℤ where
  X i := ModuleCat.of k (∀ a : α, (F a).X i)
  d i j := ModuleCat.ofHom
    { toFun := fun v a ↦ ((F a).d i j).hom (v a)
      map_add' := fun u v ↦ funext fun a ↦ map_add _ _ _
      map_smul' := fun c v ↦ funext fun a ↦ map_smul _ _ _ }
  shape i j hij := by
    apply ModuleCat.hom_ext
    ext v a
    change ((F a).d i j).hom (v a) = 0
    rw [(F a).shape i j hij]
    rfl
  d_comp_d' i j l hij hjl := by
    apply ModuleCat.hom_ext
    ext v a
    exact ConcreteCategory.congr_hom ((F a).d_comp_d i j l) (v a)

/-- Product of contracting homotopies: if every `F a` is chain-contractible, so is `piChainComplex F`. -/
theorem nonempty_homotopy_id_zero_piChainComplex {k : Type u} [Field k] {α : Type u}
    (F : α → ChainComplex (ModuleCat.{u} k) ℤ)
    (hF : ∀ a, Nonempty (Homotopy (𝟙 (F a)) 0)) :
    Nonempty (Homotopy (𝟙 (piChainComplex F)) 0) := by
  let h : ∀ a, Homotopy (𝟙 (F a)) 0 := fun a ↦ Classical.choice (hF a)
  let s : ∀ i j, (piChainComplex F).X i ⟶ (piChainComplex F).X j := fun i j ↦
    ModuleCat.ofHom
      { toFun := fun v a ↦ ((h a).hom i j).hom (v a)
        map_add' := fun u v ↦ funext fun a ↦ map_add _ _ _
        map_smul' := fun c v ↦ funext fun a ↦ map_smul _ _ _ }
  refine ⟨{
    hom := s
    zero := fun i j hij ↦ by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext a
      change ((h a).hom i j).hom (v a) = 0
      rw [(h a).zero i j hij]; rfl
    comm := fun i ↦ by
      rw [dNext_eq s (show (ComplexShape.down ℤ).Rel i (i - 1) by simp [ComplexShape.down_Rel]),
        prevD_eq s (show (ComplexShape.down ℤ).Rel (i + 1) i by simp [ComplexShape.down_Rel])]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext a
      have ha := ConcreteCategory.congr_hom ((h a).comm i) (v a)
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp [ComplexShape.down_Rel]),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp [ComplexShape.down_Rel])] at ha
      exact ha }⟩

theorem chartOfSimplex_map_le {m n : SimplexCategory} (φ : m ⟶ n)
    (a : (HCFMatching.labelSet hilbertCubeChartBasis.{u}).obj (op n)) :
    (chartOfSimplex.{u} (op n) a).openOpens.{u} ≤
      (chartOfSimplex.{u} (op m)
        ((HCFMatching.labelSet hilbertCubeChartBasis.{u}).map φ.op a)).openOpens.{u} :=
  hilbertCubeAtlas.{u}.map_dom φ.op a

/-- The cosimplicial Borel–Moore diagram `n ↦ ∏_{a : A_n} H_BM(W_a)` in
`ChainComplex (ModuleCat.{u} k) ℤ`, strictly functorial in `SimplexCategory`. -/
def borelMooreHypercoverDiagram (k : Type u) [Field k] :
    SimplexCategory ⥤ ChainComplex (ModuleCat.{u} k) ℤ where
  obj n := piChainComplex fun a : (HCFMatching.labelSet hilbertCubeChartBasis.{u}).obj (op n) ↦
    borelMooreComplex (TopCat.of HilbertCube.{u}) k (chartOfSimplex.{u} (op n) a).openOpens
  map {m n} φ :=
    { f := fun i ↦
        ModuleCat.ofHom
          (X := (piChainComplex fun a ↦
            borelMooreComplex (TopCat.of HilbertCube.{u}) k (chartOfSimplex.{u} (op m) a).openOpens).X i)
          (Y := (piChainComplex fun a ↦
            borelMooreComplex (TopCat.of HilbertCube.{u}) k (chartOfSimplex.{u} (op n) a).openOpens).X i)
          { toFun := fun v a ↦
              (((borelMooreFunctor (TopCat.of HilbertCube.{u}) k).map
                (homOfLE (chartOfSimplex_map_le.{u} φ a)).op).f i).hom
                (v ((HCFMatching.labelSet hilbertCubeChartBasis.{u}).map φ.op a))
            map_add' := fun u v ↦ funext fun a ↦ map_add _ _ _
            map_smul' := fun c v ↦ funext fun a ↦ map_smul _ _ _ }
      comm' := fun i j hij ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext a
        exact ConcreteCategory.congr_hom
          (((borelMooreFunctor (TopCat.of HilbertCube.{u}) k).map
            (homOfLE (chartOfSimplex_map_le.{u} φ a)).op).comm i j)
          (v ((HCFMatching.labelSet hilbertCubeChartBasis.{u}).map φ.op a)) }
  map_id n := by
    apply HomologicalComplex.hom_ext; intro i; apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext a
    have ha : (HCFMatching.labelSet hilbertCubeChartBasis.{u}).map (𝟙 (op n)) a = a := by
      rw [CategoryTheory.Functor.map_id]; rfl
    have hmap : ∀ (b : (HCFMatching.labelSet hilbertCubeChartBasis.{u}).obj (op n))
        (hb : b = a) (hle : (chartOfSimplex.{u} (op n) a).openOpens ≤ (chartOfSimplex.{u} (op n) b).openOpens),
        (((borelMooreFunctor (TopCat.of HilbertCube.{u}) k).map (homOfLE hle).op).f i).hom (v b) = v a := by
      rintro b rfl hle
      have hid : homOfLE hle = 𝟙 _ := Subsingleton.elim _ _
      rw [hid, op_id, (borelMooreFunctor (TopCat.of HilbertCube.{u}) k).map_id]
      rfl
    exact hmap _ ha (chartOfSimplex_map_le.{u} (𝟙 n) a)
  map_comp {m n p} φ ψ := by
    apply HomologicalComplex.hom_ext; intro i; apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext a
    let a1 := (HCFMatching.labelSet hilbertCubeChartBasis.{u}).map ψ.op a
    let a2 := (HCFMatching.labelSet hilbertCubeChartBasis.{u}).map φ.op a1
    have ha2 : (HCFMatching.labelSet hilbertCubeChartBasis.{u}).map (φ ≫ ψ).op a = a2 := by
      rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
    have hmap : ∀ (b : (HCFMatching.labelSet hilbertCubeChartBasis.{u}).obj (op m))
        (hb : b = a2) (hle : (chartOfSimplex.{u} (op p) a).openOpens ≤ (chartOfSimplex.{u} (op m) b).openOpens),
        (((borelMooreFunctor (TopCat.of HilbertCube.{u}) k).map (homOfLE hle).op).f i).hom (v b) =
        (((borelMooreFunctor (TopCat.of HilbertCube.{u}) k).map
          (homOfLE (chartOfSimplex_map_le.{u} ψ a)).op).f i).hom
          ((((borelMooreFunctor (TopCat.of HilbertCube.{u}) k).map
            (homOfLE (chartOfSimplex_map_le.{u} φ a1)).op).f i).hom (v a2)) := by
      rintro b rfl hle
      have hcomp : homOfLE hle =
          homOfLE (chartOfSimplex_map_le.{u} ψ a) ≫ homOfLE (chartOfSimplex_map_le.{u} φ a1) :=
        Subsingleton.elim _ _
      rw [hcomp, op_comp, (borelMooreFunctor (TopCat.of HilbertCube.{u}) k).map_comp]
      rfl
    exact hmap _ ha2 (chartOfSimplex_map_le.{u} (φ ≫ ψ) a)

/-- Every level `borelMooreHypercoverDiagram k n` is final in `ModCat k`. -/
theorem isFinal_borelMooreHypercoverDiagram_obj (k : Type u) [Field k] (n : SimplexCategory) :
    IsFinal (ModCat k) (modCatVertex ((borelMooreHypercoverDiagram k).obj n)) :=
  isFinal_of_homotopy_id_zero (nonempty_homotopy_id_zero_piChainComplex _ fun a ↦
    nonempty_homotopy_id_zero_of_acyclic _ (borelMooreComplex_chart_acyclic k (chartOfSimplex.{u} (op n) a)))

/-- Push an ordinary diagram `F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ` (for a small category `J`
in `Type (u + 1)`) to a simplicial map `nerve J ⟶ ModCat k`. -/
def ordinaryToModCat {k : Type u} [Field k] {J : Type (u + 1)} [SmallCategory J]
    (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) :
    nerve J ⟶ ModCat k :=
  letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
  letI : EnrichedCategory SSet.{u + 1} (TransportEnrichment (SSet.uliftFunctor.{u + 1, u})
      (ChainComplex (ModuleCat.{u} k) ℤ)) := inferInstance
  let G : discreteSimplicialCategory (Cat.of J) ⟶
      simplicialEnrichmentULift.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ) :=
    RelativeNerve.enrichedFunctorFromDiscrete
      (fun j ↦ (F.obj j : TransportEnrichment SSet.uliftFunctor.{u + 1, u}
        (ChainComplex (ModuleCat.{u} k) ℤ)))
      (fun {x y} f ↦ Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
        (SSet.uliftFunctor.{u + 1, u}).map (eHomEquiv SSet.{u} (F.map f)))
      (fun x ↦ by
        rw [F.map_id, eHomEquiv_id]
        rfl)
      (fun f g ↦ by
        rw [F.map_comp, eHomEquiv_comp, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp]
        have hunit : Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
            (SSet.uliftFunctor.{u + 1, u}).map (λ_ (𝟙_ SSet.{u})).inv =
            (λ_ (𝟙_ SSet.{u + 1})).inv ≫
            (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ⊗ₘ
              Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u}) ≫
            Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} (𝟙_ SSet.{u}) (𝟙_ SSet.{u}) := by
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
          rfl
        change Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫ _ =
          (λ_ (𝟙_ SSet.{u + 1})).inv ≫ _ ≫
            (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} _ _ ≫
              (SSet.uliftFunctor.{u + 1, u}).map (eComp SSet.{u} _ _ _))
        rw [← Category.assoc, ← Category.assoc, hunit]
        simp only [Category.assoc]
        rw [← Functor.LaxMonoidal.μ_natural_assoc,
          ← MonoidalCategory.tensorHom_comp_tensorHom_assoc])
  nerveToDiscreteSimplicialNerve J ≫
    simplicialNerveFunctor.map G ≫
    (simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).hom

/-- Naturality of `ordinaryToModCat` under precomposition with an ordinary functor `H : I ⥤ J`. -/
theorem nerveMap_comp_ordinaryToModCat {k : Type u} [Field k]
    {I J : Type (u + 1)} [SmallCategory I] [SmallCategory J]
    (H : I ⥤ J) (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) :
    nerveMap H ≫ ordinaryToModCat F = ordinaryToModCat (H ⋙ F) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  dsimp only [ordinaryToModCat]
  rw [← Category.assoc, nerveToDiscreteSimplicialNerve_naturality H, Category.assoc]
  erw [← Category.assoc (simplicialNerveFunctor.map _), ← simplicialNerveFunctor.map_comp]

/-- On vertices, `ordinaryToModCat F` sends `nerveVertex j` to `modCatVertex (F.obj j)`. -/
theorem ordinaryToModCat_vertex {k : Type u} [Field k] {J : Type (u + 1)} [SmallCategory J]
    (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) (j : J) :
    (ordinaryToModCat F).app (op ⦋0⦌) (nerveVertex j) = modCatVertex (F.obj j) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  have h1 : (simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ))
      ((ordinaryToModCat F).app (op ⦋0⦌) (nerveVertex j)) = F.obj j := by
    dsimp only [ordinaryToModCat]
    change (simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ))
      ((simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).hom.app
        (op ⦋0⦌) _) = _
    rw [simplicialNerveEnrichmentULiftIso_vertex]
    rw [coherentNerveVertexEquiv_eval]
    rfl
  exact (simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ)).injective
    (h1.trans (Equiv.apply_symm_apply _ _).symm)

/-- Ordinary cone `W_zero : [0] ⋆ AsSmall Δ ⥤ ChainComplex (ModuleCat.{u} k) ℤ` with cone point
`0` and base `borelMooreHypercoverDiagram k`. -/
def borelMooreZeroJoinFunctor (k : Type u) [Field k] :
    Join (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory) ⥤
      ChainComplex (ModuleCat.{u} k) ℤ :=
  Join.mkFunctor
    ((Functor.const _).obj (zeroChainComplex k))
    (AsSmall.down ⋙ borelMooreHypercoverDiagram k)
    { app := fun _ ↦ 0
      naturality := fun _ _ _ ↦ by simp }

/-- Restriction chain map `H_BM(Q) ⟶ ∏_{a : A_n} H_BM(W_a)` for `n : SimplexCategory`. -/
def borelMooreCoaugMap (k : Type u) [Field k] (n : SimplexCategory) :
    borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤ ⟶ (borelMooreHypercoverDiagram k).obj n where
  f i := ModuleCat.ofHom
    (X := (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤).X i)
    (Y := ((borelMooreHypercoverDiagram k).obj n).X i)
    { toFun := fun v a ↦
        (((borelMooreFunctor (TopCat.of HilbertCube.{u}) k).map
          (homOfLE (le_top : (chartOfSimplex.{u} (op n) a).openOpens ≤ ⊤)).op).f i).hom v
      map_add' := fun u v ↦ funext fun a ↦ map_add _ _ _
      map_smul' := fun c v ↦ funext fun a ↦ map_smul _ _ _ }
  comm' i j hij := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext a
    exact ConcreteCategory.congr_hom
      (((borelMooreFunctor (TopCat.of HilbertCube.{u}) k).map
        (homOfLE (le_top : (chartOfSimplex.{u} (op n) a).openOpens ≤ ⊤)).op).comm i j) v

/-- Ordinary coaugmentation cone `W_coaug : [0] ⋆ AsSmall Δ ⥤ ChainComplex (ModuleCat.{u} k) ℤ`
with cone point `H_BM(Q)` and base `borelMooreHypercoverDiagram k`. -/
def borelMooreCoaugJoinFunctor (k : Type u) [Field k] :
    Join (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory) ⥤
      ChainComplex (ModuleCat.{u} k) ℤ :=
  Join.mkFunctor
    ((Functor.const _).obj (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤))
    (AsSmall.down ⋙ borelMooreHypercoverDiagram k)
    { app := fun p ↦ borelMooreCoaugMap k (AsSmall.down.obj p.2)
      naturality := fun p q f ↦ by
        apply HomologicalComplex.hom_ext; intro i; apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext a
        let φ := AsSmall.down.map f.2
        let a1 := (HCFMatching.labelSet hilbertCubeChartBasis.{u}).map φ.op a
        have hcomp : homOfLE (le_top : (chartOfSimplex.{u} (op (AsSmall.down.obj q.2)) a).openOpens ≤ ⊤) =
            homOfLE (chartOfSimplex_map_le.{u} φ a) ≫
            homOfLE (le_top : (chartOfSimplex.{u} (op (AsSmall.down.obj p.2)) a1).openOpens ≤ ⊤) :=
          Subsingleton.elim _ _
        change (((borelMooreFunctor (TopCat.of HilbertCube.{u}) k).map
            (homOfLE (le_top : (chartOfSimplex.{u} (op (AsSmall.down.obj q.2)) a).openOpens ≤ ⊤)).op).f i).hom v =
          (((borelMooreFunctor (TopCat.of HilbertCube.{u}) k).map
            (homOfLE (chartOfSimplex_map_le.{u} φ a)).op).f i).hom
            ((((borelMooreFunctor (TopCat.of HilbertCube.{u}) k).map
              (homOfLE (le_top : (chartOfSimplex.{u} (op (AsSmall.down.obj p.2)) a1).openOpens ≤ ⊤)).op).f i).hom v)
        rw [hcomp, op_comp, (borelMooreFunctor (TopCat.of HilbertCube.{u}) k).map_comp]
        rfl }

/-- The cosimplicial Borel–Moore diagram `Δ ⟶ Mod(k)` of the Hilbert-cube chart hypercovering. -/
def borelMooreHypercoverCosimplicial (k : Type u) [Field k] :
    simplexCategoryNerve.{u + 1} ⟶ ModCat k :=
  ordinaryToModCat ((AsSmall.down (C := SimplexCategory)) ⋙ borelMooreHypercoverDiagram k)

/-- The zero cone `Δ⁰ ⋆ N(Δ) ⟶ Mod(k)` over `borelMooreHypercoverCosimplicial k` with cone point `0`. -/
def borelMooreHypercoverZeroCone (k : Type u) [Field k] :
    simplicialLeftCone simplexCategoryNerve.{u + 1} ⟶ ModCat k :=
  simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u + 1} 0).hom ×ₘ 𝟙 simplexCategoryNerve.{u + 1}) ≫
    (nerveJoinIso (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory)).inv ≫
    ordinaryToModCat (borelMooreZeroJoinFunctor k)

/-- The coaugmented cone `Δ⁰ ⋆ N(Δ) ⟶ Mod(k)` over `borelMooreHypercoverCosimplicial k` with cone
point `H_BM(Q)`. -/
def borelMooreHypercoverCoaugCone (k : Type u) [Field k] :
    simplicialLeftCone simplexCategoryNerve.{u + 1} ⟶ ModCat k :=
  simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u + 1} 0).hom ×ₘ 𝟙 simplexCategoryNerve.{u + 1}) ≫
    (nerveJoinIso (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory)).inv ≫
    ordinaryToModCat (borelMooreCoaugJoinFunctor k)

private theorem limitConeApex_joinCone {k : Type u} [Field k]
    (W : Join (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory) ⥤
      ChainComplex (ModuleCat.{u} k) ℤ) :
    limitConeApex (simplicialJoinBifunctor.map
        ((SSet.stdSimplex.isoNerve.{u + 1} 0).hom ×ₘ 𝟙 simplexCategoryNerve.{u + 1}) ≫
      (nerveJoinIso (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory)).inv ≫
      ordinaryToModCat W) = modCatVertex (W.obj (Join.left (ULift.up 0))) := by
  change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫
    simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u + 1} 0).hom ×ₘ 𝟙 _) ≫
    (nerveJoinIso _ _).inv ≫ ordinaryToModCat W) = _
  have hinl : simplicialJoinInl (nerve (ULift.{u + 1} (Fin 1))) (nerve (AsSmall.{u + 1} SimplexCategory)) ≫
      (nerveJoinIso (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory)).inv =
      nerveMap (Join.inclLeft (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory)) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inl _ _
  rw [reassoc_of% simplicialJoinInl_naturality, reassoc_of% hinl]
  have hv : SSet.yonedaEquiv ((SSet.stdSimplex.isoNerve.{u + 1} 0).hom ≫
      nerveMap (Join.inclLeft (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory))) =
      nerveVertex (Join.left (ULift.up 0)) := by
    apply ComposableArrows.ext₀
    rfl
  rw [← Category.assoc, SSet.yonedaEquiv_comp, hv]
  exact ordinaryToModCat_vertex W (Join.left (ULift.up 0))

/-- **HTT Counterexample 6.5.4.8 (vanishing cosimplicial limit in `Mod(k)`)**: The zero cone over
the cosimplicial Borel–Moore diagram `H_BM(U_•)` is a literal `IsLimitDiagram` in `Mod(k)`
(`lim_{Δ} H_BM(U_•) ≃ 0`). -/
theorem isLimitDiagram_borelMooreHypercoverZeroCone (k : Type u) [Field k] :
    IsLimitDiagram (borelMooreHypercoverZeroCone k) := by
  apply isLimitDiagram_of_forall_isFinal
  intro z
  let w := ((simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u + 1} 0).hom ×ₘ
      𝟙 simplexCategoryNerve.{u + 1}) ≫
    (nerveJoinIso (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory)).inv).app (op ⦋0⦌)) z
  obtain ⟨j, hj⟩ := nerveEquiv.symm.surjective w
  have heq : (borelMooreHypercoverZeroCone k).app (op ⦋0⦌) z =
      modCatVertex ((borelMooreZeroJoinFunctor k).obj j) := by
    change (ordinaryToModCat (borelMooreZeroJoinFunctor k)).app (op ⦋0⦌) w = _
    rw [← hj]
    exact ordinaryToModCat_vertex (borelMooreZeroJoinFunctor k) j
  rw [heq]
  cases j with
  | left _ => exact isFinal_zeroChainComplex k
  | right n => exact isFinal_borelMooreHypercoverDiagram_obj k (AsSmall.down.obj n)

/-- **HTT Counterexample 6.5.4.8 (failure of coaugmentation to be a limit in `Mod(k)`)**:
The Borel–Moore coaugmentation cone `H_BM(Q) ⟶ H_BM(U_•)` is NOT a limit diagram in `Mod(k)`
for ANY field `k` (since `lim H_BM(U_•) ≃ 0` while `H_0(H_BM(Q)) ≠ 0`). -/
theorem not_isLimitDiagram_borelMooreHypercoverCoaugCone (k : Type u) [Field k] :
    ¬ IsLimitDiagram (borelMooreHypercoverCoaugCone k) := by
  intro hlim
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  have hcomp (W : Join (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory) ⥤
      ChainComplex (ModuleCat.{u} k) ℤ)
      (hW : Join.inclRight _ _ ⋙ W = (AsSmall.down (C := SimplexCategory)) ⋙ borelMooreHypercoverDiagram k) :
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) simplexCategoryNerve.{u + 1} ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u + 1} 0).hom ×ₘ 𝟙 simplexCategoryNerve.{u + 1}) ≫
        (nerveJoinIso (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory)).inv ≫
        ordinaryToModCat W =
      borelMooreHypercoverCosimplicial k := by
    have hinr1 : simplicialJoinInr (Δ[0] : SSet.{u + 1}) simplexCategoryNerve.{u + 1} ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u + 1} 0).hom ×ₘ 𝟙 simplexCategoryNerve.{u + 1}) =
        simplicialJoinInr (nerve (ULift.{u + 1} (Fin 1))) simplexCategoryNerve.{u + 1} := by
      rw [simplicialJoinInr_naturality, Category.id_comp]
    have hinr2 : simplicialJoinInr (nerve (ULift.{u + 1} (Fin 1))) simplexCategoryNerve.{u + 1} ≫
        (nerveJoinIso (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory)).inv =
        nerveMap (Join.inclRight (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory)) :=
      LeanFormalizations.Quasicategories.nerveJoinIso_inr _ _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hinr1).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ ordinaryToModCat W) hinr2).trans
            ((nerveMap_comp_ordinaryToModCat _ _).trans (congrArg ordinaryToModCat hW)))))
  have hincl (F : ULift.{u + 1} (Fin 1) ⥤ ChainComplex (ModuleCat.{u} k) ℤ)
      (α : CategoryTheory.Prod.fst _ _ ⋙ F ⟶
        CategoryTheory.Prod.snd _ _ ⋙ ((AsSmall.down (C := SimplexCategory)) ⋙ borelMooreHypercoverDiagram k)) :
      Join.inclRight (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory) ⋙
        Join.mkFunctor F ((AsSmall.down (C := SimplexCategory)) ⋙ borelMooreHypercoverDiagram k) α =
        (AsSmall.down (C := SimplexCategory)) ⋙ borelMooreHypercoverDiagram k :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
      change (borelMooreHypercoverDiagram k).map f.down =
        𝟙 _ ≫ (borelMooreHypercoverDiagram k).map f.down ≫ 𝟙 _
      simp)
  have hbase : simplicialJoinInr (Δ[0] : SSet.{u + 1}) simplexCategoryNerve.{u + 1} ≫
      borelMooreHypercoverZeroCone k =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) simplexCategoryNerve.{u + 1} ≫
        borelMooreHypercoverCoaugCone k :=
    (hcomp (borelMooreZeroJoinFunctor k) (hincl _ _)).trans
      (hcomp (borelMooreCoaugJoinFunctor k) (hincl _ _)).symm
  obtain ⟨e⟩ := IsLimitDiagram.iso_apex (isLimitDiagram_borelMooreHypercoverZeroCone k) hlim hbase
  have h0 : limitConeApex (borelMooreHypercoverZeroCone k) = modCatVertex (zeroChainComplex k) :=
    limitConeApex_joinCone (borelMooreZeroJoinFunctor k)
  have hQ : limitConeApex (borelMooreHypercoverCoaugCone k) =
      modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤) :=
    limitConeApex_joinCone (borelMooreCoaugJoinFunctor k)
  have hIsoQ0 : SSet.HomotopyCategory.mk (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤)) ≅
      SSet.HomotopyCategory.mk (modCatVertex (zeroChainComplex k)) :=
    eqToIso (congrArg SSet.HomotopyCategory.mk hQ.symm) ≪≫ e.symm ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk h0)
  have hFinalQ : IsFinal (ModCat k) (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤)) :=
    (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedObject_iff_of_iso hIsoQ0 (-2)).2
        ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_zeroChainComplex k)))
  obtain ⟨htermQ⟩ : Nonempty (IsTerminal (SSet.HomotopyCategory.mk
      (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤)))) :=
    ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinalQ)).isTerminal_homotopyCategory
  have hEnd : SSet.HomotopyCategory.homMk (simplicialNerveEdge (𝟙 (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤))) =
      SSet.HomotopyCategory.homMk (simplicialNerveEdge (0 : borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤ ⟶ _)) :=
    htermQ.hom_ext _ _
  obtain ⟨ht⟩ := nonempty_homotopy_of_homMk_simplicialNerveEdge_eq hEnd
  have hsub0 : Subsingleton ((borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤).homology 0) := by
    have hmap : HomologicalComplex.homologyMap (𝟙 (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤)) 0 =
        HomologicalComplex.homologyMap (0 : borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤ ⟶ _) 0 :=
      ht.homologyMap_eq 0
    rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at hmap
    refine ⟨fun a b ↦ ?_⟩
    have ha := ConcreteCategory.congr_hom hmap a
    have hb := ConcreteCategory.congr_hom hmap b
    exact ha.trans hb.symm
  exact @false_of_nontrivial_of_subsingleton _
    (nontrivial_borelMooreComplex_hilbertCube_zero k) hsub0

end ModCatLimit

end BorelMooreAndModCat

section HilbertCubeHypercoverSection

open CategoryTheory Limits Opposite TopologicalSpace SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.FlasqueCohomology
open HigherToposTheory.SpacesVsSetSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod Classical

/-! ### Section 3: Hilbert-Cube Chart Hypercovering in `Shv(ULift Q)` -/

section HilbertCubeHypercover

/-- Universe-raised Hilbert cube `QSpace.{u} : Type (u + 1)` suitable for `sheavesOfSpace`
(`spaces.{u}` lives in `Type (u + 1)`), equipped with `[Small.{u} QSpace.{u}]` and
homeomorphic to `HilbertCube.{u}` via `Homeomorph.ulift`. -/
abbrev QSpace : Type (u + 1) := ULift.{u + 1} HilbertCube.{u}

instance : Small.{u} QSpace.{u} :=
  Small.mk ⟨HilbertCube.{u}, ⟨Equiv.ulift⟩⟩

/-- Canonical homeomorphism `QSpace.{u} ≃ₜ HilbertCube.{u}`. -/
def qSpaceHomeomorph : QSpace.{u} ≃ₜ HilbertCube.{u} :=
  Homeomorph.ulift

/-- Order isomorphism `Opens (TopCat.of QSpace.{u}) ≃o Opens (TopCat.of HilbertCube.{u})`. -/
def qSpaceOpensEquiv :
    Opens (TopCat.of QSpace.{u}) ≃o Opens (TopCat.of HilbertCube.{u}) where
  toFun U := ⟨qSpaceHomeomorph '' (U : Set QSpace.{u}),
    qSpaceHomeomorph.isOpenMap _ U.isOpen⟩
  invFun V := ⟨qSpaceHomeomorph ⁻¹' (V : Set HilbertCube.{u}),
    V.isOpen.preimage qSpaceHomeomorph.continuous⟩
  left_inv U := by
    apply Opens.ext
    exact qSpaceHomeomorph.preimage_image (U : Set QSpace.{u})
  right_inv V := by
    apply Opens.ext
    exact qSpaceHomeomorph.image_preimage (V : Set HilbertCube.{u})
  map_rel_iff' {U₁ U₂} := by
    change qSpaceHomeomorph '' (U₁ : Set QSpace.{u}) ⊆ qSpaceHomeomorph '' (U₂ : Set QSpace.{u}) ↔
      (U₁ : Set QSpace.{u}) ⊆ (U₂ : Set QSpace.{u})
    exact Set.image_subset_image_iff qSpaceHomeomorph.injective

/-- Contravariant functor `(Opens QSpace)ᵒᵖ ⥤ (Opens HilbertCube)ᵒᵖ`. -/
def qSpaceOpensToHilbertOp :
    (Opens (TopCat.of QSpace.{u}))ᵒᵖ ⥤ (Opens (TopCat.of HilbertCube.{u}))ᵒᵖ :=
  qSpaceOpensEquiv.monotone.functor.op

/-- Contravariant functor `(Opens HilbertCube)ᵒᵖ ⥤ (Opens QSpace)ᵒᵖ`. -/
def hilbertOpensToQSpaceOp :
    (Opens (TopCat.of HilbertCube.{u}))ᵒᵖ ⥤ (Opens (TopCat.of QSpace.{u}))ᵒᵖ :=
  qSpaceOpensEquiv.symm.monotone.functor.op

/-- Presheaf transport `TopCat.Presheaf (Type u) HilbertCube → TopCat.Presheaf (Type u) QSpace`
preserves the sheaf property (`IsSheaf`). -/
theorem isSheaf_qSpaceOpensToHilbertOp_comp (F : TopCat.Presheaf (Type u) (TopCat.of HilbertCube.{u}))
    (hF : F.IsSheaf) :
    TopCat.Presheaf.IsSheaf (X := TopCat.of QSpace.{u}) (qSpaceOpensToHilbertOp.{u} ⋙ F) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types] at hF ⊢
  intro ι U sf hcompat
  let ι' : Type u := { W : Opens (TopCat.of HilbertCube.{u}) // ∃ i : ι, qSpaceOpensEquiv (U i) = W }
  let V : ι' → Opens (TopCat.of HilbertCube.{u}) := Subtype.val
  let pick : ι' → ι := fun w ↦ w.2.choose
  have hpick (w : ι') : qSpaceOpensEquiv (U (pick w)) = V w := w.2.choose_spec
  let sf' : ∀ w : ι', F.obj (op (V w)) := fun w ↦
    F.map (eqToHom (hpick w).symm).op (sf (pick w))
  have hsup : qSpaceOpensEquiv (iSup U) = iSup V := by
    rw [map_iSup qSpaceOpensEquiv U]
    apply le_antisymm
    · refine iSup_le fun i ↦ le_iSup_of_le ⟨qSpaceOpensEquiv (U i), ⟨i, rfl⟩⟩ (le_refl _)
    · refine iSup_le fun w ↦ le_iSup_of_le (pick w) (le_of_eq (hpick w).symm)
  have hEqSec (i j : ι) (hij : qSpaceOpensEquiv (U i) = qSpaceOpensEquiv (U j)) :
      F.map (eqToHom hij.symm).op (sf i) = sf j := by
    have hUij : U i = U j := qSpaceOpensEquiv.injective hij
    have hcompatIJ := hcompat i j
    have hinfR : U i ⊓ U j = U j := inf_eq_right.2 (le_of_eq hUij.symm)
    change F.map (qSpaceOpensToHilbertOp.map (Opens.infLELeft (U i) (U j)).op) (sf i) =
      F.map (qSpaceOpensToHilbertOp.map (Opens.infLERight (U i) (U j)).op) (sf j) at hcompatIJ
    have hback := congrArg (F.map (eqToHom (by rw [hinfR] : qSpaceOpensEquiv (U i ⊓ U j) = qSpaceOpensEquiv (U j)).symm).op) hcompatIJ
    have hL : (qSpaceOpensToHilbertOp.map (Opens.infLELeft (U i) (U j)).op) ≫
        (eqToHom (by rw [hinfR] : qSpaceOpensEquiv (U i ⊓ U j) = qSpaceOpensEquiv (U j)).symm).op =
        (eqToHom hij.symm).op := Subsingleton.elim _ _
    have hR : (qSpaceOpensToHilbertOp.map (Opens.infLERight (U i) (U j)).op) ≫
        (eqToHom (by rw [hinfR] : qSpaceOpensEquiv (U i ⊓ U j) = qSpaceOpensEquiv (U j)).symm).op =
        𝟙 (op (qSpaceOpensEquiv (U j))) := Subsingleton.elim _ _
    have hlhs := (ConcreteCategory.congr_hom (F.map_comp _ _) (sf i)).symm.trans (congrArg (fun m ↦ F.map m (sf i)) hL)
    have hrhs := (ConcreteCategory.congr_hom (F.map_comp _ _) (sf j)).symm.trans
      ((congrArg (fun m ↦ F.map m (sf j)) hR).trans (ConcreteCategory.congr_hom (F.map_id _) (sf j)))
    exact hlhs.symm.trans (hback.trans hrhs)
  have hcompat' : TopCat.Presheaf.IsCompatible F V sf' := by
    intro w₁ w₂
    let i := pick w₁
    let j := pick w₂
    have hij := hcompat i j
    have hinf : qSpaceOpensEquiv (U i ⊓ U j) = V w₁ ⊓ V w₂ := by
      rw [map_inf, hpick w₁, hpick w₂]
    change F.map (qSpaceOpensToHilbertOp.map (Opens.infLELeft (U i) (U j)).op) (sf i) =
      F.map (qSpaceOpensToHilbertOp.map (Opens.infLERight (U i) (U j)).op) (sf j) at hij
    have hback := congrArg (F.map (eqToHom hinf.symm).op) hij
    have hL : qSpaceOpensToHilbertOp.map (Opens.infLELeft (U i) (U j)).op ≫ (eqToHom hinf.symm).op =
        (eqToHom (hpick w₁).symm).op ≫ (Opens.infLELeft (V w₁) (V w₂)).op := Subsingleton.elim _ _
    have hR : qSpaceOpensToHilbertOp.map (Opens.infLERight (U i) (U j)).op ≫ (eqToHom hinf.symm).op =
        (eqToHom (hpick w₂).symm).op ≫ (Opens.infLERight (V w₁) (V w₂)).op := Subsingleton.elim _ _
    have hlhs : F.map (Opens.infLELeft (V w₁) (V w₂)).op (sf' w₁) =
        F.map (eqToHom hinf.symm).op (F.map (qSpaceOpensToHilbertOp.map (Opens.infLELeft (U i) (U j)).op) (sf i)) := by
      have c1 := (ConcreteCategory.congr_hom (F.map_comp (eqToHom (hpick w₁).symm).op (Opens.infLELeft (V w₁) (V w₂)).op) (sf i)).symm
      have c2 := (ConcreteCategory.congr_hom (F.map_comp (qSpaceOpensToHilbertOp.map (Opens.infLELeft (U i) (U j)).op) (eqToHom hinf.symm).op) (sf i)).symm
      exact c1.trans ((congrArg (fun m ↦ F.map m (sf i)) hL.symm).trans c2.symm)
    have hrhs : F.map (Opens.infLERight (V w₁) (V w₂)).op (sf' w₂) =
        F.map (eqToHom hinf.symm).op (F.map (qSpaceOpensToHilbertOp.map (Opens.infLERight (U i) (U j)).op) (sf j)) := by
      have c1 := (ConcreteCategory.congr_hom (F.map_comp (eqToHom (hpick w₂).symm).op (Opens.infLERight (V w₁) (V w₂)).op) (sf j)).symm
      have c2 := (ConcreteCategory.congr_hom (F.map_comp (qSpaceOpensToHilbertOp.map (Opens.infLERight (U i) (U j)).op) (eqToHom hinf.symm).op) (sf j)).symm
      exact c1.trans ((congrArg (fun m ↦ F.map m (sf j)) hR.symm).trans c2.symm)
    exact hlhs.trans (hback.trans hrhs.symm)
  obtain ⟨g, hg, huniq⟩ := hF V sf' hcompat'
  let pHom : op (qSpaceOpensEquiv (iSup U)) ⟶ op (iSup V) := (eqToHom hsup.symm).op
  let pInv : op (iSup V) ⟶ op (qSpaceOpensEquiv (iSup U)) := (eqToHom hsup).op
  refine ⟨F.map pInv g, fun i ↦ ?_, fun s hs ↦ ?_⟩
  · let w : ι' := ⟨qSpaceOpensEquiv (U i), ⟨i, rfl⟩⟩
    change F.map (qSpaceOpensToHilbertOp.map (Opens.leSupr U i).op) (F.map pInv g) = sf i
    have hcomp : pInv ≫ qSpaceOpensToHilbertOp.map (Opens.leSupr U i).op =
        (Opens.leSupr V w).op := Subsingleton.elim _ _
    have h1 := ConcreteCategory.congr_hom ((F.map_comp pInv _).symm.trans (congrArg F.map hcomp)) g
    exact h1.trans ((hg w).trans (hEqSec (pick w) i (hpick w)))
  · have hs' : TopCat.Presheaf.IsGluing F V sf' (F.map pHom s) := by
      intro w
      have hcomp : pHom ≫ (Opens.leSupr V w).op =
          qSpaceOpensToHilbertOp.map (Opens.leSupr U (pick w)).op ≫ (eqToHom (hpick w).symm).op :=
        Subsingleton.elim _ _
      have c1 := (ConcreteCategory.congr_hom (F.map_comp pHom (Opens.leSupr V w).op) s).symm
      have c2 := (ConcreteCategory.congr_hom (F.map_comp (qSpaceOpensToHilbertOp.map (Opens.leSupr U (pick w)).op) (eqToHom (hpick w).symm).op) s).symm
      have h1 : F.map (Opens.leSupr V w).op (F.map pHom s) =
          F.map (eqToHom (hpick w).symm).op
            (F.map (qSpaceOpensToHilbertOp.map (Opens.leSupr U (pick w)).op) s) :=
        c1.trans ((congrArg (fun m ↦ F.map m s) hcomp).trans c2.symm)
      exact h1.trans (congrArg (F.map (eqToHom (hpick w).symm).op) (hs (pick w)))
    have hgs := huniq (F.map pHom s) hs'
    have hinv : pHom ≫ pInv = 𝟙 _ := Subsingleton.elim _ _
    have hback := ConcreteCategory.congr_hom ((F.map_comp pHom pInv).symm.trans
      ((congrArg F.map hinv).trans (F.map_id _))) s
    exact hback.symm.trans (congrArg (F.map pInv) hgs)

theorem isSheaf_hilbertOpensToQSpaceOp_comp (G : TopCat.Presheaf (Type u) (TopCat.of QSpace.{u}))
    (hG : G.IsSheaf) :
    TopCat.Presheaf.IsSheaf (X := TopCat.of HilbertCube.{u}) (hilbertOpensToQSpaceOp.{u} ⋙ G) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types] at hG ⊢
  intro ι V sf hcompat
  let ι' : Type (u + 1) := ULift.{u + 1} ι
  let U : ι' → Opens (TopCat.of QSpace.{u}) := fun i ↦ qSpaceOpensEquiv.symm (V i.down)
  let sf' : ∀ i : ι', G.obj (op (U i)) := fun i ↦ sf i.down
  have hsup : qSpaceOpensEquiv.symm (iSup V) = iSup U := by
    rw [map_iSup qSpaceOpensEquiv.symm V]
    apply le_antisymm
    · refine iSup_le fun i ↦ le_iSup_of_le (ULift.up i) (le_refl _)
    · refine iSup_le fun i ↦ le_iSup_of_le i.down (le_refl _)
  have hcompat' : TopCat.Presheaf.IsCompatible G U sf' := by
    intro i j
    have hij := hcompat i.down j.down
    have hinf : qSpaceOpensEquiv.symm (V i.down ⊓ V j.down) = U i ⊓ U j :=
      map_inf qSpaceOpensEquiv.symm (V i.down) (V j.down)
    change G.map (hilbertOpensToQSpaceOp.map (Opens.infLELeft (V i.down) (V j.down)).op) (sf i.down) =
      G.map (hilbertOpensToQSpaceOp.map (Opens.infLERight (V i.down) (V j.down)).op) (sf j.down) at hij
    have hback := congrArg (G.map (eqToHom hinf.symm).op) hij
    have hL : hilbertOpensToQSpaceOp.map (Opens.infLELeft (V i.down) (V j.down)).op ≫ (eqToHom hinf.symm).op =
        (Opens.infLELeft (U i) (U j)).op := Subsingleton.elim _ _
    have hR : hilbertOpensToQSpaceOp.map (Opens.infLERight (V i.down) (V j.down)).op ≫ (eqToHom hinf.symm).op =
        (Opens.infLERight (U i) (U j)).op := Subsingleton.elim _ _
    have hlhs := (ConcreteCategory.congr_hom (G.map_comp _ _) (sf i.down)).symm.trans
      (congrArg (fun m ↦ G.map m (sf i.down)) hL)
    have hrhs := (ConcreteCategory.congr_hom (G.map_comp _ _) (sf j.down)).symm.trans
      (congrArg (fun m ↦ G.map m (sf j.down)) hR)
    exact hlhs.symm.trans (hback.trans hrhs)
  obtain ⟨g, hg, huniq⟩ := hG U sf' hcompat'
  let pHom : op (qSpaceOpensEquiv.symm (iSup V)) ⟶ op (iSup U) := (eqToHom hsup.symm).op
  let pInv : op (iSup U) ⟶ op (qSpaceOpensEquiv.symm (iSup V)) := (eqToHom hsup).op
  refine ⟨G.map pInv g, fun i ↦ ?_, fun s hs ↦ ?_⟩
  · change G.map (hilbertOpensToQSpaceOp.map (Opens.leSupr V i).op) (G.map pInv g) = sf i
    have hcomp : pInv ≫ hilbertOpensToQSpaceOp.map (Opens.leSupr V i).op =
        (Opens.leSupr U (ULift.up i)).op := Subsingleton.elim _ _
    have h1 := ConcreteCategory.congr_hom ((G.map_comp pInv _).symm.trans (congrArg G.map hcomp)) g
    exact h1.trans (hg (ULift.up i))
  · have hs' : TopCat.Presheaf.IsGluing G U sf' (G.map pHom s) := by
      intro i
      have hcomp : pHom ≫ (Opens.leSupr U i).op =
          hilbertOpensToQSpaceOp.map (Opens.leSupr V i.down).op := Subsingleton.elim _ _
      have h1 := ConcreteCategory.congr_hom ((G.map_comp pHom _).symm.trans (congrArg G.map hcomp)) s
      exact h1.trans (hs i.down)
    have hgs := huniq (G.map pHom s) hs'
    have hinv : pHom ≫ pInv = 𝟙 _ := Subsingleton.elim _ _
    have hback := ConcreteCategory.congr_hom ((G.map_comp pHom pInv).symm.trans
      ((congrArg G.map hinv).trans (G.map_id _))) s
    exact hback.symm.trans (congrArg (G.map pInv) hgs)

/-- Equivalence `TopCat.Sheaf (Type u) HilbertCube ≌ SetSheaves QSpace.{u}` induced by
`Homeomorph.ulift`. -/
def hilbertToQSpaceSheaves :
    TopCat.Sheaf (Type u) (TopCat.of HilbertCube.{u}) ⥤ SetSheaves QSpace.{u} where
  obj F := ⟨qSpaceOpensToHilbertOp.{u} ⋙ F.1, isSheaf_qSpaceOpensToHilbertOp_comp F.1 F.2⟩
  map f := ObjectProperty.homMk (Functor.whiskerLeft qSpaceOpensToHilbertOp.{u} f.1)
  map_id _ := by apply ObjectProperty.hom_ext; ext; rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; ext; rfl

def qSpaceToHilbertSheaves :
    SetSheaves QSpace.{u} ⥤ TopCat.Sheaf (Type u) (TopCat.of HilbertCube.{u}) where
  obj G := ⟨hilbertOpensToQSpaceOp.{u} ⋙ G.1, isSheaf_hilbertOpensToQSpaceOp_comp G.1 G.2⟩
  map g := ObjectProperty.homMk (Functor.whiskerLeft hilbertOpensToQSpaceOp.{u} g.1)
  map_id _ := by apply ObjectProperty.hom_ext; ext; rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; ext; rfl

theorem qSpace_hilbert_op_obj (V : (Opens (TopCat.of HilbertCube.{u}))ᵒᵖ) :
    qSpaceOpensToHilbertOp.{u}.obj (hilbertOpensToQSpaceOp.{u}.obj V) = V := by
  cases V with | op V =>
  exact congrArg op (qSpaceOpensEquiv.right_inv V)

theorem hilbert_qSpace_op_obj (U : (Opens (TopCat.of QSpace.{u}))ᵒᵖ) :
    hilbertOpensToQSpaceOp.{u}.obj (qSpaceOpensToHilbertOp.{u}.obj U) = U := by
  cases U with | op U =>
  exact congrArg op (qSpaceOpensEquiv.left_inv U)

def hilbertToQSpaceSheavesEquiv :
    TopCat.Sheaf (Type u) (TopCat.of HilbertCube.{u}) ≌ SetSheaves QSpace.{u} where
  functor := hilbertToQSpaceSheaves.{u}
  inverse := qSpaceToHilbertSheaves.{u}
  unitIso := NatIso.ofComponents
    (fun F ↦
      { hom := ObjectProperty.homMk
          { app := fun V ↦ F.1.map (eqToHom (qSpace_hilbert_op_obj V).symm)
            naturality := fun V₁ V₂ i ↦ by
              change F.1.map i ≫ F.1.map _ = F.1.map _ ≫ F.1.map _
              rw [← F.1.map_comp, ← F.1.map_comp]
              exact congrArg F.1.map (Subsingleton.elim _ _) }
        inv := ObjectProperty.homMk
          { app := fun V ↦ F.1.map (eqToHom (qSpace_hilbert_op_obj V))
            naturality := fun V₁ V₂ i ↦ by
              change F.1.map _ ≫ F.1.map _ = F.1.map _ ≫ F.1.map i
              rw [← F.1.map_comp, ← F.1.map_comp]
              exact congrArg F.1.map (Subsingleton.elim _ _) }
        hom_inv_id := by
          apply ObjectProperty.hom_ext; apply NatTrans.ext; funext V
          change F.1.map _ ≫ F.1.map _ = 𝟙 _
          rw [← F.1.map_comp, eqToHom_trans, eqToHom_refl, F.1.map_id]
        inv_hom_id := by
          apply ObjectProperty.hom_ext; apply NatTrans.ext; funext V
          change F.1.map _ ≫ F.1.map _ = 𝟙 _
          rw [← F.1.map_comp, eqToHom_trans, eqToHom_refl, F.1.map_id] })
    (fun {F₁ F₂} f ↦ by
      apply ObjectProperty.hom_ext; apply NatTrans.ext; funext V
      exact (f.1.naturality _).symm)
  counitIso := NatIso.ofComponents
    (fun G ↦
      { hom := ObjectProperty.homMk
          { app := fun U ↦ G.1.map (eqToHom (hilbert_qSpace_op_obj U))
            naturality := fun U₁ U₂ i ↦ by
              change G.1.map _ ≫ G.1.map _ = G.1.map _ ≫ G.1.map i
              rw [← G.1.map_comp, ← G.1.map_comp]
              exact congrArg G.1.map (Subsingleton.elim _ _) }
        inv := ObjectProperty.homMk
          { app := fun U ↦ G.1.map (eqToHom (hilbert_qSpace_op_obj U).symm)
            naturality := fun U₁ U₂ i ↦ by
              change G.1.map i ≫ G.1.map _ = G.1.map _ ≫ G.1.map _
              rw [← G.1.map_comp, ← G.1.map_comp]
              exact congrArg G.1.map (Subsingleton.elim _ _) }
        hom_inv_id := by
          apply ObjectProperty.hom_ext; apply NatTrans.ext; funext U
          change G.1.map _ ≫ G.1.map _ = 𝟙 _
          rw [← G.1.map_comp, eqToHom_trans, eqToHom_refl, G.1.map_id]
        inv_hom_id := by
          apply ObjectProperty.hom_ext; apply NatTrans.ext; funext U
          change G.1.map _ ≫ G.1.map _ = 𝟙 _
          rw [← G.1.map_comp, eqToHom_trans, eqToHom_refl, G.1.map_id] })
    (fun {G₁ G₂} g ↦ by
      apply ObjectProperty.hom_ext; apply NatTrans.ext; funext U
      exact (g.1.naturality _).symm)
  functor_unitIso_comp F := by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext U
    change F.1.map (eqToHom (qSpace_hilbert_op_obj (qSpaceOpensToHilbertOp.obj U)).symm) ≫
      F.1.map (qSpaceOpensToHilbertOp.map (eqToHom (hilbert_qSpace_op_obj U))) = 𝟙 _
    rw [← F.1.map_comp]
    have h : (eqToHom (qSpace_hilbert_op_obj (qSpaceOpensToHilbertOp.obj U)).symm ≫
        qSpaceOpensToHilbertOp.map (eqToHom (hilbert_qSpace_op_obj U))) = 𝟙 _ :=
      Subsingleton.elim _ _
    rw [h, F.1.map_id]

/-- Representable `Type u`-valued sheaf associated to an open subset `U` of any space
`X : Type (u + 1)`: sections over `W` are `ULift.{u} (PLift (W ≤ U))`. -/
abbrev smallReprOpen {X : Type (u + 1)} [TopologicalSpace X] (U : Opens (TopCat.of X)) :
    SetSheaves X :=
  let P : TopCat.Presheaf (Type u) (TopCat.of X) :=
    { obj := fun W ↦ ULift.{u} (PLift (W.unop ≤ U))
      map := fun {W₁ W₂} i ↦ ↾fun h ↦ ULift.up ⟨(leOfHom i.unop).trans h.down.down⟩
      map_id := fun _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl
      map_comp := fun _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
  ⟨P, (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types P).2 fun _ _ sf _ ↦
    ⟨ULift.up ⟨iSup_le fun i ↦ (sf i).down.down⟩, fun _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- The simplicial set-sheaf `U_•` on `HilbertCube.{u}` associated to the chart atlas
`hilbertCubeAtlas.{u}`. Its degree-`d` sheaf is `HCFMatching.topCatSheafLevel hilbertCubeAtlas d`. -/
def hilbertCubeOrdHypercoverBase :
    SimplicialObject (TopCat.Sheaf (Type u) (TopCat.of HilbertCube.{u})) where
  obj d := HCFMatching.topCatSheafLevel hilbertCubeAtlas.{u} d
  map {d₁ d₂} φ := ObjectProperty.homMk
    { app := fun U ↦ ↾fun s ↦
        ((HCFMatching.locOpens hilbertCubeAtlas.{u}).obj U).map φ s
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext; intro s
        exact ConcreteCategory.congr_hom
          (((HCFMatching.locOpens hilbertCubeAtlas.{u}).map f).naturality φ).symm s }
  map_id d := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    exact ConcreteCategory.congr_hom
      (((HCFMatching.locOpens hilbertCubeAtlas.{u}).obj U).map_id d) s
  map_comp {d₁ d₂ d₃} φ ψ := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    exact ConcreteCategory.congr_hom
      (((HCFMatching.locOpens hilbertCubeAtlas.{u}).obj U).map_comp φ ψ) s

/-- The simplicial set-sheaf `U_•` on `QSpace.{u} = ULift HilbertCube.{u}`. -/
def hilbertCubeOrdHypercover : SimplicialObject (SetSheaves QSpace.{u}) :=
  hilbertCubeOrdHypercoverBase.{u} ⋙ hilbertToQSpaceSheaves.{u}

/-- The chart open subset of `QSpace.{u}` corresponding to simplex `a` of degree `d`. -/
def qSpaceChartOpen (d : SimplexCategoryᵒᵖ)
    (a : (HCFMatching.labelSet hilbertCubeChartBasis.{u}).obj d) :
    Opens (TopCat.of QSpace.{u}) :=
  qSpaceOpensEquiv.symm (chartOfSimplex.{u} d a).openOpens.{u}

/-- Every chart open `qSpaceChartOpen d a ⊆ QSpace` is homeomorphic to `Q × [0, 1)`. -/
def qSpaceChartOpenHomeomorph (d : SimplexCategoryᵒᵖ)
    (a : (HCFMatching.labelSet hilbertCubeChartBasis.{u}).obj d) :
    qSpaceChartOpen.{u} d a ≃ₜ HilbertCube.{u} × HalfOpenInterval :=
  let e1 : qSpaceChartOpen.{u} d a ≃ₜ (chartOfSimplex.{u} d a).openSet.{u} :=
    { toFun := fun x ↦ ⟨qSpaceHomeomorph x.1, x.2⟩
      invFun := fun y ↦ ⟨qSpaceHomeomorph.symm y.1, by
        change qSpaceHomeomorph (qSpaceHomeomorph.symm y.1) ∈ (chartOfSimplex.{u} d a).openSet.{u}
        simp [y.2]⟩
      left_inv := fun x ↦ Subtype.ext (qSpaceHomeomorph.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (qSpaceHomeomorph.apply_symm_apply y.1)
      continuous_toFun := (qSpaceHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (qSpaceHomeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  e1.trans (chartOfSimplex.{u} d a).openSetHomeomorph.{u}

/-- Transport of representable sheaves under `hilbertToQSpaceSheaves`. -/
def hilbertToQSpaceReprIso (V : Opens (TopCat.of HilbertCube.{u})) :
    hilbertToQSpaceSheaves.{u}.obj (HCFMatching.topCatReprOpen V) ≅
      smallReprOpen (qSpaceOpensEquiv.symm V) where
  hom := ObjectProperty.homMk
    { app := fun U ↦ ↾fun (f : ULift.{u} (qSpaceOpensEquiv U.unop ⟶ V)) ↦
        ULift.up (PLift.up ((qSpaceOpensEquiv.le_symm_apply).2 (leOfHom f.down)))
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _; rfl }
  inv := ObjectProperty.homMk
    { app := fun U ↦ ↾fun h ↦
        (ULift.up (homOfLE ((qSpaceOpensEquiv.le_symm_apply).1 h.down.down) :
          qSpaceOpensEquiv U.unop ⟶ V) :
          (hilbertToQSpaceSheaves.{u}.obj (HCFMatching.topCatReprOpen V)).1.obj U)
      naturality := fun U₁ U₂ i ↦ by
        apply ConcreteCategory.hom_ext; intro _
        apply ULift.ext
        change (show qSpaceOpensEquiv U₂.unop ⟶ V from _) = _
        exact Subsingleton.elim _ _ }
  hom_inv_id := by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
    apply ULift.ext
    change (show qSpaceOpensEquiv U.unop ⟶ V from _) = f.down
    exact Subsingleton.elim _ _
  inv_hom_id := by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
    rfl

/-- Elementary colimit transport along an equivalence of categories (avoids `PreservesColimit`
typeclass search timeouts). -/
def isColimit_mapCocone_of_equivalence {C D J : Type*} [Category C] [Category D] [Category J]
    (E : C ≌ D) {K : J ⥤ C} {c : Cocone K} (hc : IsColimit c) :
    IsColimit (E.functor.mapCocone c) := by
  let pullCocone (s : Cocone (K ⋙ E.functor)) : Cocone K :=
    { pt := E.inverse.obj s.pt
      ι :=
        { app := fun j ↦ E.unitIso.hom.app (K.obj j) ≫ E.inverse.map (s.ι.app j)
          naturality := fun j₁ j₂ f ↦ by
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
            have hnat : K.map f ≫ E.unitIso.hom.app (K.obj j₂) =
                E.unitIso.hom.app (K.obj j₁) ≫ E.inverse.map (E.functor.map (K.map f)) :=
              E.unitIso.hom.naturality (K.map f)
            have hsw : E.functor.map (K.map f) ≫ s.ι.app j₂ = s.ι.app j₁ := s.w f
            rw [← Category.assoc, hnat, Category.assoc, ← E.inverse.map_comp, hsw, Category.comp_id] } }
  exact
    { desc := fun s ↦ E.functor.map (hc.desc (pullCocone s)) ≫ E.counitIso.hom.app s.pt
      fac := fun s j ↦ by
        dsimp only [Functor.mapCocone_pt, Functor.mapCocone_ι_app]
        have hnat : E.functor.map (E.inverse.map (s.ι.app j)) ≫ E.counitIso.hom.app s.pt =
            E.counitIso.hom.app (E.functor.obj (K.obj j)) ≫ s.ι.app j :=
          E.counitIso.hom.naturality (s.ι.app j)
        rw [← Category.assoc, ← E.functor.map_comp, hc.fac (pullCocone s) j]
        dsimp only [pullCocone]
        rw [E.functor.map_comp, Category.assoc, hnat, ← Category.assoc, E.functor_unitIso_comp]
        exact Category.id_comp _
      uniq := fun s m hm ↦ by
        apply (cancel_mono (E.counitIso.inv.app s.pt)).1
        rw [Category.assoc, E.counitIso.hom_inv_id_app s.pt]
        dsimp only [Functor.comp_obj, Functor.id_obj]
        rw [Category.comp_id]
        have hm' : m ≫ E.counitIso.inv.app s.pt =
            E.functor.map (E.unitIso.hom.app c.pt ≫ E.inverse.map m) := by
          rw [E.functor.map_comp]
          apply (cancel_mono (E.counitIso.hom.app s.pt)).1
          have hnat : E.functor.map (E.inverse.map m) ≫ E.counitIso.hom.app s.pt =
              E.counitIso.hom.app (E.functor.obj c.pt) ≫ m :=
            E.counitIso.hom.naturality m
          rw [Category.assoc, E.counitIso.inv_hom_id_app s.pt]
          dsimp only [Functor.comp_obj, Functor.id_obj]
          rw [Category.comp_id, Category.assoc, hnat, ← Category.assoc, E.functor_unitIso_comp]
          exact (Category.id_comp _).symm
        rw [hm']
        congr 1
        refine hc.uniq (pullCocone s) _ fun j ↦ ?_
        have hnat : c.ι.app j ≫ E.unitIso.hom.app c.pt =
            E.unitIso.hom.app (K.obj j) ≫ E.inverse.map (E.functor.map (c.ι.app j)) :=
          E.unitIso.hom.naturality (c.ι.app j)
        rw [← Category.assoc, hnat, Category.assoc, ← E.inverse.map_comp]
        exact congrArg (E.unitIso.hom.app (K.obj j) ≫ E.inverse.map ·) (hm j) }

/-- Coproduct cofan exhibiting `(hilbertCubeOrdHypercover.{u}).obj d` as the coproduct of
representable chart sheaves `smallReprOpen (qSpaceChartOpen d a)`. -/
def hilbertCubeOrdHypercoverCofan (d : SimplexCategoryᵒᵖ) :
    Cofan (fun a : (HCFMatching.labelSet hilbertCubeChartBasis.{u}).obj d ↦
      smallReprOpen (qSpaceChartOpen.{u} d a)) :=
  Cofan.mk (hilbertCubeOrdHypercover.{u}.obj d) fun a ↦
    (hilbertToQSpaceReprIso (chartOfSimplex.{u} d a).openOpens.{u}).inv ≫
      hilbertToQSpaceSheaves.{u}.map (HCFMatching.topCatSheet hilbertCubeAtlas.{u} d a)

/-- **Chart coproduct presentation of `U_n` (HTT Counterexample 6.5.4.8)**:
In every simplicial degree `d`, `(hilbertCubeOrdHypercover.{u}).obj d` is a categorical coproduct
in `SetSheaves QSpace.{u}` of representable sheaves of charts `qSpaceChartOpen d a ≃ₜ Q × [0,1)`. -/
def hilbertCubeOrdHypercover_isColimit (d : SimplexCategoryᵒᵖ) :
    IsColimit (hilbertCubeOrdHypercoverCofan.{u} d) := by
  let e : Discrete.functor (fun a : (HCFMatching.labelSet hilbertCubeChartBasis.{u}).obj d ↦
        HCFMatching.topCatReprOpen (chartOfSimplex.{u} d a).openOpens.{u}) ⋙
        hilbertToQSpaceSheavesEquiv.{u}.functor ≅
      Discrete.functor (fun a : (HCFMatching.labelSet hilbertCubeChartBasis.{u}).obj d ↦
        smallReprOpen (qSpaceChartOpen.{u} d a)) :=
    Discrete.natIso fun a ↦
      show hilbertToQSpaceSheaves.{u}.obj (HCFMatching.topCatReprOpen (chartOfSimplex.{u} d a.as).openOpens.{u}) ≅
        smallReprOpen (qSpaceOpensEquiv.symm (chartOfSimplex.{u} d a.as).openOpens.{u}) from
      hilbertToQSpaceReprIso (chartOfSimplex.{u} d a.as).openOpens.{u}
  let hc : IsColimit (hilbertToQSpaceSheavesEquiv.{u}.functor.mapCocone
      (HCFMatching.topCatSheetCofan hilbertCubeAtlas.{u} d)) :=
    isColimit_mapCocone_of_equivalence hilbertToQSpaceSheavesEquiv.{u}
      (HCFMatching.topCatSheafIsColimit hilbertCubeAtlas.{u} d)
  refine (IsColimit.precomposeHomEquiv e (hilbertCubeOrdHypercoverCofan.{u} d)).1 ?_
  refine IsColimit.ofIsoColimit hc (Cocone.ext (Iso.refl _) fun a ↦ ?_)
  cases a with | mk a =>
  change hilbertToQSpaceSheaves.{u}.map (HCFMatching.topCatSheet hilbertCubeAtlas.{u} d a) ≫ 𝟙 _ =
    (hilbertToQSpaceReprIso _).hom ≫
      (hilbertToQSpaceReprIso _).inv ≫
      hilbertToQSpaceSheaves.{u}.map (HCFMatching.topCatSheet hilbertCubeAtlas.{u} d a)
  rw [Category.comp_id, Iso.hom_inv_id_assoc]

/-- **The Hilbert-cube chart hypercovering** `U_•` in the `∞`-topos `Shv(QSpace.{u})`
(HTT Counterexample 6.5.4.8). -/
def hilbertCubeHypercover :
    SimplicialObjectIn (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1}) :=
  ordinarySimplicialObjectToNerve hilbertCubeOrdHypercover.{u} ≫
    setSheavesInclusion QSpace.{u}

/-- `setSheavesInclusion X : N(Shv_Set(X)) ⟶ Shv(X)` is left exact for every `u`-small space
`X : Type (u + 1)`. -/
theorem isLeftExact_setSheavesInclusion (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    IsLeftExact (setSheavesInclusion X) := by
  have hX := isInfinityTopos_sheavesOfSpace X
  obtain ⟨L, hL⟩ := hX.isReflectiveSubcategory_truncated (n := 0) (by omega)
  have hCLim : ∀ ⦃K : SSet.{u + 1}⦄, K.Finite →
      ∀ p : K ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}), ∃ c, IsInfinityLimit p c := by
    intro K hK p
    let : FunctorToTypes.Small.{u} K := fun n ↦ by
      let : Fintype (K.obj n) := Fintype.ofFinite (K.obj n)
      exact Small.mk ⟨ULift.{u} (Fin (Fintype.card (K.obj n))),
        ⟨(Fintype.equivFin (K.obj n)).trans Equiv.ulift.symm⟩⟩
    obtain ⟨c, hcBase, hcLim⟩ :=
      HigherToposTheory.FilteredToposCartesianSections.IsInfinityTopos.exists_limitDiagram_small hX p
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hcBase⟩, ?_⟩
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hcLim
  have hFinT : AdmitsFiniteColimits (truncatedObjects 0 (sheavesOfSpace X spaces.{u})).toSSet.op :=
    truncatedObjects_admitsFiniteLimits 0 hCLim
  have hLexι : IsLeftExact (truncatedObjects 0 (sheavesOfSpace X spaces.{u})).ι :=
    (isLeftExact_iff_preservesFiniteLimitDiagrams hFinT _).2 fun _ _ c hc ↦
      hL.isLimitDiagram_comp c hc
  have hLexEq : IsLeftExact (setSheavesToTruncated X) :=
    isLeftExact_of_isCategoricalEquivalence (isCategoricalEquivalence_setSheavesToTruncated (X := X))
  rw [← setSheavesToTruncated_comp_ι]
  exact hLexEq.comp hLexι

/-! #### Locally surjective morphisms in `SetSheaves X` are effective epimorphisms in `Shv(X)` -/

/-- Local surjectivity of a morphism of set-valued sheaves on `X`. -/
def IsLocallySurjective {X : Type (u + 1)} [TopologicalSpace X]
    {F G : SetSheaves X} (f : F ⟶ G) : Prop :=
  ∀ (U : Opens (TopCat.of X)) (s : G.1.obj (op U)) (x : X), x ∈ U →
    ∃ (V : Opens (TopCat.of X)) (hVU : V ≤ U), x ∈ V ∧
      ∃ t : F.1.obj (op V), f.1.app (op V) t = G.1.map (homOfLE hVU).op s

/-- Every locally surjective morphism in `SetSheaves X` is an `EffectiveEpi`. -/
theorem effectiveEpi_of_isLocallySurjective {X : Type (u + 1)} [TopologicalSpace X]
    {F G : SetSheaves X} {f : F ⟶ G} (hf : IsLocallySurjective f) :
    EffectiveEpi f := by
  let R : SetSheaves X := pullback f f
  let p₁ : R ⟶ F := pullback.fst f f
  let p₂ : R ⟶ F := pullback.snd f f
  have hkp : IsKernelPair f p₁ p₂ :=
    IsPullback.of_isLimit (limit.isLimit (cospan f f))
  rw [effectiveEpi_iff_precomp hkp]
  intro Z
  have hZglue : TopCat.Presheaf.IsSheafUniqueGluing Z.1 :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types Z.1).1 Z.2
  have hInj : Function.Injective (fun g : G ⟶ Z ↦ f ≫ g) := by
    intro g₁ g₂ hEq
    apply ObjectProperty.hom_ext
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    cases U with | op U =>
    have hcov : ∀ x : U, ∃ (V : Opens (TopCat.of X)) (hVU : V ≤ U), (x : X) ∈ V ∧
        ∃ t : F.1.obj (op V), f.1.app (op V) t = G.1.map (homOfLE hVU).op s :=
      fun x ↦ hf U s x.1 x.2
    choose V hVU hxV t ht using hcov
    have hsup : iSup V = U := by
      apply Opens.ext; ext x
      simp only [Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe]
      exact ⟨fun ⟨y, hy⟩ ↦ hVU y hy, fun hx ↦ ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩⟩
    let s1 : Z.1.obj (op (iSup V)) := Z.1.map (eqToHom hsup).op (g₁.1.app (op U) s)
    let s2 : Z.1.obj (op (iSup V)) := Z.1.map (eqToHom hsup).op (g₂.1.app (op U) s)
    have hloc (i : U) : Z.1.map (Opens.leSupr V i).op s1 = Z.1.map (Opens.leSupr V i).op s2 := by
      have hcomp : (eqToHom hsup).op ≫ (Opens.leSupr V i).op = (homOfLE (hVU i)).op :=
        Subsingleton.elim _ _
      have hs1 : Z.1.map (Opens.leSupr V i).op s1 =
          Z.1.map (homOfLE (hVU i)).op (g₁.1.app (op U) s) :=
        (ConcreteCategory.congr_hom (Z.1.map_comp _ _) _).symm.trans
          (congrArg (fun m ↦ Z.1.map m _) hcomp)
      have hs2 : Z.1.map (Opens.leSupr V i).op s2 =
          Z.1.map (homOfLE (hVU i)).op (g₂.1.app (op U) s) :=
        (ConcreteCategory.congr_hom (Z.1.map_comp _ _) _).symm.trans
          (congrArg (fun m ↦ Z.1.map m _) hcomp)
      rw [hs1, hs2]
      have hn1 := ConcreteCategory.congr_hom (g₁.1.naturality (homOfLE (hVU i)).op).symm s
      have hn2 := ConcreteCategory.congr_hom (g₂.1.naturality (homOfLE (hVU i)).op).symm s
      change Z.1.map (homOfLE (hVU i)).op (g₁.1.app (op U) s) =
        g₁.1.app (op (V i)) (G.1.map (homOfLE (hVU i)).op s) at hn1
      change Z.1.map (homOfLE (hVU i)).op (g₂.1.app (op U) s) =
        g₂.1.app (op (V i)) (G.1.map (homOfLE (hVU i)).op s) at hn2
      rw [hn1, hn2, ← ht i]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun m : F ⟶ Z ↦ m.hom) hEq) (op (V i))) (t i)
    obtain ⟨_, _, hg⟩ := hZglue V (fun i ↦ Z.1.map (Opens.leSupr V i).op s1) (by
      intro i j
      have hL := (ConcreteCategory.congr_hom (Z.1.map_comp (Opens.leSupr V i).op (Opens.infLELeft (V i) (V j)).op) s1).symm
      have hR := (ConcreteCategory.congr_hom (Z.1.map_comp (Opens.leSupr V j).op (Opens.infLERight (V i) (V j)).op) s1).symm
      exact hL.trans ((congrArg (fun m ↦ Z.1.map m s1) (Subsingleton.elim _ _)).trans hR.symm))
    have hs12 : s1 = s2 := (hg s1 (fun _ ↦ rfl)).trans (hg s2 (fun i ↦ (hloc i).symm)).symm
    have hback := congrArg (Z.1.map (eqToHom hsup.symm).op) hs12
    have hid : (eqToHom hsup).op ≫ (eqToHom hsup.symm).op = 𝟙 (op U) := Subsingleton.elim _ _
    have hc1 : Z.1.map (eqToHom hsup.symm).op s1 = g₁.1.app (op U) s :=
      (ConcreteCategory.congr_hom (Z.1.map_comp _ _) _).symm.trans
        ((congrArg (fun m ↦ Z.1.map m _) hid).trans (ConcreteCategory.congr_hom (Z.1.map_id _) _))
    have hc2 : Z.1.map (eqToHom hsup.symm).op s2 = g₂.1.app (op U) s :=
      (ConcreteCategory.congr_hom (Z.1.map_comp _ _) _).symm.trans
        ((congrArg (fun m ↦ Z.1.map m _) hid).trans (ConcreteCategory.congr_hom (Z.1.map_id _) _))
    exact hc1.symm.trans (hback.trans hc2)
  refine ⟨hInj, subset_antisymm (by rintro _ ⟨g, rfl⟩; change p₁ ≫ f ≫ g = p₂ ≫ f ≫ g; rw [← Category.assoc, hkp.w, Category.assoc]) fun h hh ↦ ?_⟩
  change p₁ ≫ h = p₂ ≫ h at hh
  have hEqSec : ∀ (W : Opens (TopCat.of X)) (t₁ t₂ : F.1.obj (op W)),
      f.1.app (op W) t₁ = f.1.app (op W) t₂ → h.1.app (op W) t₁ = h.1.app (op W) t₂ := by
    intro W t₁ t₂ hft
    let rW : SetSheaves X := smallReprOpen W
    let m₁ : rW ⟶ F := ObjectProperty.homMk
      { app := fun V ↦ ↾fun u ↦ F.1.map (homOfLE u.down.down).op t₁
        naturality := fun V₁ V₂ i ↦ by
          apply ConcreteCategory.hom_ext; intro u
          change F.1.map _ t₁ = F.1.map i (F.1.map (homOfLE u.down.down).op t₁)
          exact (congrArg (fun m ↦ F.1.map m t₁) (Subsingleton.elim _ _)).trans
            (ConcreteCategory.congr_hom (F.1.map_comp _ _) t₁) }
    let m₂ : rW ⟶ F := ObjectProperty.homMk
      { app := fun V ↦ ↾fun u ↦ F.1.map (homOfLE u.down.down).op t₂
        naturality := fun V₁ V₂ i ↦ by
          apply ConcreteCategory.hom_ext; intro u
          change F.1.map _ t₂ = F.1.map i (F.1.map (homOfLE u.down.down).op t₂)
          exact (congrArg (fun m ↦ F.1.map m t₂) (Subsingleton.elim _ _)).trans
            (ConcreteCategory.congr_hom (F.1.map_comp _ _) t₂) }
    have hm : m₁ ≫ f = m₂ ≫ f := by
      apply ObjectProperty.hom_ext; apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro u
      change f.1.app V (F.1.map (homOfLE u.down.down).op t₁) =
        f.1.app V (F.1.map (homOfLE u.down.down).op t₂)
      have hn1 := ConcreteCategory.congr_hom (f.1.naturality (homOfLE u.down.down).op) t₁
      have hn2 := ConcreteCategory.congr_hom (f.1.naturality (homOfLE u.down.down).op) t₂
      change f.1.app V (F.1.map (homOfLE u.down.down).op t₁) =
        G.1.map (homOfLE u.down.down).op (f.1.app (op W) t₁) at hn1
      change f.1.app V (F.1.map (homOfLE u.down.down).op t₂) =
        G.1.map (homOfLE u.down.down).op (f.1.app (op W) t₂) at hn2
      exact hn1.trans ((congrArg (G.1.map (homOfLE u.down.down).op) hft).trans hn2.symm)
    let lift : rW ⟶ R := pullback.lift m₁ m₂ hm
    have hmh : m₁ ≫ h = m₂ ≫ h := by
      calc m₁ ≫ h = (lift ≫ p₁) ≫ h := by rw [pullback.lift_fst]
        _ = lift ≫ p₁ ≫ h := Category.assoc _ _ _
        _ = lift ≫ p₂ ≫ h := by rw [hh]
        _ = (lift ≫ p₂) ≫ h := (Category.assoc _ _ _).symm
        _ = m₂ ≫ h := by rw [pullback.lift_snd]
    have hev := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun m : rW ⟶ Z ↦ m.hom) hmh) (op W))
      (show rW.1.obj (op W) from ULift.up (PLift.up (le_refl W)))
    change h.1.app (op W) (F.1.map (homOfLE (le_refl W)).op t₁) =
      h.1.app (op W) (F.1.map (homOfLE (le_refl W)).op t₂) at hev
    have hid : (homOfLE (le_refl W)).op = 𝟙 (op W) := Subsingleton.elim _ _
    rw [hid, F.1.map_id] at hev
    exact hev
  have hExGlue (U : Opens (TopCat.of X)) (s : G.1.obj (op U)) :
      ∃ z : Z.1.obj (op U),
        ∀ (V : Opens (TopCat.of X)) (hVU : V ≤ U) (t : F.1.obj (op V)),
          f.1.app (op V) t = G.1.map (homOfLE hVU).op s →
            Z.1.map (homOfLE hVU).op z = h.1.app (op V) t := by
    have hcov : ∀ x : U, ∃ (V : Opens (TopCat.of X)) (hVU : V ≤ U), (x : X) ∈ V ∧
        ∃ t : F.1.obj (op V), f.1.app (op V) t = G.1.map (homOfLE hVU).op s :=
      fun x ↦ hf U s x.1 x.2
    choose V hVU hxV t ht using hcov
    have hsup : iSup V = U := by
      apply Opens.ext; ext x
      simp only [Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe]
      exact ⟨fun ⟨y, hy⟩ ↦ hVU y hy, fun hx ↦ ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩⟩
    have hcompat : TopCat.Presheaf.IsCompatible Z.1 V (fun i ↦ h.1.app (op (V i)) (t i)) := by
      intro i j
      have hn1 := ConcreteCategory.congr_hom (h.1.naturality (Opens.infLELeft (V i) (V j)).op).symm (t i)
      have hn2 := ConcreteCategory.congr_hom (h.1.naturality (Opens.infLERight (V i) (V j)).op).symm (t j)
      change Z.1.map (Opens.infLELeft (V i) (V j)).op (h.1.app (op (V i)) (t i)) =
        h.1.app (op (V i ⊓ V j)) (F.1.map (Opens.infLELeft (V i) (V j)).op (t i)) at hn1
      change Z.1.map (Opens.infLERight (V i) (V j)).op (h.1.app (op (V j)) (t j)) =
        h.1.app (op (V i ⊓ V j)) (F.1.map (Opens.infLERight (V i) (V j)).op (t j)) at hn2
      rw [hn1, hn2]
      apply hEqSec
      have hf1 := ConcreteCategory.congr_hom (f.1.naturality (Opens.infLELeft (V i) (V j)).op) (t i)
      have hf2 := ConcreteCategory.congr_hom (f.1.naturality (Opens.infLERight (V i) (V j)).op) (t j)
      change f.1.app (op (V i ⊓ V j)) (F.1.map (Opens.infLELeft (V i) (V j)).op (t i)) =
        G.1.map (Opens.infLELeft (V i) (V j)).op (f.1.app (op (V i)) (t i)) at hf1
      change f.1.app (op (V i ⊓ V j)) (F.1.map (Opens.infLERight (V i) (V j)).op (t j)) =
        G.1.map (Opens.infLERight (V i) (V j)).op (f.1.app (op (V j)) (t j)) at hf2
      rw [hf1, hf2, ht i, ht j]
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← G.1.map_comp, ← G.1.map_comp]
      exact congrArg (fun m ↦ G.1.map m s) (Subsingleton.elim _ _)
    obtain ⟨zSup, hzSup, _⟩ := hZglue V (fun i ↦ h.1.app (op (V i)) (t i)) hcompat
    let z : Z.1.obj (op U) := Z.1.map (eqToHom hsup.symm).op zSup
    refine ⟨z, fun W hWU tW htW ↦ ?_⟩
    let Wcov : U → Opens (TopCat.of X) := fun i ↦ W ⊓ V i
    have hWsup : iSup Wcov = W := by
      apply Opens.ext; ext x
      simp only [Opens.coe_iSup, Set.mem_iUnion, Wcov, Opens.coe_inf, Set.mem_inter_iff,
        SetLike.mem_coe]
      exact ⟨fun ⟨_, h1, _⟩ ↦ h1, fun hx ↦ ⟨⟨x, hWU hx⟩, hx, hxV ⟨x, hWU hx⟩⟩⟩
    let z1 : Z.1.obj (op (iSup Wcov)) := Z.1.map (eqToHom hWsup).op (Z.1.map (homOfLE hWU).op z)
    let z2 : Z.1.obj (op (iSup Wcov)) := Z.1.map (eqToHom hWsup).op (h.1.app (op W) tW)
    have hloc (i : U) : Z.1.map (Opens.leSupr Wcov i).op z1 = Z.1.map (Opens.leSupr Wcov i).op z2 := by
      have h1comp : (eqToHom hsup.symm).op ≫ (homOfLE hWU).op ≫ (eqToHom hWsup).op ≫
          (Opens.leSupr Wcov i).op = (Opens.leSupr V i).op ≫ (Opens.infLERight W (V i)).op :=
        Subsingleton.elim _ _
      have h2comp : (eqToHom hWsup).op ≫ (Opens.leSupr Wcov i).op = (Opens.infLELeft W (V i)).op :=
        Subsingleton.elim _ _
      have lhsEq : Z.1.map (Opens.leSupr Wcov i).op z1 =
          h.1.app (op (W ⊓ V i)) (F.1.map (Opens.infLERight W (V i)).op (t i)) := by
        dsimp only [z1, z]
        have hstep1 : Z.1.map (Opens.leSupr Wcov i).op (Z.1.map (eqToHom hWsup).op
            (Z.1.map (homOfLE hWU).op (Z.1.map (eqToHom hsup.symm).op zSup))) =
            Z.1.map ((eqToHom hsup.symm).op ≫ (homOfLE hWU).op ≫ (eqToHom hWsup).op ≫
              (Opens.leSupr Wcov i).op) zSup := by
          simp only [Z.1.map_comp, ConcreteCategory.comp_apply]
        rw [hstep1, h1comp, Z.1.map_comp]
        change Z.1.map (Opens.infLERight W (V i)).op (Z.1.map (Opens.leSupr V i).op zSup) = _
        rw [hzSup i]
        exact ConcreteCategory.congr_hom (h.1.naturality (Opens.infLERight W (V i)).op).symm (t i)
      have rhsEq : Z.1.map (Opens.leSupr Wcov i).op z2 =
          h.1.app (op (W ⊓ V i)) (F.1.map (Opens.infLELeft W (V i)).op tW) := by
        dsimp only [z2]
        rw [← ConcreteCategory.comp_apply, ← Z.1.map_comp, h2comp]
        exact ConcreteCategory.congr_hom (h.1.naturality (Opens.infLELeft W (V i)).op).symm tW
      rw [lhsEq, rhsEq]
      apply hEqSec
      have hf1 := ConcreteCategory.congr_hom (f.1.naturality (Opens.infLERight W (V i)).op) (t i)
      have hf2 := ConcreteCategory.congr_hom (f.1.naturality (Opens.infLELeft W (V i)).op) tW
      change f.1.app (op (W ⊓ V i)) (F.1.map (Opens.infLERight W (V i)).op (t i)) =
        G.1.map (Opens.infLERight W (V i)).op (f.1.app (op (V i)) (t i)) at hf1
      change f.1.app (op (W ⊓ V i)) (F.1.map (Opens.infLELeft W (V i)).op tW) =
        G.1.map (Opens.infLELeft W (V i)).op (f.1.app (op W) tW) at hf2
      rw [hf1, hf2, ht i, htW]
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← G.1.map_comp, ← G.1.map_comp]
      exact congrArg (fun m ↦ G.1.map m s) (Subsingleton.elim _ _)
    obtain ⟨_, _, huniqW⟩ := hZglue Wcov (fun i ↦ Z.1.map (Opens.leSupr Wcov i).op z1) (by
      intro i j
      have hL := (ConcreteCategory.congr_hom (Z.1.map_comp (Opens.leSupr Wcov i).op (Opens.infLELeft (Wcov i) (Wcov j)).op) z1).symm
      have hR := (ConcreteCategory.congr_hom (Z.1.map_comp (Opens.leSupr Wcov j).op (Opens.infLERight (Wcov i) (Wcov j)).op) z1).symm
      exact hL.trans ((congrArg (fun m ↦ Z.1.map m z1) (Subsingleton.elim _ _)).trans hR.symm))
    have hz12 : z1 = z2 := (huniqW z1 (fun _ ↦ rfl)).trans (huniqW z2 (fun i ↦ (hloc i).symm)).symm
    have hback := congrArg (Z.1.map (eqToHom hWsup.symm).op) hz12
    have hid : (eqToHom hWsup).op ≫ (eqToHom hWsup.symm).op = 𝟙 (op W) := Subsingleton.elim _ _
    have hc1 : Z.1.map (eqToHom hWsup.symm).op z1 = Z.1.map (homOfLE hWU).op z :=
      (ConcreteCategory.congr_hom (Z.1.map_comp _ _) _).symm.trans
        ((congrArg (fun m ↦ Z.1.map m _) hid).trans (ConcreteCategory.congr_hom (Z.1.map_id _) _))
    have hc2 : Z.1.map (eqToHom hWsup.symm).op z2 = h.1.app (op W) tW :=
      (ConcreteCategory.congr_hom (Z.1.map_comp _ _) _).symm.trans
        ((congrArg (fun m ↦ Z.1.map m _) hid).trans (ConcreteCategory.congr_hom (Z.1.map_id _) _))
    exact hc1.symm.trans (hback.trans hc2)
  choose gFun hgFun using hExGlue
  let g : G ⟶ Z := ObjectProperty.homMk
    { app := fun U ↦ ↾fun s ↦ gFun U.unop s
      naturality := fun U₁ U₂ i ↦ by
        cases U₁ with | op U₁ =>
        cases U₂ with | op U₂ =>
        apply ConcreteCategory.hom_ext; intro s
        have hcov : ∀ x : U₂, ∃ (V : Opens (TopCat.of X)) (hVU : V ≤ U₂), (x : X) ∈ V ∧
            ∃ t : F.1.obj (op V), f.1.app (op V) t = G.1.map (homOfLE hVU).op (G.1.map i s) :=
          fun x ↦ hf U₂ (G.1.map i s) x.1 x.2
        choose V hVU hxV t ht using hcov
        have hsup : iSup V = U₂ := by
          apply Opens.ext; ext x
          simp only [Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe]
          exact ⟨fun ⟨y, hy⟩ ↦ hVU y hy, fun hx ↦ ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩⟩
        let s1 : Z.1.obj (op (iSup V)) := Z.1.map (eqToHom hsup).op (Z.1.map i (gFun U₁ s))
        let s2 : Z.1.obj (op (iSup V)) := Z.1.map (eqToHom hsup).op (gFun U₂ (G.1.map i s))
        have hloc (j : U₂) : Z.1.map (Opens.leSupr V j).op s1 = Z.1.map (Opens.leSupr V j).op s2 := by
          have hle1 : V j ≤ U₁ := (hVU j).trans (leOfHom i.unop)
          have h1comp : i ≫ (eqToHom hsup).op ≫ (Opens.leSupr V j).op = (homOfLE hle1).op :=
            Subsingleton.elim _ _
          have h2comp : (eqToHom hsup).op ≫ (Opens.leSupr V j).op = (homOfLE (hVU j)).op :=
            Subsingleton.elim _ _
          have ht1 : f.1.app (op (V j)) (t j) = G.1.map (homOfLE hle1).op s := by
            rw [ht j, ← ConcreteCategory.comp_apply, ← G.1.map_comp]
            exact congrArg (fun m ↦ G.1.map m s) (Subsingleton.elim _ _)
          have hlhs : Z.1.map (Opens.leSupr V j).op s1 = h.1.app (op (V j)) (t j) := by
            dsimp only [s1]
            have hstep1 : Z.1.map (Opens.leSupr V j).op (Z.1.map (eqToHom hsup).op
                (Z.1.map i (gFun U₁ s))) =
                Z.1.map (i ≫ (eqToHom hsup).op ≫ (Opens.leSupr V j).op) (gFun U₁ s) := by
              simp only [Z.1.map_comp, ConcreteCategory.comp_apply]
            rw [hstep1, h1comp]
            exact hgFun U₁ s (V j) hle1 (t j) ht1
          have hrhs : Z.1.map (Opens.leSupr V j).op s2 = h.1.app (op (V j)) (t j) := by
            dsimp only [s2]
            rw [← ConcreteCategory.comp_apply, ← Z.1.map_comp, h2comp]
            exact hgFun U₂ (G.1.map i s) (V j) (hVU j) (t j) (ht j)
          exact hlhs.trans hrhs.symm
        obtain ⟨_, _, huniq⟩ := hZglue V (fun j ↦ Z.1.map (Opens.leSupr V j).op s1) (by
          intro j₁ j₂
          have hL := (ConcreteCategory.congr_hom (Z.1.map_comp (Opens.leSupr V j₁).op (Opens.infLELeft (V j₁) (V j₂)).op) s1).symm
          have hR := (ConcreteCategory.congr_hom (Z.1.map_comp (Opens.leSupr V j₂).op (Opens.infLERight (V j₁) (V j₂)).op) s1).symm
          exact hL.trans ((congrArg (fun m ↦ Z.1.map m s1) (Subsingleton.elim _ _)).trans hR.symm))
        have hs12 : s1 = s2 := (huniq s1 (fun _ ↦ rfl)).trans (huniq s2 (fun j ↦ (hloc j).symm)).symm
        have hback := congrArg (Z.1.map (eqToHom hsup.symm).op) hs12
        have hid : (eqToHom hsup).op ≫ (eqToHom hsup.symm).op = 𝟙 (op U₂) := Subsingleton.elim _ _
        have hc1 : Z.1.map (eqToHom hsup.symm).op s1 = Z.1.map i (gFun U₁ s) :=
          (ConcreteCategory.congr_hom (Z.1.map_comp _ _) _).symm.trans
            ((congrArg (fun m ↦ Z.1.map m _) hid).trans (ConcreteCategory.congr_hom (Z.1.map_id _) _))
        have hc2 : Z.1.map (eqToHom hsup.symm).op s2 = gFun U₂ (G.1.map i s) :=
          (ConcreteCategory.congr_hom (Z.1.map_comp _ _) _).symm.trans
            ((congrArg (fun m ↦ Z.1.map m _) hid).trans (ConcreteCategory.congr_hom (Z.1.map_id _) _))
        exact hc2.symm.trans (hback.symm.trans hc1) }
  refine ⟨g, ?_⟩
  apply ObjectProperty.hom_ext; apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t
  cases U with | op U =>
  have h1 := hgFun U (f.1.app (op U) t) U (le_refl U) t (by
    have hid : (homOfLE (le_refl U)).op = 𝟙 (op U) := Subsingleton.elim _ _
    rw [hid, G.1.map_id]; rfl)
  have hid : (homOfLE (le_refl U)).op = 𝟙 (op U) := Subsingleton.elim _ _
  rw [hid, Z.1.map_id] at h1
  exact h1

/-- Transfer `EffectiveEpi` along an equivalence of categories (direct `EffectiveEpiStruct` proof!). -/
private theorem effectiveEpi_of_equivalence_map {C D : Type*} [Category C] [Category D]
    (E : C ≌ D) {X Y : C} {f : X ⟶ Y} (hf : EffectiveEpi f) :
    EffectiveEpi (E.functor.map f) := by
  let : E.functor.IsEquivalence := E.isEquivalence_functor
  obtain ⟨⟨s⟩⟩ := hf
  refine ⟨⟨{
    desc := fun {W} e he ↦
      E.functor.map (s.desc (E.unitIso.hom.app X ≫ E.inverse.map e) fun {Z'} g₁ g₂ h12 ↦ by
        have h' : E.functor.map g₁ ≫ E.functor.map f = E.functor.map g₂ ≫ E.functor.map f := by
          rw [← E.functor.map_comp, ← E.functor.map_comp, h12]
        have he' := he (E.functor.map g₁) (E.functor.map g₂) h'
        have hinv := congrArg E.inverse.map he'
        rw [E.inverse.map_comp, E.inverse.map_comp] at hinv
        have hnat1 : g₁ ≫ E.unitIso.hom.app X =
            E.unitIso.hom.app Z' ≫ E.inverse.map (E.functor.map g₁) :=
          E.unitIso.hom.naturality g₁
        have hnat2 : g₂ ≫ E.unitIso.hom.app X =
            E.unitIso.hom.app Z' ≫ E.inverse.map (E.functor.map g₂) :=
          E.unitIso.hom.naturality g₂
        calc g₁ ≫ E.unitIso.hom.app X ≫ E.inverse.map e
            = (E.unitIso.hom.app Z' ≫ E.inverse.map (E.functor.map g₁)) ≫ E.inverse.map e := by
              rw [← Category.assoc, hnat1]
          _ = E.unitIso.hom.app Z' ≫ E.inverse.map (E.functor.map g₁ ≫ e) := by
              rw [Category.assoc, E.inverse.map_comp]
          _ = E.unitIso.hom.app Z' ≫ E.inverse.map (E.functor.map g₂ ≫ e) := by rw [he']
          _ = (E.unitIso.hom.app Z' ≫ E.inverse.map (E.functor.map g₂)) ≫ E.inverse.map e := by
              rw [E.inverse.map_comp, Category.assoc]
          _ = g₂ ≫ E.unitIso.hom.app X ≫ E.inverse.map e := by
              rw [← hnat2, Category.assoc]) ≫ E.counitIso.hom.app W
    fac := fun {W} e he ↦ by
      have hnat : E.functor.map (E.inverse.map e) ≫ E.counitIso.hom.app W =
          E.counitIso.hom.app (E.functor.obj X) ≫ e := E.counitIso.hom.naturality e
      rw [← Category.assoc, ← E.functor.map_comp, s.fac, E.functor.map_comp, Category.assoc,
        hnat, ← Category.assoc, E.functor_unitIso_comp, Category.id_comp]
    uniq := fun {W} e he m hm ↦ by
      apply (cancel_mono (E.counitIso.inv.app W)).1
      rw [Category.assoc, E.counitIso.hom_inv_id_app W]
      change m ≫ E.counitIso.inv.app W = E.functor.map (s.desc _ _) ≫ 𝟙 _
      rw [Category.comp_id]
      have hm' : m ≫ E.counitIso.inv.app W = E.functor.map (E.unitIso.hom.app Y ≫ E.inverse.map m) := by
        rw [E.functor.map_comp]
        apply (cancel_mono (E.counitIso.hom.app W)).1
        have hnat : E.functor.map (E.inverse.map m) ≫ E.counitIso.hom.app W =
            E.counitIso.hom.app (E.functor.obj Y) ≫ m := E.counitIso.hom.naturality m
        rw [Category.assoc, E.counitIso.inv_hom_id_app W]
        dsimp only [Functor.comp_obj, Functor.id_obj]
        rw [Category.comp_id, Category.assoc, hnat, ← Category.assoc, E.functor_unitIso_comp]
        exact (Category.id_comp _).symm
      rw [hm']
      congr 1
      apply s.uniq
      have hnatf : f ≫ E.unitIso.hom.app Y =
          E.unitIso.hom.app X ≫ E.inverse.map (E.functor.map f) := E.unitIso.hom.naturality f
      rw [← Category.assoc, hnatf, Category.assoc, ← E.inverse.map_comp, hm]
  }⟩⟩

/-- Reflect `EffectiveEpi` along an equivalence of categories. -/
private theorem effectiveEpi_of_equivalence_inverse_map {C D : Type*} [Category C] [Category D]
    (E : C ≌ D) {X Y : D} {f : X ⟶ Y} (hf : EffectiveEpi (E.inverse.map f)) :
    EffectiveEpi f := by
  have h1 : EffectiveEpi (E.functor.map (E.inverse.map f)) :=
    effectiveEpi_of_equivalence_map E hf
  have hnatf : E.functor.map (E.inverse.map f) ≫ E.counitIso.hom.app Y =
      E.counitIso.hom.app X ≫ f := E.counitIso.hom.naturality f
  obtain ⟨⟨s⟩⟩ := h1
  refine ⟨⟨{
    desc := fun {W} e he ↦
      E.counitIso.inv.app Y ≫ s.desc (E.counitIso.hom.app X ≫ e) fun {Z'} g₁ g₂ h12 ↦ by
        have h' : (g₁ ≫ E.counitIso.hom.app X) ≫ f = (g₂ ≫ E.counitIso.hom.app X) ≫ f := by
          rw [Category.assoc, Category.assoc, ← hnatf, ← Category.assoc, h12, Category.assoc]
        have he' := he (g₁ ≫ E.counitIso.hom.app X) (g₂ ≫ E.counitIso.hom.app X) h'
        simpa only [Category.assoc] using he'
    fac := fun {W} e he ↦ by
      apply (cancel_epi (E.counitIso.hom.app X)).1
      let d := s.desc (E.counitIso.hom.app X ≫ e) (fun {Z'} g₁ g₂ h12 ↦ by
        have h' : (g₁ ≫ E.counitIso.hom.app X) ≫ f = (g₂ ≫ E.counitIso.hom.app X) ≫ f := by
          rw [Category.assoc, Category.assoc, ← hnatf, ← Category.assoc, h12, Category.assoc]
        have he' := he (g₁ ≫ E.counitIso.hom.app X) (g₂ ≫ E.counitIso.hom.app X) h'
        simpa only [Category.assoc] using he')
      change E.counitIso.hom.app X ≫ f ≫ E.counitIso.inv.app Y ≫ d = E.counitIso.hom.app X ≫ e
      calc E.counitIso.hom.app X ≫ f ≫ E.counitIso.inv.app Y ≫ d
          = (E.counitIso.hom.app X ≫ f) ≫ E.counitIso.inv.app Y ≫ d := by rw [Category.assoc]
        _ = (E.functor.map (E.inverse.map f) ≫ E.counitIso.hom.app Y) ≫
              E.counitIso.inv.app Y ≫ d := by rw [← hnatf]
        _ = E.functor.map (E.inverse.map f) ≫
              (E.counitIso.hom.app Y ≫ E.counitIso.inv.app Y) ≫ d := by simp only [Category.assoc]
        _ = E.functor.map (E.inverse.map f) ≫ d := by
            rw [E.counitIso.hom_inv_id_app Y]
            change E.functor.map (E.inverse.map f) ≫ 𝟙 _ ≫ d = _
            rw [Category.id_comp]
        _ = E.counitIso.hom.app X ≫ e := s.fac _ _
    uniq := fun {W} e he m hm ↦ by
      apply (cancel_epi (E.counitIso.hom.app Y)).1
      rw [← Category.assoc, E.counitIso.hom_inv_id_app Y]
      dsimp only [Functor.comp_obj, Functor.id_obj]
      rw [Category.id_comp]
      exact s.uniq _ _ (E.counitIso.hom.app Y ≫ m) (by
        rw [← Category.assoc, hnatf, Category.assoc, hm])
  }⟩⟩

/-- Canonical equivalence `J ⥤ (nerve J).HomotopyCategory` for any small category `J`. -/
private def toNerveHo (J : Type (u + 1)) [SmallCategory J] :
    J ⥤ (nerve J).HomotopyCategory where
  obj j := .mk (nerveVertex j)
  map f := homMk (nerve.edgeMk f)
  map_id j := (congrArg homMk (nerve.edgeMk_id j)).trans (HomotopyCategory.homMk_id _)
  map_comp f g := (HomotopyCategory.homMk_comp_homMk
    ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some).symm

private instance (J : Type (u + 1)) [SmallCategory J] : (toNerveHo J).IsEquivalence where
  faithful := ⟨fun {X Y f g} h ↦ by
    have key (f : X ⟶ Y) : (SSet.Truncated.HomotopyCategory.descOfTruncation
        (𝟙 ((SSet.truncation 2).obj (nerve J)))).map (homMk (nerve.edgeMk f)) = f :=
      (SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
        (nerve.homEquiv_edgeMk f)
    rw [← key f, ← key g]
    exact congrArg _ h⟩
  full := ⟨fun f ↦ by
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
    exact ⟨g, rfl⟩⟩
  essSurj := ⟨fun X ↦ ⟨nerveEquiv (HomotopyCategory.objEquiv X),
    ⟨eqToIso (congrArg HomotopyCategory.mk (nerveEquiv.symm_apply_apply _))⟩⟩⟩

/-- Transparent equivalence `SetSheaves X ≌ h(τ≤0 Shv(X))` whose functor is literally
`toNerveHo (SetSheaves X) ⋙ mapHomotopyCategory (setSheavesToTruncated X)`. -/
private def setSheavesHoEquiv (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    SetSheaves X ≌ (truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).toSSet.HomotopyCategory :=
  letI : (mapHomotopyCategory (setSheavesToTruncated X)).IsEquivalence :=
    (isCategoricalEquivalence_setSheavesToTruncated (X := X)).isEquivalence_mapHomotopyCategory
  letI : (toNerveHo (SetSheaves X) ⋙ mapHomotopyCategory (setSheavesToTruncated X)).IsEquivalence :=
    Functor.isEquivalence_trans _ _
  (toNerveHo (SetSheaves X) ⋙ mapHomotopyCategory (setSheavesToTruncated X)).asEquivalence

/-- Every locally surjective morphism `f : F ⟶ G` in `SetSheaves X` maps under
`setSheavesInclusion X` to a literal `IsEffectiveEpimorphism` in `Shv(X)`. -/
theorem isEffectiveEpimorphism_setSheavesInclusion_map_of_isLocallySurjective
    {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    {F G : SetSheaves X} {f : F ⟶ G} (hf : IsLocallySurjective f) :
    IsEffectiveEpimorphism ((nerve.edgeMk f).map (setSheavesInclusion X)) := by
  have hEff : EffectiveEpi f := effectiveEpi_of_isLocallySurjective hf
  let E := setSheavesHoEquiv X
  have hEffT : EffectiveEpi (E.functor.map f) := effectiveEpi_of_equivalence_map E hEff
  have hEffHom : EffectiveEpi (homMk ((nerve.edgeMk f).map (setSheavesToTruncated X))) := hEffT
  have hX := isInfinityTopos_sheavesOfSpace X
  have hStep : IsEffectiveEpimorphism (((nerve.edgeMk f).map (setSheavesToTruncated X)).map
      (truncatedObjects 0 (sheavesOfSpace X spaces.{u})).ι) :=
    (hX.effectiveEpi_homMk_iff_isEffectiveEpimorphism _).1 hEffHom
  have hTrans : ∀ {A B C : SSet.{u + 1}} {g₁ : A ⟶ B} {g₂ : B ⟶ C} {h : A ⟶ C},
      g₁ ≫ g₂ = h → ∀ {u v : A _⦋0⦌} (e : Edge u v),
        IsEffectiveEpimorphism ((e.map g₁).map g₂) → IsEffectiveEpimorphism (e.map h) := by
    rintro _ _ _ _ _ _ rfl _ _ e he; exact he
  exact hTrans (setSheavesToTruncated_comp_ι (X := X)) (nerve.edgeMk f) hStep

/-! #### Explicit `m`-coskeleton in `SetSheaves X` via `stdSimplexSk` -/

/-- The `m`-skeleton subcomplex `sk_m(Δ[k]) ⊆ Δ[k]`: simplices `⦋p⦌ ⟶ ⦋k⦌` factoring through
some `⦋j⦌` with `j ≤ m`. -/
def stdSimplexSk (m : ℕ) (k : SimplexCategory) : SSet.Subcomplex (Δ[k.len] : SSet.{u}) where
  obj d := Set.ofPred fun (f : (Δ[k.len] : SSet.{u}).obj d) ↦
    ∃ (j : SimplexCategory.Truncated m) (g : d.unop ⟶ j.obj) (h : j.obj ⟶ k),
      SSet.stdSimplex.objEquiv f = g ≫ h
  map {d₁ d₂} φ f := by
    rintro ⟨j, g, h, hgh⟩
    refine ⟨j, φ.unop ≫ g, h, ?_⟩
    change φ.unop ≫ SSet.stdSimplex.objEquiv f = (φ.unop ≫ g) ≫ h
    rw [hgh, Category.assoc]

/-- Functorial action of `θ : k₁ ⟶ k₂` on `stdSimplexSk m`. -/
def stdSimplexSkMap (m : ℕ) {k₁ k₂ : SimplexCategory} (θ : k₁ ⟶ k₂) :
    (stdSimplexSk.{u} m k₁ : SSet.{u}) ⟶ (stdSimplexSk.{u} m k₂ : SSet.{u}) where
  app d := ↾fun f ↦
    ⟨(SSet.stdSimplex.map θ).app d f.1, by
      obtain ⟨j, g, h, hgh⟩ := f.2
      refine ⟨j, g, h ≫ θ, ?_⟩
      change SSet.stdSimplex.objEquiv f.1 ≫ θ = g ≫ h ≫ θ
      rw [hgh, Category.assoc]⟩
  naturality d₁ d₂ φ := by
    apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext
    exact ConcreteCategory.congr_hom ((SSet.stdSimplex.map θ).naturality φ) f.1

theorem stdSimplexSkMap_id (m : ℕ) (k : SimplexCategory) :
    stdSimplexSkMap.{u} m (𝟙 k) = 𝟙 _ := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_id k) d) f.1

theorem stdSimplexSkMap_comp (m : ℕ) {k₁ k₂ k₃ : SimplexCategory} (θ₁ : k₁ ⟶ k₂) (θ₂ : k₂ ⟶ k₃) :
    stdSimplexSkMap.{u} m (θ₁ ≫ θ₂) = stdSimplexSkMap.{u} m θ₁ ≫ stdSimplexSkMap.{u} m θ₂ := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_comp θ₁ θ₂) d) f.1

/-- For `k.len ≤ m`, `stdSimplexSk m k = ⊤` (every simplex of `Δ[k]` lies in `sk_m(Δ[k])`). -/
theorem stdSimplexSk_eq_top_of_le {m : ℕ} {k : SimplexCategory} (hk : k.len ≤ m) :
    stdSimplexSk.{u} m k = ⊤ := by
  ext d f
  simp only [Subfunctor.top_obj, Set.mem_univ, iff_true]
  exact ⟨⟨k, hk⟩, SSet.stdSimplex.objEquiv f, 𝟙 k, (Category.comp_id _).symm⟩

/-- At `k = ⦋m + 1⦌`, `stdSimplexSk m ⦋m + 1⦌` coincides literally with `∂Δ[m + 1]`. -/
theorem stdSimplexSk_succ_eq_boundary (m : ℕ) :
    stdSimplexSk.{u} m ⦋m + 1⦌ = ∂Δ[m + 1] := by
  ext d f
  constructor
  · rintro ⟨j, g, h, hgh⟩ hsurj
    have hsurj_h : Function.Surjective h.toOrderHom := by
      intro y
      obtain ⟨x, hx⟩ := hsurj y
      refine ⟨g.toOrderHom x, ?_⟩
      have := congrArg (fun φ : d.unop ⟶ ⦋m + 1⦌ ↦ φ.toOrderHom x) hgh
      exact this.symm.trans hx
    have hcard : Fintype.card (Fin (m + 2)) ≤ Fintype.card (Fin (j.obj.len + 1)) :=
      Fintype.card_le_of_surjective h.toOrderHom hsurj_h
    simp only [Fintype.card_fin] at hcard
    have hle : j.obj.len ≤ m := j.property
    omega
  · intro hnsurj
    obtain ⟨y, hy⟩ : ∃ y : Fin (m + 2), ∀ x, (SSet.stdSimplex.objEquiv f).toOrderHom x ≠ y := by
      by_contra hall
      push Not at hall
      exact hnsurj hall
    let h : ⦋m⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.δ y
    have hmem : ∀ x, ∃ z : Fin (m + 1), y.succAbove z = (SSet.stdSimplex.objEquiv f).toOrderHom x :=
      fun x ↦ Fin.exists_succAbove_eq (hy x)
    let gFun : Fin (d.unop.len + 1) → Fin (m + 1) := fun x ↦ (hmem x).choose
    have hgSpec (x : Fin (d.unop.len + 1)) :
        y.succAbove (gFun x) = (SSet.stdSimplex.objEquiv f).toOrderHom x := (hmem x).choose_spec
    have hgMono : Monotone gFun := by
      intro x₁ x₂ hx
      have h1 : y.succAbove (gFun x₁) ≤ y.succAbove (gFun x₂) := by
        rw [hgSpec x₁, hgSpec x₂]
        exact (SSet.stdSimplex.objEquiv f).toOrderHom.monotone hx
      exact (Fin.succAbove_le_succAbove_iff).1 h1
    let g : d.unop ⟶ ⦋m⦌ := SimplexCategory.Hom.mk ⟨gFun, hgMono⟩
    refine ⟨⟨⦋m⦌, le_refl m⟩, g, h, ?_⟩
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x
    exact (hgSpec x).symm

/-- Given a simplicial set-valued sheaf `U : (Opens X)ᵒᵖ ⥤ SSet.{u}` (whose levelwise presheaves
are sheaves), its explicit `m`-coskeleton level presheaf has sections
`W ↦ ((stdSimplexSk m k : SSet.{u}) ⟶ U.obj (op W))`. -/
abbrev coskSheafLevelPresheaf {X : Type (u + 1)} [TopologicalSpace X]
    (U : (Opens (TopCat.of X))ᵒᵖ ⥤ SSet.{u}) (m : ℕ) (k : SimplexCategory) :
    TopCat.Presheaf (Type u) (TopCat.of X) where
  obj W := ((stdSimplexSk.{u} m k : SSet.{u}) ⟶ U.obj W)
  map {W₁ W₂} i := ↾fun φ ↦ φ ≫ U.map i
  map_id W := by
    apply ConcreteCategory.hom_ext; intro φ; exact (U.map_id W ▸ Category.comp_id φ)
  map_comp i j := by
    apply ConcreteCategory.hom_ext; intro φ
    change φ ≫ U.map (i ≫ j) = (φ ≫ U.map i) ≫ U.map j
    rw [U.map_comp, Category.assoc]

theorem isSheaf_coskSheafLevelPresheaf {X : Type (u + 1)} [TopologicalSpace X]
    (U : (Opens (TopCat.of X))ᵒᵖ ⥤ SSet.{u})
    (hU : ∀ d : SimplexCategoryᵒᵖ, TopCat.Presheaf.IsSheaf (X := TopCat.of X)
      (U ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d))
    (m : ℕ) (k : SimplexCategory) :
    TopCat.Presheaf.IsSheaf (X := TopCat.of X) (coskSheafLevelPresheaf U m k) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
  intro ι W sf hcompat
  have hglue (d : SimplexCategoryᵒᵖ) :
      TopCat.Presheaf.IsSheafUniqueGluing
        (U ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d) :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).1 (hU d)
  have hpt (d : SimplexCategoryᵒᵖ) (σ : (stdSimplexSk.{u} m k : SSet.{u}).obj d) :
      ∃! x : (U.obj (op (iSup W))).obj d,
        ∀ i : ι, ((U.map (Opens.leSupr W i).op).app d) x = (sf i).app d σ := by
    have hcomp : TopCat.Presheaf.IsCompatible
        (U ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d) W
        (fun i ↦ (sf i).app d σ) := by
      intro i j
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hcompat i j) d) σ
    exact hglue d W (fun i ↦ (sf i).app d σ) hcomp
  let g : (stdSimplexSk.{u} m k : SSet.{u}) ⟶ U.obj (op (iSup W)) :=
    { app := fun d ↦ ↾fun σ ↦ (hpt d σ).choose
      naturality := fun d₁ d₂ ψ ↦ by
        apply ConcreteCategory.hom_ext; intro σ
        have h1 : ∀ i : ι, ((U.map (Opens.leSupr W i).op).app d₂)
            ((U.obj (op (iSup W))).map ψ ((hpt d₁ σ).choose)) =
            (sf i).app d₂ ((stdSimplexSk.{u} m k : SSet.{u}).map ψ σ) := by
          intro i
          have hn1 := ConcreteCategory.congr_hom ((U.map (Opens.leSupr W i).op).naturality ψ)
            ((hpt d₁ σ).choose)
          change ((U.map (Opens.leSupr W i).op).app d₂)
            ((U.obj (op (iSup W))).map ψ ((hpt d₁ σ).choose)) =
            (U.obj (op (W i))).map ψ (((U.map (Opens.leSupr W i).op).app d₁) ((hpt d₁ σ).choose)) at hn1
          have hspec := (hpt d₁ σ).choose_spec.1 i
          have hn2 := ConcreteCategory.congr_hom ((sf i).naturality ψ).symm σ
          change (U.obj (op (W i))).map ψ ((sf i).app d₁ σ) =
            (sf i).app d₂ ((stdSimplexSk.{u} m k : SSet.{u}).map ψ σ) at hn2
          exact hn1.trans ((congrArg ((U.obj (op (W i))).map ψ) hspec).trans hn2)
        exact ((hpt d₂ _).choose_spec.2 _ h1).symm }
  refine ⟨g, fun i ↦ ?_, fun g' hg' ↦ ?_⟩
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
    exact (hpt d σ).choose_spec.1 i
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
    exact (hpt d σ).choose_spec.2 (g'.app d σ) fun i ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app (hg' i) d) σ

/-- The explicit `m`-coskeleton simplicial sheaf `coskSheaf m U : SimplicialObject (SetSheaves X)`. -/
abbrev coskSheaf {X : Type (u + 1)} [TopologicalSpace X]
    (U : (Opens (TopCat.of X))ᵒᵖ ⥤ SSet.{u})
    (hU : ∀ d : SimplexCategoryᵒᵖ, TopCat.Presheaf.IsSheaf (X := TopCat.of X)
      (U ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d))
    (m : ℕ) : SimplicialObject (SetSheaves X) where
  obj k := ⟨coskSheafLevelPresheaf U m k.unop, isSheaf_coskSheafLevelPresheaf U hU m k.unop⟩
  map {k₁ k₂} θ := ObjectProperty.homMk
    { app := fun W ↦ ↾fun (φ : (stdSimplexSk.{u} m k₁.unop : SSet.{u}) ⟶ U.obj W) ↦
        (stdSimplexSkMap.{u} m θ.unop ≫ φ : (stdSimplexSk.{u} m k₂.unop : SSet.{u}) ⟶ U.obj W)
      naturality := fun W₁ W₂ i ↦ by
        apply ConcreteCategory.hom_ext
        intro (φ : (stdSimplexSk.{u} m k₁.unop : SSet.{u}) ⟶ U.obj W₁)
        exact (Category.assoc (stdSimplexSkMap.{u} m θ.unop) φ (U.map i)).symm }
  map_id k := by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext
    intro (φ : (stdSimplexSk.{u} m k.unop : SSet.{u}) ⟶ U.obj W)
    change stdSimplexSkMap.{u} m (𝟙 k.unop) ≫ φ = φ
    rw [stdSimplexSkMap_id, Category.id_comp]
  map_comp {k₁ k₂ k₃} θ₁ θ₂ := by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext
    intro (φ : (stdSimplexSk.{u} m k₁.unop : SSet.{u}) ⟶ U.obj W)
    change stdSimplexSkMap.{u} m (θ₂.unop ≫ θ₁.unop) ≫ φ =
      stdSimplexSkMap.{u} m θ₂.unop ≫ stdSimplexSkMap.{u} m θ₁.unop ≫ φ
    rw [stdSimplexSkMap_comp, Category.assoc]

/-- The simplicial set-sheaf `U` viewed as `SimplicialObject (SetSheaves X)`. -/
abbrev simplicialSheafOfPresheaf {X : Type (u + 1)} [TopologicalSpace X]
    (U : (Opens (TopCat.of X))ᵒᵖ ⥤ SSet.{u})
    (hU : ∀ d : SimplexCategoryᵒᵖ, TopCat.Presheaf.IsSheaf (X := TopCat.of X)
      (U ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d)) :
    SimplicialObject (SetSheaves X) where
  obj d := ⟨U ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d, hU d⟩
  map {d₁ d₂} θ := ObjectProperty.homMk
    { app := fun W ↦ ↾fun s ↦ (U.obj W).map θ s
      naturality := fun W₁ W₂ i ↦ by
        apply ConcreteCategory.hom_ext; intro s
        exact ConcreteCategory.congr_hom ((U.map i).naturality θ).symm s }
  map_id d := by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro s
    exact ConcreteCategory.congr_hom ((U.obj W).map_id d) s
  map_comp θ₁ θ₂ := by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro s
    exact ConcreteCategory.congr_hom ((U.obj W).map_comp θ₁ θ₂) s

/-- Canonical unit morphism `toCoskSheaf m U : simplicialSheafOfPresheaf U hU ⟶ coskSheaf U hU m`. -/
def toCoskSheaf {X : Type (u + 1)} [TopologicalSpace X]
    (U : (Opens (TopCat.of X))ᵒᵖ ⥤ SSet.{u})
    (hU : ∀ d : SimplexCategoryᵒᵖ, TopCat.Presheaf.IsSheaf (X := TopCat.of X)
      (U ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d))
    (m : ℕ) :
    simplicialSheafOfPresheaf U hU ⟶ coskSheaf U hU m where
  app k := ObjectProperty.homMk
    { app := fun W ↦ ↾fun s ↦
        (stdSimplexSk.{u} m k.unop).ι ≫ SSet.yonedaEquiv.symm s
      naturality := fun W₁ W₂ i ↦ by
        apply ConcreteCategory.hom_ext; intro s
        change (stdSimplexSk.{u} m k.unop).ι ≫ SSet.yonedaEquiv.symm ((U.map i).app k s) =
          ((stdSimplexSk.{u} m k.unop).ι ≫ SSet.yonedaEquiv.symm s) ≫ U.map i
        rw [Category.assoc, SSet.yonedaEquiv_symm_comp] }
  naturality {k₁ k₂} θ := by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro s
    change (stdSimplexSk.{u} m k₂.unop).ι ≫ SSet.yonedaEquiv.symm ((U.obj W).map θ s) =
      stdSimplexSkMap.{u} m θ.unop ≫ (stdSimplexSk.{u} m k₁.unop).ι ≫ SSet.yonedaEquiv.symm s
    have hι : stdSimplexSkMap.{u} m θ.unop ≫ (stdSimplexSk.{u} m k₁.unop).ι =
        (stdSimplexSk.{u} m k₂.unop).ι ≫ SSet.stdSimplex.map θ.unop := rfl
    rw [← Category.assoc, hι, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    rfl

/-- For `k.len ≤ m`, `(toCoskSheaf U hU m).app (op k)` is an isomorphism in `SetSheaves X`. -/
theorem isIso_toCoskSheaf_of_le {X : Type (u + 1)} [TopologicalSpace X]
    (U : (Opens (TopCat.of X))ᵒᵖ ⥤ SSet.{u})
    (hU : ∀ d : SimplexCategoryᵒᵖ, TopCat.Presheaf.IsSheaf (X := TopCat.of X)
      (U ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d))
    {m : ℕ} {k : SimplexCategory} (hk : k.len ≤ m) :
    IsIso ((toCoskSheaf U hU m).app (op k)) := by
  have htop : stdSimplexSk.{u} m k = ⊤ := stdSimplexSk_eq_top_of_le hk
  let eTop : (stdSimplexSk.{u} m k : SSet.{u}) ≅ Δ[k.len] :=
    (Subcomplex.eqToIso htop) ≪≫ Subcomplex.topIso Δ[k.len]
  have heTop : eTop.hom = (stdSimplexSk.{u} m k).ι := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f; rfl
  let inv : (coskSheaf U hU m).obj (op k) ⟶ (simplicialSheafOfPresheaf U hU).obj (op k) :=
    ObjectProperty.homMk
      { app := fun W ↦ ↾fun φ ↦ SSet.yonedaEquiv (eTop.inv ≫ φ)
        naturality := fun W₁ W₂ i ↦ by
          apply ConcreteCategory.hom_ext; intro φ
          change SSet.yonedaEquiv (eTop.inv ≫ φ ≫ U.map i) =
            (U.map i).app (op k) (SSet.yonedaEquiv (eTop.inv ≫ φ))
          rw [← Category.assoc, SSet.yonedaEquiv_comp] }
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro s
    change SSet.yonedaEquiv (eTop.inv ≫ (stdSimplexSk.{u} m k).ι ≫ SSet.yonedaEquiv.symm s) = s
    rw [← heTop, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  · apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro φ
    change (stdSimplexSk.{u} m k).ι ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (eTop.inv ≫ φ)) = φ
    rw [Equiv.symm_apply_apply, ← heTop, Iso.hom_inv_id_assoc]

/-- Given a morphism `f : simplicialSheafOfPresheaf U hU ⟶ V` of simplicial set-sheaves that is an
isomorphism in all degrees `≤ m`, there is a canonical morphism `ψ : V ⟶ coskSheaf U hU m` with
`f ≫ ψ = toCoskSheaf U hU m`. -/
private def toCoskSheafOfIsoLe {X : Type (u + 1)} [TopologicalSpace X]
    (U : (Opens (TopCat.of X))ᵒᵖ ⥤ SSet.{u})
    (hU : ∀ d : SimplexCategoryᵒᵖ, TopCat.Presheaf.IsSheaf (X := TopCat.of X)
      (U ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d))
    (m : ℕ) {V : SimplicialObject (SetSheaves X)}
    (f : simplicialSheafOfPresheaf U hU ⟶ V)
    (hf : ∀ k : SimplexCategory, k.len ≤ m → IsIso (f.app (op k))) :
    { ψ : V ⟶ coskSheaf U hU m // f ≫ ψ = toCoskSheaf U hU m } := by
  let invF (j : SimplexCategory.Truncated m) : V.obj (op j.obj) ⟶ (simplicialSheafOfPresheaf U hU).obj (op j.obj) :=
    @inv _ _ _ _ (f.app (op j.obj)) (hf j.obj j.property)
  have hinvF_nat (j₁ j₂ : SimplexCategory.Truncated m) (θ : j₁.obj ⟶ j₂.obj) :
      V.map θ.op ≫ invF j₁ = invF j₂ ≫ (simplicialSheafOfPresheaf U hU).map θ.op := by
    have : IsIso (f.app (op j₁.obj)) := hf j₁.obj j₁.property
    have : IsIso (f.app (op j₂.obj)) := hf j₂.obj j₂.property
    dsimp only [invF]
    rw [IsIso.comp_inv_eq, Category.assoc]
    have hnat : (simplicialSheafOfPresheaf U hU).map θ.op ≫ f.app (op j₁.obj) =
        f.app (op j₂.obj) ≫ V.map θ.op := f.naturality θ.op
    rw [hnat, IsIso.inv_hom_id_assoc]
  have hinvF_left (j : SimplexCategory.Truncated m) : f.app (op j.obj) ≫ invF j = 𝟙 _ := by
    have : IsIso (f.app (op j.obj)) := hf j.obj j.property
    exact IsIso.hom_inv_id _
  have factorIndep (k : SimplexCategory) (W : (Opens (TopCat.of X))ᵒᵖ) (v : (V.obj (op k)).1.obj W)
      (d : SimplexCategoryᵒᵖ) (f₀ : (Δ[k.len] : SSet.{u}).obj d)
      (j₁ j₂ : SimplexCategory.Truncated m)
      (g₁ : d.unop ⟶ j₁.obj) (h₁ : j₁.obj ⟶ k) (hEq₁ : SSet.stdSimplex.objEquiv f₀ = g₁ ≫ h₁)
      (g₂ : d.unop ⟶ j₂.obj) (h₂ : j₂.obj ⟶ k) (hEq₂ : SSet.stdSimplex.objEquiv f₀ = g₂ ≫ h₂) :
      (U.obj W).map g₁.op ((invF j₁).1.app W ((V.map h₁.op).1.app W v)) =
      (U.obj W).map g₂.op ((invF j₂).1.app W ((V.map h₂.op).1.app W v)) := by
    have toImg (j : SimplexCategory.Truncated m) (g : d.unop ⟶ j.obj) (h : j.obj ⟶ k)
        (hEq : SSet.stdSimplex.objEquiv f₀ = g ≫ h) :
        let Iobj : SimplexCategory := image (SSet.stdSimplex.objEquiv f₀)
        let hIlen : Iobj.len ≤ m := by
          let mf : MonoFactorisation (SSet.stdSimplex.objEquiv f₀) :=
            { I := image h
              m := image.ι h
              e := g ≫ factorThruImage h
              fac := by rw [Category.assoc, image.fac, ← hEq] }
          have hmono : Mono (image.lift mf) := mono_of_mono_fac (image.lift_fac mf)
          have hle1 : Iobj.len ≤ (image h).len := SimplexCategory.len_le_of_mono (image.lift mf)
          have hle2 : (image h).len ≤ j.obj.len := SimplexCategory.len_le_of_epi (factorThruImage h)
          exact (hle1.trans hle2).trans j.property
        let jI : SimplexCategory.Truncated m := ⟨Iobj, hIlen⟩
        (U.obj W).map g.op ((invF j).1.app W ((V.map h.op).1.app W v)) =
          (U.obj W).map (factorThruImage (SSet.stdSimplex.objEquiv f₀)).op
            ((invF jI).1.app W ((V.map (image.ι (SSet.stdSimplex.objEquiv f₀)).op).1.app W v)) := by
      intro Iobj hIlen jI
      let imH : SimplexCategory.Truncated m :=
        ⟨image h, (SimplexCategory.len_le_of_epi (factorThruImage h)).trans j.property⟩
      let lI : Iobj ⟶ image h := image.lift
        { I := image h, m := image.ι h, e := g ≫ factorThruImage h,
          fac := by rw [Category.assoc, image.fac, ← hEq] }
      have hlI_fac : lI ≫ image.ι h = image.ι (SSet.stdSimplex.objEquiv f₀) :=
        image.lift_fac _
      have hV1 : V.map h.op ≫ invF j =
          V.map (image.ι h).op ≫ invF imH ≫ (simplicialSheafOfPresheaf U hU).map (factorThruImage h).op := by
        rw [← hinvF_nat j imH (factorThruImage h), ← Category.assoc, ← V.map_comp, ← op_comp, image.fac]
      have hV2 : V.map (image.ι (SSet.stdSimplex.objEquiv f₀)).op ≫ invF jI =
          V.map (image.ι h).op ≫ invF imH ≫ (simplicialSheafOfPresheaf U hU).map lI.op := by
        rw [← hinvF_nat jI imH lI, ← Category.assoc, ← V.map_comp, ← op_comp, hlI_fac]
      have hs1 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun m : V.obj (op k) ⟶ (simplicialSheafOfPresheaf U hU).obj (op j.obj) ↦ m.hom) hV1) W) v
      have hs2 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun m : V.obj (op k) ⟶ (simplicialSheafOfPresheaf U hU).obj (op jI.obj) ↦ m.hom) hV2) W) v
      change (invF j).1.app W ((V.map h.op).1.app W v) =
        (U.obj W).map (factorThruImage h).op ((invF imH).1.app W ((V.map (image.ι h).op).1.app W v)) at hs1
      change (invF jI).1.app W ((V.map (image.ι (SSet.stdSimplex.objEquiv f₀)).op).1.app W v) =
        (U.obj W).map lI.op ((invF imH).1.app W ((V.map (image.ι h).op).1.app W v)) at hs2
      rw [hs1, hs2]
      let w0 := (invF imH).1.app W ((V.map (image.ι h).op).1.app W v)
      have hcomp1 := (ConcreteCategory.congr_hom ((U.obj W).map_comp (factorThruImage h).op g.op) w0).symm
      have hcomp2 := (ConcreteCategory.congr_hom ((U.obj W).map_comp lI.op (factorThruImage (SSet.stdSimplex.objEquiv f₀)).op) w0).symm
      have hmor : g ≫ factorThruImage h = factorThruImage (SSet.stdSimplex.objEquiv f₀) ≫ lI := by
        apply (cancel_mono (image.ι h)).1
        rw [Category.assoc, image.fac, Category.assoc, hlI_fac, image.fac, hEq]
      exact hcomp1.trans ((congrArg (fun θ : d.unop ⟶ image h ↦ (U.obj W).map θ.op w0) hmor).trans hcomp2.symm)
    exact (toImg j₁ g₁ h₁ hEq₁).trans (toImg j₂ g₂ h₂ hEq₂).symm
  let ψMap (k : SimplexCategory) (W : (Opens (TopCat.of X))ᵒᵖ) (v : (V.obj (op k)).1.obj W) :
      (stdSimplexSk.{u} m k : SSet.{u}) ⟶ U.obj W :=
    { app := fun d ↦ ↾fun s ↦
        let j := s.2.choose
        let g := s.2.choose_spec.choose
        let h := s.2.choose_spec.choose_spec.choose
        (U.obj W).map g.op ((invF j).1.app W ((V.map h.op).1.app W v))
      naturality := fun d₁ d₂ θ ↦ by
        apply ConcreteCategory.hom_ext; intro s
        let j₁ := s.2.choose
        let g₁ := s.2.choose_spec.choose
        let h₁ := s.2.choose_spec.choose_spec.choose
        have hEq₁ : SSet.stdSimplex.objEquiv s.1 = g₁ ≫ h₁ := s.2.choose_spec.choose_spec.choose_spec
        let s' := (stdSimplexSk.{u} m k : SSet.{u}).map θ s
        let j₂ := s'.2.choose
        let g₂ := s'.2.choose_spec.choose
        let h₂ := s'.2.choose_spec.choose_spec.choose
        have hEq₂ : SSet.stdSimplex.objEquiv s'.1 = g₂ ≫ h₂ := s'.2.choose_spec.choose_spec.choose_spec
        change (U.obj W).map g₂.op ((invF j₂).1.app W ((V.map h₂.op).1.app W v)) =
          (U.obj W).map θ ((U.obj W).map g₁.op ((invF j₁).1.app W ((V.map h₁.op).1.app W v)))
        let w1 := (invF j₁).1.app W ((V.map h₁.op).1.app W v)
        have hc := ConcreteCategory.congr_hom ((U.obj W).map_comp g₁.op θ) w1
        refine (factorIndep k W v d₂ s'.1 j₂ j₁ g₂ h₂ hEq₂ (θ.unop ≫ g₁) h₁ ?_).trans hc
        exact (congrArg (θ.unop ≫ ·) hEq₁).trans (Category.assoc θ.unop g₁ h₁).symm }
  let ψ : V ⟶ coskSheaf U hU m :=
    { app := fun k ↦ ObjectProperty.homMk
        { app := fun W ↦ ↾fun v ↦ ψMap k.unop W v
          naturality := fun W₁ W₂ i ↦ by
            apply ConcreteCategory.hom_ext; intro v
            apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
            let j := s.2.choose
            let g := s.2.choose_spec.choose
            let h := s.2.choose_spec.choose_spec.choose
            change (U.obj W₂).map g.op ((invF j).1.app W₂ ((V.map h.op).1.app W₂ ((V.obj k).1.map i v))) =
              (U.map i).app d ((U.obj W₁).map g.op ((invF j).1.app W₁ ((V.map h.op).1.app W₁ v)))
            have h1 := ConcreteCategory.congr_hom ((V.map h.op).1.naturality i) v
            have h2 := ConcreteCategory.congr_hom ((invF j).1.naturality i) ((V.map h.op).1.app W₁ v)
            have h3 := ConcreteCategory.congr_hom ((U.map i).naturality g.op).symm ((invF j).1.app W₁ ((V.map h.op).1.app W₁ v))
            change (V.map h.op).1.app W₂ ((V.obj k).1.map i v) = (V.obj (op j.obj)).1.map i ((V.map h.op).1.app W₁ v) at h1
            change (invF j).1.app W₂ ((V.obj (op j.obj)).1.map i ((V.map h.op).1.app W₁ v)) =
              (U.map i).app (op j.obj) ((invF j).1.app W₁ ((V.map h.op).1.app W₁ v)) at h2
            change (U.obj W₂).map g.op ((U.map i).app (op j.obj) ((invF j).1.app W₁ ((V.map h.op).1.app W₁ v))) =
              (U.map i).app d ((U.obj W₁).map g.op ((invF j).1.app W₁ ((V.map h.op).1.app W₁ v))) at h3
            rw [h1, h2, h3] }
      naturality := fun {k₁ k₂} θ ↦ by
        apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro v
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
        let j₁ := s.2.choose
        let g₁ := s.2.choose_spec.choose
        let h₁ := s.2.choose_spec.choose_spec.choose
        have hEq₁ : SSet.stdSimplex.objEquiv s.1 = g₁ ≫ h₁ := s.2.choose_spec.choose_spec.choose_spec
        let s' := (stdSimplexSkMap.{u} m θ.unop).app d s
        let j₂ := s'.2.choose
        let g₂ := s'.2.choose_spec.choose
        let h₂ := s'.2.choose_spec.choose_spec.choose
        have hEq₂ : SSet.stdSimplex.objEquiv s'.1 = g₂ ≫ h₂ := s'.2.choose_spec.choose_spec.choose_spec
        change (U.obj W).map g₁.op ((invF j₁).1.app W ((V.map h₁.op).1.app W ((V.map θ).1.app W v))) =
          (U.obj W).map g₂.op ((invF j₂).1.app W ((V.map h₂.op).1.app W v))
        have hVcomp : (V.map h₁.op).1.app W ((V.map θ).1.app W v) = (V.map (h₁ ≫ θ.unop).op).1.app W v := by
          have := ConcreteCategory.congr_hom
            (NatTrans.congr_app (congrArg (fun m : V.obj k₁ ⟶ V.obj (op j₁.obj) ↦ m.hom) (V.map_comp θ h₁.op)) W) v
          exact this.symm
        rw [hVcomp]
        exact factorIndep k₁.unop W v d s'.1 j₁ j₂ g₁ (h₁ ≫ θ.unop)
          ((congrArg (· ≫ θ.unop) hEq₁).trans (Category.assoc g₁ h₁ θ.unop)) g₂ h₂ hEq₂ }
  refine ⟨ψ, ?_⟩
  apply NatTrans.ext; funext k; apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W
  apply ConcreteCategory.hom_ext; intro x; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
  let j := s.2.choose
  let g := s.2.choose_spec.choose
  let h := s.2.choose_spec.choose_spec.choose
  have hEq : SSet.stdSimplex.objEquiv s.1 = g ≫ h := s.2.choose_spec.choose_spec.choose_spec
  change (U.obj W).map g.op ((invF j).1.app W ((V.map h.op).1.app W ((f.app k).1.app W x))) =
    (U.obj W).map (SSet.stdSimplex.objEquiv s.1).op x
  have hnat := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun m : (simplicialSheafOfPresheaf U hU).obj k ⟶ V.obj (op j.obj) ↦ m.hom)
      (f.naturality h.op).symm) W) x
  change (V.map h.op).1.app W ((f.app k).1.app W x) = (f.app (op j.obj)).1.app W ((U.obj W).map h.op x) at hnat
  rw [hnat]
  have hid := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun m : (simplicialSheafOfPresheaf U hU).obj (op j.obj) ⟶
      (simplicialSheafOfPresheaf U hU).obj (op j.obj) ↦ m.hom) (hinvF_left j)) W)
    ((U.obj W).map h.op x)
  change (invF j).1.app W ((f.app (op j.obj)).1.app W ((U.obj W).map h.op x)) = (U.obj W).map h.op x at hid
  rw [hid]
  have hc := (ConcreteCategory.congr_hom ((U.obj W).map_comp h.op g.op) x).symm
  exact hc.trans (congrArg (fun θ : d.unop ⟶ k.unop ↦ (U.obj W).map θ.op x) hEq.symm)

/-! #### Nerve-homotopy & evaluation helpers -/

private theorem isCategoricalEquivalence_nerveMap_local {A B : Type (u + 1)} [SmallCategory A]
    [SmallCategory B] (F : A ⥤ B) [F.IsEquivalence] :
    SimplicialMap.IsCategoricalEquivalence (nerveMap F) := by
  refine (SimplicialMap.isGeometricEquivalence_iff _).2
    ⟨isFullyFaithful_nerveMap (.ofFullyFaithful F), ?_⟩
  refine ⟨fun Y ↦ ?_⟩
  let N := toNerveHo B
  let a := F.objPreimage (N.objPreimage Y)
  exact ⟨(toNerveHo A).obj a, ⟨eqToIso (congrArg HomotopyCategory.mk
    (nerveMap_app_mk₀ F a)) ≪≫ N.mapIso (F.objObjPreimageIso _) ≪≫ N.objObjPreimageIso Y⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the image of a natural transformation `η : F ⟶ G` of ordinary simplicial objects
under `ordinarySimplicialObjectNerveIso D` at any vertex `x : (simplexCategoryNerve).op _⦋0⦌`
recovers the literal component edge `η.app (op k)` in `nerve D`. -/
private theorem evalAtVertex_ordinarySimplicialObjectNerveIso_edge {D : Type u} [SmallCategory D]
    {F G : SimplicialObject D} (η : F ⟶ G) (x : (simplexCategoryNerve.{u}).op _⦋0⦌) :
    let k : SimplexCategory := AsSmall.down.obj (nerveEquiv (SSet.opObjEquiv x))
    (((nerve.edgeMk η).map (ordinarySimplicialObjectNerveIso D).hom).map
      (evalAtVertex x (nerve D))).edge = (nerve.edgeMk (η.app (op k))).edge := by
  intro k
  let e := ordinarySimplicialObjectNerveIso D
  have hx : (nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌) x =
      nerveVertex (op (AsSmall.up.obj k)) := by
    have h1 : (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
        (nerveVertex (op (AsSmall.up.obj k))) = x := by
      apply SSet.opObjEquiv.injective
      apply ComposableArrows.ext₀
      exact nerveOpIso_hom_app_obj (AsSmall.{u} SimplexCategory)
        (nerveVertex (op (AsSmall.up.obj k))) 0
    rw [← h1]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (nerveOpIso (AsSmall.{u} SimplexCategory)).hom_inv_id (op ⦋0⦌)) _
  have hLHS : SSet.yonedaEquiv.symm
      (((nerve.edgeMk η).map e.hom).map (evalAtVertex x (nerve D))).edge =
      SSet.yonedaEquiv.symm (nerve.edgeMk η).edge ≫ e.hom ≫ evalAtVertex x (nerve D) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  apply SSet.yonedaEquiv.symm.injective
  rw [hLHS, ← Category.assoc, comp_evalAtVertex, MonoidalClosed.uncurry_natural_left,
    uncurry_ordinarySimplicialObjectNerveIso]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app, nerveMap_app]
  have hconst : (nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋1⦌)
      ((SSet.const x : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      ComposableArrows.mk₁ (𝟙 (op (AsSmall.up.obj k))) := by
    dsimp only [simplexCategoryNerve] at hx ⊢
    have hn : (SSet.const x : (Δ[1] : SSet.{u}) ⟶ _) ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).inv =
        (SSet.const (nerveVertex (op (AsSmall.up.obj k))) : (Δ[1] : SSet.{u}) ⟶ _) :=
      (SSet.const_comp _ _).trans (congrArg (SSet.const : _ → ((Δ[1] : SSet.{u}) ⟶ _)) hx)
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hn (op ⦋1⦌))
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    refine hv.trans (ComposableArrows.ext₁ rfl rfl ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (ComposableArrows.mk₀ (op (AsSmall.up.obj k))).map_id (0 : Fin 1)
  have hfst : (((nerveOpIso (AsSmall.{u} SimplexCategory)).inv ▷ nerve (SimplicialObject D)).app (op ⦋1⦌)
      (((nerve (AsSmall.{u} SimplexCategory)).op ◁ SSet.yonedaEquiv.symm (nerve.edgeMk η).edge).app (op ⦋1⦌)
        (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]))))).1 =
      ComposableArrows.mk₁ (𝟙 (op (AsSmall.up.obj k))) := hconst
  have hsnd : (((nerveOpIso (AsSmall.{u} SimplexCategory)).inv ▷ nerve (SimplicialObject D)).app (op ⦋1⦌)
      (((nerve (AsSmall.{u} SimplexCategory)).op ◁ SSet.yonedaEquiv.symm (nerve.edgeMk η).edge).app (op ⦋1⦌)
        (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]))))).2 =
      ComposableArrows.mk₁ η :=
    Equiv.apply_symm_apply SSet.yonedaEquiv (nerve.edgeMk η).edge
  dsimp only [simplexCategoryNerve]
  change ((ordinarySimplicialObjectEvaluation D).mapComposableArrows 1).obj
    (Functor.prod' _ _) = ComposableArrows.mk₁ (η.app (op k))
  rw [hfst, hsnd]
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (ordinarySimplicialObjectEvaluation D).map
      (X := (op (AsSmall.up.obj k), F)) (Y := (op (AsSmall.up.obj k), G))
      (𝟙 (op (AsSmall.up.obj k)), η) = η.app (op k)
  rw [ordinarySimplicialObjectEvaluation_map]
  change F.map (𝟙 (op k)) ≫ η.app (op k) = η.app (op k)
  rw [F.map_id, Category.id_comp]

/-- `0`-truncated objects of any `∞`-topos admit all countable limits (`AdmitsCountableLimits`). -/
private theorem admitsCountableLimits_truncatedObjects_zero {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialCoskeleton.AdmitsCountableLimits (truncatedObjects 0 X : SSet.{u + 1}) := by
  intro K hK p
  let i := (truncatedObjects 0 X).ι
  obtain ⟨q, hqBase, hqLim⟩ := hX.admitsCountableLimits hK (p ≫ i)
  have hRange : Subcomplex.range q ≤ truncatedObjects 0 X :=
    hqLim.range_le_truncatedObjects (k := 0) (fun x ↦ by
      have hx := (p.app (op ⦋0⦌) x).property
      have hmem : (simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) x ∈
          (truncatedObjects 0 X).obj (op ⦋0⦌) := by
        rw [hqBase]
        exact hx
      exact (mem_fullSubcategory_obj_zero (truncatedObjectProperty 0 X) _).1 hmem)
  let q' : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ (truncatedObjects 0 X : SSet.{u + 1}) :=
    Subcomplex.lift q hRange
  have hq'i : q' ≫ i = q := Subcomplex.lift_ι q hRange
  have hq'Base : simplicialLeftConeDiagram.app K ≫ q' = p := by
    apply (cancel_mono i).1
    rw [Category.assoc]
    exact (congrArg (simplicialLeftConeDiagram.app K ≫ ·) hq'i).trans hqBase
  exact ⟨q', hq'Base, IsLimitDiagram.isLimitDiagram_truncatedObjects (k := 0) (hq'i.symm ▸ hqLim)⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Counterexample 6.5.4.8 (Hypercovering theorem)**: `hilbertCubeHypercover.{u}` is a
literal `IsHypercovering` in the `∞`-topos `sheavesOfSpace QSpace.{u} spaces.{u}`. -/
theorem isHypercovering_hilbertCubeHypercover :
    IsHypercovering hilbertCubeHypercover.{u} := by
  have hShv := isInfinityTopos_sheavesOfSpace QSpace.{u}
  let S : SSet.{u + 1} := sheavesOfSpace QSpace.{u} spaces.{u}
  let T : SSet.{u + 1} := truncatedObjects 0 S
  let D := SetSheaves QSpace.{u}
  let N : SSet.{u + 1} := nerve D
  let U : (Opens (TopCat.of QSpace.{u}))ᵒᵖ ⥤ SSet.{u} :=
    qSpaceOpensToHilbertOp.{u} ⋙ HCFMatching.locOpens hilbertCubeAtlas.{u}
  have hU (d : SimplexCategoryᵒᵖ) : TopCat.Presheaf.IsSheaf (X := TopCat.of QSpace.{u})
      (U ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d) :=
    (hilbertCubeOrdHypercover.{u}.obj d).2
  have hUeq : simplicialSheafOfPresheaf U hU = hilbertCubeOrdHypercover.{u} :=
    CategoryTheory.Functor.ext
      (fun d ↦ ObjectProperty.FullSubcategory.ext rfl)
      (fun d₁ d₂ φ ↦ by
        apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W; rfl)
  intro n
  cases n with
  | zero =>
    let t : D := terminal D
    have hTerm : IsFinal S ((setSheavesInclusion QSpace.{u}).app (op ⦋0⦌) (nerveVertex t)) :=
      (isLeftExact_setSheavesInclusion QSpace.{u}).isFinal_image
        ((isFinal_nerve_iff_nonempty_isTerminal t).2 ⟨terminalIsTerminal⟩)
    let f0 : hilbertCubeOrdHypercover.{u}.obj (op ⦋0⦌) ⟶ t := terminal.from _
    have hf0 : IsLocallySurjective f0 := by
      intro W s x hx
      have hbf := HCFMatching.hasLocalBoundaryFillers_locOpens hilbertCubeChartBasis.{u}
        isTopologicalBasis_hilbertCubeChartBasis.{u} ⊤
      let W' : Opens (TopCat.of HilbertCube.{u}) := qSpaceOpensEquiv W
      have hx' : qSpaceHomeomorph x ∈ W' := ⟨x, hx, rfl⟩
      have hEmpty : ∀ (d : SimplexCategoryᵒᵖ) (y : (∂Δ[0] : SSet.{u}).obj d), False := by
        intro d y
        apply y.2
        intro z
        exact ⟨0, Fin.ext (by omega)⟩
      let g : (∂Δ[0] : SSet.{u}) ⟶ (HCFMatching.locOpens hilbertCubeAtlas.{u}).obj (op W') :=
        { app := fun d ↦ ↾fun y ↦ (hEmpty d y).elim
          naturality := fun d₁ d₂ _ ↦ by
            apply ConcreteCategory.hom_ext; intro y; exact (hEmpty d₁ y).elim }
      obtain ⟨V', hV'W', hxV', b, _⟩ := hbf W' le_top 0 g (qSpaceHomeomorph x) hx'
      let V : Opens (TopCat.of QSpace.{u}) := qSpaceOpensEquiv.symm V'
      have hVW : V ≤ W := (qSpaceOpensEquiv.symm_apply_le).2 hV'W'
      have hxV : x ∈ V := hxV'
      have hEqV : qSpaceOpensEquiv V = V' := qSpaceOpensEquiv.apply_symm_apply V'
      let sV : (hilbertCubeOrdHypercover.{u}.obj (op ⦋0⦌)).1.obj (op V) :=
        ((HCFMatching.locOpens hilbertCubeAtlas.{u}).map (eqToHom (congrArg op hEqV.symm))).app (op ⦋0⦌)
          (SSet.yonedaEquiv b)
      refine ⟨V, hVW, hxV, sV, ?_⟩
      have hSub : Subsingleton (t.1.obj (op V)) := by
        constructor
        intro a b
        let rV : D := smallReprOpen V
        let mA : rV ⟶ t := ObjectProperty.homMk
          { app := fun W₀ ↦ ↾fun u ↦ t.1.map (homOfLE u.down.down).op a
            naturality := fun _ _ i ↦ by
              apply ConcreteCategory.hom_ext; intro u
              change t.1.map _ a = t.1.map i (t.1.map (homOfLE u.down.down).op a)
              exact (congrArg (fun m ↦ t.1.map m a) (Subsingleton.elim _ _)).trans
                (ConcreteCategory.congr_hom (t.1.map_comp _ _) a) }
        let mB : rV ⟶ t := ObjectProperty.homMk
          { app := fun W₀ ↦ ↾fun u ↦ t.1.map (homOfLE u.down.down).op b
            naturality := fun _ _ i ↦ by
              apply ConcreteCategory.hom_ext; intro u
              change t.1.map _ b = t.1.map i (t.1.map (homOfLE u.down.down).op b)
              exact (congrArg (fun m ↦ t.1.map m b) (Subsingleton.elim _ _)).trans
                (ConcreteCategory.congr_hom (t.1.map_comp _ _) b) }
        have hm : mA = mB := terminalIsTerminal.hom_ext mA mB
        have hev := ConcreteCategory.congr_hom
          (NatTrans.congr_app (congrArg (fun m : rV ⟶ t ↦ m.hom) hm) (op V))
          (show rV.1.obj (op V) from ULift.up (PLift.up (le_refl V)))
        change t.1.map (homOfLE (le_refl V)).op a = t.1.map (homOfLE (le_refl V)).op b at hev
        have hid : (homOfLE (le_refl V)).op = 𝟙 (op V) := Subsingleton.elim _ _
        rw [hid, t.1.map_id] at hev
        exact hev
      exact Subsingleton.elim _ _
    have hEpi0 : IsEffectiveEpimorphism ((nerve.edgeMk f0).map (setSheavesInclusion QSpace.{u})) :=
      isEffectiveEpimorphism_setSheavesInclusion_map_of_isLocallySurjective hf0
    have hDeg0 : SSet.yonedaEquiv (hilbertCubeHypercover.{u}.degree 0) =
        (setSheavesInclusion QSpace.{u}).app (op ⦋0⦌)
          (nerveVertex (hilbertCubeOrdHypercover.{u}.obj (op ⦋0⦌))) := by
      rw [SimplicialObjectIn.yonedaEquiv_degree]
      change (setSheavesInclusion QSpace.{u}).app (op ⦋0⦌)
        ((ordinarySimplicialObjectToNerve hilbertCubeOrdHypercover.{u}).app (op ⦋0⦌)
          (simplexVertex.{u + 1} 0)) = _
      congr 1
      dsimp only [ordinarySimplicialObjectToNerve]
      have hx0 : (nerveOpIso (AsSmall.{u + 1} SimplexCategory)).inv.app (op ⦋0⦌)
          (simplexVertex.{u + 1} 0) = nerveVertex (op (AsSmall.up.obj ⦋0⦌)) := by
        have h1 : (nerveOpIso (AsSmall.{u + 1} SimplexCategory)).hom.app (op ⦋0⦌)
            (nerveVertex (op (AsSmall.up.obj ⦋0⦌))) = simplexVertex.{u + 1} 0 := by
          apply (SSet.opObjEquiv (X := nerve (AsSmall.{u + 1} SimplexCategory))).injective
          have hs : SSet.opObjEquiv (X := nerve (AsSmall.{u + 1} SimplexCategory))
              (simplexVertex.{u + 1} 0) = nerveVertex (AsSmall.up.obj ⦋0⦌) :=
            Equiv.apply_symm_apply (SSet.opObjEquiv (X := nerve (AsSmall.{u + 1} SimplexCategory)))
              (nerveVertex (AsSmall.up.obj ⦋0⦌))
          rw [hs]
          apply ComposableArrows.ext₀
          exact nerveOpIso_hom_app_obj _ _ 0
        rw [← h1]
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (nerveOpIso (AsSmall.{u + 1} SimplexCategory)).hom_inv_id (op ⦋0⦌)) _
      change (nerveMap _).app (op ⦋0⦌)
        ((nerveOpIso (AsSmall.{u + 1} SimplexCategory)).inv.app (op ⦋0⦌) (simplexVertex.{u + 1} 0)) = _
      rw [hx0]
      exact nerveMap_app_mk₀ _ _
    have hEdgeEpi : ∀ {u₀ v₀ u₁ v₁ : S _⦋0⦌} (e₀ : Edge u₀ v₀) (e₁ : Edge u₁ v₁),
        e₀.edge = e₁.edge → IsEffectiveEpimorphism e₁ → IsEffectiveEpimorphism e₀ := by
      intro u₀ v₀ u₁ v₁ e₀ e₁ he h1
      have hu0 : u₀ = u₁ := e₀.src_eq.symm.trans ((congrArg (S.δ 1) he).trans e₁.src_eq)
      have hv0 : v₀ = v₁ := e₀.tgt_eq.symm.trans ((congrArg (S.δ 0) he).trans e₁.tgt_eq)
      subst hu0; subst hv0
      rwa [Edge.ext he]
    exact (isHypercovering_degree_zero_iff hilbertCubeHypercover.{u} hTerm
      (((nerve.edgeMk f0).map (setSheavesInclusion QSpace.{u})).ofEq hDeg0.symm rfl)).2
        (hEdgeEpi _ _ rfl hEpi0)
  | succ m =>
    -- Obtain an actual `m`-coskeleton unit `αT` in `T = τ≤0 Shv(QSpace)` via `nonempty_rightExtension`
    let : (simplexCategoryNerve.{u + 1}).Quasicategory :=
      inferInstanceAs (nerve (AsSmall.{u + 1} SimplexCategory)).Quasicategory
    let : (simplexCategoryNerve.{u + 1}).op.Quasicategory :=
      LeanFormalizations.Quasicategories.quasicategory_op
    let : (SimplicialCoskeleton.truncatedIndex.{u + 1} (m : WithBot ℕ)).Quasicategory :=
      fullSubcategory_quasicategory _
    have hCountT : SimplicialCoskeleton.AdmitsCountableLimits T :=
      admitsCountableLimits_truncatedObjects_zero hShv
    obtain ⟨RT⟩ := SimplicialCoskeleton.nonempty_rightExtension (m : WithBot ℕ) T hCountT
    obtain ⟨ηT, hηT⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 RT.adjunction
    let U_shv : SimplicialObject D := simplicialSheafOfPresheaf U hU
    let U_T : SimplicialObjectIn T := ordinarySimplicialObjectToNerve U_shv ≫ setSheavesToTruncated QSpace.{u}
    let αT := ηT.component (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 1}).op T U_T)
    have hUnitT : IsCoskeletonUnit (m : WithBot ℕ) αT :=
      isCoskeletonUnit_adjunctionUnit RT ηT hηT U_T
    -- Left exactness of `ιT : T ⟶ S` pushes `αT` to a literal `m`-coskeleton unit in `S = Shv(QSpace)`
    obtain ⟨L0, hL0⟩ := hShv.isReflectiveSubcategory_truncated (n := 0) (by omega)
    have hCLimS : ∀ ⦃K : SSet.{u + 1}⦄, K.Finite → ∀ p : K ⟶ S, ∃ c, IsInfinityLimit p c := by
      intro K hK p
      let : FunctorToTypes.Small.{u} K := fun k ↦ by
        let : Fintype (K.obj k) := Fintype.ofFinite (K.obj k)
        exact Small.mk ⟨ULift.{u} (Fin (Fintype.card (K.obj k))),
          ⟨(Fintype.equivFin (K.obj k)).trans Equiv.ulift.symm⟩⟩
      obtain ⟨c, hcBase, hcLim⟩ :=
        HigherToposTheory.FilteredToposCartesianSections.IsInfinityTopos.exists_limitDiagram_small hShv p
      refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hcBase⟩, ?_⟩
      rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
      exact hcLim
    have hLexι : IsLeftExact (truncatedObjects 0 S).ι :=
      (isLeftExact_iff_preservesFiniteLimitDiagrams
        (truncatedObjects_admitsFiniteLimits 0 hCLimS) _).2 fun _ _ c hc ↦
          hL0.isLimitDiagram_comp c hc
    have hUnitS1 : IsCoskeletonUnit (m : WithBot ℕ)
        (αT.map ((ihom (simplexCategoryNerve.{u + 1}).op).map (truncatedObjects 0 S).ι)) :=
      hUnitT.postcomp_of_isLeftExact hLexι
    -- Helper: `((ihom B).map G).app 0 (functionSpaceVertexEquiv B X f) = functionSpaceVertexEquiv B Y (f ≫ G)`
    have hIhomVert : ∀ {B X Y : SSet.{u + 1}} (f : B ⟶ X) (G : X ⟶ Y),
        ((ihom B).map G).app (op ⦋0⦌) (functionSpaceVertexEquiv B X f) =
          functionSpaceVertexEquiv B Y (f ≫ G) := by
      intro B X Y f G
      have hf : ∀ {Z : SSet.{u + 1}} (h : B ⟶ Z),
          functionSpaceVertexEquiv B Z h =
            SSet.yonedaEquiv (MonoidalClosed.curry (CartesianMonoidalCategory.fst B Δ[0] ≫ h)) := by
        intro Z h
        simp only [functionSpaceVertexEquiv, Equiv.trans_apply,
          MonoidalClosed.curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom,
          Category.comp_id, MonoidalClosed.curry', ← MonoidalClosed.curry_natural_left,
          CartesianMonoidalCategory.rightUnitor_hom,
          CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      rw [hf f, hf (f ≫ G), ← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right,
        Category.assoc]
    -- Transport `αT` along the categorical equivalence `gT : T ⟶ N = nerve D`
    let cIso : hoFunctor.obj N ≅ Cat.of D := asIso (nerveAdjunction.counit.app (Cat.of D))
    let eUnit : D ≌ N.HomotopyCategory :=
      CategoryTheory.Equivalence.mk cIso.inv.toFunctor cIso.hom.toFunctor
        (eqToIso (congrArg Cat.Hom.toFunctor cIso.inv_hom_id).symm)
        (eqToIso (congrArg Cat.Hom.toFunctor cIso.hom_inv_id))
    have : eUnit.functor.IsEquivalence := eUnit.isEquivalence_functor
    have : (mapHomotopyCategory (setSheavesToTruncated QSpace.{u})).IsEquivalence :=
      (isCategoricalEquivalence_setSheavesToTruncated (X := QSpace.{u})).isEquivalence_mapHomotopyCategory
    have : (eUnit.functor ⋙ mapHomotopyCategory (setSheavesToTruncated QSpace.{u})).IsEquivalence :=
      Functor.isEquivalence_trans _ _
    let E : D ≌ T.HomotopyCategory :=
      (eUnit.functor ⋙ mapHomotopyCategory (setSheavesToTruncated QSpace.{u})).asEquivalence
    let : E.inverse.IsEquivalence := E.isEquivalence_inverse
    let gT : T ⟶ N := nerveAdjunction.unit.app T ≫ nerveMap E.inverse
    have hgTEq : SimplicialMap.IsCategoricalEquivalence gT :=
      (isCategoricalEquivalence_truncatedObjects_zero_nerveUnit S).comp
        (isCategoricalEquivalence_nerveMap_local E.inverse)
    have hLexG : IsLeftExact gT := isLeftExact_of_isCategoricalEquivalence hgTEq
    let αN := αT.map ((ihom (simplexCategoryNerve.{u + 1}).op).map gT)
    have hUnitN : IsCoskeletonUnit (m : WithBot ℕ) αN :=
      hUnitT.postcomp_of_isLeftExact hLexG
    -- Extract the literal morphism `fN : U'_shv ⟶ V_N` in `SimplicialObject D` via `ordinarySimplicialObjectNerveIso D`
    let eIso := ordinarySimplicialObjectNerveIso D
    let αOrd := αN.map eIso.inv
    let uN := ((ihom (simplexCategoryNerve.{u + 1}).op).map gT).app (op ⦋0⦌)
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 1}).op T U_T)
    let vN := ((ihom (simplexCategoryNerve.{u + 1}).op).map gT).app (op ⦋0⦌)
      ((SimplicialCoskeleton.restriction (m : WithBot ℕ) T ≫ RT.extension).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 1}).op T U_T))
    let U'_shv : SimplicialObject D := nerveEquiv (eIso.inv.app (op ⦋0⦌) uN)
    let V_N : SimplicialObject D := nerveEquiv (eIso.inv.app (op ⦋0⦌) vN)
    obtain ⟨fN, hfN_eq⟩ : ∃ (fN : U'_shv ⟶ V_N), (nerve.edgeMk fN).edge = αOrd.edge := by
      let fN : U'_shv ⟶ V_N :=
        eqToHom (by
          dsimp only [U'_shv]
          have hs := αOrd.src_eq
          exact (congrArg nerveEquiv hs).symm) ≫
        αOrd.edge.map' 0 1 ≫
        eqToHom (by
          dsimp only [V_N]
          have ht := αOrd.tgt_eq
          exact congrArg nerveEquiv ht)
      refine ⟨fN, ?_⟩
      refine ComposableArrows.ext₁ ?_ ?_ ?_
      · exact congrArg nerveEquiv αOrd.src_eq.symm
      · exact congrArg nerveEquiv αOrd.tgt_eq.symm
      · simp [fN, ComposableArrows.hom]
    have hαN_edge : ((nerve.edgeMk fN).map eIso.hom).edge = αN.edge := by
      change eIso.hom.app (op ⦋1⦌) (nerve.edgeMk fN).edge = αN.edge
      rw [hfN_eq]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app eIso.inv_hom_id (op ⦋1⦌)) αN.edge
    -- Identify `U'_shv` with `U_shv ⋙ (E.functor ⋙ E.inverse)` and get `uIso : U_shv ≅ U'_shv`
    have nerveMap_comp' : ∀ {A B C : Type (u + 1)} [SmallCategory A] [SmallCategory B] [SmallCategory C]
        (F : A ⥤ B) (G : B ⥤ C), nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := by
      intro A B C _ _ _ F G
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
    have hSetG : setSheavesToTruncated QSpace.{u} ≫ gT = nerveMap (E.functor ⋙ E.inverse) := by
      dsimp only [gT]
      have hNatU : setSheavesToTruncated QSpace.{u} ≫ nerveAdjunction.unit.app T =
          nerveAdjunction.unit.app N ≫ nerveMap (mapHomotopyCategory (setSheavesToTruncated QSpace.{u})) :=
        nerveAdjunction.unit.naturality (setSheavesToTruncated QSpace.{u})
      rw [← Category.assoc, hNatU, Category.assoc]
      have hU0 : nerveAdjunction.unit.app N = nerveMap eUnit.functor := by
        have htri : nerveAdjunction.unit.app N ≫ nerveFunctor.map cIso.hom = 𝟙 N :=
          nerveAdjunction.right_triangle_components (Cat.of D)
        calc nerveAdjunction.unit.app N
            = nerveAdjunction.unit.app N ≫ nerveFunctor.map (cIso.hom ≫ cIso.inv) := by
              rw [cIso.hom_inv_id, nerveFunctor.map_id]
              exact (Category.comp_id _).symm
          _ = (nerveAdjunction.unit.app N ≫ nerveFunctor.map cIso.hom) ≫ nerveMap eUnit.functor := by
              rw [nerveFunctor.map_comp, ← Category.assoc]; rfl
          _ = nerveMap eUnit.functor := by rw [htri]; exact Category.id_comp _
      have hComp : eUnit.functor ⋙ mapHomotopyCategory (setSheavesToTruncated QSpace.{u}) = E.functor := rfl
      rw [hU0, nerveMap_comp', nerveMap_comp']
      change nerveMap ((eUnit.functor ⋙ mapHomotopyCategory (setSheavesToTruncated QSpace.{u})) ⋙ E.inverse) = _
      rw [hComp]
    have hU'_eq : U'_shv = U_shv ⋙ (E.functor ⋙ E.inverse) := by
      have hOrd : ordinarySimplicialObjectToNerve U'_shv =
          ordinarySimplicialObjectToNerve (U_shv ⋙ (E.functor ⋙ E.inverse)) := by
        have h1 : ordinarySimplicialObjectToNerve U'_shv =
            simplicialObjectVertexEquiv N (eIso.hom.app (op ⦋0⦌) (nerveVertex U'_shv)) :=
          (simplicialObjectVertexEquiv_ordinarySimplicialObjectNerveIso D U'_shv).symm
        have h2 : eIso.hom.app (op ⦋0⦌) (nerveVertex U'_shv) =
            functionSpaceVertexEquiv (simplexCategoryNerve.{u + 1}).op N (U_T ≫ gT) := by
          have hv : nerveVertex U'_shv = eIso.inv.app (op ⦋0⦌) uN := nerveEquiv.symm_apply_apply _
          rw [hv]
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app eIso.inv_hom_id (op ⦋0⦌)) uN).trans
            (hIhomVert U_T gT)
        rw [h1, h2, GroupoidResolutionReflectivity.simplicialObjectVertexEquiv_functionSpaceVertexEquiv]
        dsimp only [U_T, ordinarySimplicialObjectToNerve, simplexCategoryNerve]
        rw [Category.assoc, Category.assoc, hSetG, nerveMap_comp']
        rfl
      have hMap : nerveMap ((AsSmall.down (C := SimplexCategory)).op ⋙ U'_shv) =
          nerveMap ((AsSmall.down (C := SimplexCategory)).op ⋙ U_shv ⋙ (E.functor ⋙ E.inverse)) :=
        (cancel_epi (nerveOpIso (AsSmall.{u + 1} SimplexCategory)).inv).1 hOrd
      have hFun : (AsSmall.down (C := SimplexCategory)).op ⋙ U'_shv =
          (AsSmall.down (C := SimplexCategory)).op ⋙ U_shv ⋙ (E.functor ⋙ E.inverse) := by
        have hCat : Cat.Hom.ofFunctor (C := Cat.of (AsSmall.{u + 1} SimplexCategory)ᵒᵖ) (D := Cat.of D)
            ((AsSmall.down (C := SimplexCategory)).op ⋙ U'_shv) =
            Cat.Hom.ofFunctor (C := Cat.of (AsSmall.{u + 1} SimplexCategory)ᵒᵖ) (D := Cat.of D)
            ((AsSmall.down (C := SimplexCategory)).op ⋙ U_shv ⋙ (E.functor ⋙ E.inverse)) :=
          nerveFunctor.fullyfaithful.map_injective hMap
        exact congrArg Cat.Hom.toFunctor hCat
      calc U'_shv = (AsSmall.up (C := SimplexCategory)).op ⋙ (AsSmall.down (C := SimplexCategory)).op ⋙ U'_shv := rfl
        _ = (AsSmall.up (C := SimplexCategory)).op ⋙ (AsSmall.down (C := SimplexCategory)).op ⋙
              U_shv ⋙ (E.functor ⋙ E.inverse) := by rw [hFun]
        _ = U_shv ⋙ (E.functor ⋙ E.inverse) := rfl
    let uIso : U_shv ≅ U'_shv :=
      Functor.isoWhiskerLeft U_shv E.unitIso ≪≫ eqToIso hU'_eq.symm
    let f₀ : U_shv ⟶ V_N := uIso.hom ≫ fN
    -- Check `fN` (hence `f₀`) is an isomorphism in all degrees `≤ m`
    have hfN_iso : ∀ k : SimplexCategory, k.len ≤ m → IsIso (fN.app (op k)) := by
      intro k hk
      let xVal : (simplexCategoryNerve.{u + 1}).op _⦋0⦌ := simplexVertex.{u + 1} k.len
      have hxMem : xVal ∈ (fullSubcategory (simplexCategoryNerve.{u + 1}).op
          (SimplicialCoskeleton.diagramDegreeAtMost.{u + 1} (m : WithBot ℕ))).obj (op ⦋0⦌) := by
        rw [mem_fullSubcategory_obj_zero]
        change PointwiseKanExtension.oppositeObjectProperty (SimplicialCoskeleton.simplexBound (m : WithBot ℕ))
          (HomotopyCategory.mk (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k.len⦌))))
        rw [PointwiseKanExtension.oppositeObjectProperty_mk]
        exact WithBot.coe_le_coe.2 hk
      let x : (SimplicialCoskeleton.truncatedIndex.{u + 1} (m : WithBot ℕ)) _⦋0⦌ := ⟨xVal, hxMem⟩
      have hIsoPt := (PointwiseIsomorphisms.isIso_homMk_iff
        (αN.map (SimplicialCoskeleton.restriction (m : WithBot ℕ) N))).1 hUnitN.2 x
      have hCompEval : SimplicialCoskeleton.restriction (m : WithBot ℕ) N ≫
          PointwiseIsomorphisms.evaluation _ N x = evalAtVertex xVal N := by
        have hpre : MonoidalClosed.uncurry ((MonoidalClosed.pre
            (SimplicialCoskeleton.inclusion (m : WithBot ℕ))).app N) =
            (SimplicialCoskeleton.inclusion (m : WithBot ℕ) ▷ _) ≫ MonoidalClosed.uncurry (𝟙 _) := by
          rw [← MonoidalClosed.uncurry_pre_app, Category.id_comp]
        change (MonoidalClosed.pre (SimplicialCoskeleton.inclusion (m : WithBot ℕ))).app N ≫
          evalAtVertex x N = _
        rw [comp_evalAtVertex, hpre, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
          SSet.const_comp]
        rfl
      have hEdgeEq : ((αN.map (SimplicialCoskeleton.restriction (m : WithBot ℕ) N)).map
          (PointwiseIsomorphisms.evaluation _ N x)).edge = (nerve.edgeMk (fN.app (op k))).edge := by
        have h1 : ((αN.map (SimplicialCoskeleton.restriction (m : WithBot ℕ) N)).map
            (PointwiseIsomorphisms.evaluation _ N x)).edge =
            (((nerve.edgeMk fN).map eIso.hom).map (evalAtVertex xVal N)).edge := by
          change (SimplicialCoskeleton.restriction (m : WithBot ℕ) N ≫
            PointwiseIsomorphisms.evaluation _ N x).app (op ⦋1⦌) αN.edge = _
          rw [hCompEval, ← hαN_edge]; rfl
        rw [h1, evalAtVertex_ordinarySimplicialObjectNerveIso_edge fN xVal]
        have hkEq : AsSmall.down.obj (nerveEquiv (SSet.opObjEquiv xVal)) = k := by
          dsimp only [xVal, simplexVertex]
          rw [Equiv.apply_symm_apply]
          rfl
        rw [hkEq]
      have hIsoNerve : IsIso ((toNerveHo D).map (fN.app (op k))) := by
        have hEdgeIso : ∀ {u₀ v₀ u₁ v₁ : N _⦋0⦌} (e₀ : Edge u₀ v₀) (e₁ : Edge u₁ v₁),
            e₀.edge = e₁.edge → IsIso (homMk e₀) → IsIso (homMk e₁) := by
          intro u₀ v₀ u₁ v₁ e₀ e₁ he h1
          have hu0 : u₀ = u₁ := e₀.src_eq.symm.trans ((congrArg (N.δ 1) he).trans e₁.src_eq)
          have hv0 : v₀ = v₁ := e₀.tgt_eq.symm.trans ((congrArg (N.δ 0) he).trans e₁.tgt_eq)
          subst hu0; subst hv0
          rwa [← Edge.ext he]
        exact hEdgeIso _ _ hEdgeEq hIsoPt
      exact isIso_of_reflects_iso (fN.app (op k)) (toNerveHo D)
    have hf₀_iso : ∀ k : SimplexCategory, k.len ≤ m → IsIso (f₀.app (op k)) := by
      intro k hk
      have := hfN_iso k hk
      change IsIso (uIso.hom.app (op k) ≫ fN.app (op k))
      infer_instance
    -- Construct `ψ : V_N ⟶ coskSheaf U hU m` with `f₀ ≫ ψ = toCoskSheaf U hU m`
    obtain ⟨ψ, hψ⟩ := toCoskSheafOfIsoLe U hU m f₀ hf₀_iso
    -- Use `bijective_mapHomotopyCategory_pre_of_isPointwiseRightKan` on `V_N` to get `φ : coskSheaf U hU m ⟶ V_N`
    have hV_kan : IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost.{u + 1} (m : WithBot ℕ))
        (ordinarySimplicialObjectToNerve V_N) := by
      have hvEq : (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 1}).op N).symm vN =
          ordinarySimplicialObjectToNerve V_N := by
        have h1 : eIso.hom.app (op ⦋0⦌) (nerveVertex V_N) = vN := by
          have hv : nerveVertex V_N = eIso.inv.app (op ⦋0⦌) vN := nerveEquiv.symm_apply_apply _
          rw [hv]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app eIso.inv_hom_id (op ⦋0⦌)) vN
        rw [← h1]
        have h2 := simplicialObjectVertexEquiv_ordinarySimplicialObjectNerveIso D V_N
        apply (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 1}).op N).injective
        rw [Equiv.apply_symm_apply]
        apply (simplicialObjectVertexEquiv N).injective
        exact h2.trans (GroupoidResolutionReflectivity.simplicialObjectVertexEquiv_functionSpaceVertexEquiv _).symm
      have hKan := hUnitN.1
      rwa [hvEq] at hKan
    -- Helper: `Hom(W, V_N) → Hom_{Ho(Fun(truncatedIndex m, N))}(r(W), r(V_N))` is bijective for every `W`
    let embedHo : SimplicialObject D ⥤ (simplicialObjectCategory N).HomotopyCategory :=
      toNerveHo (SimplicialObject D) ⋙ mapHomotopyCategory eIso.hom
    have hEmbedObj (W : SimplicialObject D) :
        embedHo.obj W = HomotopyCategory.mk (functionSpaceVertexEquiv _ N (ordinarySimplicialObjectToNerve W)) :=
      congrArg HomotopyCategory.mk ((simplicialObjectVertexEquiv N).injective
        ((simplicialObjectVertexEquiv_ordinarySimplicialObjectNerveIso D W).trans
          (GroupoidResolutionReflectivity.simplicialObjectVertexEquiv_functionSpaceVertexEquiv _).symm))
    let restrHo : SimplicialObject D ⥤
        ((ihom (SimplicialCoskeleton.truncatedIndex.{u + 1} (m : WithBot ℕ))).obj N).HomotopyCategory :=
      embedHo ⋙ mapHomotopyCategory (SimplicialCoskeleton.restriction (m : WithBot ℕ) N)
    have hRestrBij (W : SimplicialObject D) :
        Function.Bijective (fun g : W ⟶ V_N ↦ restrHo.map g) := by
      have h1 := bijective_mapHomotopyCategory_pre_of_isPointwiseRightKan
        (SimplicialCoskeleton.diagramDegreeAtMost.{u + 1} (m : WithBot ℕ))
        (ordinarySimplicialObjectToNerve W) (ordinarySimplicialObjectToNerve V_N) hV_kan
      let : (toNerveHo (SimplicialObject D)).IsEquivalence := inferInstance
      let : (mapHomotopyCategory eIso.hom).IsEquivalence :=
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eIso.hom).isEquivalence_mapHomotopyCategory
      let : embedHo.IsEquivalence := Functor.isEquivalence_trans _ _
      have hEmbedBij : Function.Bijective (fun g : W ⟶ V_N ↦ embedHo.map g) :=
        ⟨fun a b hab ↦ embedHo.map_injective hab, fun f ↦ ⟨embedHo.preimage f, embedHo.map_preimage f⟩⟩
      have hPreBij : Function.Bijective
          ((mapHomotopyCategory (SimplicialCoskeleton.restriction (m : WithBot ℕ) N)).map
            (X := embedHo.obj W) (Y := embedHo.obj V_N)) := by
        rw [hEmbedObj W, hEmbedObj V_N]
        exact h1
      exact hPreBij.comp hEmbedBij
    -- `restrHo.map (toCoskSheaf U hU m)` and `restrHo.map f₀` are both isomorphisms!
    have hIsoRestrOfLe : ∀ {W₁ W₂ : SimplicialObject D} (θ : W₁ ⟶ W₂),
        (∀ k : SimplexCategory, k.len ≤ m → IsIso (θ.app (op k))) → IsIso (restrHo.map θ) := by
      intro W₁ W₂ θ hθ
      change IsIso (homMk (((nerve.edgeMk θ).map eIso.hom).map
        (SimplicialCoskeleton.restriction (m : WithBot ℕ) N)))
      rw [PointwiseIsomorphisms.isIso_homMk_iff]
      intro x
      let k : SimplexCategory := AsSmall.down.obj (nerveEquiv (SSet.opObjEquiv x.val))
      have hk : k.len ≤ m := by
        have hx := (mem_fullSubcategory_obj_zero _ _).1 x.2
        have hxv : x.val = SSet.opObjEquiv.symm (SSet.opObjEquiv x.val) :=
          (SSet.opObjEquiv.symm_apply_apply x.val).symm
        rw [hxv] at hx
        change PointwiseKanExtension.oppositeObjectProperty (SimplicialCoskeleton.simplexBound (m : WithBot ℕ))
          (HomotopyCategory.mk (SSet.opObjEquiv.symm (SSet.opObjEquiv x.val))) at hx
        rw [PointwiseKanExtension.oppositeObjectProperty_mk] at hx
        exact WithBot.coe_le_coe.1 hx
      have : IsIso (θ.app (op k)) := hθ k hk
      have hCompEval : SimplicialCoskeleton.restriction (m : WithBot ℕ) N ≫
          PointwiseIsomorphisms.evaluation _ N x = evalAtVertex x.val N := by
        have hpre : MonoidalClosed.uncurry ((MonoidalClosed.pre
            (SimplicialCoskeleton.inclusion (m : WithBot ℕ))).app N) =
            (SimplicialCoskeleton.inclusion (m : WithBot ℕ) ▷ _) ≫ MonoidalClosed.uncurry (𝟙 _) := by
          rw [← MonoidalClosed.uncurry_pre_app, Category.id_comp]
        change (MonoidalClosed.pre (SimplicialCoskeleton.inclusion (m : WithBot ℕ))).app N ≫
          evalAtVertex x N = _
        rw [comp_evalAtVertex, hpre, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
          SSet.const_comp]
        rfl
      have hEdgeEq : ((((nerve.edgeMk θ).map eIso.hom).map
          (SimplicialCoskeleton.restriction (m : WithBot ℕ) N)).map
          (PointwiseIsomorphisms.evaluation _ N x)).edge = (nerve.edgeMk (θ.app (op k))).edge := by
        have h1 : ((((nerve.edgeMk θ).map eIso.hom).map
            (SimplicialCoskeleton.restriction (m : WithBot ℕ) N)).map
            (PointwiseIsomorphisms.evaluation _ N x)).edge =
            (((nerve.edgeMk θ).map eIso.hom).map (evalAtVertex x.val N)).edge := by
          change (SimplicialCoskeleton.restriction (m : WithBot ℕ) N ≫
            PointwiseIsomorphisms.evaluation _ N x).app (op ⦋1⦌) _ = _
          rw [hCompEval]; rfl
        exact h1.trans (evalAtVertex_ordinarySimplicialObjectNerveIso_edge θ x.val)
      have hIsoNerve : IsIso (homMk (nerve.edgeMk (θ.app (op k)))) :=
        (toNerveHo D).map_isIso (θ.app (op k))
      have hEdgeIso : ∀ {u₀ v₀ u₁ v₁ : N _⦋0⦌} (e₀ : Edge u₀ v₀) (e₁ : Edge u₁ v₁),
          e₀.edge = e₁.edge → IsIso (homMk e₁) → IsIso (homMk e₀) := by
        intro u₀ v₀ u₁ v₁ e₀ e₁ he h1
        have hu0 : u₀ = u₁ := e₀.src_eq.symm.trans ((congrArg (N.δ 1) he).trans e₁.src_eq)
        have hv0 : v₀ = v₁ := e₀.tgt_eq.symm.trans ((congrArg (N.δ 0) he).trans e₁.tgt_eq)
        subst hu0; subst hv0
        rwa [Edge.ext he]
      exact hEdgeIso _ _ hEdgeEq hIsoNerve
    have : IsIso (restrHo.map (toCoskSheaf U hU m)) :=
      hIsoRestrOfLe (toCoskSheaf U hU m) fun k hk ↦ isIso_toCoskSheaf_of_le U hU hk
    have : IsIso (restrHo.map f₀) := hIsoRestrOfLe f₀ hf₀_iso
    obtain ⟨φ, hφ⟩ := (hRestrBij (coskSheaf U hU m)).2
      (inv (restrHo.map (toCoskSheaf U hU m)) ≫ restrHo.map f₀)
    have hComp_f₀ : toCoskSheaf U hU m ≫ φ = f₀ := by
      apply (hRestrBij U_shv).1
      dsimp only at hφ ⊢
      rw [restrHo.map_comp, hφ, IsIso.hom_inv_id_assoc]
    have hSplit : ψ ≫ φ = 𝟙 V_N := by
      apply (hRestrBij V_N).1
      dsimp only
      apply (cancel_epi (restrHo.map f₀)).1
      rw [← restrHo.map_comp, ← Category.assoc, hψ, hComp_f₀, restrHo.map_id, Category.comp_id]
    -- Local surjectivity of `(toCoskSheaf U hU m).app (op ⦋m + 1⦌)` from `HCFMatching.hasLocalBoundaryFillers_locOpens`
    have hLocSurjCosk : IsLocallySurjective ((toCoskSheaf U hU m).app (op ⦋m + 1⦌)) := by
      intro W s x hx
      have hbf := HCFMatching.hasLocalBoundaryFillers_locOpens hilbertCubeChartBasis.{u}
        isTopologicalBasis_hilbertCubeChartBasis.{u} ⊤
      let W' : Opens (TopCat.of HilbertCube.{u}) := qSpaceOpensEquiv W
      have hx' : qSpaceHomeomorph x ∈ W' := ⟨x, hx, rfl⟩
      let eB : (∂Δ[m + 1] : SSet.{u}) ≅ (stdSimplexSk.{u} m ⦋m + 1⦌ : SSet.{u}) :=
        Subcomplex.eqToIso (stdSimplexSk_succ_eq_boundary m).symm
      let s' : (stdSimplexSk.{u} m ⦋m + 1⦌ : SSet.{u}) ⟶
          (HCFMatching.locOpens hilbertCubeAtlas.{u}).obj (op W') := s
      let g : (∂Δ[m + 1] : SSet.{u}) ⟶ (HCFMatching.locOpens hilbertCubeAtlas.{u}).obj (op W') :=
        eB.hom ≫ s'
      obtain ⟨V', hV'W', hxV', b, hb⟩ := hbf W' le_top (m + 1) g (qSpaceHomeomorph x) hx'
      let V : Opens (TopCat.of QSpace.{u}) := qSpaceOpensEquiv.symm V'
      have hVW : V ≤ W := (qSpaceOpensEquiv.symm_apply_le).2 hV'W'
      have hxV : x ∈ V := hxV'
      have hEqV : qSpaceOpensEquiv V = V' := qSpaceOpensEquiv.apply_symm_apply V'
      let b' : (Δ[m + 1] : SSet.{u}) ⟶ U.obj (op V) :=
        b ≫ (HCFMatching.locOpens hilbertCubeAtlas.{u}).map (eqToHom (congrArg op hEqV.symm))
      refine ⟨V, hVW, hxV, SSet.yonedaEquiv b', ?_⟩
      change (stdSimplexSk.{u} m ⦋m + 1⦌).ι ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv b') =
        s' ≫ U.map (homOfLE hVW).op
      rw [Equiv.symm_apply_apply]
      have hι : (stdSimplexSk.{u} m ⦋m + 1⦌).ι = eB.inv ≫ (SSet.boundary (m + 1)).ι := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y; rfl
      have hmap : (HCFMatching.locOpens hilbertCubeAtlas.{u}).map (homOfLE hV'W').op ≫
          (HCFMatching.locOpens hilbertCubeAtlas.{u}).map (eqToHom (congrArg op hEqV.symm)) =
          U.map (homOfLE hVW).op := by
        rw [← (HCFMatching.locOpens hilbertCubeAtlas.{u}).map_comp]
        exact congrArg (HCFMatching.locOpens hilbertCubeAtlas.{u}).map
          (Subsingleton.elim _ (qSpaceOpensToHilbertOp.map (homOfLE hVW).op))
      calc (stdSimplexSk.{u} m ⦋m + 1⦌).ι ≫ b'
          = (eB.inv ≫ (SSet.boundary (m + 1)).ι ≫ b) ≫
              (HCFMatching.locOpens hilbertCubeAtlas.{u}).map (eqToHom (congrArg op hEqV.symm)) := by
            rw [hι]; simp only [b', Category.assoc]
        _ = (eB.inv ≫ g ≫ (HCFMatching.locOpens hilbertCubeAtlas.{u}).map (homOfLE hV'W').op) ≫
              (HCFMatching.locOpens hilbertCubeAtlas.{u}).map (eqToHom (congrArg op hEqV.symm)) := by
            rw [hb]; rfl
        _ = s' ≫ U.map (homOfLE hVW).op := by
            simp only [g, Category.assoc, Iso.inv_hom_id_assoc, hmap]
    -- Deduce local surjectivity of `fN.app (op ⦋m + 1⦌)` via `toCoskSheaf ≫ φ = uIso.hom ≫ fN` and `ψ ≫ φ = 𝟙`
    have hLocSurjFN : IsLocallySurjective (fN.app (op ⦋m + 1⦌)) := by
      intro W s x hx
      let sCosk := (ψ.app (op ⦋m + 1⦌)).1.app (op W) s
      obtain ⟨V, hVW, hxV, t, ht⟩ := hLocSurjCosk W sCosk x hx
      refine ⟨V, hVW, hxV, (uIso.hom.app (op ⦋m + 1⦌)).1.app (op V) t, ?_⟩
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun m : U_shv.obj (op ⦋m + 1⦌) ⟶ V_N.obj (op ⦋m + 1⦌) ↦ m.hom)
          (congrArg (fun θ : U_shv ⟶ V_N ↦ θ.app (op ⦋m + 1⦌)) hComp_f₀)) (op V)) t
      change (φ.app (op ⦋m + 1⦌)).1.app (op V) (((toCoskSheaf U hU m).app (op ⦋m + 1⦌)).1.app (op V) t) =
        (fN.app (op ⦋m + 1⦌)).1.app (op V) ((uIso.hom.app (op ⦋m + 1⦌)).1.app (op V) t) at h1
      rw [← h1, ht]
      have h2 := ConcreteCategory.congr_hom ((φ.app (op ⦋m + 1⦌)).1.naturality (homOfLE hVW).op) sCosk
      change (φ.app (op ⦋m + 1⦌)).1.app (op V) (((coskSheaf U hU m).obj (op ⦋m + 1⦌)).1.map (homOfLE hVW).op sCosk) =
        (V_N.obj (op ⦋m + 1⦌)).1.map (homOfLE hVW).op ((φ.app (op ⦋m + 1⦌)).1.app (op W) sCosk) at h2
      rw [h2]
      have h3 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun m : V_N.obj (op ⦋m + 1⦌) ⟶ V_N.obj (op ⦋m + 1⦌) ↦ m.hom)
          (congrArg (fun θ : V_N ⟶ V_N ↦ θ.app (op ⦋m + 1⦌)) hSplit)) (op W)) s
      change (φ.app (op ⦋m + 1⦌)).1.app (op W) sCosk = s at h3
      rw [h3]
    have hEffFN : EffectiveEpi (fN.app (op ⦋m + 1⦌)) :=
      effectiveEpi_of_isLocallySurjective hLocSurjFN
    -- Match `fN.app (op ⦋m + 1⦌)` with `E.inverse.map (homMk (αT.map (evalAtDegree T (m + 1))))`
    have hDegEdge : ((αT.map (evalAtDegree T (m + 1))).map gT).edge =
        (nerve.edgeMk (fN.app (op ⦋m + 1⦌))).edge := by
      have hNat : (ihom (simplexCategoryNerve.{u + 1}).op).map gT ≫ evalAtDegree N (m + 1) =
          evalAtDegree T (m + 1) ≫ gT :=
        ihom_map_comp_evalAtVertex (simplexVertex.{u + 1} (m + 1)) gT
      have h1 : ((αT.map (evalAtDegree T (m + 1))).map gT).edge =
          (((nerve.edgeMk fN).map eIso.hom).map (evalAtDegree N (m + 1))).edge := by
        change (evalAtDegree T (m + 1) ≫ gT).app (op ⦋1⦌) αT.edge = _
        rw [← hNat]
        change (evalAtDegree N (m + 1)).app (op ⦋1⦌) αN.edge = _
        rw [← hαN_edge]; rfl
      rw [h1]
      have h2 := evalAtVertex_ordinarySimplicialObjectNerveIso_edge fN (simplexVertex.{u + 1} (m + 1))
      have hkEq : AsSmall.down.obj (nerveEquiv (SSet.opObjEquiv (simplexVertex.{u + 1} (m + 1)))) =
          ⦋m + 1⦌ := by
        unfold simplexVertex; rw [Equiv.apply_symm_apply]; rfl
      rw [hkEq] at h2
      exact h2
    have hEffT : EffectiveEpi (homMk (αT.map (evalAtDegree T (m + 1)))) := by
      let gHo : T.HomotopyCategory ≌ N.HomotopyCategory :=
        @Functor.asEquivalence _ _ _ _ (mapHomotopyCategory gT) hgTEq.isEquivalence_mapHomotopyCategory
      have hEffN : EffectiveEpi ((toNerveHo D).map (fN.app (op ⦋m + 1⦌))) :=
        effectiveEpi_of_equivalence_map (toNerveHo D).asEquivalence hEffFN
      have hEffEdge : ∀ {u₀ v₀ u₁ v₁ : N _⦋0⦌} (e₀ : Edge u₀ v₀) (e₁ : Edge u₁ v₁),
          e₀.edge = e₁.edge → EffectiveEpi (homMk e₁) → EffectiveEpi (homMk e₀) := by
        intro u₀ v₀ u₁ v₁ e₀ e₁ he h1
        have hu0 : u₀ = u₁ := e₀.src_eq.symm.trans ((congrArg (N.δ 1) he).trans e₁.src_eq)
        have hv0 : v₀ = v₁ := e₀.tgt_eq.symm.trans ((congrArg (N.δ 0) he).trans e₁.tgt_eq)
        subst hu0; subst hv0
        rwa [Edge.ext he]
      have hEffMap : EffectiveEpi (gHo.functor.map (homMk (αT.map (evalAtDegree T (m + 1))))) :=
        hEffEdge ((αT.map (evalAtDegree T (m + 1))).map gT) (nerve.edgeMk (fN.app (op ⦋m + 1⦌)))
          hDegEdge hEffN
      exact effectiveEpi_of_equivalence_inverse_map gHo.symm hEffMap
    have hEpiS : IsEffectiveEpimorphism ((αT.map (evalAtDegree T (m + 1))).map (truncatedObjects 0 S).ι) :=
      (hShv.effectiveEpi_homMk_iff_isEffectiveEpimorphism _).1 hEffT
    -- Package `αS` on `hilbertCubeHypercover.{u}`
    have hSrcEq : ((ihom (simplexCategoryNerve.{u + 1}).op).map (truncatedObjects 0 S).ι).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 1}).op T U_T) =
        functionSpaceVertexEquiv (simplexCategoryNerve.{u + 1}).op S hilbertCubeHypercover.{u} := by
      rw [hIhomVert U_T (truncatedObjects 0 S).ι]
      dsimp only [U_T, U_shv, hilbertCubeHypercover]
      rw [Category.assoc, setSheavesToTruncated_comp_ι, hUeq]
    let αS := (αT.map ((ihom (simplexCategoryNerve.{u + 1}).op).map (truncatedObjects 0 S).ι)).ofEq hSrcEq rfl
    have hUnitS : IsCoskeletonUnit (m : WithBot ℕ) αS := by
      dsimp only [αS]
      have hOfEq : ∀ {u₀ u₁ v₀ : (simplicialObjectCategory S) _⦋0⦌} (h : u₀ = u₁) (a : Edge u₀ v₀),
          IsCoskeletonUnit (m : WithBot ℕ) a → IsCoskeletonUnit (m : WithBot ℕ) (a.ofEq h rfl) := by
        rintro _ _ _ rfl a ha; exact ha
      exact hOfEq hSrcEq _ hUnitS1
    have hEpiαS : IsEffectiveEpimorphism (αS.map (evalAtDegree S (m + 1))) := by
      have hNat : (ihom (simplexCategoryNerve.{u + 1}).op).map (truncatedObjects 0 S).ι ≫
          evalAtDegree S (m + 1) =
          evalAtDegree T (m + 1) ≫ (truncatedObjects 0 S).ι :=
        ihom_map_comp_evalAtVertex (simplexVertex.{u + 1} (m + 1)) (truncatedObjects 0 S).ι
      have hEdge : (αS.map (evalAtDegree S (m + 1))).edge =
          ((αT.map (evalAtDegree T (m + 1))).map (truncatedObjects 0 S).ι).edge := by
        change ((ihom (simplexCategoryNerve.{u + 1}).op).map (truncatedObjects 0 S).ι ≫
          evalAtDegree S (m + 1)).app (op ⦋1⦌) αT.edge = _
        rw [hNat]; rfl
      have hEdgeEpi : ∀ {u₀ v₀ u₁ v₁ : S _⦋0⦌} (e₀ : Edge u₀ v₀) (e₁ : Edge u₁ v₁),
          e₀.edge = e₁.edge → IsEffectiveEpimorphism e₁ → IsEffectiveEpimorphism e₀ := by
        intro u₀ v₀ u₁ v₁ e₀ e₁ he h1
        have hu0 : u₀ = u₁ := e₀.src_eq.symm.trans ((congrArg (S.δ 1) he).trans e₁.src_eq)
        have hv0 : v₀ = v₁ := e₀.tgt_eq.symm.trans ((congrArg (S.δ 0) he).trans e₁.tgt_eq)
        subst hu0; subst hv0
        rwa [Edge.ext he]
      exact hEdgeEpi _ _ hEdge hEpiS
    exact ⟨_, αS, hUnitS, hEpiαS⟩

/-- **HTT Counterexample 6.5.4.8 (`∞`-connective realization)**: Any geometric realization of
`hilbertCubeHypercover.{u}` in `Shv(QSpace.{u})` is an `∞`-connective object (`IsNConnectiveObject ⊤`). -/
theorem isNConnectiveObject_realization_hilbertCubeHypercover
    {W : AugmentedSimplicialObjectIn (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1})}
    (hW : IsGeometricRealization hilbertCubeHypercover.{u} W) :
    IsNConnectiveObject ⊤ (W.app (op ⦋0⦌) augmentedEmptyVertex) :=
  (isInfinityTopos_sheavesOfSpace QSpace.{u}).isNConnectiveObject_of_isHypercovering
    isHypercovering_hilbertCubeHypercover.{u} hW

/-! #### Conditional Non-Hyperdescent Bridge -/

/-- **Conditional non-hyperdescent bridge (HTT Counterexample 6.5.4.8)**:
`hilbertCubeHypercover.{u}` is a hypercovering of `Shv(QSpace.{u})` whose geometric realization is
`∞`-connective (`isHypercovering_hilbertCubeHypercover`,
`isNConnectiveObject_realization_hilbertCubeHypercover`), while on the Borel–Moore side
`borelMooreHypercoverZeroCone k` is a limit diagram in `ModCat k` and
`borelMooreHypercoverCoaugCone k` is NOT a limit diagram in `ModCat k`. Consequently, any
quasicategory functor `φ : Shv(QSpace.{u}) ⟶ (ModCat k).op` sending an augmented cone on
`hilbertCubeHypercover` to the opposite of `borelMooreHypercoverCoaugCone k` cannot carry that
augmented cone to a colimit diagram in `(ModCat k).op` (equivalently, its opposite cone cannot be a
limit diagram in `ModCat k`). -/
theorem not_isLimitDiagram_of_eq_borelMooreHypercoverCoaugCone
    (k : Type u) [Field k]
    {q : simplicialLeftCone (simplexCategoryNerve.{u + 1}) ⟶ ModCat k}
    (hq : q = borelMooreHypercoverCoaugCone k) :
    ¬ IsLimitDiagram q := by
  rw [hq]
  exact not_isLimitDiagram_borelMooreHypercoverCoaugCone k

end HilbertCubeHypercover

end HilbertCubeHypercoverSection

end

end HigherToposTheory.BorelMooreHypercoverCounterexample
