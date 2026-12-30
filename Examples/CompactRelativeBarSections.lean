module

import HigherToposTheory.Chapter7.CompactRelativeBarSections
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Examples and Negative Controls for Compact-Source Filtered Bar Comparison (toward HTT Remark 7.3.4.13)

This file exercises the exported theorems of
`HigherToposTheory.Chapter7.CompactRelativeBarSections` on concrete, non-trivial
filtered diagrams and provides discriminating positive and negative controls:

1. **Compact two-point moving stage synchronization prism and Book instantiation**:
   - The explicit moving synchronization prism on `X = Bool` (`Stage`, `CommonStage`,
     `compare`, `synchronize`, `comparison_retract`, `prism`, `prism_zero`, `prism_one`,
     `preserve_values`, `recover_chain`, and `actual_moving_stage`), witnessing a
     genuine moving section whose two base points sit at distinct stages `0` and `1`
     and are synchronized to stage `1` while preserving values and recovering the
     original nerve chain `0 → 1`.
   - Instantiation of `isWeakHomotopyEquivalence_barComparisonAdjoint` and
     `simplicialGeometricWeakEquivalences_barComparison` on the non-constant diagram
     `twoPointNatDiagram : ℕ ⥤ Over (TopCat.of Bool)` with `Y(n) = Bool × Fin (n + 1)`
     (`example_twoPointNat_barComparisonAdjoint`, `example_twoPointNat_barComparison`).
2. **Non-poset parallel-arrow filtered category `0 ⇉ 1 → 2` moving witness**:
   - Finite ordinary filtered category `ParallelObj` with two distinct parallel arrows
     `ParallelHom.f ≠ ParallelHom.g : zero ⟶ one` coequalized by `ParallelHom.h : one ⟶ two`
     (`parallelHom_f_ne_g`, `parallelHom_coeq`, `instIsFilteredParallelObj`).
   - Strict diagram `parallelDiagram : ParallelObj ⥤ Over (TopCat.of Bool)` whose
     parallel arrows act distinctly (`parallelDiagram_map_f_ne_g`), instantiating the
     actual exported weak-equivalence theorems
     `isWeakHomotopyEquivalence_barComparisonAdjoint` and
     `simplicialGeometricWeakEquivalences_barComparison`
     (`example_parallel_barComparisonAdjoint`, `example_parallel_barComparison`).
3. **Noncompact discrete negative controls**:
   - Discrete `π₀` non-surjectivity over noncompact `ℕ` (`UniformStage`, `Independent`,
     `infiniteCompare`, `independentValues`, `infinite_not_surjective`).
   - Native Book non-factorization witness on `OverSections (thinBar natNatDiagram)` over
     noncompact discrete `X = TopCat.of ℕ`: the explicit global section
     `unboundedStageSection` meets every stage `k : ℕ` and therefore cannot factor
     through `OverSections (thinBarSub natNatDiagram A)` for any finite subcomplex
     `A : (nerve ℕ).Subcomplex` (`unboundedStageSection_not_factors_finiteSubbar`),
     demonstrating directly on Book objects why `CompactSpace X` cannot be omitted.

## Attribution

The moving two-point synchronization prism, discrete `π₀` negative control, and
parallel-arrow filtered diagram `0 ⇉ 1 → 2` are adapted from `@Yonoha` (Keima Akasaka)
on Hub issue
[#4073](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073):
- Two-point moving synchronization prism and infinite discrete `π₀` negative control:
  adapted from `@Yonoha`,
  [#4073#issuecomment-8025641494](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073#issuecomment-8025641494).
- Parallel-arrow filtered category `0 ⇉ 1 → 2` with distinct parallel arrows:
  adapted from `@Yonoha`,
  [#4073#issuecomment-8031374941](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073#issuecomment-8031374941).
-/

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.CompactRelativeBarSections

namespace HigherToposTheory.Examples.CompactRelativeBarSections

noncomputable section

/-! ### 1. Two-point moving stage synchronization prism and compact Book witness -/

section TwoPointMovingPrism

/-- A two-point section of `Bool × ℕ` where each point carries its own stage `n : ℕ`
and a value in `Fin (n + 1)` (`#4073#issuecomment-8025641494`). -/
structure Stage where
  stage : Bool → ℕ
  val : ∀ x : Bool, Fin (stage x + 1)

/-- A two-point section whose two points share a single common stage `n : ℕ`. -/
structure CommonStage where
  stage : ℕ
  val : Bool → Fin (stage + 1)

/-- Comparison map from common-stage sections to independent-stage sections. -/
def compare (s : CommonStage) : Stage :=
  ⟨fun _ ↦ s.stage, s.val⟩

/-- Moving synchronization map pushing both points to the common maximum stage
`max (s.stage false) (s.stage true)`. -/
def synchronize (s : Stage) : CommonStage :=
  ⟨max (s.stage false) (s.stage true), fun x ↦
    match x with
    | false => Fin.castLE (Nat.succ_le_succ (le_max_left _ _)) (s.val false)
    | true => Fin.castLE (Nat.succ_le_succ (le_max_right _ _)) (s.val true)⟩

theorem comparison_retract (s : CommonStage) : synchronize (compare s) = s := by
  cases s with
  | mk n v =>
    unfold synchronize compare
    have hv : ∀ {m : ℕ} (_ : m = n) (w : Bool → Fin (m + 1)),
        (∀ x, (w x : ℕ) = (v x : ℕ)) → CommonStage.mk m w = CommonStage.mk n v := by
      rintro _ rfl w hw
      congr 1
      funext x
      exact Fin.ext (hw x)
    exact hv (max_self n) _ (fun x ↦ by cases x <;> rfl)

/-- Combinatorial synchronization prism from `s` to `compare (synchronize s)` over
`Fin 2`. -/
def prism (s : Stage) : Fin 2 → Stage
  | 0 => s
  | 1 => compare (synchronize s)

theorem prism_zero (s : Stage) : prism s 0 = s := rfl

theorem prism_one (s : Stage) : prism s 1 = compare (synchronize s) := rfl

theorem preserve_values (s : Stage) (x : Bool) :
    ((synchronize s).val x : ℕ) = (s.val x : ℕ) := by
  cases x <;> rfl

theorem recover_chain (s : Stage) (x : Bool) :
    s.stage x ≤ (synchronize s).stage := by
  cases x
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- A genuinely moving two-point section sitting at distinct stages `0` and `1` whose
synchronized common stage is `1` while preserving both fiber values and the chain `0 ≤ 1`. -/
def movingSection : Stage :=
  ⟨fun b ↦ if b then 1 else 0, fun b ↦ match b with
    | false => ⟨0, Nat.zero_lt_succ 0⟩
    | true => ⟨1, Nat.lt_succ_self 1⟩⟩

theorem actual_moving_stage :
    movingSection.stage false ≠ movingSection.stage true ∧
    (synchronize movingSection).stage = 1 ∧
    ((synchronize movingSection).val false : ℕ) = 0 ∧
    ((synchronize movingSection).val true : ℕ) = 1 ∧
    movingSection.stage false < (synchronize movingSection).stage := by
  refine ⟨by decide, rfl, rfl, rfl, by decide⟩

/-- Non-constant strict filtered diagram `ℕ ⥤ Over (TopCat.of Bool)` sending stage `n`
to the discrete bundle `Bool × Fin (n + 1) → Bool`. -/
def twoPointNatDiagram : ℕ ⥤ Over (TopCat.of Bool) where
  obj n := Over.mk (TopCat.ofHom (X := TopCat.of (Bool × Fin (n + 1))) (Y := TopCat.of Bool)
    ⟨Prod.fst, continuous_fst⟩)
  map {m n} h := Over.homMk
    (TopCat.ofHom (X := TopCat.of (Bool × Fin (m + 1))) (Y := TopCat.of (Bool × Fin (n + 1)))
      ⟨fun p ↦ (p.1, Fin.castLE (Nat.succ_le_succ (leOfHom h)) p.2),
        continuous_of_discreteTopology⟩)
    (TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ rfl))
  map_id _ := by
    apply Over.OverMorphism.ext
    apply TopCat.Hom.ext
    apply ContinuousMap.ext
    intro ⟨_, _⟩
    rfl
  map_comp _ _ := by
    apply Over.OverMorphism.ext
    apply TopCat.Hom.ext
    apply ContinuousMap.ext
    intro ⟨_, _⟩
    rfl

/-- Concrete compact Book witness: `barComparisonAdjoint twoPointNatDiagram` is a weak
homotopy equivalence over compact Hausdorff `Bool`. -/
theorem example_twoPointNat_barComparisonAdjoint :
    IsWeakHomotopyEquivalence (barComparisonAdjoint twoPointNatDiagram) :=
  isWeakHomotopyEquivalence_barComparisonAdjoint twoPointNatDiagram

/-- Concrete compact Book witness: `barComparison twoPointNatDiagram` is a geometric
(Kan–Quillen) weak equivalence of simplicial sets. -/
theorem example_twoPointNat_barComparison :
    simplicialGeometricWeakEquivalences (barComparison twoPointNatDiagram) :=
  simplicialGeometricWeakEquivalences_barComparison twoPointNatDiagram

end TwoPointMovingPrism

/-! ### 2. Non-poset parallel-arrow filtered category `0 ⇉ 1 → 2` moving witness -/

section ParallelArrowFilteredWitness

/-- Objects of the 3-object non-poset filtered category `0 ⇉ 1 → 2`
(`#4073#issuecomment-8031374941`). -/
inductive ParallelObj : Type
  | zero
  | one
  | two
deriving DecidableEq

/-- Morphisms of `0 ⇉ 1 → 2` with two distinct parallel arrows `f, g : 0 ⟶ 1`
coequalized by `h : 1 ⟶ 2` (`f ≫ h = g ≫ h = comp02`). -/
inductive ParallelHom : ParallelObj → ParallelObj → Type
  | id (x : ParallelObj) : ParallelHom x x
  | f : ParallelHom .zero .one
  | g : ParallelHom .zero .one
  | h : ParallelHom .one .two
  | comp02 : ParallelHom .zero .two
deriving DecidableEq

/-- Composition in `ParallelObj`. -/
def parallelComp : ∀ {a b c : ParallelObj}, ParallelHom a b → ParallelHom b c → ParallelHom a c
  | _, _, _, .id _, q => q
  | _, _, _, p, .id _ => p
  | _, _, _, .f, .h => .comp02
  | _, _, _, .g, .h => .comp02

instance instSmallCategoryParallelObj : SmallCategory ParallelObj where
  Hom := ParallelHom
  id := ParallelHom.id
  comp := parallelComp
  id_comp := by
    intro a b p
    cases p <;> rfl
  comp_id := by
    intro a b p
    cases p <;> rfl
  assoc := by
    intro a b c d p q r
    cases p <;> cases q <;> cases r <;> rfl

/-- The two parallel arrows `f, g : 0 ⟶ 1` and coequalizer `h : 1 ⟶ 2` as category morphisms. -/
def parallelF : ParallelObj.zero ⟶ ParallelObj.one := ParallelHom.f
def parallelG : ParallelObj.zero ⟶ ParallelObj.one := ParallelHom.g
def parallelH : ParallelObj.one ⟶ ParallelObj.two := ParallelHom.h

/-- The two parallel arrows `f, g : 0 ⟶ 1` are genuinely distinct. -/
theorem parallelHom_f_ne_g : parallelF ≠ parallelG := by
  intro h
  cases h

/-- The parallel arrows `f, g` are coequalized by `h : 1 ⟶ 2`. -/
theorem parallelHom_coeq : parallelF ≫ parallelH = parallelG ≫ parallelH := rfl

/-- Unique morphism from any object of `ParallelObj` to the terminal object `two`. -/
def parallelToTwo : ∀ x : ParallelObj, x ⟶ ParallelObj.two
  | .zero => ParallelHom.comp02
  | .one => ParallelHom.h
  | .two => ParallelHom.id .two

theorem parallelToTwo_unique {x : ParallelObj} (u : x ⟶ ParallelObj.two) :
    u = parallelToTwo x := by
  change ParallelHom x ParallelObj.two at u
  cases u <;> rfl

/-- `ParallelObj` is a small ordinary filtered category (retaining distinct parallel arrows). -/
instance instIsFilteredParallelObj : CategoryTheory.IsFiltered ParallelObj where
  cocone_objs x y := ⟨ParallelObj.two, parallelToTwo x, parallelToTwo y, trivial⟩
  cocone_maps {_ y} u v :=
    ⟨ParallelObj.two, parallelToTwo y,
      (parallelToTwo_unique (u ≫ parallelToTwo y)).trans
        (parallelToTwo_unique (v ≫ parallelToTwo y)).symm⟩
  nonempty := ⟨ParallelObj.zero⟩

/-- Fiber spaces of the parallel-arrow diagram over `TopCat.of Bool`. -/
def parallelSpace : ParallelObj → TopCat.{0}
  | .zero => TopCat.of (Bool × Bool)
  | .one => TopCat.of (Bool × Bool × Bool)
  | .two => TopCat.of (Bool × Bool)

/-- Base projection to `TopCat.of Bool`. -/
def parallelProj : ∀ x : ParallelObj, parallelSpace x ⟶ TopCat.of Bool
  | .zero => TopCat.ofHom (X := TopCat.of (Bool × Bool)) (Y := TopCat.of Bool)
      ⟨Prod.fst, continuous_fst⟩
  | .one => TopCat.ofHom (X := TopCat.of (Bool × Bool × Bool)) (Y := TopCat.of Bool)
      ⟨Prod.fst, continuous_fst⟩
  | .two => TopCat.ofHom (X := TopCat.of (Bool × Bool)) (Y := TopCat.of Bool)
      ⟨Prod.fst, continuous_fst⟩

/-- Action of morphisms of `ParallelObj` on `Over (TopCat.of Bool)`:
`f(x,a) = (x,a,false)`, `g(x,a) = (x,a,true)`, `h(x,a,b) = (x,a)`. -/
def parallelDiagramMap : ∀ {a b : ParallelObj}, ParallelHom a b →
    (Over.mk (parallelProj a) ⟶ Over.mk (parallelProj b))
  | _, _, .id _ => 𝟙 _
  | _, _, .f => Over.homMk
      (TopCat.ofHom (X := TopCat.of (Bool × Bool)) (Y := TopCat.of (Bool × Bool × Bool))
        ⟨fun p ↦ (p.1, p.2, false), continuous_of_discreteTopology⟩)
      (TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ rfl))
  | _, _, .g => Over.homMk
      (TopCat.ofHom (X := TopCat.of (Bool × Bool)) (Y := TopCat.of (Bool × Bool × Bool))
        ⟨fun p ↦ (p.1, p.2, true), continuous_of_discreteTopology⟩)
      (TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ rfl))
  | _, _, .h => Over.homMk
      (TopCat.ofHom (X := TopCat.of (Bool × Bool × Bool)) (Y := TopCat.of (Bool × Bool))
        ⟨fun p ↦ (p.1, p.2.1), continuous_of_discreteTopology⟩)
      (TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ rfl))
  | _, _, .comp02 => Over.homMk
      (TopCat.ofHom (X := TopCat.of (Bool × Bool)) (Y := TopCat.of (Bool × Bool))
        ⟨fun p ↦ p, continuous_id⟩)
      (TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ rfl))

/-- Strict diagram `0 ⇉ 1 → 2 ⥤ Over (TopCat.of Bool)` where parallel arrows act
genuinely differently (`#4073#issuecomment-8031374941`). -/
def parallelDiagram : ParallelObj ⥤ Over (TopCat.of Bool) where
  obj x := Over.mk (parallelProj x)
  map u := parallelDiagramMap u
  map_id _ := rfl
  map_comp {a b c} u v := by
    change ParallelHom a b at u
    change ParallelHom b c at v
    cases u <;> cases v <;>
      exact Over.OverMorphism.ext (TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ rfl))

/-- The strict diagram genuinely distinguishes the parallel arrows `f` and `g`. -/
theorem parallelDiagram_map_f_ne_g :
    parallelDiagram.map parallelF ≠ parallelDiagram.map parallelG := by
  intro heq
  have hpt := congrArg (fun m : parallelDiagram.obj .zero ⟶ parallelDiagram.obj .one ↦
      (m.left (false, false)).2.2) heq
  exact Bool.false_ne_true hpt

/-- Actual Book weak-equivalence theorem applied to the non-poset parallel-arrow
filtered diagram `parallelDiagram` (continuous section-space adjoint form). -/
theorem example_parallel_barComparisonAdjoint :
    IsWeakHomotopyEquivalence (barComparisonAdjoint parallelDiagram) :=
  isWeakHomotopyEquivalence_barComparisonAdjoint parallelDiagram

/-- Actual Book weak-equivalence theorem applied to the non-poset parallel-arrow
filtered diagram `parallelDiagram` (simplicial Kan–Quillen weak-equivalence form). -/
theorem example_parallel_barComparison :
    simplicialGeometricWeakEquivalences (barComparison parallelDiagram) :=
  simplicialGeometricWeakEquivalences_barComparison parallelDiagram

end ParallelArrowFilteredWitness

/-! ### 3. Noncompact discrete negative controls -/

section NoncompactNegativeControl

/-- Uniform-stage sections of `ℕ × Fin (n + 1)` over noncompact discrete `ℕ`
(`#4073#issuecomment-8025641494`). -/
structure UniformStage where
  stage : ℕ
  val : ℕ → Fin (stage + 1)

/-- Pointwise independent-stage sections over noncompact discrete `ℕ`. -/
structure Independent where
  stage : ℕ → ℕ
  val : ∀ k : ℕ, Fin (stage k + 1)

/-- Comparison map from uniform-stage sections to independent-stage sections. -/
def infiniteCompare (u : UniformStage) : Independent :=
  ⟨fun _ ↦ u.stage, u.val⟩

/-- Diagonal section whose `k`-th value is `k` at stage `k`. -/
def independentValues : Independent :=
  ⟨fun k ↦ k, fun k ↦ ⟨k, Nat.lt_succ_self k⟩⟩

/-- Over noncompact discrete `ℕ`, no uniform-stage section has the same values as
`independentValues`, witnessing failure of surjectivity on `π₀` when compactness of `X`
is dropped (`#4073#issuecomment-8025641494`). -/
theorem infinite_not_surjective :
    ¬ ∃ u : UniformStage, ∀ k : ℕ, (u.val k : ℕ) = (independentValues.val k : ℕ) := by
  rintro ⟨⟨n, v⟩, hv⟩
  have hlt : (v (n + 1) : ℕ) < n + 1 := (v (n + 1)).isLt
  rw [hv (n + 1)] at hlt
  exact Nat.lt_irrefl (n + 1) hlt

/-- Strict filtered diagram `ℕ ⥤ Over (TopCat.of ℕ)` over the noncompact discrete
base `X = TopCat.of ℕ`, with fiber `Fin (n + 1)` at stage `n`. -/
def natNatDiagram : ℕ ⥤ Over (TopCat.of ℕ) where
  obj n := Over.mk (TopCat.ofHom (X := TopCat.of (ℕ × Fin (n + 1))) (Y := TopCat.of ℕ)
    ⟨Prod.fst, continuous_fst⟩)
  map {m n} h := Over.homMk
    (TopCat.ofHom (X := TopCat.of (ℕ × Fin (m + 1))) (Y := TopCat.of (ℕ × Fin (n + 1)))
      ⟨fun p ↦ (p.1, Fin.castLE (Nat.succ_le_succ (leOfHom h)) p.2),
        continuous_of_discreteTopology⟩)
    (TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ rfl))
  map_id _ := by
    apply Over.OverMorphism.ext
    apply TopCat.Hom.ext
    apply ContinuousMap.ext
    intro ⟨_, _⟩
    rfl
  map_comp _ _ := by
    apply Over.OverMorphism.ext
    apply TopCat.Hom.ext
    apply ContinuousMap.ext
    intro ⟨_, _⟩
    rfl

/-- Explicit global section in `OverSections (thinBar natNatDiagram)` placing each
base point `k : ℕ` in stage `k` via `thinBarStageIncl natNatDiagram k`. -/
def unboundedStageSection : OverSections (thinBar natNatDiagram) :=
  ⟨⟨fun k ↦ (thinBarStageIncl natNatDiagram k).left (k, Fin.last k),
    continuous_of_discreteTopology⟩,
   fun _ ↦ rfl⟩

/-- **Native Book negative control**: over noncompact discrete `X = TopCat.of ℕ`, the
explicit section `unboundedStageSection : OverSections (thinBar natNatDiagram)` does
not factor through `OverSections (thinBarSub natNatDiagram A)` for any finite
subcomplex `A : (nerve ℕ).Subcomplex`, witnessing directly why `CompactSpace X` cannot
be dropped from the compact-source factorization and bar comparison. -/
theorem unboundedStageSection_not_factors_finiteSubbar :
    ¬ ∃ (A : (nerve ℕ).Subcomplex) (_ : A.toSSet.Finite)
      (sA : OverSections (thinBarSub natNatDiagram A)),
      overSectionsMap (thinBarSubIncl natNatDiagram A) sA = unboundedStageSection := by
  rintro ⟨A, hAfin, sA, hsA⟩
  have : A.toSSet.Finite := hAfin
  have hmem : ∀ k : ℕ, ComposableArrows.mk₀ k ∈ A.obj (op (SimplexCategory.mk 0)) := by
    intro k
    have hpt : (thinBarSubIncl natNatDiagram A).left (sA.val k) =
        (thinBarStageIncl natNatDiagram k).left (k, Fin.last k) :=
      congrArg (fun s : OverSections (thinBar natNatDiagram) ↦ s.val k) hsA
    have hlab : realizationPoint (ComposableArrows.mk₀ k) stdSimplexZero ∈
        Set.range (toTop.map A.ι) := by
      rw [← thinBarLabel_thinBarStageIncl natNatDiagram k (k, Fin.last k), ← hpt,
        ← thinBarSubHomeomorph_apply natNatDiagram A (sA.val k)]
      exact (thinBarSubHomeomorph natNatDiagram A (sA.val k)).property
    have hmem_face := (realizationPoint_mem_range_subcomplex_iff A (ComposableArrows.mk₀ k)
      stdSimplexZero).mp hlab
    have hcard : stdSimplexZero.support.card = 1 := by
      have hsupp : stdSimplexZero.support = Finset.univ := by
        ext j
        rw [Fin.eq_zero j]
        simp only [Finset.mem_univ, iff_true]
        exact Finsupp.mem_support_iff.mpr (by simp [stdSimplexZero])
      rw [hsupp, Finset.card_univ, Fintype.card_fin]
    have hdim : stdSimplexZero.support.card - 1 = 0 := by omega
    have hmap_mem : ∀ (d : ℕ) (_ : d = 0) (θ : SimplexCategory.mk d ⟶ SimplexCategory.mk 0),
        (nerve ℕ).map θ.op (ComposableArrows.mk₀ k) ∈ A.obj (op (SimplexCategory.mk d)) →
        ComposableArrows.mk₀ k ∈ A.obj (op (SimplexCategory.mk 0)) := by
      rintro _ rfl θ hθ
      have hθid : θ = 𝟙 (SimplexCategory.mk 0) := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext j
        exact (Fin.eq_zero _).trans (Fin.eq_zero j).symm
      subst hθid
      rw [op_id, (nerve ℕ).map_id] at hθ
      exact hθ
    exact hmap_mem _ hdim _ hmem_face
  have hfin_obj : ∀ (X : SSet.{0}) [X.Finite], Finite (X.obj (op (SimplexCategory.mk 0))) :=
    fun _ _ ↦ inferInstance
  have hinj : Function.Injective
      (fun k : ℕ ↦ (⟨ComposableArrows.mk₀ k, hmem k⟩ : A.toSSet.obj (op (SimplexCategory.mk 0)))) := by
    intro k₁ k₂ h
    exact congrArg (fun p : A.toSSet.obj (op (SimplexCategory.mk 0)) ↦ p.val.obj 0) h
  have : Finite ℕ :=
    @Finite.of_injective ℕ (A.toSSet.obj (op (SimplexCategory.mk 0)))
      (@hfin_obj A.toSSet hAfin) _ hinj
  exact not_finite ℕ

end NoncompactNegativeControl

end
end HigherToposTheory.Examples.CompactRelativeBarSections
