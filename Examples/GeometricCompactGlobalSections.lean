module

import HigherToposTheory.Chapter7.GeometricCompactGlobalSections
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import Mathlib.Topology.UnitInterval

/-!
# Examples and Discriminating Controls for Geometric Compact Global Sections (HTT Remark 7.3.4.13, partial)

This file exercises the exported theorems of
`HigherToposTheory.Chapter7.GeometricCompactGlobalSections` with narrow imports only (never
`import HigherToposTheory`) and provides discriminating positive and negative controls:

1. **Compact Hausdorff positive witnesses (including non-coherent `unitInterval`)**:
   - Instantiates `isSmallKappaContinuous_sheafGlobalSections_geometric_ulift` on compact
     Hausdorff `Bool` and on the connected non-coherent compact Hausdorff space `unitInterval`
     (`[0, 1]`), where `CompactOpen` does not form a basis (`example_bool_geometric_globalSections`,
     `example_unitInterval_geometric_globalSections`).
2. **Unconditional noncompact necessity controls (Hausdorff open subset and non-Hausdorff space)**:
   - On compact Hausdorff `unitInterval`, evaluation at the noncompact open subset
     `U = (0, 1]` fails to preserve small filtered colimits
     (`example_openSubinterval_not_isSmallKappaContinuous`), contrasting with global sections
     on the full compact space `[0, 1]`.
   - On a non-Hausdorff noncompact Alexandrov space `DownsetNat` (`ℕ` with downward-closed open
     sets), `compactSpace_of_isSmallKappaContinuous_sheafGlobalSections` shows directly — without
     any separation hypothesis — that global sections fail to preserve small filtered colimits
     (`example_downsetNat_not_t2`, `example_downsetNat_not_isSmallKappaContinuous`).
   - On discrete noncompact `ℕ`, `isSmallKappaContinuous_sheafGlobalSections_ulift_iff_compactSpace`
     gives `¬ IsSmallKappaContinuous (sheafGlobalSections (ULift ℕ) spaces) Cardinal.aleph0`
     (`example_nat_not_isSmallKappaContinuous`).
3. **Book parallel-arrow cone discrimination over `Bool` (`0 ⇉ 1 → 2`)**:
   - On the non-poset filtered parallel-arrow diagram
     `parallelDiagram : ParallelObj ⥤ Over (TopCat.of Bool)`, constructs two strict cocones
     `parallelCoconeKeep` and `parallelCoconeErase` with the **identical base diagram** and
     **identical apex** `Over.mk (Bool × Bool → Bool)`:
     - `parallelCoconeKeep` preserves the surviving fiber coordinate; its colimit comparison
       `colimit.desc` and `relativeSingularPostcomp (thinBarCollapse parallelCoconeKeep) ⊤` are
       geometric weak equivalences (`example_parallelCoconeKeep_colimitDesc_weq`,
       `example_parallelCoconeKeep_collapse_weq`).
     - `parallelCoconeErase` erases the surviving fiber coordinate to `false`; its colimit
       comparison collapses distinct constant sections (`false` vs `true`) on `0`-simplices and
       fails to be a geometric weak equivalence, so
       `relativeSingularPostcomp (thinBarCollapse parallelCoconeErase) ⊤` is **not** a geometric
       weak equivalence (`example_parallelCoconeErase_colimitDesc_not_weq`,
       `example_parallelCoconeErase_collapse_not_weq`).
4. **Discrete `ℕ` moving control on `natNatDiagram`**:
   - For every `0`-simplex `z` of `diagBar (relativeSectionDiagram natNatDiagram)`, the section
     `barComparison natNatDiagram z` lies in a single stage `n` and its observed fiber values are
     uniformly bounded by `n` (`barComparison_natNat_uniformly_bounded`), whereas
     `unboundedStageVertex` attains every value `k : ℕ`, showing directly that `barComparison`
     over noncompact `ℕ` misses the component of `unboundedStageVertex`
     (`barComparison_natNat_misses_unboundedStageSection`).

## Attribution

- Four-step geometric proof and discriminating parallel-arrow / noncompact open / moving
  controls: adapted from `@u9lyfish` on Hub issue
  [#4073#issuecomment-8131823692](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073#issuecomment-8131823692).
- Parallel-arrow filtered diagram `0 ⇉ 1 → 2` (`ParallelObj`, `parallelDiagram`) and discrete
  `ℕ` moving diagram (`natNatDiagram`, `unboundedStageSection`): adapted from `@Yonoha`
  (Keima Akasaka) on Hub issue
  [#4073#issuecomment-8031374941](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073#issuecomment-8031374941)
  and
  [#4073#issuecomment-8038092160](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073#issuecomment-8038092160).
-/

open CategoryTheory Limits Opposite SSet TopologicalSpace Convexity
open HigherToposTheory HigherToposTheory.CompactRelativeBarSections
  HigherToposTheory.GeometricCompactGlobalSections
open scoped unitInterval

namespace HigherToposTheory.Examples.GeometricCompactGlobalSections

noncomputable section

/-! ### 1. Compact Hausdorff positive witnesses (including non-coherent `[0, 1]`) -/

/-- Geometric proof of HTT Corollary 7.3.4.12 instantiated on compact Hausdorff `Bool`. -/
theorem example_bool_geometric_globalSections :
    IsSmallKappaContinuous.{1, 0, 0}
      (sheafGlobalSections (ULift.{1} Bool) spaces.{0}) Cardinal.aleph0 :=
  isSmallKappaContinuous_sheafGlobalSections_geometric_ulift Bool

/-- Geometric proof of HTT Corollary 7.3.4.12 instantiated on the connected compact Hausdorff
unit interval `I = [0, 1]` (which is not coherent, since its only compact opens are `∅` and
`I`). -/
theorem example_unitInterval_geometric_globalSections :
    IsSmallKappaContinuous.{1, 0, 0}
      (sheafGlobalSections (ULift.{1} I) spaces.{0}) Cardinal.aleph0 :=
  isSmallKappaContinuous_sheafGlobalSections_geometric_ulift I

/-- Sharp Hausdorff equivalence instantiated on `Bool`. -/
theorem example_bool_iff_compactSpace :
    IsSmallKappaContinuous.{1, 0, 0}
      (sheafGlobalSections (ULift.{1} Bool) spaces.{0}) Cardinal.aleph0 ↔
      CompactSpace Bool :=
  isSmallKappaContinuous_sheafGlobalSections_ulift_iff_compactSpace Bool

/-! ### 2. Unconditional noncompact necessity controls (open subinterval and non-Hausdorff space) -/

/-- Over discrete noncompact `ℕ`, global sections do not preserve small filtered colimits. -/
theorem example_nat_not_isSmallKappaContinuous :
    ¬ IsSmallKappaContinuous.{1, 0, 0}
      (sheafGlobalSections (ULift.{1} ℕ) spaces.{0}) Cardinal.aleph0 := by
  rw [isSmallKappaContinuous_sheafGlobalSections_ulift_iff_compactSpace ℕ]
  intro h
  obtain ⟨t, ht⟩ := h.isCompact_univ.elim_finite_subcover
    (fun n : ℕ ↦ ({n} : Set ℕ)) (fun _ ↦ isOpen_discrete _)
    (fun n _ ↦ Set.mem_iUnion.2 ⟨n, rfl⟩)
  let m : ℕ := t.sup id + 1
  obtain ⟨n, hn, hm⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ m))
  have hle : m ≤ t.sup id := hm ▸ Finset.le_sup (f := id) hn
  exact Nat.not_succ_le_self (t.sup id) hle

/-- The noncompact open subset `(0, 1]` of `ULift [0, 1]`. -/
def positiveUnitIntervalOpen : Opens (ULift.{1} I) :=
  ⟨{x | (0 : ℝ) < (x.down : ℝ)},
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_uliftDown)⟩

/-- `(0, 1]` is not compact inside `ULift [0, 1]`. -/
theorem not_isCompact_positiveUnitIntervalOpen :
    ¬ IsCompact (positiveUnitIntervalOpen : Set (ULift.{1} I)) := by
  intro hComp
  let U : ℕ → Set (ULift.{1} I) := fun n ↦ {x | (1 / (n + 1 : ℝ)) < (x.down : ℝ)}
  have hOpen : ∀ n, IsOpen (U n) := fun n ↦
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_uliftDown)
  have hCov : (positiveUnitIntervalOpen : Set (ULift.{1} I)) ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (x.down : ℝ) from hx)
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  obtain ⟨t, ht⟩ := hComp.elim_finite_subcover U hOpen hCov
  let m : ℕ := t.sup id + 1
  have hm_pos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
  have hm_le : 1 / (m + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (m + 1 : ℝ))]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  let x : ULift.{1} I := ULift.up ⟨1 / (m + 1 : ℝ), hm_pos.le, hm_le⟩
  have hx_mem : x ∈ (positiveUnitIntervalOpen : Set (ULift.{1} I)) := hm_pos
  obtain ⟨n, hn_t, hxn⟩ := Set.mem_iUnion₂.1 (ht hx_mem)
  have hnm : n ≤ t.sup id := Finset.le_sup (f := id) hn_t
  have hlt : (n + 1 : ℝ) < (m + 1 : ℝ) := by
    have : n < m := Nat.lt_succ_of_le hnm
    exact_mod_cast Nat.succ_lt_succ this
  have hle : (1 / (m + 1 : ℝ)) ≤ (1 / (n + 1 : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hlt.le
  exact not_lt_of_ge hle hxn

/-- Contrasting with `example_unitInterval_geometric_globalSections`: inside compact Hausdorff
`[0, 1]`, sheaf evaluation on the noncompact open subset `(0, 1]` does **not** preserve small
filtered colimits. -/
theorem example_openSubinterval_not_isSmallKappaContinuous :
    ¬ IsSmallKappaContinuous.{1, 0, 0}
      (sheafEvaluation spaces.{0} positiveUnitIntervalOpen) Cardinal.aleph0 :=
  fun h ↦ not_isCompact_positiveUnitIntervalOpen
    (isCompact_of_isSmallKappaContinuous_sheafEvaluation h)

/-- Wrapper around `ℕ` carrying the downward-closed Alexandrov topology (a set `S ⊆ ℕ` is open
iff `n ∈ S` and `m ≤ n` imply `m ∈ S`): non-Hausdorff and noncompact. -/
structure DownsetNat where
  val : ℕ

instance instTopologicalSpaceDownsetNat : TopologicalSpace DownsetNat where
  IsOpen S := ∀ ⦃a b : DownsetNat⦄, a ∈ S → b.val ≤ a.val → b ∈ S
  isOpen_univ := fun _ _ _ _ ↦ trivial
  isOpen_inter _ _ hS hT _ _ h hle := ⟨hS h.1 hle, hT h.2 hle⟩
  isOpen_sUnion _ hS _ _ := by
    rintro ⟨U, hU, ha⟩ hle
    exact ⟨U, hU, hS U hU ha hle⟩

/-- `DownsetNat` is not Hausdorff: every nonempty open set contains `⟨0⟩`. -/
theorem example_downsetNat_not_t2 : ¬ T2Space DownsetNat := by
  intro hT2
  obtain ⟨U, V, hU, hV, h0U, h1V, hDisj⟩ :=
    @t2_separation DownsetNat _ hT2 (DownsetNat.mk 0) (DownsetNat.mk 1) (by
      intro heq; cases heq)
  have h0V : DownsetNat.mk 0 ∈ V := hV h1V (Nat.zero_le 1)
  exact Set.disjoint_left.1 hDisj h0U h0V

/-- `DownsetNat` is not compact: covered by the strictly increasing opens `{a | a.val < n}`. -/
theorem example_downsetNat_not_compact : ¬ CompactSpace DownsetNat := by
  intro hComp
  let U : ℕ → Set DownsetNat := fun n ↦ {a | a.val < n}
  have hOpen : ∀ n, IsOpen (U n) := fun _ _ _ ha hle ↦ lt_of_le_of_lt hle ha
  have hCov : (Set.univ : Set DownsetNat) ⊆ ⋃ n, U n := fun a _ ↦
    Set.mem_iUnion.2 ⟨a.val + 1, Nat.lt_succ_self a.val⟩
  obtain ⟨t, ht⟩ := hComp.isCompact_univ.elim_finite_subcover U hOpen hCov
  let m : ℕ := t.sup id
  obtain ⟨n, hn_t, hlt⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (DownsetNat.mk m)))
  exact not_lt_of_ge (Finset.le_sup (f := id) hn_t) hlt

/-- **Unconditional non-Hausdorff negative control**:
`compactSpace_of_isSmallKappaContinuous_sheafGlobalSections` applies to non-Hausdorff
`DownsetNat` (with zero separation assumption) to show that global sections on `ULift DownsetNat`
do not preserve small filtered colimits. -/
theorem example_downsetNat_not_isSmallKappaContinuous :
    ¬ IsSmallKappaContinuous.{1, 0, 0}
      (sheafGlobalSections (ULift.{1} DownsetNat) spaces.{0}) Cardinal.aleph0 := by
  intro h
  have : CompactSpace (ULift.{1} DownsetNat) :=
    compactSpace_of_isSmallKappaContinuous_sheafGlobalSections h
  exact example_downsetNat_not_compact Homeomorph.ulift.compactSpace

/-! ### 3. Book parallel-arrow cone discrimination over `Bool` (`0 ⇉ 1 → 2`) -/

/-- Objects of the 3-object non-poset filtered category `0 ⇉ 1 → 2`
(`#4073#issuecomment-8031374941`). -/
inductive ParallelObj : Type where
  | zero
  | one
  | two
deriving DecidableEq

/-- Morphisms of `0 ⇉ 1 → 2` with two distinct parallel arrows `f, g : 0 ⟶ 1`
coequalized by `h : 1 ⟶ 2`. -/
inductive ParallelHom : ParallelObj → ParallelObj → Type where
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
  id_comp := by intro a b p; cases p <;> rfl
  comp_id := by intro a b p; cases p <;> rfl
  assoc := by intro a b c d p q r; cases p <;> cases q <;> cases r <;> rfl

/-- Unique morphism from any object of `ParallelObj` to the terminal object `.two`. -/
def parallelToTwo : ∀ x : ParallelObj, x ⟶ ParallelObj.two
  | .zero => ParallelHom.comp02
  | .one => ParallelHom.h
  | .two => ParallelHom.id .two

theorem parallelToTwo_unique {x : ParallelObj} (u : x ⟶ ParallelObj.two) :
    u = parallelToTwo x := by
  change ParallelHom x ParallelObj.two at u
  cases u <;> rfl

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

/-- Strict diagram `0 ⇉ 1 → 2 ⥤ Over (TopCat.of Bool)` where parallel arrows act genuinely
differently (`#4073#issuecomment-8031374941`). -/
def parallelDiagram : ParallelObj ⥤ Over (TopCat.of Bool) where
  obj x := Over.mk (parallelProj x)
  map u := parallelDiagramMap u
  map_id _ := rfl
  map_comp {a b c} u v := by
    change ParallelHom a b at u
    change ParallelHom b c at v
    cases u <;> cases v <;>
      exact Over.OverMorphism.ext (TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ rfl))

/-- Cocone on `parallelDiagram` with apex `parallelDiagram.obj .two` (`Bool × Bool → Bool`)
preserving the surviving fiber coordinate. -/
def parallelCoconeKeep : Cocone parallelDiagram where
  pt := parallelDiagram.obj .two
  ι :=
    { app := fun x ↦ parallelDiagram.map (parallelToTwo x)
      naturality := fun {x y} u ↦ by
        change parallelDiagram.map u ≫ parallelDiagram.map (parallelToTwo y) =
          parallelDiagram.map (parallelToTwo x) ≫ 𝟙 _
        rw [Category.comp_id, ← parallelDiagram.map_comp,
          parallelToTwo_unique (u ≫ parallelToTwo y)] }

/-- Endomorphism of `parallelDiagram.obj .two = (Bool × Bool → Bool)` erasing the fiber
coordinate to `false`. -/
def parallelFiberErase : parallelDiagram.obj .two ⟶ parallelDiagram.obj .two :=
  Over.homMk
    (TopCat.ofHom (X := TopCat.of (Bool × Bool)) (Y := TopCat.of (Bool × Bool))
      ⟨fun p ↦ (p.1, false), continuous_of_discreteTopology⟩)
    (TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ rfl))

/-- Second cocone on `parallelDiagram` with the **identical base diagram** and **identical apex**
`parallelDiagram.obj .two`, erasing the surviving fiber coordinate to `false`. -/
def parallelCoconeErase : Cocone parallelDiagram where
  pt := parallelDiagram.obj .two
  ι :=
    { app := fun x ↦ parallelDiagram.map (parallelToTwo x) ≫ parallelFiberErase
      naturality := fun {x y} u ↦ by
        change parallelDiagram.map u ≫ parallelDiagram.map (parallelToTwo y) ≫ parallelFiberErase =
          (parallelDiagram.map (parallelToTwo x) ≫ parallelFiberErase) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, ← parallelDiagram.map_comp,
          parallelToTwo_unique (u ≫ parallelToTwo y)] }

/-- Both cocones have literally the same apex object. -/
theorem parallelCoconeKeep_pt_eq_erase :
    parallelCoconeKeep.pt = parallelCoconeErase.pt := rfl

private theorem isIso_colimitDesc_parallelCoconeKeep :
    IsIso (colimit.desc (relativeSectionDiagram parallelDiagram)
      (relativeSectionCocone parallelCoconeKeep)) := by
  let inv : (relativeSectionCocone parallelCoconeKeep).pt ⟶
      colimit (relativeSectionDiagram parallelDiagram) :=
    colimit.ι (relativeSectionDiagram parallelDiagram) ParallelObj.two
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply colimit.hom_ext
    intro x
    rw [Category.comp_id]
    have h1 := colimit.ι_desc_assoc (relativeSectionCocone parallelCoconeKeep) x inv
    have h2 : (relativeSectionCocone parallelCoconeKeep).ι.app x =
        (relativeSectionDiagram parallelDiagram).map (parallelToTwo x) := rfl
    rw [h1, h2]
    exact colimit.w (relativeSectionDiagram parallelDiagram) (parallelToTwo x)
  · have h1 := colimit.ι_desc (relativeSectionCocone parallelCoconeKeep) ParallelObj.two
    refine h1.trans ?_
    change relativeSingularPostcomp (𝟙 (parallelDiagram.obj ParallelObj.two)) ⊤ = 𝟙 _
    ext n s
    apply Subtype.ext; ext z; rfl

/-- On `parallelCoconeKeep`, the colimit comparison `colimit.desc` is an isomorphism (hence a
geometric weak equivalence), because `.two` is terminal in `ParallelObj`. -/
theorem example_parallelCoconeKeep_colimitDesc_weq :
    simplicialGeometricWeakEquivalences
      (colimit.desc (relativeSectionDiagram parallelDiagram)
        (relativeSectionCocone parallelCoconeKeep)) := by
  have := isIso_colimitDesc_parallelCoconeKeep
  exact simplicialGeometricWeakEquivalences.of_isIso _

/-- On `parallelCoconeKeep`, `relativeSingularPostcomp (thinBarCollapse parallelCoconeKeep) ⊤` is a
geometric weak equivalence (via `barComparison_comp_collapse` and `barComparison`). -/
theorem example_parallelCoconeKeep_collapse_weq :
    simplicialGeometricWeakEquivalences
      (relativeSingularPostcomp (thinBarCollapse parallelCoconeKeep) ⊤) := by
  have : MorphismProperty.HasTwoOutOfThreeProperty simplicialGeometricWeakEquivalences.{0} := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
  have hRHS : simplicialGeometricWeakEquivalences
      (diagBarAug (relativeSectionDiagram parallelDiagram) ≫
        colimit.desc (relativeSectionDiagram parallelDiagram)
          (relativeSectionCocone parallelCoconeKeep)) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_diagBarAug (relativeSectionDiagram parallelDiagram))
      example_parallelCoconeKeep_colimitDesc_weq
  rw [← barComparison_comp_collapse parallelCoconeKeep] at hRHS
  exact simplicialGeometricWeakEquivalences.of_precomp _ _
    (simplicialGeometricWeakEquivalences_barComparison parallelDiagram) hRHS

/-- Constant global section of `parallelDiagram.obj .two` taking fiber value `b : Bool`. -/
def parallelConstSection (b : Bool) :
    (relativeSingularSet (parallelDiagram.obj ParallelObj.two) ⊤).obj
      (op (SimplexCategory.mk 0)) :=
  ⟨⟨fun z ↦ (z.1.1, b), continuous_of_discreteTopology⟩, fun _ ↦ rfl⟩

/-- On `parallelCoconeErase`, `colimit.desc` is **not** a geometric weak equivalence: its
composition with `colimit.ι .two` sends both `parallelConstSection false` and
`parallelConstSection true` to the same vertex, whereas those two vertices lie in distinct path
components of the discrete space `relativeSingularSet (parallelDiagram.obj .two) ⊤`. -/
theorem example_parallelCoconeErase_colimitDesc_not_weq :
    ¬ simplicialGeometricWeakEquivalences
      (colimit.desc (relativeSectionDiagram parallelDiagram)
        (relativeSectionCocone parallelCoconeErase)) := by
  intro hWeq
  have : IsIso (colimit.ι (relativeSectionDiagram parallelDiagram) ParallelObj.two) := by
    let d : colimit (relativeSectionDiagram parallelDiagram) ⟶
        (relativeSectionDiagram parallelDiagram).obj ParallelObj.two :=
      colimit.desc (relativeSectionDiagram parallelDiagram)
        (relativeSectionCocone parallelCoconeKeep)
    have hcomp : colimit.ι (relativeSectionDiagram parallelDiagram) ParallelObj.two ≫ d =
        𝟙 ((relativeSectionDiagram parallelDiagram).obj ParallelObj.two) := by
      have h1 := colimit.ι_desc (relativeSectionCocone parallelCoconeKeep) ParallelObj.two
      change colimit.ι (relativeSectionDiagram parallelDiagram) ParallelObj.two ≫
        colimit.desc (relativeSectionDiagram parallelDiagram)
          (relativeSectionCocone parallelCoconeKeep) = _
      rw [h1]
      change relativeSingularPostcomp (𝟙 (parallelDiagram.obj ParallelObj.two)) ⊤ = 𝟙 _
      ext n s; apply Subtype.ext; ext z; rfl
    refine ⟨⟨d, hcomp, ?_⟩⟩
    apply colimit.hom_ext
    intro x
    rw [Category.comp_id]
    have h1 := colimit.ι_desc_assoc (relativeSectionCocone parallelCoconeKeep) x
      (colimit.ι (relativeSectionDiagram parallelDiagram) ParallelObj.two)
    have h2 : (relativeSectionCocone parallelCoconeKeep).ι.app x =
        (relativeSectionDiagram parallelDiagram).map (parallelToTwo x) := rfl
    change colimit.ι (relativeSectionDiagram parallelDiagram) x ≫
      colimit.desc (relativeSectionDiagram parallelDiagram)
        (relativeSectionCocone parallelCoconeKeep) ≫
      colimit.ι (relativeSectionDiagram parallelDiagram) ParallelObj.two = _
    rw [h1, h2]
    exact colimit.w (relativeSectionDiagram parallelDiagram) (parallelToTwo x)
  have hEraseWeq : simplicialGeometricWeakEquivalences
      (relativeSingularPostcomp parallelFiberErase ⊤) := by
    have hEq : colimit.ι (relativeSectionDiagram parallelDiagram) ParallelObj.two ≫
        colimit.desc (relativeSectionDiagram parallelDiagram)
          (relativeSectionCocone parallelCoconeErase) =
        relativeSingularPostcomp parallelFiberErase ⊤ := by
      have h1 := colimit.ι_desc (relativeSectionCocone parallelCoconeErase) ParallelObj.two
      rw [h1]
      change relativeSingularPostcomp (𝟙 (parallelDiagram.obj ParallelObj.two) ≫ parallelFiberErase) ⊤ =
        relativeSingularPostcomp parallelFiberErase ⊤
      rw [Category.id_comp]
    rw [← hEq]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso
        (colimit.ι (relativeSectionDiagram parallelDiagram) ParallelObj.two)) hWeq
  -- Any geometric weak equivalence induces a bijection on `π₀`.
  let K := relativeSingularSet (parallelDiagram.obj ParallelObj.two) ⊤
  let f : K ⟶ K := relativeSingularPostcomp parallelFiberErase ⊤
  have hIsoQ : IsIso (simplicialGeometricWeakEquivalences.Q.map f) :=
    Localization.inverts simplicialGeometricWeakEquivalences.Q
      simplicialGeometricWeakEquivalences f hEraseWeq
  have hBij : Function.Bijective (mapπ₀ f) :=
    bijective_mapπ₀_of_localized_isIso simplicialGeometricWeakEquivalences.Q f hIsoQ
  -- Yet `f` collapses `parallelConstSection false` and `parallelConstSection true`.
  have hSame : f.app (op (SimplexCategory.mk 0)) (parallelConstSection false) =
      f.app (op (SimplexCategory.mk 0)) (parallelConstSection true) := by
    apply Subtype.ext; ext z; rfl
  have hPi0Eq : π₀.mk (parallelConstSection false) = π₀.mk (parallelConstSection true) :=
    hBij.1 (by rw [mapπ₀_mk, mapπ₀_mk, hSame])
  -- Contradiction: `evalFiber : s ↦ (s (false, stdSimplexZero)).2` is constant on path components.
  let evalFiber : K.obj (op (SimplexCategory.mk 0)) → Bool :=
    fun s ↦ (s.val (⟨false, trivial⟩, stdSimplexZero)).2
  have hInv : ∀ {a b : K.obj (op (SimplexCategory.mk 0))},
      K.Edge a b → evalFiber a = evalFiber b := by
    intro a b e
    let γ : C(StdSimplex ℝ (Fin 2), Bool) :=
      ⟨fun z ↦ (e.edge.val (⟨false, trivial⟩, z)).2,
        continuous_snd.comp (e.edge.val.continuous.comp (continuous_const.prodMk continuous_id))⟩
    let v0 : StdSimplex ℝ (Fin 2) := stdSimplexZero.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom
    let v1 : StdSimplex ℝ (Fin 2) := stdSimplexZero.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom
    have hconst : γ v0 = γ v1 :=
      (isPreconnected_univ.image γ γ.continuous.continuousOn).subsingleton
        ⟨v0, Set.mem_univ _, rfl⟩ ⟨v1, Set.mem_univ _, rfl⟩
    have h0 : γ v0 = evalFiber a :=
      congrArg (fun s : RelativeSingularSimplex (parallelDiagram.obj ParallelObj.two) ⊤
        (SimplexCategory.mk 0) ↦ (s.val (⟨false, trivial⟩, stdSimplexZero)).2) e.src_eq
    have h1 : γ v1 = evalFiber b :=
      congrArg (fun s : RelativeSingularSimplex (parallelDiagram.obj ParallelObj.two) ⊤
        (SimplexCategory.mk 0) ↦ (s.val (⟨false, trivial⟩, stdSimplexZero)).2) e.tgt_eq
    rw [← h0, ← h1]
    exact hconst
  have hBoolEq : evalFiber (parallelConstSection false) = evalFiber (parallelConstSection true) :=
    congrArg (SSet.π₀.lift evalFiber (fun _ _ e ↦ hInv e)) hPi0Eq
  cases hBoolEq

/-- On `parallelCoconeErase`, `relativeSingularPostcomp (thinBarCollapse parallelCoconeErase) ⊤`
is **not** a geometric weak equivalence, discriminating it from `parallelCoconeKeep` on the exact
same base and apex. -/
theorem example_parallelCoconeErase_collapse_not_weq :
    ¬ simplicialGeometricWeakEquivalences
      (relativeSingularPostcomp (thinBarCollapse parallelCoconeErase) ⊤) := by
  intro hWeq
  have : MorphismProperty.HasTwoOutOfThreeProperty simplicialGeometricWeakEquivalences.{0} := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
  have hLHS : simplicialGeometricWeakEquivalences
      (barComparison parallelDiagram ≫
        relativeSingularPostcomp (thinBarCollapse parallelCoconeErase) ⊤) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_barComparison parallelDiagram) hWeq
  rw [barComparison_comp_collapse parallelCoconeErase] at hLHS
  exact example_parallelCoconeErase_colimitDesc_not_weq
    (simplicialGeometricWeakEquivalences.of_precomp _ _
      (simplicialGeometricWeakEquivalences_diagBarAug (relativeSectionDiagram parallelDiagram)) hLHS)

/-! ### 4. Discrete `ℕ` moving negative control on `natNatDiagram` -/

/-- Strict filtered diagram `ℕ ⥤ Over (TopCat.of ℕ)` over noncompact discrete `ℕ`, with fiber
`Fin (n + 1)` at stage `n`. -/
def natNatDiagram : ℕ ⥤ Over (TopCat.of ℕ) where
  obj n := Over.mk (TopCat.ofHom (X := TopCat.of (ℕ × Fin (n + 1))) (Y := TopCat.of ℕ)
    ⟨Prod.fst, continuous_fst⟩)
  map {m n} h := Over.homMk
    (TopCat.ofHom (X := TopCat.of (ℕ × Fin (m + 1))) (Y := TopCat.of (ℕ × Fin (n + 1)))
      ⟨fun p ↦ (p.1, Fin.castLE (Nat.succ_le_succ (leOfHom h)) p.2),
        continuous_of_discreteTopology⟩)
    (TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ rfl))
  map_id _ := by
    apply Over.OverMorphism.ext; apply TopCat.Hom.ext; apply ContinuousMap.ext
    intro ⟨_, _⟩; rfl
  map_comp _ _ := by
    apply Over.OverMorphism.ext; apply TopCat.Hom.ext; apply ContinuousMap.ext
    intro ⟨_, _⟩; rfl

/-- Explicit moving global section placing each base point `k : ℕ` in stage `k`. -/
def unboundedStageSection : OverSections (thinBar natNatDiagram) :=
  ⟨⟨fun k ↦ (thinBarStageIncl natNatDiagram k).left (k, Fin.last k),
    continuous_of_discreteTopology⟩,
   fun _ ↦ rfl⟩

/-- The natural-number fiber value observed on any point of `thinBar natNatDiagram` via the
constant cocone into discrete `ℕ` (well-defined because `Fin.castLE` preserves `(· : ℕ)`). -/
def natNatFiberVal : C(ThinRealization (simplicialReplacement natNatDiagram), ℕ) :=
  thinRealizationDesc
    (fun c ↦ (c.2.1.2.2 : ℕ))
    (continuous_sigma fun _ ↦
      (Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff'.1
        (continuous_sigma fun tau ↦
          (continuous_of_discreteTopology (α := ℕ × Fin (tau.obj 0 + 1))
            (f := fun p : ℕ × Fin (tau.obj 0 + 1) ↦ (p.2 : ℕ))).comp continuous_fst)))
    (fun _ _ _ ↦ rfl)

/-- Every `0`-simplex in `diagBar (relativeSectionDiagram natNatDiagram)` is carried by
`barComparison natNatDiagram` to a global section whose observed fiber values over `ℕ` are
uniformly bounded by a single stage `N : ℕ`. -/
theorem barComparison_natNat_uniformly_bounded
    (z : (diagBar (relativeSectionDiagram natNatDiagram)).obj (op (SimplexCategory.mk 0))) :
    ∃ N : ℕ, ∀ k : ℕ,
      natNatFiberVal (((barComparison natNatDiagram).app (op (SimplexCategory.mk 0)) z).val
        (⟨k, trivial⟩, stdSimplexZero)) ≤ N := by
  rcases z with ⟨tau, s⟩
  refine ⟨tau.obj 0, fun k ↦ ?_⟩
  exact Nat.lt_succ_iff.1 (s.val (⟨k, trivial⟩, stdSimplexZero)).2.isLt

/-- The unbounded moving global section `unboundedStageSection` viewed as a `0`-simplex of
`relativeSingularSet (thinBar natNatDiagram) ⊤`. -/
def unboundedStageVertex :
    (relativeSingularSet (thinBar natNatDiagram) ⊤).obj (op (SimplexCategory.mk 0)) :=
  ⟨⟨fun p ↦ unboundedStageSection.val p.1.1,
    unboundedStageSection.val.continuous.comp (continuous_subtype_val.comp continuous_fst)⟩,
   fun p ↦ unboundedStageSection.property p.1.1⟩

/-- Over noncompact discrete `ℕ`, `barComparison natNatDiagram` is **not** surjective on `π₀`:
no `0`-simplex of `diagBar (relativeSectionDiagram natNatDiagram)` lands in the path component
of `unboundedStageVertex`, because every point in the image has uniformly bounded fiber values
whereas `unboundedStageVertex` attains every value `k : ℕ`. -/
theorem barComparison_natNat_misses_unboundedStageSection :
    ¬ ∃ z : (diagBar (relativeSectionDiagram natNatDiagram)).obj (op (SimplexCategory.mk 0)),
      π₀.mk ((barComparison natNatDiagram).app (op (SimplexCategory.mk 0)) z) =
        π₀.mk unboundedStageVertex := by
  rintro ⟨z, hz⟩
  obtain ⟨N, hN⟩ := barComparison_natNat_uniformly_bounded z
  let obs : (relativeSingularSet (thinBar natNatDiagram) ⊤).obj (op (SimplexCategory.mk 0)) → ℕ :=
    fun s ↦ natNatFiberVal (s.val (⟨N + 1, trivial⟩, stdSimplexZero))
  have hInv : ∀ {a b : (relativeSingularSet (thinBar natNatDiagram) ⊤).obj
        (op (SimplexCategory.mk 0))},
      (relativeSingularSet (thinBar natNatDiagram) ⊤).Edge a b → obs a = obs b := by
    intro a b e
    let γ : C(StdSimplex ℝ (Fin 2), ℕ) :=
      ⟨fun t ↦ natNatFiberVal (e.edge.val (⟨N + 1, trivial⟩, t)),
        natNatFiberVal.continuous.comp
          (e.edge.val.continuous.comp (continuous_const.prodMk continuous_id))⟩
    let v0 : StdSimplex ℝ (Fin 2) := stdSimplexZero.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom
    let v1 : StdSimplex ℝ (Fin 2) := stdSimplexZero.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom
    have hconst : γ v0 = γ v1 :=
      (isPreconnected_univ.image γ γ.continuous.continuousOn).subsingleton
        ⟨v0, Set.mem_univ _, rfl⟩ ⟨v1, Set.mem_univ _, rfl⟩
    have h0 : γ v0 = obs a :=
      congrArg (fun s : RelativeSingularSimplex (thinBar natNatDiagram) ⊤
        (SimplexCategory.mk 0) ↦
          natNatFiberVal (s.val (⟨N + 1, trivial⟩, stdSimplexZero))) e.src_eq
    have h1 : γ v1 = obs b :=
      congrArg (fun s : RelativeSingularSimplex (thinBar natNatDiagram) ⊤
        (SimplexCategory.mk 0) ↦
          natNatFiberVal (s.val (⟨N + 1, trivial⟩, stdSimplexZero))) e.tgt_eq
    rw [← h0, ← h1]
    exact hconst
  have hObsEq :
      obs ((barComparison natNatDiagram).app (op (SimplexCategory.mk 0)) z) =
        obs unboundedStageVertex :=
    congrArg (SSet.π₀.lift obs (fun _ _ e ↦ hInv e)) hz
  have hle : obs unboundedStageVertex ≤ N := hObsEq ▸ hN (N + 1)
  have hEqN : obs unboundedStageVertex = N + 1 := rfl
  rw [hEqN] at hle
  exact Nat.not_succ_le_self N hle

end

end HigherToposTheory.Examples.GeometricCompactGlobalSections
