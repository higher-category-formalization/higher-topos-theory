module

public import HigherToposTheory.Chapter6.HypercompleteStalkObstruction
public import HigherToposTheory.Chapter7.CellLikeProperMorphisms
public import HigherToposTheory.Chapter7.CellLikeWarningBridge
public import HigherToposTheory.Chapter7.ProperTopologicalMaps

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.HypercompletionLocalization
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.AdjunctionRestriction
import HigherToposTheory.Chapter7.CellLikeArbitraryBaseConverse
import HigherToposTheory.Chapter7.HypercompletionExistence
import HigherToposTheory.Chapter7.OpenRestriction
import HigherToposTheory.Chapter7.OpenSubsetSlices
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SheafPullbackSections
import HigherToposTheory.Chapter7.StalkFunctors
import all HigherToposTheory.Chapter7.InfinityToposPoints
import all HigherToposTheory.Chapter7.SpaceColimitComponents
import all HigherToposTheory.Chapter7.StalkwiseEquivalences
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Topology.Metrizable.Urysohn
import all HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample
import all HigherToposTheory.Chapter6.HypercompleteProperBaseChangeStageSheaves
import all HigherToposTheory.Chapter7.CellLikeProperMorphisms
import all HigherToposTheory.Chapter7.CellLikeSheafMaps
import all HigherToposTheory.Chapter7.SheafStalks

/-!
# Pullback-coefficient stalk-vs-fiber-sections counterexample for HTT Remark 6.5.4.9

[HTT Remark 6.5.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=705)
(April 9, 2017, printed p. 687).

`HigherToposTheory.Chapter6.HypercompleteStalkObstruction` established the first half of
HTT Remark 6.5.4.9 unconditionally (for every small space `Y` and continuous map `p : X ⟶ Y`,
`Shv(Y)^∧` has enough points and the unit `u : F ⟶ p_*^∧ (p^*)^∧ F` is an equivalence if and only
if it is an equivalence on stalks), together with the stalk-vs-fiber-sections obstruction for the
general hypercomplete sheaf `counterexampleSheaf` on `Q × [0, 1] ⟶ [0, 1]`.

This module completes the full printed statement of HTT Remark 6.5.4.9 by realizing the
stalk-vs-fiber-sections mismatch and the failure of the hypercomplete unit on an explicit
**pullback sheaf `(p^*)^∧ F`** with `F ∈ Shv(Y)^∧`, for a single proper surjection
`p : Q × [0, 1] ⟶ Y` of compact metrizable spaces whose fibers are all contractible (hence of
trivial sheaf shape). On this very same map `p`:
* the **ordinary** geometric morphism `p_* : Shv(Q × [0, 1]) ⟶ Shv(Y)` is proper and its ordinary
  inverse image `p^* : Shv(Y) ⟶ Shv(Q × [0, 1])` is fully faithful (cell-like);
* yet the **hypercomplete** inverse image `(p^*)^∧ : Shv(Y)^∧ ⟶ Shv(Q × [0, 1])^∧` is **not**
  fully faithful: there exists `F ∈ Shv(Y)^∧` with `(p^*)^∧ F ≃ counterexampleSheafHyp` such that
  the fiber global sections `Γ(X_y, ((p^*)^∧ F)|_{X_y}^∧)` are contractible whereas the direct-image
  stalk `(p_*^∧ (p^*)^∧ F)_y` has at least two path components, so the two spaces in Remark 6.5.4.9
  are inequivalent and the hypercomplete unit `F ⟶ p_*^∧ (p^*)^∧ F` fails at `y`.

## Attribution

The slab-quotient construction (`p : Q × [0, 1] ⟶ Y` collapsing `A = {1/3 ≤ q₀ ≤ 2/3, t = 0}` to
`y`), the two-component stalk argument for `K = (p_* G)_y` via prefix-1 box fillers and Mayer–Vietoris
gluing, the pullback-coefficient recovery `F₀ = H ×_{i_* K} 1` with `F = F₀^∧`, and the ordinary
recollement contrast follow the mathematical proof communicated by `@u9lyfish` on Hub `#4003`:
* `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4003#issuecomment-8129414892`
following the `#4670` handoff and exact review:
* `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4670#issuecomment-8129252281`
* `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4670#issuecomment-8106479728`
built on `counterexampleSheaf` from `HypercompleteProperBaseChangeCounterexample` (`@windshower`)
and the stalkwise detection API from `HypercompleteStalkObstruction` (`@Dharmavati213`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet Set
  TopologicalSpace Topology
open HigherToposTheory.CompactOrOpen (sheavesToKSheaves)
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality
open HigherToposTheory.HypercompleteStalkObstruction
open HigherToposTheory.ProperBaseChangeCounterexample
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ProperTopologicalMaps
open HigherToposTheory.CellLikeProperMorphisms
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.ClosedSubtoposLocalization
open HigherToposTheory.ClosedSubtoposPullback
open HigherToposTheory.SliceClassification (isIso_top_of_isPullbackSquare)
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory.HypercompletePullbackStalkCounterexample

noncomputable section

/-! ### Section 1: The slab quotient `p : Q × [0, 1] ⟶ Y` -/

/-- Distance-like weight vanishing precisely on the closed slab
`A = {1/3 ≤ q₀ ≤ 2/3, t = 0} ⊆ Q × [0, 1]`. -/
@[expose] def slabWeight (q : HilbertCube) (t : unitInterval) : ℝ :=
  (t : ℝ) + max 0 ((1 / 3 : ℝ) - (q 0 : ℝ)) + max 0 ((q 0 : ℝ) - (2 / 3 : ℝ))

theorem slabWeight_nonneg (q : HilbertCube) (t : unitInterval) : 0 ≤ slabWeight q t := by
  unfold slabWeight
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have h1 : (0 : ℝ) ≤ max 0 ((1 / 3 : ℝ) - (q 0 : ℝ)) := le_max_left _ _
  have h2 : (0 : ℝ) ≤ max 0 ((q 0 : ℝ) - (2 / 3 : ℝ)) := le_max_left _ _
  linarith

theorem continuous_slabWeight : Continuous (fun p : HilbertCube × unitInterval ↦ slabWeight p.1 p.2) := by
  unfold slabWeight
  have hq0 : Continuous (fun p : HilbertCube × unitInterval ↦ (p.1 0 : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply 0).comp continuous_fst)
  have ht : Continuous (fun p : HilbertCube × unitInterval ↦ (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact (ht.add (continuous_const.max (continuous_const.sub hq0))).add
    (continuous_const.max (hq0.sub continuous_const))

/-- The closed convex slab `A = {1/3 ≤ q₀ ≤ 2/3, t = 0}` inside `TotalSpaceU = Q × [0, 1]`. -/
@[expose] def slabSet : Set TotalSpaceU.{u} :=
  {x | (1 / 3 : ℝ) ≤ (x.1.down 0 : ℝ) ∧ (x.1.down 0 : ℝ) ≤ (2 / 3 : ℝ) ∧ x.2.down = 0}

theorem slabWeight_eq_zero_iff (x : TotalSpaceU.{u}) :
    slabWeight x.1.down x.2.down = 0 ↔ x ∈ slabSet.{u} := by
  unfold slabWeight slabSet
  simp only [Set.mem_ofPred_eq]
  have ht : (0 : ℝ) ≤ (x.2.down : ℝ) := x.2.down.2.1
  have h1 : (0 : ℝ) ≤ max 0 ((1 / 3 : ℝ) - (x.1.down 0 : ℝ)) := le_max_left _ _
  have h2 : (0 : ℝ) ≤ max 0 ((x.1.down 0 : ℝ) - (2 / 3 : ℝ)) := le_max_left _ _
  constructor
  · intro h
    have ht0 : (x.2.down : ℝ) = 0 := by linarith
    have hm1 : max 0 ((1 / 3 : ℝ) - (x.1.down 0 : ℝ)) = 0 := by linarith
    have hm2 : max 0 ((x.1.down 0 : ℝ) - (2 / 3 : ℝ)) = 0 := by linarith
    have hq1 : (1 / 3 : ℝ) - (x.1.down 0 : ℝ) ≤ 0 := (max_eq_left_iff.1 hm1)
    have hq2 : (x.1.down 0 : ℝ) - (2 / 3 : ℝ) ≤ 0 := (max_eq_left_iff.1 hm2)
    exact ⟨by linarith, by linarith, Subtype.ext ht0⟩
  · rintro ⟨hq1, hq2, ht0⟩
    have ht' : (x.2.down : ℝ) = 0 := congrArg Subtype.val ht0
    have hm1 : max 0 ((1 / 3 : ℝ) - (x.1.down 0 : ℝ)) = 0 := max_eq_left (by linarith)
    have hm2 : max 0 ((x.1.down 0 : ℝ) - (2 / 3 : ℝ)) = 0 := max_eq_left (by linarith)
    linarith

theorem isClosed_slabSet : IsClosed slabSet.{u} := by
  have hq0 : Continuous (fun x : TotalSpaceU.{u} ↦ (x.1.down 0 : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply 0).comp (continuous_uliftDown.comp continuous_fst))
  have ht : Continuous (fun x : TotalSpaceU.{u} ↦ x.2.down) :=
    continuous_uliftDown.comp continuous_snd
  have heq : slabSet.{u} =
      Set.ofPred (fun x : TotalSpaceU.{u} ↦ (1 / 3 : ℝ) ≤ (x.1.down 0 : ℝ)) ∩
        (Set.ofPred (fun x : TotalSpaceU.{u} ↦ (x.1.down 0 : ℝ) ≤ (2 / 3 : ℝ)) ∩
          Set.ofPred (fun x : TotalSpaceU.{u} ↦ x.2.down = 0)) := by
    ext x; simp [slabSet]
  rw [heq]
  exact (isClosed_le continuous_const hq0).inter
    ((isClosed_le hq0 continuous_const).inter (isClosed_eq ht continuous_const))

/-- The ambient target space `ULift (ℝ × ℝ × (ℕ → ℝ))` into which the slab quotient embeds. -/
abbrev SlabAmbientU : Type u := ULift.{u, 0} (ℝ × ℝ × (ℕ → ℝ))

/-- Raw quotient map `(q, t) ↦ (w, t, (w · qₙ)ₙ)` collapsing `slabSet` to `(0, 0, 0)`. -/
@[expose] def slabRawMap (x : TotalSpaceU.{u}) : SlabAmbientU.{u} :=
  let w := slabWeight x.1.down x.2.down
  ULift.up (w, (x.2.down : ℝ), fun n ↦ w * (x.1.down n : ℝ))

theorem continuous_slabRawMap : Continuous slabRawMap.{u} := by
  have hw : Continuous (fun x : TotalSpaceU.{u} ↦ slabWeight x.1.down x.2.down) :=
    continuous_slabWeight.comp
      ((continuous_uliftDown.comp continuous_fst).prodMk (continuous_uliftDown.comp continuous_snd))
  have ht : Continuous (fun x : TotalSpaceU.{u} ↦ (x.2.down : ℝ)) :=
    continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)
  have hprod : Continuous (fun x : TotalSpaceU.{u} ↦ fun n : ℕ ↦
      slabWeight x.1.down x.2.down * (x.1.down n : ℝ)) :=
    continuous_pi fun n ↦
      hw.mul (continuous_subtype_val.comp
        ((continuous_apply n).comp (continuous_uliftDown.comp continuous_fst)))
  exact continuous_uliftUp.comp (hw.prodMk (ht.prodMk hprod))

/-- **The quotient space `Y = (Q × [0, 1]) / A`**, realized as the compact metrizable image of
`slabRawMap` in `ULift (ℝ × ℝ × (ℕ → ℝ))`. -/
abbrev SlabQuotientU : Type u := Set.range slabRawMap.{u}

instance : CompactSpace SlabQuotientU.{u} :=
  isCompact_iff_compactSpace.1 (isCompact_range continuous_slabRawMap.{u})

instance : T2Space SlabQuotientU.{u} := inferInstance

instance : LocallyCompactSpace SlabQuotientU.{u} := inferInstance

instance : SecondCountableTopology SlabQuotientU.{u} :=
  have : SecondCountableTopology SlabAmbientU.{u} :=
    (Homeomorph.ulift.{u, 0} (X := ℝ × ℝ × (ℕ → ℝ))).isEmbedding.secondCountableTopology
  inferInstance

instance : MetrizableSpace SlabQuotientU.{u} :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable SlabQuotientU.{u}

/-- **The proper quotient surjection `p : Q × [0, 1] ⟶ Y`** collapsing only the closed convex slab
`A = {1/3 ≤ q₀ ≤ 2/3, t = 0}` to a single point `y`. -/
def slabQuotientMap : C(TotalSpaceU.{u}, SlabQuotientU.{u}) :=
  ⟨fun x ↦ ⟨slabRawMap.{u} x, ⟨x, rfl⟩⟩, continuous_slabRawMap.{u}.subtype_mk _⟩

theorem surjective_slabQuotientMap : Function.Surjective slabQuotientMap.{u} := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

theorem isProperMap_slabQuotientMap : IsProperMap slabQuotientMap.{u} :=
  slabQuotientMap.{u}.continuous.isProperMap

/-- The canonical center point `(fun _ ↦ 1/2, 0)` of the collapsed slab `A`. -/
def slabCenter : TotalSpaceU.{u} :=
  (ULift.up (fun _ ↦ (⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩⟩ : unitInterval)), ULift.up 0)

theorem slabCenter_mem_slabSet : slabCenter.{u} ∈ slabSet.{u} := by
  refine ⟨?_, ?_, rfl⟩ <;> norm_num [slabCenter]

/-- The distinguished point `y ∈ Y` onto which the slab `A` is collapsed. -/
def slabPoint : SlabQuotientU.{u} := slabQuotientMap.{u} slabCenter.{u}

/-- The lifted distinguished point `y ∈ ULift Y`. -/
abbrev slabPointU : ULift.{u + 1} SlabQuotientU.{u} := ULift.up slabPoint.{u}

theorem slabPoint_val :
    slabPoint.{u}.1 = ULift.up ((0 : ℝ), (0 : ℝ), fun _ : ℕ ↦ (0 : ℝ)) := by
  have hw : slabWeight slabCenter.{u}.1.down slabCenter.{u}.2.down = 0 :=
    (slabWeight_eq_zero_iff slabCenter.{u}).2 slabCenter_mem_slabSet.{u}
  change slabRawMap.{u} slabCenter.{u} = _
  unfold slabRawMap
  simp only [hw, zero_mul]
  rfl

/-- The fiber of `slabQuotientMap` over `slabPoint` is precisely `slabSet`. -/
theorem slabQuotientMap_eq_slabPoint_iff (x : TotalSpaceU.{u}) :
    slabQuotientMap.{u} x = slabPoint.{u} ↔ x ∈ slabSet.{u} := by
  constructor
  · intro h
    have hval := congrArg (fun z : SlabQuotientU.{u} ↦ z.1.down.1) h
    rw [slabPoint_val] at hval
    exact (slabWeight_eq_zero_iff x).1 hval
  · intro hx
    have hw : slabWeight x.1.down x.2.down = 0 := (slabWeight_eq_zero_iff x).2 hx
    have ht : (x.2.down : ℝ) = 0 := congrArg Subtype.val hx.2.2
    apply Subtype.ext
    rw [slabPoint_val]
    change slabRawMap.{u} x = _
    unfold slabRawMap
    simp [hw, ht]

/-- Away from `slabSet`, `slabQuotientMap` is injective (every fiber over `y' ≠ y` is a
singleton). -/
theorem slabQuotientMap_inj_of_notMem_slabSet {x₁ x₂ : TotalSpaceU.{u}}
    (hx₁ : x₁ ∉ slabSet.{u}) (heq : slabQuotientMap.{u} x₁ = slabQuotientMap.{u} x₂) :
    x₁ = x₂ := by
  have hw_pos : slabWeight x₁.1.down x₁.2.down ≠ 0 :=
    fun h ↦ hx₁ ((slabWeight_eq_zero_iff x₁).1 h)
  have h1 : slabWeight x₁.1.down x₁.2.down = slabWeight x₂.1.down x₂.2.down :=
    congrArg (fun z : SlabQuotientU.{u} ↦ z.1.down.1) heq
  have h2 : (x₁.2.down : ℝ) = (x₂.2.down : ℝ) :=
    congrArg (fun z : SlabQuotientU.{u} ↦ z.1.down.2.1) heq
  have h3 : ∀ n : ℕ,
      slabWeight x₁.1.down x₁.2.down * (x₁.1.down n : ℝ) =
      slabWeight x₂.1.down x₂.2.down * (x₂.1.down n : ℝ) :=
    fun n ↦ congrFun (congrArg (fun z : SlabQuotientU.{u} ↦ z.1.down.2.2) heq) n
  apply Prod.ext
  · apply ULift.ext
    funext n
    apply Subtype.ext
    have hn := h3 n
    rw [← h1] at hn
    exact mul_left_cancel₀ hw_pos hn
  · exact ULift.ext (Subtype.ext h2)

/-- The collapsed fiber `slabSet = p⁻¹({y})` as a type in `Type u`. -/
abbrev SlabFiberU : Type u := {x : TotalSpaceU.{u} // x ∈ slabSet.{u}}

/-- The closed inclusion `A ↪ Q × [0, 1]` of the collapsed slab fiber. -/
def slabFiberIncl : C(SlabFiberU.{u}, TotalSpaceU.{u}) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem isClosedEmbedding_slabFiberIncl : IsClosedEmbedding slabFiberIncl.{u} :=
  isClosed_slabSet.{u}.isClosedEmbedding_subtypeVal

instance : CompactSpace SlabFiberU.{u} :=
  isCompact_iff_compactSpace.1 isClosed_slabSet.{u}.isCompact

theorem range_slabFiberIncl :
    Set.range slabFiberIncl.{u} = slabQuotientMap.{u} ⁻¹' {slabPoint.{u}} := by
  ext x
  simp [slabFiberIncl, slabQuotientMap_eq_slabPoint_iff]

/-- The collapsed slab fiber `A` is contractible (by straight-line contraction to `slabCenter`). -/
instance contractibleSpace_slabFiber : ContractibleSpace SlabFiberU.{u} := by
  refine (contractible_iff_id_nullhomotopic SlabFiberU.{u}).2 ?_
  let c : SlabFiberU.{u} := ⟨slabCenter.{u}, slabCenter_mem_slabSet.{u}⟩
  refine ⟨c, ⟨{
    toFun := fun p ↦
      ⟨(ULift.up fun n ↦
          ⟨(1 - (p.1 : ℝ)) * (p.2.1.1.down n : ℝ) + (p.1 : ℝ) * (1 / 2 : ℝ), by
            have hs0 : (0 : ℝ) ≤ (p.1 : ℝ) := p.1.2.1
            have hs1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
            have hq0 : (0 : ℝ) ≤ (p.2.1.1.down n : ℝ) := (p.2.1.1.down n).2.1
            have hq1 : (p.2.1.1.down n : ℝ) ≤ 1 := (p.2.1.1.down n).2.2
            constructor <;> nlinarith⟩,
        ULift.up 0), by
        refine ⟨?_, ?_, rfl⟩
        · have hs0 : (0 : ℝ) ≤ (p.1 : ℝ) := p.1.2.1
          have hs1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
          have hq0 : (1 / 3 : ℝ) ≤ (p.2.1.1.down 0 : ℝ) := p.2.2.1
          nlinarith
        · have hs0 : (0 : ℝ) ≤ (p.1 : ℝ) := p.1.2.1
          have hs1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
          have hq1 : (p.2.1.1.down 0 : ℝ) ≤ (2 / 3 : ℝ) := p.2.2.2.1
          nlinarith⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have hcoord : ∀ n : ℕ, Continuous (fun p : unitInterval × SlabFiberU.{u} ↦
          (⟨(1 - (p.1 : ℝ)) * (p.2.1.1.down n : ℝ) + (p.1 : ℝ) * (1 / 2 : ℝ), by
            have hs0 : (0 : ℝ) ≤ (p.1 : ℝ) := p.1.2.1
            have hs1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
            have hq0 : (0 : ℝ) ≤ (p.2.1.1.down n : ℝ) := (p.2.1.1.down n).2.1
            have hq1 : (p.2.1.1.down n : ℝ) ≤ 1 := (p.2.1.1.down n).2.2
            constructor <;> nlinarith⟩ : unitInterval)) := fun n ↦ by
        refine Continuous.subtype_mk ?_ _
        have hs : Continuous (fun p : unitInterval × SlabFiberU.{u} ↦ (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hqn : Continuous (fun p : unitInterval × SlabFiberU.{u} ↦ (p.2.1.1.down n : ℝ)) :=
          continuous_subtype_val.comp ((continuous_apply n).comp
            (continuous_uliftDown.comp (continuous_fst.comp (continuous_subtype_val.comp
              continuous_snd))))
        exact ((continuous_const.sub hs).mul hqn).add (hs.mul continuous_const)
      exact (continuous_uliftUp.comp (continuous_pi hcoord)).prodMk continuous_const
    map_zero_left := fun x ↦ by
      apply Subtype.ext
      apply Prod.ext
      · apply ULift.ext; funext n; apply Subtype.ext
        change (1 - (0 : ℝ)) * (x.1.1.down n : ℝ) + (0 : ℝ) * (1 / 2 : ℝ) = (x.1.1.down n : ℝ)
        ring
      · exact ULift.ext x.2.2.2.symm
    map_one_left := fun x ↦ by
      apply Subtype.ext
      apply Prod.ext
      · apply ULift.ext; funext n; apply Subtype.ext
        change (1 - (1 : ℝ)) * (x.1.1.down n : ℝ) + (1 : ℝ) * (1 / 2 : ℝ) = (1 / 2 : ℝ)
        ring
      · rfl }⟩⟩

/-- **Every fiber of `slabQuotientMap` is contractible**: over `slabPoint` it is homeomorphic to
the convex slab `SlabFiberU`, and over every `y ≠ slabPoint` it is a singleton. -/
theorem contractibleSpace_slabQuotientMap_preimage (y : SlabQuotientU.{u}) :
    ContractibleSpace (slabQuotientMap.{u} ⁻¹' {y} : Set TotalSpaceU.{u}) := by
  by_cases hy : y = slabPoint.{u}
  · subst hy
    let e : (slabQuotientMap.{u} ⁻¹' {slabPoint.{u}} : Set TotalSpaceU.{u}) ≃ₜ SlabFiberU.{u} :=
      { toFun := fun x ↦ ⟨x.1, (slabQuotientMap_eq_slabPoint_iff x.1).1 x.2⟩
        invFun := fun x ↦ ⟨x.1, (slabQuotientMap_eq_slabPoint_iff x.1).2 x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    exact e.contractibleSpace_iff.2 (contractibleSpace_slabFiber.{u})
  · obtain ⟨x₀, hx₀⟩ := surjective_slabQuotientMap.{u} y
    have hx₀_not : x₀ ∉ slabSet.{u} := fun h ↦
      hy (hx₀.symm.trans ((slabQuotientMap_eq_slabPoint_iff x₀).2 h))
    have : Unique (slabQuotientMap.{u} ⁻¹' {y} : Set TotalSpaceU.{u}) :=
      { default := ⟨x₀, hx₀⟩
        uniq := fun ⟨x, hx⟩ ↦ Subtype.ext
          (slabQuotientMap_inj_of_notMem_slabSet hx₀_not (hx₀.trans hx.symm)).symm }
    infer_instance

/-- Every fiber of `slabQuotientMap` has trivial sheaf shape (`HasTrivialSheafShape`). -/
theorem hasTrivialSheafShape_slabQuotientMap_preimage (y : SlabQuotientU.{u}) :
    HasTrivialSheafShape (ULift.{u + 1} (slabQuotientMap.{u} ⁻¹' {y} : Set TotalSpaceU.{u})) := by
  have : CompactSpace (slabQuotientMap.{u} ⁻¹' {y} : Set TotalSpaceU.{u}) :=
    isCompact_iff_compactSpace.1 (isProperMap_slabQuotientMap.{u}.isCompact_preimage
      isCompact_singleton)
  have : ContractibleSpace (slabQuotientMap.{u} ⁻¹' {y} : Set TotalSpaceU.{u}) :=
    contractibleSpace_slabQuotientMap_preimage y
  refine CellLikeWarningBridge.hasTrivialSheafShape_of_forall_nullHomotopic fun K _ f ↦ ?_
  obtain ⟨p, hp⟩ := id_nullhomotopic
    (slabQuotientMap.{u} ⁻¹' {y} : Set TotalSpaceU.{u})
  exact ⟨f p, by simpa using (ContinuousMap.Homotopic.refl f).comp hp⟩

/-- The collapsed slab fiber `SlabFiberU` has trivial sheaf shape. -/
theorem hasTrivialSheafShape_slabFiber :
    HasTrivialSheafShape (ULift.{u + 1} SlabFiberU.{u}) := by
  refine CellLikeWarningBridge.hasTrivialSheafShape_of_forall_nullHomotopic fun K _ f ↦ ?_
  obtain ⟨p, hp⟩ := id_nullhomotopic SlabFiberU.{u}
  exact ⟨f p, by simpa using (ContinuousMap.Homotopic.refl f).comp hp⟩

/-- Away from `slabPoint`, `slabQuotientMap` restricts to a homeomorphism between open complements.
-/
def slabOpenComplHomeomorph :
    ({x : TotalSpaceU.{u} // slabQuotientMap.{u} x ≠ slabPoint.{u}} : Type u) ≃ₜ
      ({y : SlabQuotientU.{u} // y ≠ slabPoint.{u}} : Type u) := by
  let f : {x : TotalSpaceU.{u} // slabQuotientMap.{u} x ≠ slabPoint.{u}} →
      {y : SlabQuotientU.{u} // y ≠ slabPoint.{u}} :=
    fun x ↦ ⟨slabQuotientMap.{u} x.1, x.2⟩
  have hf_cont : Continuous f :=
    (slabQuotientMap.{u}.continuous.comp continuous_subtype_val).subtype_mk _
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ h
      apply Subtype.ext
      have hx₁ : x₁.1 ∉ slabSet.{u} := fun hm ↦
        x₁.2 ((slabQuotientMap_eq_slabPoint_iff x₁.1).2 hm)
      exact slabQuotientMap_inj_of_notMem_slabSet hx₁ (congrArg Subtype.val h)
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := surjective_slabQuotientMap.{u} y
      exact ⟨⟨x, hy⟩, rfl⟩
  have hf_closed : IsClosedMap f := by
    intro C hC
    rw [isClosed_induced_iff] at hC ⊢
    obtain ⟨F, hF, rfl⟩ := hC
    refine ⟨slabQuotientMap.{u} '' F, isProperMap_slabQuotientMap.{u}.isClosedMap F hF, ?_⟩
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨x, hxF, rfl⟩
      exact ⟨⟨x, hy⟩, hxF, rfl⟩
    · rintro ⟨⟨x, hx⟩, hxF, hxy⟩
      exact ⟨x, hxF, congrArg Subtype.val hxy⟩
  let e := Equiv.ofBijective f hf_bij
  refine { toEquiv := e, continuous_toFun := hf_cont, continuous_invFun := ?_ }
  rw [continuous_iff_isClosed]
  intro C hC
  have hpre : e.symm ⁻¹' C = f '' C := by
    ext y
    constructor
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      change e.symm (e x) ∈ C
      rwa [e.symm_apply_apply]
  change IsClosed (e.symm ⁻¹' C)
  rw [hpre]
  exact hf_closed C hC

@[simp]
theorem slabOpenComplHomeomorph_apply
    (x : {x : TotalSpaceU.{u} // slabQuotientMap.{u} x ≠ slabPoint.{u}}) :
    (slabOpenComplHomeomorph.{u} x).1 = slabQuotientMap.{u} x.1 := by
  unfold slabOpenComplHomeomorph
  rfl

/-! ### Section 2: Two distinct path components in the stalk `K = (p_* G)_y` -/

/-- The lifted quotient map `pU : ULift (Q × [0, 1]) ⟶ ULift Y`. -/
abbrev slabQuotientMapU :
    C(ULift.{u + 1} TotalSpaceU.{u}, ULift.{u + 1} SlabQuotientU.{u}) :=
  uliftContinuousMap.{u, u + 1} slabQuotientMap.{u}

/-- The lifted fiber inclusion `jA : ULift A ↪ ULift (Q × [0, 1])`. -/
abbrev slabFiberInclU :
    C(ULift.{u + 1} SlabFiberU.{u}, ULift.{u + 1} TotalSpaceU.{u}) :=
  uliftContinuousMap.{u, u + 1} slabFiberIncl.{u}

/-- The open half-space `{q₀ < 3/4}` in `ULift (Q × [0, 1])`. -/
private def leftHalfOpen : Opens (ULift.{u + 1} TotalSpaceU.{u}) :=
  ⟨Set.ofPred fun p ↦ (p.down.1.down 0 : ℝ) < (3 / 4 : ℝ),
    isOpen_lt (continuous_subtype_val.comp ((continuous_apply 0).comp
      (continuous_uliftDown.comp (continuous_fst.comp continuous_uliftDown)))) continuous_const⟩

/-- The open half-space `{q₀ > 1/4}` in `ULift (Q × [0, 1])`. -/
private def rightHalfOpen : Opens (ULift.{u + 1} TotalSpaceU.{u}) :=
  ⟨Set.ofPred fun p ↦ (1 / 4 : ℝ) < (p.down.1.down 0 : ℝ),
    isOpen_lt continuous_const (continuous_subtype_val.comp ((continuous_apply 0).comp
      (continuous_uliftDown.comp (continuous_fst.comp continuous_uliftDown))))⟩

/-- Helper: `counterexampleSheaf` has a `0`-simplex over any single-coordinate box
`{p | p.down.1.down 0 ∈ J.set}` for any `J : BasicUnitInterval`. -/
private theorem nonempty_sheafSections_counterexampleSheaf_coordZeroBox
    (J : BasicUnitInterval) :
    Nonempty ((sheafSections counterexampleSheaf.{u}
      ⟨Set.ofPred fun p : ULift.{u + 1} TotalSpaceU.{u} ↦ p.down.1.down 0 ∈ J.set,
        J.isOpen.preimage ((continuous_apply 0).comp (continuous_uliftDown.comp
          (continuous_fst.comp continuous_uliftDown)))⟩) _⦋0⦌) := by
  let U : Opens (ULift.{u + 1} TotalSpaceU.{u}) :=
    ⟨Set.ofPred fun p : ULift.{u + 1} TotalSpaceU.{u} ↦ p.down.1.down 0 ∈ J.set,
      J.isOpen.preimage ((continuous_apply 0).comp (continuous_uliftDown.comp
        (continuous_fst.comp continuous_uliftDown)))⟩
  let emptyBdry : (∂Δ[0] : SSet.{u}) ⟶ sheafSections counterexampleSheaf.{u} U :=
    (SSet.boundary_zero.{u} ▸ SSet.Subcomplex.isInitialBot :
      IsInitial ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).to _
  obtain ⟨h, -⟩ := exists_counterexampleSheaf_boundary_filler_of_factors 0 U (fun n gn ↦ by
    have hfac : (simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫
        (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U)).app (op ⦋0⦌) (ULift.up n) =
        sheafValue (stageSheaf.{u} n)
          (preimageOpens (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n)) U) := by
      rw [← Category.assoc, counterexampleLimitCone_base]
      change (sheafEvaluation spaces.{u} U).app (op ⦋0⦌)
        ((sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}).map
          (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (stagePushforward.{u} n)) = _
      rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
      change (sheafEvaluation spaces.{u} U).app (op ⦋0⦌) (stagePushforward.{u} n) = _
      rw [sheafEvaluation_app_vertex]
      change sheafValue (stagePushforward.{u} n) U = _
      rw [stagePushforward, sheafValue_sheafDirectImage]
    have hM : 1 ≤ n + 1 := Nat.succ_pos n
    let Jvec : Fin 1 → BasicUnitInterval := fun _ ↦ J
    have hpre : preimageOpens (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n)) U =
        liftedCubeOpenBox.{u} hM Jvec := by
      ext x
      change x ∈ preimageOpens (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n)) U ↔
        x ∈ liftedCubeOpenBox.{u} hM Jvec
      rw [mem_liftedCubeOpenBox_iff]
      change ((if h : (0 : ℕ) < n + 1 then x.down.down ⟨0, h⟩ else 0) ∈ J.set) ↔
        ∀ i : Fin 1, x.down.down (Fin.castLE hM i) ∈ J.set
      simp only [Nat.succ_pos n, ↓reduceDIte]
      constructor
      · intro hx i
        fin_cases i
        exact hx
      · intro hx
        exact hx 0
    have hsecEq : (spaces.vertexEquiv
        ((simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫
          (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U)).app (op ⦋0⦌) (ULift.up
            n))).obj =
        sheafSections (stageSheaf.{u} n) (liftedCubeOpenBox.{u} hM Jvec) := by
      rw [hfac, hpre]
    obtain ⟨h', hh'⟩ := exists_stageSheaf_box_filler hM (le_refl 1) Jvec (gn ≫ eqToHom hsecEq)
    refine ⟨h' ≫ eqToHom hsecEq.symm, ?_⟩
    calc (SSet.boundary 0).ι ≫ h' ≫ eqToHom hsecEq.symm
        = ((SSet.boundary 0).ι ≫ h') ≫ eqToHom hsecEq.symm := (Category.assoc _ _ _).symm
      _ = (gn ≫ eqToHom hsecEq) ≫ eqToHom hsecEq.symm := by rw [hh']
      _ = gn := by rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]) emptyBdry
  exact ⟨SSet.yonedaEquiv h⟩

private theorem nonempty_sheafSections_counterexampleSheaf_leftHalfOpen :
    Nonempty ((sheafSections counterexampleSheaf.{u} leftHalfOpen.{u}) _⦋0⦌) :=
  nonempty_sheafSections_counterexampleSheaf_coordZeroBox
    (.left (3 / 4 : ℝ) (by norm_num) (by norm_num))

private theorem nonempty_sheafSections_counterexampleSheaf_rightHalfOpen :
    Nonempty ((sheafSections counterexampleSheaf.{u} rightHalfOpen.{u}) _⦋0⦌) :=
  nonempty_sheafSections_counterexampleSheaf_coordZeroBox
    (.right (1 / 4 : ℝ) (by norm_num) (by norm_num))

/-- Binary-union gluing on `π₀` for any sheaf of spaces `F`: if two components over `U` and `V`
agree in `π₀` on `U ⊓ V`, then there exists a component over `U ⊔ V`. -/
private theorem exists_π₀_sup_of_eq_inf {Z : Type (u + 1)} [TopologicalSpace Z]
    (F : (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) _⦋0⦌) (U V : Opens Z)
    (a : π₀ (sheafSections F U)) (b : π₀ (sheafSections F V))
    (h : mapπ₀ (sheafSectionsRestriction F (inf_le_left : U ⊓ V ≤ U)) a =
      mapπ₀ (sheafSectionsRestriction F (inf_le_right : U ⊓ V ≤ V)) b) :
    Nonempty (π₀ (sheafSections F (U ⊔ V))) := by
  let sq := posetSquare (w := U ⊔ V) (u := U) (v := V) (t := U ⊓ V)
    le_sup_left le_sup_right inf_le_left inf_le_right
  let cov : Set (Opens Z) := {W | W ≤ U ∨ W ≤ V}
  have hS : IsCoveringSieve (U ⊔ V) cov := by
    refine ⟨fun W W' hle hW ↦ hW.imp hle.trans hle.trans,
      fun W hW ↦ hW.elim (fun h ↦ h.trans le_sup_left) (fun h ↦ h.trans le_sup_right),
      fun z hz ↦ ?_⟩
    rw [Set.mem_iUnion₂]
    exact hz.elim (fun hU ↦ ⟨U, .inl le_rfl, hU⟩) (fun hV ↦ ⟨V, .inr le_rfl, hV⟩)
  have hpb : IsPullbackSquare (sq ≫ sheafDiagram F) :=
    (isLimitDiagram_posetCone_union_iff_isPullbackSquare (· ∈ cov) (sheafDiagram F)
      le_sup_left le_sup_right inf_le_left inf_le_right
      (fun W hWU hWV ↦ le_inf hWU hWV) fun _ _ ↦ Iff.rfl).1
        (isSheaf_sheafDiagram F (U ⊔ V) _ hS)
  have hSide {a' b' : Opens Z} (hab : b' ≤ a') (m : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1])
      (hm : m ≫ sq = SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE hab).op).edge) :
      SSet.yonedaEquiv.symm (sheafRestriction F hab).edge = m ≫ (sq ≫ sheafDiagram F) :=
    ((SSet.yonedaEquiv_symm_comp (nerve.edgeMk (homOfLE hab).op).edge (sheafDiagram F)).symm.trans
      (congrArg (· ≫ sheafDiagram F) hm.symm)).trans (Category.assoc _ _ _)
  have hSide_xa : SSet.yonedaEquiv.symm (sheafRestriction F (le_sup_left : U ≤ U ⊔ V)).edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ (sq ≫ sheafDiagram F) :=
    hSide le_sup_left _
      (SSet.yonedaEquiv.injective (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
  have hSide_xb : SSet.yonedaEquiv.symm (sheafRestriction F (le_sup_right : V ≤ U ⊔ V)).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (sq ≫ sheafDiagram F) :=
    hSide le_sup_right _
      (SSet.yonedaEquiv.injective (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
  have hSide_ac : SSet.yonedaEquiv.symm (sheafRestriction F (inf_le_left : U ⊓ V ≤ U)).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (sq ≫ sheafDiagram F) :=
    hSide inf_le_left _
      (SSet.yonedaEquiv.injective (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
  have hSide_bc : SSet.yonedaEquiv.symm (sheafRestriction F (inf_le_right : U ⊓ V ≤ V)).edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ (sq ≫ sheafDiagram F) :=
    hSide inf_le_right _
      (SSet.yonedaEquiv.injective (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
  obtain ⟨m, -, -⟩ := hpb.exists_π₀_spaces hSide_xa hSide_xb hSide_ac hSide_bc a b h
  exact ⟨m⟩

/-- The direct image `H := p_* G` in `Shv(ULift Y)`. -/
abbrev pushforwardCounterexampleSheaf :
    (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  (sheafDirectImage slabQuotientMapU.{u} spaces.{u}).app (op ⦋0⦌) counterexampleSheaf.{u}

/-- The direct image `H = p_* G` is hypercomplete. -/
theorem mem_hypercompletion_pushforwardCounterexampleSheaf :
    pushforwardCounterexampleSheaf.{u} ∈
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
        SSet.{u + 1})).obj (op ⦋0⦌) :=
  mem_hypercompletion_sheafDirectImage slabQuotientMapU.{u} mem_hypercompletion_counterexampleSheaf.{u}

/-- Extract an inequality `V ≤ U` from an edge in the nerve of the opposite of a partial order. -/
private theorem le_of_nerve_op_edge {P : Type*} [PartialOrder P] {U V : P}
    (e : Edge (posetOpVertex U) (posetOpVertex V)) : V ≤ U := by
  have hsrc : e.edge.obj 0 = op U := congrArg (fun z : ComposableArrows Pᵒᵖ 0 ↦ z.obj 0) e.src_eq
  have htgt : e.edge.obj 1 = op V := congrArg (fun z : ComposableArrows Pᵒᵖ 0 ↦ z.obj 0) e.tgt_eq
  have hle : (e.edge.obj 1).unop ≤ (e.edge.obj 0).unop := leOfHom (e.edge.map' 0 1).unop
  rw [hsrc, htgt] at hle
  exact hle

/-- The homotopy category of the nerve of `Pᵒᵖ` for any nonempty downward-directed partial order
`P` is filtered. -/
private theorem isFiltered_nerve_op_homotopyCategory {P : Type*} [PartialOrder P]
    (hNonempty : Nonempty P) (hInf : ∀ x y : P, ∃ w : P, w ≤ x ∧ w ≤ y) :
    CategoryTheory.IsFiltered (nerve Pᵒᵖ).HomotopyCategory := by
  refine CategoryTheory.IsFiltered.mk (toIsFilteredOrEmpty := ⟨?_, ?_⟩) (nonempty := ?_)
  · intro x y
    induction x using HomotopyCategory.rec with | mk x => ?_
    induction y using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨Uop, rfl⟩ := nerveVertex_surjective x
    obtain ⟨Vop, rfl⟩ := nerveVertex_surjective y
    obtain ⟨W, hWU, hWV⟩ := hInf Uop.unop Vop.unop
    exact ⟨HomotopyCategory.mk (posetOpVertex W),
      homMk (nerve.edgeMk (homOfLE hWU : W ⟶ Uop.unop).op),
      homMk (nerve.edgeMk (homOfLE hWV : W ⟶ Vop.unop).op),
      trivial⟩
  · intro x y f g
    refine ⟨y, 𝟙 y, ?_⟩
    rw [Category.comp_id, Category.comp_id]
    induction x using HomotopyCategory.rec with | mk x => ?_
    induction y using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨e₁, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    obtain ⟨e₂, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    have heq_e : e₁ = e₂ := Edge.ext (ComposableArrows.ext₁
      (congrArg (fun z : ComposableArrows Pᵒᵖ 0 ↦ z.obj 0) (e₁.src_eq.trans e₂.src_eq.symm))
      (congrArg (fun z : ComposableArrows Pᵒᵖ 0 ↦ z.obj 0) (e₁.tgt_eq.trans e₂.tgt_eq.symm))
      (Subsingleton.elim _ _))
    rw [heq_e]
  · obtain ⟨p₀⟩ := hNonempty
    exact ⟨HomotopyCategory.mk (posetOpVertex p₀)⟩

/-- Two edges in `nerve Pᵒᵖ` between the same `posetOpVertex` endpoints are equal. -/
private theorem eq_nerve_edgeMk_of_posetOpVertex {P : Type*} [PartialOrder P] {U V : P}
    (e : Edge (posetOpVertex U) (posetOpVertex V)) (hV : V ≤ U) :
    e = nerve.edgeMk (homOfLE hV : V ⟶ U).op :=
  Edge.ext (ComposableArrows.ext₁
    (congrArg (fun z : ComposableArrows Pᵒᵖ 0 ↦ z.obj 0) e.src_eq)
    (congrArg (fun z : ComposableArrows Pᵒᵖ 0 ↦ z.obj 0) e.tgt_eq)
    (Subsingleton.elim _ _))

/-- Functoriality of `mapπ₀ (sheafSectionsRestriction F _)` under inclusion composition. -/
private theorem mapπ₀_sheafSectionsRestriction_comp {Z : Type (u + 1)} [TopologicalSpace Z]
    (F : (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {A B C : Opens Z} (h1 : A ≤ B) (h2 : B ≤ C) (c : (sheafSections F C).π₀) :
    mapπ₀ (sheafSectionsRestriction F h1) (mapπ₀ (sheafSectionsRestriction F h2) c) =
      mapπ₀ (sheafSectionsRestriction F (h1.trans h2)) c := by
  have h := spacesπ₀_map_homMk (sheafRestriction F (h1.trans h2)) c
  have h1' := spacesπ₀_map_homMk (sheafRestriction F h1)
  have h2' := spacesπ₀_map_homMk (sheafRestriction F h2) c
  have hcomp : homMk (sheafRestriction F h2) ≫ homMk (sheafRestriction F h1) =
      homMk (sheafRestriction F (h1.trans h2)) := by
    have hn : homMk (nerve.edgeMk (homOfLE h2).op) ≫ homMk (nerve.edgeMk (homOfLE h1).op) =
        homMk (nerve.edgeMk (homOfLE (h1.trans h2)).op) := by
      let τ : (nerve (Opens Z)ᵒᵖ : SSet.{u + 1}) _⦋2⦌ :=
        ComposableArrows.mk₂ (homOfLE h2).op (homOfLE h1).op
      have h2s : (nerve _).δ (2 : Fin 3) τ = (nerve.edgeMk (homOfLE h2).op).edge :=
        ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      have h0s : (nerve _).δ (0 : Fin 3) τ = (nerve.edgeMk (homOfLE h1).op).edge :=
        ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      have h1s : (nerve _).δ (1 : Fin 3) τ = (nerve.edgeMk (homOfLE (h1.trans h2)).op).edge :=
        ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      exact HomotopyCategory.homMk_comp_homMk
        { simplex := τ, d₂ := h2s, d₀ := h0s, d₁ := h1s }
    have hmap := congrArg (mapHomotopyCategory (sheafDiagram F)).map hn
    rw [Functor.map_comp] at hmap
    exact (congrArg₂ (· ≫ ·) (mapHomotopyCategory_map_homMk _ _)
        (mapHomotopyCategory_map_homMk _ _)).symm.trans
      (hmap.trans (mapHomotopyCategory_map_homMk _ _))
  have hpi : spacesπ₀.map (homMk (sheafRestriction F h1))
      (spacesπ₀.map (homMk (sheafRestriction F h2)) c) =
      spacesπ₀.map (homMk (sheafRestriction F h2) ≫ homMk (sheafRestriction F h1)) c :=
    (ConcreteCategory.congr_hom (spacesπ₀.map_comp (homMk (sheafRestriction F h2))
      (homMk (sheafRestriction F h1))) c).symm
  exact (h1' _).symm.trans
    ((congrArg (spacesπ₀.map (homMk (sheafRestriction F h1))) h2'.symm).trans
      (hpi.trans ((ConcreteCategory.congr_hom (congrArg spacesπ₀.map hcomp) c).trans h)))

/-- Identify the `π₀`-action of a stalk diagram `D = openNhdsNerve y ≫ sheafDiagram H` on an edge
of `openNhdsNerve y` with `mapπ₀ (sheafSectionsRestriction H hV)`. -/
private theorem stalkConeDiagram_map_eq_sheafSectionsRestriction {Y : Type (u + 1)}
    [TopologicalSpace Y] (H : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) (y : Y)
    {D : (nerve {V : Opens Y // y ∈ V}ᵒᵖ : SSet.{u + 1}) ⟶ spaces.{u}}
    (hD_base : D = openNhdsNerve y ≫ sheafDiagram H)
    {V V₀ : {V : Opens Y // y ∈ V}}
    (hobjV : D.app (op ⦋0⦌) (posetOpVertex V) = sheafValue H V.1)
    (hobjV₀ : D.app (op ⦋0⦌) (posetOpVertex V₀) = sheafValue H V₀.1)
    (e : Edge (posetOpVertex V) (posetOpVertex V₀)) (hV : V₀.1 ≤ V.1)
    (c : (sheafSections H V.1).π₀) :
    spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk hobjV₀))
        ((mapHomotopyCategory D ⋙ spacesπ₀).map (homMk e)
          (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk hobjV.symm)) c)) =
      mapπ₀ (sheafSectionsRestriction H hV) c := by
  have he_eq : e = nerve.edgeMk (homOfLE hV : V₀ ⟶ V).op :=
    eq_nerve_edgeMk_of_posetOpVertex e hV
  subst he_eq
  have hcomp :
      eqToHom (congrArg HomotopyCategory.mk hobjV.symm) ≫
        (mapHomotopyCategory D).map
          (homMk (nerve.edgeMk (homOfLE hV : V₀ ⟶ V).op)) ≫
        eqToHom (congrArg HomotopyCategory.mk hobjV₀) =
      homMk (sheafRestriction H hV) := by
    have hedge : ((nerve.edgeMk (homOfLE hV : V₀ ⟶ V).op).map D).edge =
        (sheafRestriction H hV).edge :=
      (congrArg (fun k : (nerve {V : Opens Y // y ∈ V}ᵒᵖ : SSet.{u + 1}) ⟶ spaces.{u} ↦
          k.app (op ⦋1⦌) (nerve.edgeMk (homOfLE hV : V₀ ⟶ V).op).edge) hD_base).trans
        (congrArg ((sheafDiagram H).app (op ⦋1⦌))
          (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
    have hof := LeanFormalizations.Quasicategories.homMk_ofEq
      ((nerve.edgeMk (homOfLE hV : V₀ ⟶ V).op).map D) hobjV hobjV₀
    have hofEq : ((nerve.edgeMk (homOfLE hV : V₀ ⟶ V).op).map D).ofEq
        hobjV hobjV₀ = sheafRestriction H hV := Edge.ext hedge
    rw [hofEq] at hof
    have hof' : eqToHom (congrArg HomotopyCategory.mk hobjV.symm) ≫
        homMk ((nerve.edgeMk (homOfLE hV : V₀ ⟶ V).op).map D) ≫
        eqToHom (congrArg HomotopyCategory.mk hobjV₀) =
        homMk (sheafRestriction H hV) :=
      (congrArg (eqToHom (congrArg HomotopyCategory.mk hobjV.symm) ≫ ·) hof.symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ homMk (sheafRestriction H hV))
            ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.id_comp _)))
    exact (congrArg (fun m ↦ eqToHom (congrArg HomotopyCategory.mk hobjV.symm) ≫ m ≫
        eqToHom (congrArg HomotopyCategory.mk hobjV₀))
      (mapHomotopyCategory_map_homMk D (nerve.edgeMk (homOfLE hV : V₀ ⟶ V).op))).trans hof'
  have hpi1 := ConcreteCategory.congr_hom (spacesπ₀.map_comp
    ((mapHomotopyCategory D).map (homMk (nerve.edgeMk (homOfLE hV : V₀ ⟶ V).op)))
    (eqToHom (congrArg HomotopyCategory.mk hobjV₀)))
    (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk hobjV.symm)) c)
  have hpi2 := ConcreteCategory.congr_hom (spacesπ₀.map_comp
    (eqToHom (congrArg HomotopyCategory.mk hobjV.symm))
    ((mapHomotopyCategory D).map (homMk (nerve.edgeMk (homOfLE hV : V₀ ⟶ V).op)) ≫
      eqToHom (congrArg HomotopyCategory.mk hobjV₀))) c
  exact hpi1.symm.trans (hpi2.symm.trans
    ((ConcreteCategory.congr_hom (congrArg spacesπ₀.map hcomp) c).trans
      (spacesπ₀_map_homMk (sheafRestriction H hV) c)))

/-- Generic filtered-colimit shrinking lemma for `π₀` of a sheaf stalk at a point `y`: given
sections over two open neighborhoods `V_L`, `V_R` of `y`, their germs in `π₀(H_y)` are equal only
if their restrictions already agree in `π₀(H(V₀))` on some smaller open neighborhood `V₀ ∋ y`. -/
private theorem exists_stalk_germs_with_shrinking {Y : Type (u + 1)} [TopologicalSpace Y]
    [Small.{u} Y]
    (H : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) (y : Y)
    {V_L V_R : Opens Y} (hy_VL : y ∈ V_L) (hy_VR : y ∈ V_R)
    (cL : π₀ (sheafSections H V_L)) (cR : π₀ (sheafSections H V_R)) :
    ∃ c₁ c₂ : spacesπ₀.obj (HomotopyCategory.mk ((pointOfSpace y).inverseImage.app (op ⦋0⦌) H)),
      c₁ = c₂ →
        ∃ (V₀ : Opens Y), y ∈ V₀ ∧ ∃ (hL : V₀ ≤ V_L) (hR : V₀ ≤ V_R),
          mapπ₀ (sheafSectionsRestriction H hL) cL =
            mapπ₀ (sheafSectionsRestriction H hR) cR := by
  let K : SSet.{u + 1} := nerve {V : Opens Y // y ∈ V}ᵒᵖ
  obtain ⟨Q, hQ, hQedge⟩ := exists_isStalkTransformation_pointOfSpace (Edge.id H) y
  let qH : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := ι₀ ≫ Q
  have hqH_col : IsColimitDiagram qH := hQ.2
  have hqH_base : colimitConeDiagram qH = openNhdsNerve y ≫ sheafDiagram H := hQ.base_zero
  have hqH_apex : colimitConeApex qH = (pointOfSpace y).inverseImage.app (op ⦋0⦌) H := by
    have hsrc := congrArg (fun f : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} ↦
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) hQedge
    have hLHS : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
        transformationEdge Q (simplicialRightConeVertex K)) = colimitConeApex qH := by
      have hc : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          lift (SSet.const (simplicialRightConeVertex K)) (𝟙 _) =
          SSet.const (simplicialRightConeVertex K) ≫ ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [ι₀, SSet.comp_const]
        · simp [ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [transformationEdge, ← Category.assoc, hc, Category.assoc,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      change (ι₀ ≫ Q).app (op ⦋0⦌) (simplicialRightConeVertex K) =
        SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ qH)
      rw [SSet.yonedaEquiv_comp]
      rfl
    have hRHS : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm
        ((Edge.id H).map (pointOfSpace y).inverseImage).edge) =
        (pointOfSpace y).inverseImage.app (op ⦋0⦌) H := by
      rw [((Edge.id H).map (pointOfSpace y).inverseImage).δ_one_yonedaEquiv_symm,
        Equiv.apply_symm_apply]
    exact hLHS.symm.trans (hsrc.trans hRHS)
  have hobj (V : {V : Opens Y // y ∈ V}) :
      (colimitConeDiagram qH).app (op ⦋0⦌) (posetOpVertex V) = sheafValue H V.1 := by
    rw [hqH_base]
    exact congrArg ((sheafDiagram H).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  let toApex : (spaceComponentsCocone qH).pt ⟶
      spacesπ₀.obj (HomotopyCategory.mk ((pointOfSpace y).inverseImage.app (op ⦋0⦌) H)) :=
    spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk hqH_apex))
  let vL : (mapHomotopyCategory (colimitConeDiagram qH) ⋙ spacesπ₀).obj
      (HomotopyCategory.mk (posetOpVertex ⟨V_L, hy_VL⟩)) :=
    spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hobj ⟨V_L, hy_VL⟩).symm)) cL
  let vR : (mapHomotopyCategory (colimitConeDiagram qH) ⋙ spacesπ₀).obj
      (HomotopyCategory.mk (posetOpVertex ⟨V_R, hy_VR⟩)) :=
    spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hobj ⟨V_R, hy_VR⟩).symm)) cR
  refine ⟨toApex ((spaceComponentsCocone qH).ι.app (.mk (posetOpVertex ⟨V_L, hy_VL⟩)) vL),
    toApex ((spaceComponentsCocone qH).ι.app (.mk (posetOpVertex ⟨V_R, hy_VR⟩)) vR), ?_⟩
  intro heq
  have hIsoToApex : IsIso toApex :=
    (spacesπ₀.mapIso (eqToIso (congrArg HomotopyCategory.mk hqH_apex))).isIso_hom
  have heqCocone : (spaceComponentsCocone qH).ι.app (.mk (posetOpVertex ⟨V_L, hy_VL⟩)) vL =
      (spaceComponentsCocone qH).ι.app (.mk (posetOpVertex ⟨V_R, hy_VR⟩)) vR :=
    ((CategoryTheory.isIso_iff_bijective _).1 hIsoToApex).1 heq
  have : CategoryTheory.IsFiltered K.HomotopyCategory :=
    isFiltered_nerve_op_homotopyCategory ⟨⟨⊤, trivial⟩⟩
      fun U V ↦ ⟨⟨U.1 ⊓ V.1, U.2, V.2⟩, inf_le_left (α := Opens _), inf_le_right (α := Opens _)⟩
  obtain ⟨k, fL, fR, hEqk⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff _ (isColimit_spaceComponentsCocone hqH_col)).1 heqCocone
  induction k using HomotopyCategory.rec with | mk k => ?_
  obtain ⟨V₀op, rfl⟩ := nerveVertex_surjective k
  let V₀ : {V : Opens Y // y ∈ V} := V₀op.unop
  obtain ⟨eL, rfl⟩ := exists_edge_of_homotopyCategory_hom fL
  obtain ⟨eR, rfl⟩ := exists_edge_of_homotopyCategory_hom fR
  have hV₀L : V₀.1 ≤ V_L := le_of_nerve_op_edge (P := {V : Opens Y // y ∈ V}) eL
  have hV₀R : V₀.1 ≤ V_R := le_of_nerve_op_edge (P := {V : Opens Y // y ∈ V}) eR
  refine ⟨V₀.1, V₀.2, hV₀L, hV₀R, ?_⟩
  have hL := stalkConeDiagram_map_eq_sheafSectionsRestriction H y hqH_base
    (hobj ⟨V_L, hy_VL⟩) (hobj V₀) eL hV₀L cL
  have hR := stalkConeDiagram_map_eq_sheafSectionsRestriction H y hqH_base
    (hobj ⟨V_R, hy_VR⟩) (hobj V₀) eR hV₀R cR
  have hcon := congrArg (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hobj V₀)))) hEqk
  exact hL.symm.trans (hcon.trans hR)

/-- Mayer–Vietoris gluing contradiction: two sections of `counterexampleSheaf` over `leftHalfOpen`
and `rightHalfOpen` cannot agree in `π₀` on any `p`-saturated open neighborhood `W = p⁻¹(V₀)` of
the slab `A`, because gluing with `{q₀ < 1/3}` and `{q₀ > 2/3}` yields a section over an open
neighborhood of `Q × {0}`. -/
private theorem false_of_halfOpen_sections_agree_on_slab_nbhd
    (sL : (sheafSections counterexampleSheaf.{u} leftHalfOpen.{u}) _⦋0⦌)
    (sR : (sheafSections counterexampleSheaf.{u} rightHalfOpen.{u}) _⦋0⦌)
    (V₀ : Opens (ULift.{u + 1} SlabQuotientU.{u})) (hy₀ : slabPointU.{u} ∈ V₀)
    (hWL : preimageOpens slabQuotientMapU.{u} V₀ ≤ leftHalfOpen.{u})
    (hWR : preimageOpens slabQuotientMapU.{u} V₀ ≤ rightHalfOpen.{u})
    (hEqW : mapπ₀ (sheafSectionsRestriction counterexampleSheaf.{u} hWL) (π₀.mk sL) =
      mapπ₀ (sheafSectionsRestriction counterexampleSheaf.{u} hWR) (π₀.mk sR)) : False := by
  let W : Opens (ULift.{u + 1} TotalSpaceU.{u}) := preimageOpens slabQuotientMapU.{u} V₀
  let L_strip : Opens (ULift.{u + 1} TotalSpaceU.{u}) :=
    ⟨Set.ofPred fun p ↦ (p.down.1.down 0 : ℝ) < (1 / 3 : ℝ),
      isOpen_lt (continuous_subtype_val.comp ((continuous_apply 0).comp
        (continuous_uliftDown.comp (continuous_fst.comp continuous_uliftDown)))) continuous_const⟩
  let R_strip : Opens (ULift.{u + 1} TotalSpaceU.{u}) :=
    ⟨Set.ofPred fun p ↦ (2 / 3 : ℝ) < (p.down.1.down 0 : ℝ),
      isOpen_lt continuous_const (continuous_subtype_val.comp ((continuous_apply 0).comp
        (continuous_uliftDown.comp (continuous_fst.comp continuous_uliftDown))))⟩
  let W_L : Opens (ULift.{u + 1} TotalSpaceU.{u}) := W ⊔ L_strip
  let W_R : Opens (ULift.{u + 1} TotalSpaceU.{u}) := W ⊔ R_strip
  have hWLL : W_L ≤ leftHalfOpen.{u} := sup_le hWL fun p hp ↦ by
    change (p.down.1.down 0 : ℝ) < (3 / 4 : ℝ)
    change (p.down.1.down 0 : ℝ) < (1 / 3 : ℝ) at hp
    linarith
  have hWRR : W_R ≤ rightHalfOpen.{u} := sup_le hWR fun p hp ↦ by
    change (1 / 4 : ℝ) < (p.down.1.down 0 : ℝ)
    change (2 / 3 : ℝ) < (p.down.1.down 0 : ℝ) at hp
    linarith
  have hInf : W_L ⊓ W_R = W := by
    apply le_antisymm
    · rintro p ⟨hpL | hpL, hpR | hpR⟩
      · exact hpL
      · exact hpL
      · exact hpR
      · change (p.down.1.down 0 : ℝ) < (1 / 3 : ℝ) at hpL
        change (2 / 3 : ℝ) < (p.down.1.down 0 : ℝ) at hpR
        linarith
    · exact le_inf le_sup_left le_sup_left
  let aL : π₀ (sheafSections counterexampleSheaf.{u} W_L) :=
    mapπ₀ (sheafSectionsRestriction counterexampleSheaf.{u} hWLL) (π₀.mk sL)
  let bR : π₀ (sheafSections counterexampleSheaf.{u} W_R) :=
    mapπ₀ (sheafSectionsRestriction counterexampleSheaf.{u} hWRR) (π₀.mk sR)
  have hAgree : mapπ₀ (sheafSectionsRestriction counterexampleSheaf.{u} (inf_le_left : W_L ⊓ W_R ≤ W_L)) aL =
      mapπ₀ (sheafSectionsRestriction counterexampleSheaf.{u} (inf_le_right : W_L ⊓ W_R ≤ W_R)) bR := by
    have h1 := mapπ₀_sheafSectionsRestriction_comp counterexampleSheaf.{u}
      (inf_le_left : W_L ⊓ W_R ≤ W_L) hWLL (π₀.mk sL)
    have h2 := mapπ₀_sheafSectionsRestriction_comp counterexampleSheaf.{u}
      (inf_le_right : W_L ⊓ W_R ≤ W_R) hWRR (π₀.mk sR)
    have hcast {U₁ U₂ V : Opens (ULift.{u + 1} TotalSpaceU.{u})} (heq : U₁ = U₂)
        (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (x : (sheafSections counterexampleSheaf.{u} V).π₀) :
        mapπ₀ (sheafSectionsRestriction counterexampleSheaf.{u} h₁) x =
          mapπ₀ (eqToHom (congrArg (sheafSections counterexampleSheaf.{u}) heq.symm))
            (mapπ₀ (sheafSectionsRestriction counterexampleSheaf.{u} h₂) x) := by
      subst heq; simp
    have hInfL := hcast hInf (inf_le_left.trans hWLL) hWL (π₀.mk sL)
    have hInfR := hcast hInf (inf_le_right.trans hWRR) hWR (π₀.mk sR)
    exact h1.trans (hInfL.trans ((congrArg _ hEqW).trans (hInfR.symm.trans h2.symm)))
  obtain ⟨m⟩ := exists_π₀_sup_of_eq_inf counterexampleSheaf.{u} W_L W_R aL bR hAgree
  obtain ⟨s, -⟩ := π₀.mk_surjective m
  have hZeroSlice : ∀ q : ULift.{u + 1} HilbertCubeU.{u},
      uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} q ∈ W_L ⊔ W_R := by
    intro q
    by_cases hlt : (q.down.down 0 : ℝ) < (1 / 3 : ℝ)
    · exact Or.inl (Or.inr hlt)
    · by_cases hgt : (2 / 3 : ℝ) < (q.down.down 0 : ℝ)
      · exact Or.inr (Or.inr hgt)
      · refine Or.inl (Or.inl ?_)
        have hmem : (uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} q).down ∈ slabSet.{u} :=
          ⟨not_lt.1 hlt, not_lt.1 hgt, rfl⟩
        change slabQuotientMapU.{u} (uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} q) ∈ V₀
        have hpq : slabQuotientMapU.{u} (uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} q) =
            slabPointU.{u} :=
          ULift.ext ((slabQuotientMap_eq_slabPoint_iff _).2 hmem)
        rw [hpq]
        exact hy₀
  exact (isEmpty_sheafSections_counterexampleSheaf (W_L ⊔ W_R) hZeroSlice).false s

/-- **Key two-component stalk theorem**: the stalk `K = (p_* G)_y` at `y = slabPointU` has at least
two distinct path components (`cL ≠ cR`). In particular, `K` is nonempty and not contractible. -/
theorem exists_two_components_stalk_pushforwardCounterexampleSheaf :
    ∃ c₁ c₂ : spacesπ₀.obj
      (HomotopyCategory.mk ((pointOfSpace slabPointU.{u}).inverseImage.app (op ⦋0⦌)
        pushforwardCounterexampleSheaf.{u})), c₁ ≠ c₂ := by
  let H := pushforwardCounterexampleSheaf.{u}
  let pU := slabQuotientMapU.{u}
  let yU := slabPointU.{u}
  have hpClosed : IsClosedMap pU :=
    (isProperMap_uliftContinuousMap isProperMap_slabQuotientMap.{u}).isClosedMap
  have hAL : ∀ x : ULift.{u + 1} TotalSpaceU.{u}, pU x = yU → x ∈ leftHalfOpen.{u} := by
    intro x hx
    have hmem : x.down ∈ slabSet.{u} :=
      (slabQuotientMap_eq_slabPoint_iff x.down).1 (congrArg ULift.down hx)
    change (x.down.1.down 0 : ℝ) < (3 / 4 : ℝ)
    linarith [hmem.2.1]
  have hAR : ∀ x : ULift.{u + 1} TotalSpaceU.{u}, pU x = yU → x ∈ rightHalfOpen.{u} := by
    intro x hx
    have hmem : x.down ∈ slabSet.{u} :=
      (slabQuotientMap_eq_slabPoint_iff x.down).1 (congrArg ULift.down hx)
    change (1 / 4 : ℝ) < (x.down.1.down 0 : ℝ)
    linarith [hmem.1]
  let V_L : Opens (ULift.{u + 1} SlabQuotientU.{u}) :=
    ⟨(pU '' (leftHalfOpen.{u} : Set _)ᶜ)ᶜ,
      (hpClosed _ leftHalfOpen.{u}.isOpen.isClosed_compl).isOpen_compl⟩
  let V_R : Opens (ULift.{u + 1} SlabQuotientU.{u}) :=
    ⟨(pU '' (rightHalfOpen.{u} : Set _)ᶜ)ᶜ,
      (hpClosed _ rightHalfOpen.{u}.isOpen.isClosed_compl).isOpen_compl⟩
  have hy_VL : yU ∈ V_L := by
    rintro ⟨x, hxNot, hpx⟩
    exact hxNot (hAL x hpx)
  have hy_VR : yU ∈ V_R := by
    rintro ⟨x, hxNot, hpx⟩
    exact hxNot (hAR x hpx)
  have hpreL : preimageOpens pU V_L ≤ leftHalfOpen.{u} := by
    intro x hx; by_contra hnot; exact hx ⟨x, hnot, rfl⟩
  have hpreR : preimageOpens pU V_R ≤ rightHalfOpen.{u} := by
    intro x hx; by_contra hnot; exact hx ⟨x, hnot, rfl⟩
  obtain ⟨sL⟩ := nonempty_sheafSections_counterexampleSheaf_leftHalfOpen.{u}
  obtain ⟨sR⟩ := nonempty_sheafSections_counterexampleSheaf_rightHalfOpen.{u}
  let sL_pre : (sheafSections counterexampleSheaf.{u} (preimageOpens pU V_L)) _⦋0⦌ :=
    (sheafSectionsRestriction counterexampleSheaf.{u} hpreL).app (op ⦋0⦌) sL
  let sR_pre : (sheafSections counterexampleSheaf.{u} (preimageOpens pU V_R)) _⦋0⦌ :=
    (sheafSectionsRestriction counterexampleSheaf.{u} hpreR).app (op ⦋0⦌) sR
  have hsecH (V : Opens (ULift.{u + 1} SlabQuotientU.{u})) :
      sheafSections H V = sheafSections counterexampleSheaf.{u} (preimageOpens pU V) :=
    congrArg (fun z ↦ (spaces.vertexEquiv z).obj) (sheafValue_sheafDirectImage pU counterexampleSheaf.{u} V)
  let cL_H : π₀ (sheafSections H V_L) := mapπ₀ (eqToHom (hsecH V_L).symm) (π₀.mk sL_pre)
  let cR_H : π₀ (sheafSections H V_R) := mapπ₀ (eqToHom (hsecH V_R).symm) (π₀.mk sR_pre)
  obtain ⟨c₁, c₂, hShrink⟩ := exists_stalk_germs_with_shrinking H yU hy_VL hy_VR cL_H cR_H
  refine ⟨c₁, c₂, fun heq ↦ ?_⟩
  obtain ⟨V₀, hy₀, hV₀L, hV₀R, hEqH⟩ := hShrink heq
  have hrest_direct {V₁ V₂ : Opens (ULift.{u + 1} SlabQuotientU.{u})} (hle : V₁ ≤ V₂) :
      eqToHom (hsecH V₂).symm ≫ sheafSectionsRestriction H hle ≫ eqToHom (hsecH V₁) =
        sheafSectionsRestriction counterexampleSheaf.{u} ((preimageOpens pU).monotone hle) := by
    have hedge : (sheafRestriction H hle).edge =
        (sheafRestriction counterexampleSheaf.{u} ((preimageOpens pU).monotone hle)).edge := by
      change (sheafDiagram H).app (op ⦋1⦌) _ = (sheafDiagram counterexampleSheaf.{u}).app (op ⦋1⦌) _
      rw [show H = (sheafDirectImage pU spaces.{u}).app (op ⦋0⦌) counterexampleSheaf.{u} from rfl,
        sheafDiagram_sheafDirectImage]
      change (sheafDiagram counterexampleSheaf.{u}).app (op ⦋1⦌) _ = _
      congr 1
      exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    have hof : (sheafRestriction H hle).ofEq
        (sheafValue_sheafDirectImage pU counterexampleSheaf.{u} V₂)
        (sheafValue_sheafDirectImage pU counterexampleSheaf.{u} V₁) =
        sheafRestriction counterexampleSheaf.{u} ((preimageOpens pU).monotone hle) :=
      Edge.ext hedge
    have hcastEdge {a b a' b' : spaces.{u} _⦋0⦌} (e : Edge a b) (ha : a = a') (hb : b = b') :
        eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) ha.symm) ≫
          (spacesHom e).hom ≫
          eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hb) =
        (spacesHom (e.ofEq ha hb)).hom := by
      subst ha; subst hb
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact congrArg (fun x ↦ (spacesHom x).hom) (Edge.ext rfl)
    dsimp only [sheafSectionsRestriction]
    rw [← hof]
    exact hcastEdge (sheafRestriction H hle)
      (sheafValue_sheafDirectImage pU counterexampleSheaf.{u} V₂)
      (sheafValue_sheafDirectImage pU counterexampleSheaf.{u} V₁)
  have hWL : preimageOpens pU V₀ ≤ leftHalfOpen.{u} := ((preimageOpens pU).monotone hV₀L).trans hpreL
  have hWR : preimageOpens pU V₀ ≤ rightHalfOpen.{u} := ((preimageOpens pU).monotone hV₀R).trans hpreR
  have hL1 : mapπ₀ (eqToHom (hsecH V₀)) (mapπ₀ (sheafSectionsRestriction H hV₀L) cL_H) =
      mapπ₀ (sheafSectionsRestriction counterexampleSheaf.{u} hWL) (π₀.mk sL) := by
    have hstep := congrArg (fun f ↦ mapπ₀ f (π₀.mk sL_pre)) (hrest_direct hV₀L)
    simp only [mapπ₀_comp_apply] at hstep
    exact hstep.trans (mapπ₀_sheafSectionsRestriction_comp counterexampleSheaf.{u}
      ((preimageOpens pU).monotone hV₀L) hpreL (π₀.mk sL))
  have hR1 : mapπ₀ (eqToHom (hsecH V₀)) (mapπ₀ (sheafSectionsRestriction H hV₀R) cR_H) =
      mapπ₀ (sheafSectionsRestriction counterexampleSheaf.{u} hWR) (π₀.mk sR) := by
    have hstep := congrArg (fun f ↦ mapπ₀ f (π₀.mk sR_pre)) (hrest_direct hV₀R)
    simp only [mapπ₀_comp_apply] at hstep
    exact hstep.trans (mapπ₀_sheafSectionsRestriction_comp counterexampleSheaf.{u}
      ((preimageOpens pU).monotone hV₀R) hpreR (π₀.mk sR))
  exact false_of_halfOpen_sections_agree_on_slab_nbhd sL sR V₀ hy₀ hWL hWR
    (hL1.symm.trans ((congrArg (mapπ₀ (eqToHom (hsecH V₀))) hEqH).trans hR1))

theorem not_subsingleton_π₀_stalk_pushforwardCounterexampleSheaf :
    ¬ Subsingleton (spacesπ₀.obj
      (HomotopyCategory.mk ((pointOfSpace slabPointU.{u}).inverseImage.app (op ⦋0⦌)
        pushforwardCounterexampleSheaf.{u}))) := by
  intro hsub
  obtain ⟨c₁, c₂, hne⟩ := exists_two_components_stalk_pushforwardCounterexampleSheaf.{u}
  exact hne (hsub.elim c₁ c₂)

/-! ### Section 3: Recovering the pullback coefficient `F₀ = H ×_{i_* K} 1` and `F = F₀^∧` -/

/-- Closed inclusion of the distinguished point `slabPointU` into `ULift SlabQuotientU`. -/
private def slabPointInclU : C(PUnit.{u + 2}, ULift.{u + 1} SlabQuotientU.{u}) :=
  ⟨fun _ ↦ slabPointU.{u}, continuous_const⟩

private theorem isClosedEmbedding_slabPointInclU : IsClosedEmbedding slabPointInclU.{u} :=
  slabPointInclU.{u}.continuous.isClosedEmbedding (Function.injective_of_subsingleton _)

/-- A `Homeomorph` induces a strict isomorphism on `sheafDirectImage`, so its `sheafPullback` has
invertible unit and counit. -/
private theorem isIso_unit_counit_sheafPullback_of_homeomorph {A B : Type (u + 1)}
    [TopologicalSpace A] [TopologicalSpace B] [Small.{u} A] [Small.{u} B]
    {f : C(A, B)} (e : A ≃ₜ B) (hf : f = ⟨e, e.continuous⟩)
    (adj : mapHomotopyCategory (sheafPullback f) ⊣
      mapHomotopyCategory (sheafDirectImage f spaces.{u})) :
    IsIso adj.unit ∧ IsIso adj.counit := by
  subst hf
  let f : C(A, B) := ⟨e, e.continuous⟩
  let g : C(B, A) := ⟨e.symm, e.symm.continuous⟩
  have hfg : sheafDirectImage f spaces.{u} ≫ sheafDirectImage g spaces.{u} = 𝟙 _ := by
    rw [← sheafDirectImage_comp]
    have hcomp : g.comp f = ContinuousMap.id A := ContinuousMap.ext fun a ↦ e.symm_apply_apply a
    rw [hcomp]
    apply (cancel_mono (sheavesOfSpace A spaces.{u}).ι).1
    rw [sheafDirectImage_ι, Category.id_comp]
    have hpre : preimageOpens (ContinuousMap.id A) = OrderHom.id := by
      ext U x; rfl
    rw [hpre]
    have hnerve : nerveMap (OrderHom.id : Opens A →o Opens A).monotone.functor.op = 𝟙 _ :=
      nerveMap_id _
    rw [hnerve, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id]
  have hgf : sheafDirectImage g spaces.{u} ≫ sheafDirectImage f spaces.{u} = 𝟙 _ := by
    rw [← sheafDirectImage_comp]
    have hcomp : f.comp g = ContinuousMap.id B := ContinuousMap.ext fun b ↦ e.apply_symm_apply b
    rw [hcomp]
    apply (cancel_mono (sheavesOfSpace B spaces.{u}).ι).1
    rw [sheafDirectImage_ι, Category.id_comp]
    have hpre : preimageOpens (ContinuousMap.id B) = OrderHom.id := by
      ext U x; rfl
    rw [hpre]
    have hnerve : nerveMap (OrderHom.id : Opens B →o Opens B).monotone.functor.op = 𝟙 _ :=
      nerveMap_id _
    rw [hnerve, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id]
  let eqv : (sheavesOfSpace A spaces.{u} : SSet.{u + 1}).HomotopyCategory ≌
      (sheavesOfSpace B spaces.{u} : SSet.{u + 1}).HomotopyCategory :=
    CategoryTheory.Equivalence.mk
      (mapHomotopyCategory (sheafDirectImage f spaces.{u}))
      (mapHomotopyCategory (sheafDirectImage g spaces.{u}))
      (eqToIso ((congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)).symm.trans
        ((congrArg mapHomotopyCategory hfg).symm.trans
          (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))))
      (eqToIso ((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
        ((congrArg mapHomotopyCategory hgf).trans
          (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)))))
  have : (mapHomotopyCategory (sheafDirectImage f spaces.{u})).IsEquivalence :=
    eqv.isEquivalence_functor
  have hcounit : IsIso adj.counit := inferInstance
  have hunit : IsIso adj.unit := by
    refine (NatTrans.isIso_iff_isIso_app adj.unit).2 fun Y ↦ ?_
    have htri : adj.unit.app (eqv.functor.obj (eqv.inverse.obj Y)) ≫
        eqv.functor.map (adj.counit.app (eqv.inverse.obj Y)) = 𝟙 _ :=
      adj.right_triangle_components (eqv.inverse.obj Y)
    have hcomp : IsIso (adj.unit.app (eqv.functor.obj (eqv.inverse.obj Y)) ≫
        eqv.functor.map (adj.counit.app (eqv.inverse.obj Y))) := by
      rw [htri]; infer_instance
    have hIsoR : IsIso (adj.unit.app (eqv.functor.obj (eqv.inverse.obj Y))) :=
      IsIso.of_isIso_comp_right _ (eqv.functor.map (adj.counit.app (eqv.inverse.obj Y)))
    exact (NatTrans.isIso_app_iff_of_iso adj.unit (eqv.counitIso.app Y)).1 hIsoR
  exact ⟨hunit, hcounit⟩

/-- Dual of `isIso_map_unit_app_iff_of_isIso_pushPullTransform` for counits: in a left-adjointable
square of functors whose left vertical adjunction has an isomorphism counit, `q'^*` sends `adjp.counit`
to an isomorphism. -/
private theorem isIso_map_counit_of_isIso_pushPullTransform
    {C' D' C D : Type*} [Category* C'] [Category* D'] [Category* C] [Category* D]
    {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    {qL : D ⥤ C} {q'L : D' ⥤ C'} {pL : D ⥤ D'} {p'L : C ⥤ C'}
    (adjq : qL ⊣ q) (adjq' : q'L ⊣ q') (adjp : pL ⊣ p) (adjp' : p'L ⊣ p')
    (η : q' ⋙ p ≅ p' ⋙ q) [IsIso (pushPullTransform adjq adjq' η.hom)]
    (G : D') [IsIso (adjp'.counit.app (q'L.obj G))] :
    IsIso (q'L.map (adjp.counit.app G)) := by
  let θ : qL ⋙ p'L ≅ pL ⋙ q'L :=
    (adjq.comp adjp').leftAdjointUniq ((adjp.comp adjq').ofNatIsoRight η)
  have hkey : θ.hom.app (p.obj G) ≫ q'L.map (adjp.counit.app G) =
      p'L.map ((pushPullTransform adjq adjq' η.hom).app G) ≫ adjp'.counit.app (q'L.obj G) := by
    apply (adjp'.homEquiv _ _).injective
    apply (adjq.homEquiv _ _).injective
    have h₁ : (adjp'.homEquiv (qL.obj (p.obj G)) (q'L.obj G))
        (p'L.map ((pushPullTransform adjq adjq' η.hom).app G) ≫
        adjp'.counit.app (q'L.obj G)) = (pushPullTransform adjq adjq' η.hom).app G := by
      simp [Adjunction.homEquiv_unit]
    change (adjq.homEquiv (p.obj G) (p'.obj (q'L.obj G)))
        ((adjp'.homEquiv (qL.obj (p.obj G)) (q'L.obj G))
          (θ.hom.app (p.obj G) ≫ q'L.map (adjp.counit.app G))) =
      (adjq.homEquiv (p.obj G) (p'.obj (q'L.obj G)))
        ((adjp'.homEquiv (qL.obj (p.obj G)) (q'L.obj G))
          (p'L.map ((pushPullTransform adjq adjq' η.hom).app G) ≫ adjp'.counit.app (q'L.obj G)))
    rw [h₁, adj_homEquiv_pushPullTransform]
    have hL : (adjq.homEquiv (p.obj G) (p'.obj (q'L.obj G)))
        ((adjp'.homEquiv (qL.obj (p.obj G)) (q'L.obj G))
          (θ.hom.app (p.obj G) ≫ q'L.map (adjp.counit.app G))) =
        ((adjq.comp adjp').homEquiv (p.obj G) (q'L.obj G))
          (θ.hom.app (p.obj G) ≫ q'L.map (adjp.counit.app G)) := by
      simp [Adjunction.homEquiv_unit]
    rw [hL, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
    have hunit : (adjq.comp adjp').unit.app (p.obj G) ≫ (p' ⋙ q).map (θ.hom.app (p.obj G)) =
        ((adjp.comp adjq').ofNatIsoRight η).unit.app (p.obj G) :=
      Adjunction.unit_leftAdjointUniq_hom_app (adjq.comp adjp')
        ((adjp.comp adjq').ofNatIsoRight η) (p.obj G)
    have hof : ((adjp.comp adjq').ofNatIsoRight η).unit.app (p.obj G) =
        adjp.unit.app (p.obj G) ≫ p.map (adjq'.unit.app (pL.obj (p.obj G))) ≫
          η.hom.app (q'L.obj (pL.obj (p.obj G))) := by
      simp [Adjunction.ofNatIsoRight, Adjunction.comp]
    have hnat : η.hom.app (q'L.obj (pL.obj (p.obj G))) ≫
        (p' ⋙ q).map (q'L.map (adjp.counit.app G)) =
        (q' ⋙ p).map (q'L.map (adjp.counit.app G)) ≫ η.hom.app (q'L.obj G) :=
      (η.hom.naturality (q'L.map (adjp.counit.app G))).symm
    rw [hunit, hof, Category.assoc, Category.assoc, hnat]
    change adjp.unit.app (p.obj G) ≫ p.map (adjq'.unit.app (pL.obj (p.obj G))) ≫
        (p.map (q'.map (q'L.map (adjp.counit.app G))) ≫ η.hom.app (q'L.obj G)) = _
    have hnat_u : adjq'.unit.app (pL.obj (p.obj G)) ≫ q'.map (q'L.map (adjp.counit.app G)) =
        adjp.counit.app G ≫ adjq'.unit.app G :=
      adjq'.unit_naturality (adjp.counit.app G)
    rw [← Category.assoc (p.map _), ← p.map_comp, hnat_u,
      p.map_comp, Category.assoc, ← Category.assoc (adjp.unit.app (p.obj G)),
      adjp.right_triangle_components]
    exact Category.id_comp _
  have : IsIso (p'L.map ((pushPullTransform adjq adjq' η.hom).app G) ≫
      adjp'.counit.app (q'L.obj G)) := inferInstance
  rw [← hkey] at this
  exact IsIso.of_isIso_comp_left (θ.hom.app (p.obj G)) _

/-- Helper: if `e : A ⟶ B` in `Shv(Z)` is an equivalence on sections over every open `V ≤ U`,
then its open restriction to `U` is an isomorphism in `h(Shv(U))`. -/
private theorem isIso_homMk_sheafOpenRestriction_of_forall_le {Z : Type (u + 1)}
    [TopologicalSpace Z] (U : Opens Z)
    {A B : (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) _⦋0⦌} (e : Edge A B)
    (he : ∀ V : Opens Z, V ≤ U → IsIso (homMk (e.map (sheafEvaluation spaces.{u} V)))) :
    IsIso (homMk (e.map (sheafOpenRestriction (j := ⟨((↑) : U → Z), continuous_subtype_val⟩)
      U.isOpenEmbedding' spaces.{u}))) := by
  let j : C(U, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := U.isOpenEmbedding'
  refine isIso_homMk_of_forall_mem_basis (B := Set.univ)
    (Opens.isBasis_iff_cover.2 fun O ↦ ⟨{O}, Set.subset_univ _, sSup_singleton.symm⟩)
    (fun _ _ _ _ ↦ trivial) fun O _ ↦ ?_
  have hle : imageOpens hj O ≤ U := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hedge : (e.map (sheafEvaluation spaces.{u} (imageOpens hj O))).edge =
      (sheafValueMap (e.map (sheafOpenRestriction hj spaces.{u})) O).edge :=
    congrArg (fun k : (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) ⟶ spaces.{u} ↦
      k.app (op ⦋1⦌) e.edge) (sheafOpenRestriction_sheafEvaluation hj spaces.{u} O).symm
  exact isIso_homMk_of_edge_eq _ _ hedge (he (imageOpens hj O) hle)

/-- Helper: for any continuous map `p : X ⟶ Y` and point `x ∈ X`, the composite
`(pointOfSpace x)^* ∘ p^*` sends a morphism `e` to an iso iff `(pointOfSpace (p x))^*` does; in
particular `(pointOfSpace x)^* (p^* F)` is final whenever `(pointOfSpace (p x))^* F` is final. -/
private theorem isFinal_pointOfSpace_sheafPullback {X Y : Type (u + 1)}
    [TopologicalSpace X] [TopologicalSpace Y] [Small.{u} X] [Small.{u} Y]
    (p : C(X, Y)) (x : X)
    {F : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hF : IsFinal spaces.{u} ((pointOfSpace (p x)).inverseImage.app (op ⦋0⦌) F)) :
    IsFinal spaces.{u} ((pointOfSpace x).inverseImage.app (op ⦋0⦌)
      ((sheafPullback p).app (op ⦋0⦌) F)) := by
  obtain ⟨tY, htY⟩ := exists_isFinal_sheavesOfSpace Y
    isInfinityTopos_spaces.connectivityAmbient.exists_isFinal
  obtain ⟨eRaw, h1, h0⟩ := htY.exists_hom F
  let e : Edge F tY := Edge.mk eRaw h1 h0
  have htY_stalk : IsFinal spaces.{u} ((pointOfSpace (p x)).inverseImage.app (op ⦋0⦌) tY) :=
    (pointOfSpace (p x)).leftExact.isFinal_image htY
  have he_px : IsIso (homMk (e.map (pointOfSpace (p x)).inverseImage)) := by
    obtain ⟨tF⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hF).isTerminal_homotopyCategory
    obtain ⟨tT⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 htY_stalk).isTerminal_homotopyCategory
    have h := tT.hom_ext (homMk (e.map (pointOfSpace (p x)).inverseImage))
      (tF.uniqueUpToIso tT).hom
    exact h ▸ inferInstance
  -- Compare right adjoints `(pointOfSpace x).pushforward ≫ p_*` and `(pointOfSpace (p x)).pushforward`.
  have hAdjComp : IsQuasicategoryLeftAdjoint
      (sheafPullback p ≫ (pointOfSpace x).inverseImage)
      ((pointOfSpace x).pushforward ≫ sheafDirectImage p spaces.{u}) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (sheafPullback_isLeftAdjoint p) (pointOfSpace x).adjunction
  have hPushIso (K : spaces.{u} _⦋0⦌) :
      Nonempty (HomotopyCategory.mk (((pointOfSpace x).pushforward ≫
          sheafDirectImage p spaces.{u}).app (op ⦋0⦌) K) ≅
        HomotopyCategory.mk ((pointOfSpace (p x)).pushforward.app (op ⦋0⦌) K)) := by
    obtain ⟨P, hP, hPtop, hPfin⟩ := pointOfSpace_pushforward x K
    have hDiag : sheafDiagram (((pointOfSpace x).pushforward ≫
        sheafDirectImage p spaces.{u}).app (op ⦋0⦌) K) =
        nerveMap (memOrderHom (p x)).monotone.functor.op ≫ P := by
      change sheafDiagram ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌)
          ((pointOfSpace x).pushforward.app (op ⦋0⦌) K)) = _
      rw [sheafDiagram_sheafDirectImage, hP, ← Category.assoc]
      congr 1
    have hUniq := (exists_stalkFunctor (p x)).choose_spec.choose_spec.2.2.2.2
      (((pointOfSpace x).pushforward ≫ sheafDirectImage p spaces.{u}).app (op ⦋0⦌) K)
      P hDiag hPfin
    rwa [hPtop] at hUniq
  have he_comp : IsIso (homMk (e.map (sheafPullback p ≫ (pointOfSpace x).inverseImage))) := by
    obtain ⟨adjComp⟩ := hAdjComp.nonempty_adjunction
    obtain ⟨adjPx⟩ := (pointOfSpace (p x)).adjunction.nonempty_adjunction
    have : IsIso ((mapHomotopyCategory (pointOfSpace (p x)).inverseImage).map (homMk e)) := he_px
    have hIso : IsIso ((mapHomotopyCategory (sheafPullback p ≫ (pointOfSpace x).inverseImage)).map
        (homMk e)) :=
      isIso_map_of_essImage adjPx adjComp (fun K ↦ by
        induction K using HomotopyCategory.rec with | mk K =>
        obtain ⟨i⟩ := hPushIso K
        exact ⟨HomotopyCategory.mk K, ⟨i.symm⟩⟩) (homMk e)
    rwa [mapHomotopyCategory_map_homMk] at hIso
  have htX_stalk : IsFinal spaces.{u}
      ((pointOfSpace x).inverseImage.app (op ⦋0⦌) ((sheafPullback p).app (op ⦋0⦌) tY)) :=
    (pointOfSpace x).leftExact.isFinal_image ((isLeftExact_sheafPullback p).isFinal_image htY)
  exact isFinal_of_iso (asIso (homMk (e.map (sheafPullback p ≫ (pointOfSpace x).inverseImage)))).symm
    htX_stalk

/-- Helper: any edge between two final objects of `spaces` is an isomorphism in `h(spaces)`. -/
private theorem isIso_homMk_of_isFinal_spaces {x y : spaces.{u} _⦋0⦌}
    (hx : IsFinal spaces.{u} x) (hy : IsFinal spaces.{u} y) (e : Edge x y) :
    IsIso (homMk e) := by
  obtain ⟨t1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hx).isTerminal_homotopyCategory
  obtain ⟨t2⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hy).isTerminal_homotopyCategory
  have h := t2.hom_ext (homMk e) (t1.uniqueUpToIso t2).hom
  exact h ▸ inferInstance

/-- Helper: if `f ≫ g = 𝟙 X` and `g` is an isomorphism, then `f` is an isomorphism. -/
private theorem isIso_left_of_comp_eq_id {C : Type*} [Category* C] {X Y : C}
    {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) (hg : IsIso g) : IsIso f := by
  have : IsIso (f ≫ g) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_right f g

/-- Helper: `f_*` preserves final sheaves of spaces. -/
private theorem isFinal_sheafDirectImage {A B : Type (u + 1)}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    {E : (sheavesOfSpace A spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hE : IsFinal (sheavesOfSpace A spaces.{u} : SSet.{u + 1}) E) :
    IsFinal (sheavesOfSpace B spaces.{u} : SSet.{u + 1})
      ((sheafDirectImage f spaces.{u}).app (op ⦋0⦌) E) := by
  refine (isFinal_sheavesOfSpace_iff isInfinityTopos_spaces.connectivityAmbient.exists_isFinal _).2
    fun V ↦ ?_
  rw [sheafEvaluation_app_vertex]
  change IsFinal spaces.{u} (sheafValue ((sheafDirectImage f spaces.{u}).app (op ⦋0⦌) E) V)
  rw [sheafValue_sheafDirectImage]
  have h := (isFinal_sheavesOfSpace_iff
    isInfinityTopos_spaces.connectivityAmbient.exists_isFinal E).1 hE (preimageOpens f V)
  rwa [sheafEvaluation_app_vertex] at h

/-- Helper: if `f⁻¹ V = ⊥`, then `(f_* E)(V)` is final in `spaces`. -/
private theorem isFinal_sheafEvaluation_sheafDirectImage_of_preimage_eq_bot
    {A B : Type (u + 1)} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    (E : (sheavesOfSpace A spaces.{u} : SSet.{u + 1}) _⦋0⦌) {V : Opens B}
    (hV : preimageOpens f V = ⊥) :
    IsFinal spaces.{u} ((sheafEvaluation spaces.{u} V).app (op ⦋0⦌)
      ((sheafDirectImage f spaces.{u}).app (op ⦋0⦌) E)) := by
  rw [sheafEvaluation_app_vertex]
  change IsFinal spaces.{u} (sheafValue ((sheafDirectImage f spaces.{u}).app (op ⦋0⦌) E) V)
  rw [sheafValue_sheafDirectImage, hV]
  exact (isSheaf_sheafDiagram E).isFinal_bot

/-- Helper: the open complement of `slabPointU` in `ULift SlabQuotientU`. -/
private def slabPointComplU : Opens (ULift.{u + 1} SlabQuotientU.{u}) :=
  ⟨{y | y ≠ slabPointU.{u}}, isOpen_compl_singleton⟩

/-- Helper: the lifted homeomorphism `pU⁻¹(Y \ {y}) ≃ₜ (Y \ {y})`. -/
private def slabOpenComplHomeomorphU :
    (preimageOpens slabQuotientMapU.{u} slabPointComplU.{u} :
      Opens (ULift.{u + 1} TotalSpaceU.{u})) ≃ₜ slabPointComplU.{u} :=
  let eX : (preimageOpens slabQuotientMapU.{u} slabPointComplU.{u} :
      Opens (ULift.{u + 1} TotalSpaceU.{u})) ≃ₜ
      {z : TotalSpaceU.{u} // slabQuotientMap.{u} z ≠ slabPoint.{u}} :=
    { toFun := fun z ↦ ⟨z.1.down, fun h ↦ z.2 (ULift.ext h)⟩
      invFun := fun z ↦ ⟨ULift.up z.1, fun h ↦ z.2 (congrArg ULift.down h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _ }
  let eY : {z : SlabQuotientU.{u} // z ≠ slabPoint.{u}} ≃ₜ slabPointComplU.{u} :=
    { toFun := fun z ↦ ⟨ULift.up z.1, fun h ↦ z.2 (congrArg ULift.down h)⟩
      invFun := fun z ↦ ⟨z.1.down, fun h ↦ z.2 (ULift.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _ }
  (eX.trans slabOpenComplHomeomorph.{u}).trans eY

private theorem restrictPreimage_slabQuotientMapU_eq :
    slabQuotientMapU.{u}.restrictPreimage (slabPointComplU.{u} : Set _) =
      ⟨slabOpenComplHomeomorphU.{u}, slabOpenComplHomeomorphU.{u}.continuous⟩ :=
  ContinuousMap.ext fun _ ↦ Subtype.ext (ULift.ext rfl)

/-- Helper (Case A of `exists_ordinary_pullbackCoeff`): `counterexampleSheaf` has final stalk at
every point `x` in the collapsed slab fiber `p⁻¹({y})`. -/
private theorem isFinal_stalk_counterexampleSheaf_of_mem_slabFiber
    (x : ULift.{u + 1} TotalSpaceU.{u}) (hx : slabQuotientMapU.{u} x = slabPointU.{u}) :
    IsFinal spaces.{u}
      ((pointOfSpace x).inverseImage.app (op ⦋0⦌) counterexampleSheaf.{u}) := by
  have hxSlab : x.down ∈ slabSet.{u} :=
    (slabQuotientMap_eq_slabPoint_iff x.down).1 (congrArg ULift.down hx)
  let q : ULift.{u + 1} HilbertCubeU.{u} := ULift.up x.down.1
  have hxq : uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} q = x := by
    apply ULift.ext; apply Prod.ext
    · rfl
    · exact ULift.ext hxSlab.2.2.symm
  obtain ⟨tX, htX⟩ := exists_isFinal_sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u})
    isInfinityTopos_spaces.connectivityAmbient.exists_isFinal
  obtain ⟨eRaw, h1, h0⟩ := htX.exists_hom counterexampleSheaf.{u}
  let eX : Edge counterexampleSheaf.{u} tX := Edge.mk eRaw h1 h0
  have hconnQ := isNConnective_top_sheafInverseImage_counterexampleSheaf htX eX
  let j'U := uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u}
  have hj'U : IsClosedEmbedding j'U := isClosedEmbedding_properBaseChangeFiberIncl.uliftMap
  have hIsoStalkQ : IsIso (homMk ((eX.map (sheafPullback j'U)).map (pointOfSpace q).inverseImage)) := by
    have hhom := (sheafPullback_isLeftAdjoint j'U).areHomotopic_of_commonRightAdjoint
      (sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces hj'U)
    have h1 := (isNConnective_top_iff_forall_isIso_map.1 hconnQ) q
    exact ((hhom.comp_right (pointOfSpace q).inverseImage).isIso_homMk_map_iff eX).2 h1
  have hAdjCompQ : IsQuasicategoryLeftAdjoint
      (sheafPullback j'U ≫ (pointOfSpace q).inverseImage)
      ((pointOfSpace q).pushforward ≫ sheafDirectImage j'U spaces.{u}) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (sheafPullback_isLeftAdjoint j'U)
      (pointOfSpace q).adjunction
  have hPushIsoQ (K : spaces.{u} _⦋0⦌) :
      Nonempty (HomotopyCategory.mk (((pointOfSpace q).pushforward ≫
          sheafDirectImage j'U spaces.{u}).app (op ⦋0⦌) K) ≅
        HomotopyCategory.mk ((pointOfSpace x).pushforward.app (op ⦋0⦌) K)) := by
    obtain ⟨P, hP, hPtop, hPfin⟩ := pointOfSpace_pushforward q K
    have hDiag : sheafDiagram (((pointOfSpace q).pushforward ≫
        sheafDirectImage j'U spaces.{u}).app (op ⦋0⦌) K) =
        nerveMap (memOrderHom x).monotone.functor.op ≫ P := by
      change sheafDiagram ((sheafDirectImage j'U spaces.{u}).app (op ⦋0⦌)
          ((pointOfSpace q).pushforward.app (op ⦋0⦌) K)) = _
      rw [sheafDiagram_sheafDirectImage, hP, ← Category.assoc, nerveMap_comp]
      congr 1
      exact congrArg nerveMap (CategoryTheory.Functor.ext
        (F := (preimageOpens j'U).monotone.functor.op ⋙ (memOrderHom q).monotone.functor.op)
        (G := (memOrderHom x).monotone.functor.op)
        (fun V ↦ congrArg op (ULift.ext (propext (show (j'U q ∈ V.unop) ↔ (x ∈ V.unop) by rw [hxq]))))
        fun _ _ _ ↦ Subsingleton.elim _ _)
    have hUniq := (exists_stalkFunctor x).choose_spec.choose_spec.2.2.2.2
      (((pointOfSpace q).pushforward ≫ sheafDirectImage j'U spaces.{u}).app (op ⦋0⦌) K)
      P hDiag hPfin
    rwa [hPtop] at hUniq
  obtain ⟨adjCompQ⟩ := hAdjCompQ.nonempty_adjunction
  obtain ⟨adjX⟩ := (pointOfSpace x).adjunction.nonempty_adjunction
  have : IsIso ((mapHomotopyCategory (sheafPullback j'U ≫ (pointOfSpace q).inverseImage)).map
      (homMk eX)) := by
    rw [mapHomotopyCategory_map_homMk]
    exact isIso_homMk_of_edge_eq _ _ rfl hIsoStalkQ
  have heX_x : IsIso (homMk (eX.map (pointOfSpace x).inverseImage)) := by
    have hIso := isIso_map_of_essImage adjCompQ adjX (fun K ↦ by
      induction K using HomotopyCategory.rec with | mk K =>
      obtain ⟨i⟩ := hPushIsoQ K
      exact ⟨HomotopyCategory.mk K, ⟨i⟩⟩) (homMk eX)
    rwa [mapHomotopyCategory_map_homMk] at hIso
  exact isFinal_of_iso (@asIso _ _ _ _ _ heX_x).symm
    ((pointOfSpace x).leftExact.isFinal_image htX)

/-- Helper (Case B of `exists_ordinary_pullbackCoeff`): if `fH : F₀ ⟶ p_* G` is an equivalence on
sections over every open avoiding `slabPointU`, then its adjoint `α : p^* F₀ ⟶ G` is a stalk
equivalence at every `x` with `pU x ≠ slabPointU`. -/
private theorem isIso_stalk_adjoint_off_slabPoint
    {F₀ : (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {fH : Edge F₀ pushforwardCounterexampleSheaf.{u}}
    (hfH_off : ∀ V : Opens (ULift.{u + 1} SlabQuotientU.{u}), slabPointU.{u} ∉ V →
      IsIso (homMk (fH.map (sheafEvaluation spaces.{u} V))))
    (adjp : mapHomotopyCategory (sheafPullback slabQuotientMapU.{u}) ⊣
      mapHomotopyCategory (sheafDirectImage slabQuotientMapU.{u} spaces.{u}))
    {α : Edge ((sheafPullback slabQuotientMapU.{u}).app (op ⦋0⦌) F₀) counterexampleSheaf.{u}}
    (hα : homMk α =
      (adjp.homEquiv (HomotopyCategory.mk F₀) (HomotopyCategory.mk counterexampleSheaf.{u})).symm
        (homMk fH))
    (x : ULift.{u + 1} TotalSpaceU.{u}) (hx : slabQuotientMapU.{u} x ≠ slabPointU.{u}) :
    IsIso (homMk (α.map (pointOfSpace x).inverseImage)) := by
  let X_U := ULift.{u + 1} TotalSpaceU.{u}
  let Y_U := ULift.{u + 1} SlabQuotientU.{u}
  let pU := slabQuotientMapU.{u}
  let U_Y : Opens Y_U := slabPointComplU.{u}
  let U_X : Opens X_U := preimageOpens pU U_Y
  let j_Y : C(U_Y, Y_U) := ⟨Subtype.val, continuous_subtype_val⟩
  let j_X : C(U_X, X_U) := ⟨Subtype.val, continuous_subtype_val⟩
  let p_open : C(U_X, U_Y) := pU.restrictPreimage (U_Y : Set Y_U)
  have hOpenBase := isLeftAdjointableSquare_sheafDirectImage_open_subset (p := pU) spaces.{u}
    U_Y.isOpen
  obtain ⟨adj_jY⟩ := (sheafOpenRestriction_isLeftAdjoint (j := j_Y)
    U_Y.isOpenEmbedding' spaces.{u}).nonempty_adjunction
  obtain ⟨adj_jX⟩ := (sheafOpenRestriction_isLeftAdjoint (j := j_X)
    U_X.isOpenEmbedding' spaces.{u}).nonempty_adjunction
  obtain ⟨adjp_open⟩ := (sheafPullback_isLeftAdjoint p_open).nonempty_adjunction
  have hSqIso := (isLeftAdjointable_iff_isIso_pushPullTransform adj_jY adj_jX
    (strictSquareIso (sheafDirectImage_square (p := pU) (i := j_Y) (p' := p_open) (i' := j_X)
      spaces.{u} fun _ ↦ rfl))).1 hOpenBase
  have : IsIso (pushPullTransform adj_jY adj_jX
    (strictSquareIso (sheafDirectImage_square (p := pU) (i := j_Y) (p' := p_open) (i' := j_X)
      spaces.{u} fun _ ↦ rfl)).hom) := hSqIso
  have hCounitOpen : IsIso adjp_open.counit :=
    (isIso_unit_counit_sheafPullback_of_homeomorph slabOpenComplHomeomorphU.{u}
      restrictPreimage_slabQuotientMapU_eq.{u} adjp_open).2
  have : IsIso (adjp_open.counit.app ((mapHomotopyCategory
      (sheafOpenRestriction (j := j_X) U_X.isOpenEmbedding' spaces.{u})).obj
      (HomotopyCategory.mk counterexampleSheaf.{u}))) :=
    (NatTrans.isIso_iff_isIso_app adjp_open.counit).1 hCounitOpen _
  have hjX_counit : IsIso ((mapHomotopyCategory
      (sheafOpenRestriction (j := j_X) U_X.isOpenEmbedding' spaces.{u})).map
      (adjp.counit.app (HomotopyCategory.mk counterexampleSheaf.{u}))) :=
    isIso_map_counit_of_isIso_pushPullTransform adj_jY adj_jX adjp adjp_open
      (strictSquareIso (sheafDirectImage_square (p := pU) (i := j_Y) (p' := p_open) (i' := j_X)
        spaces.{u} fun _ ↦ rfl)) (HomotopyCategory.mk counterexampleSheaf.{u})
  have hjY_fH : IsIso ((mapHomotopyCategory
      (sheafOpenRestriction (j := j_Y) U_Y.isOpenEmbedding' spaces.{u})).map (homMk fH)) := by
    rw [mapHomotopyCategory_map_homMk]
    exact isIso_homMk_sheafOpenRestriction_of_forall_le U_Y fH fun V hV ↦
      hfH_off V (fun hy ↦ hV hy rfl)
  let θ : mapHomotopyCategory (sheafPullback pU) ⋙
      mapHomotopyCategory (sheafOpenRestriction (j := j_X) U_X.isOpenEmbedding' spaces.{u}) ≅
      mapHomotopyCategory (sheafOpenRestriction (j := j_Y) U_Y.isOpenEmbedding' spaces.{u}) ⋙
      mapHomotopyCategory (sheafPullback p_open) :=
    ((adjp.comp adj_jX).ofNatIsoRight (strictSquareIso (sheafDirectImage_square (p := pU)
      (i := j_Y) (p' := p_open) (i' := j_X) spaces.{u} fun _ ↦ rfl))).leftAdjointUniq
      (adj_jY.comp adjp_open)
  have hjX_pfH : IsIso ((mapHomotopyCategory
      (sheafOpenRestriction (j := j_X) U_X.isOpenEmbedding' spaces.{u})).map
      ((mapHomotopyCategory (sheafPullback pU)).map (homMk fH))) :=
    (NatIso.isIso_map_iff θ (homMk fH)).2
      (@Functor.map_isIso _ _ _ _ _ _ (mapHomotopyCategory (sheafPullback p_open)) _ hjY_fH)
  have hα_decomp : homMk α =
      (mapHomotopyCategory (sheafPullback slabQuotientMapU.{u})).map (homMk fH) ≫
        adjp.counit.app (HomotopyCategory.mk counterexampleSheaf.{u}) :=
    hα.trans (adjp.homEquiv_counit (HomotopyCategory.mk F₀)
      (HomotopyCategory.mk counterexampleSheaf.{u}) (homMk fH))
  have hjX_α_eq : (mapHomotopyCategory (sheafOpenRestriction (j := j_X)
      U_X.isOpenEmbedding' spaces.{u})).map (homMk α) =
      (mapHomotopyCategory (sheafOpenRestriction (j := j_X)
        U_X.isOpenEmbedding' spaces.{u})).map
        ((mapHomotopyCategory (sheafPullback slabQuotientMapU.{u})).map (homMk fH)) ≫
      (mapHomotopyCategory (sheafOpenRestriction (j := j_X)
        U_X.isOpenEmbedding' spaces.{u})).map
        (adjp.counit.app (HomotopyCategory.mk counterexampleSheaf.{u})) :=
    (congrArg (mapHomotopyCategory (sheafOpenRestriction (j := j_X)
      U_X.isOpenEmbedding' spaces.{u})).map hα_decomp).trans
      ((mapHomotopyCategory (sheafOpenRestriction (j := j_X)
        U_X.isOpenEmbedding' spaces.{u})).map_comp
        ((mapHomotopyCategory (sheafPullback slabQuotientMapU.{u})).map (homMk fH))
        (adjp.counit.app (HomotopyCategory.mk counterexampleSheaf.{u})))
  have hjX_α_map : IsIso ((mapHomotopyCategory (sheafOpenRestriction (j := j_X)
      U_X.isOpenEmbedding' spaces.{u})).map (homMk α)) :=
    hjX_α_eq.symm ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hjX_pfH hjX_counit
  have hjX_α : IsIso (homMk (α.map (sheafOpenRestriction (j := j_X)
      U_X.isOpenEmbedding' spaces.{u}))) := by
    rwa [mapHomotopyCategory_map_homMk] at hjX_α_map
  refine (isIso_map_pointOfSpace_iff α x).2 (isStalkEquivalence_of_forall_exists fun V hxV ↦ ?_)
  let O : Opens U_X := preimageOpens j_X V
  have hO_eq : imageOpens (j := j_X) U_X.isOpenEmbedding' O = V ⊓ U_X := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.2⟩
    · rintro ⟨hzV, hzU⟩
      exact ⟨⟨z, hzU⟩, hzV, rfl⟩
  refine ⟨V ⊓ U_X, inf_le_left, ⟨hxV, hx⟩, ?_⟩
  have hIsoO : IsIso (homMk ((α.map (sheafOpenRestriction (j := j_X)
      U_X.isOpenEmbedding' spaces.{u})).map (sheafEvaluation spaces.{u} O))) := by
    rw [← mapHomotopyCategory_map_homMk]
    exact (mapHomotopyCategory (sheafEvaluation spaces.{u} O)).map_isIso _
  have hEvEq : sheafOpenRestriction (j := j_X) U_X.isOpenEmbedding' spaces.{u} ≫
      sheafEvaluation spaces.{u} O = sheafEvaluation spaces.{u} (V ⊓ U_X) := by
    rw [sheafOpenRestriction_sheafEvaluation, hO_eq]
  have hedge : ((α.map (sheafOpenRestriction (j := j_X) U_X.isOpenEmbedding' spaces.{u})).map
      (sheafEvaluation spaces.{u} O)).edge =
      (α.map (sheafEvaluation spaces.{u} (V ⊓ U_X))).edge :=
    congrArg (fun k : (sheavesOfSpace X_U spaces.{u} : SSet.{u + 1}) ⟶ spaces.{u} ↦
      k.app (op ⦋1⦌) α.edge) hEvEq
  exact isIso_homMk_of_edge_eq _ _ hedge hIsoO

/-- Evaluation of a pullback square in `Shv(Z)` at an open `V` is a pullback square in `spaces`. -/
private theorem isPullbackSquare_sheafEvaluation_of_isPullbackSquare {Z : Type (u + 1)}
    [TopologicalSpace Z] {sq : Δ[1] ⊗ Δ[1] ⟶ (sheavesOfSpace Z spaces.{u} : SSet.{u + 1})}
    (hsq : IsPullbackSquare sq) (V : Opens Z) :
    IsPullbackSquare (sq ≫ sheafEvaluation spaces.{u} V) :=
  (isPullbackSquare_sheavesOfSpace_iff admitsFiniteColimits_op_spaces sq).1 hsq V

/-- Global sections of the point-inverse image `i^* H` are isomorphic in `h(𝒮)` to the stalk
`(pointOfSpace y).inverseImage H`. -/
private theorem nonempty_iso_globalSections_pointInverseImage {Y : Type (u + 1)} [TopologicalSpace Y]
    [Small.{u} Y] [T2Space Y] [LocallyCompactSpace Y]
    (H : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) (y : Y)
    (iy : C(PUnit.{u + 2}, Y)) (hy : iy PUnit.unit = y) (hiy : IsClosedEmbedding iy) :
    Nonempty (HomotopyCategory.mk ((sheafGlobalSections PUnit.{u + 2} spaces.{u}).app (op ⦋0⦌)
        ((sheafInverseImage.{u + 1, u} hasLeftExactFilteredColimits_spaces
          admitsSmallLimits_spaces hiy.injective).app (op ⦋0⦌) H)) ≅
      HomotopyCategory.mk ((pointOfSpace y).inverseImage.app (op ⦋0⦌) H)) := by
  let iStar := sheafInverseImage.{u + 1, u} hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces hiy.injective
  let Γ_pt := sheafGlobalSections PUnit.{u + 2} spaces.{u}
  have hΓK_eq : Γ_pt.app (op ⦋0⦌) (iStar.app (op ⦋0⦌) H) =
      (sheavesToKSheaves.{u + 1, u} Y spaces.{u} hasLeftExactFilteredColimits_spaces ≫
        kSheafEvaluation spaces.{u} (pointCompact y)).app (op ⦋0⦌) H := by
    have hfun : iStar ≫ Γ_pt =
        sheavesToKSheaves.{u + 1, u} Y spaces.{u} hasLeftExactFilteredColimits_spaces ≫
          kSheafEvaluation spaces.{u} (pointCompact y) := by
      dsimp only [iStar, Γ_pt]
      rw [sheafInverseImage_sheafGlobalSections]
      refine congrArg (fun K ↦ sheavesToKSheaves.{u + 1, u} Y spaces.{u}
          hasLeftExactFilteredColimits_spaces ≫ kSheafEvaluation spaces.{u} K)
        (Subtype.ext (Set.ext fun z ↦ ⟨?_, ?_⟩))
      · rintro ⟨_, -, rfl⟩; exact hy
      · rintro rfl; exact ⟨PUnit.unit, trivial, hy⟩
    exact congrArg (fun k : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) ⟶ spaces.{u} ↦
      k.app (op ⦋0⦌) H) hfun
  let KN : SSet.{u + 1} := nerve {V : Opens Y // y ∈ V}ᵒᵖ
  obtain ⟨Q₁, hQ₁, hQ₁e⟩ := exists_isStalkTransformation_kSheafEvaluation
    hasLeftExactFilteredColimits_spaces (Edge.id H) y
  obtain ⟨Q₂, hQ₂, hQ₂e⟩ := exists_isStalkTransformation_pointOfSpace (Edge.id H) y
  have hbase : simplicialRightConeDiagram.app KN ≫ (ι₀ ≫ Q₁) =
      simplicialRightConeDiagram.app KN ≫ (ι₀ ≫ Q₂) :=
    hQ₁.base_zero.trans hQ₂.base_zero.symm
  obtain ⟨i⟩ := colimit_apices_iso hbase hQ₁.2 hQ₂.2
  have hc : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
      lift (SSet.const (simplicialRightConeVertex KN)) (𝟙 _) =
      SSet.const (simplicialRightConeVertex KN) ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ι₀, SSet.comp_const]
    · simp [ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hpt : (simplicialRightConePoint.app KN : (Δ[0] : SSet.{u + 1}) ⟶ _) =
      SSet.const (simplicialRightConeVertex KN) :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  have h1 : SSet.yonedaEquiv (simplicialRightConePoint.app KN ≫ (ι₀ ≫ Q₁)) =
      Γ_pt.app (op ⦋0⦌) (iStar.app (op ⦋0⦌) H) := by
    rw [hΓK_eq]
    have hsrc := congrArg (fun f : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} ↦
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) hQ₁e
    rw [hpt, ← Category.assoc, ← hc, Category.assoc]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
      transformationEdge Q₁ (simplicialRightConeVertex KN)) = _
    rw [hsrc, ((Edge.id H).map _).δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have h2 : SSet.yonedaEquiv (simplicialRightConePoint.app KN ≫ (ι₀ ≫ Q₂)) =
      (pointOfSpace y).inverseImage.app (op ⦋0⦌) H := by
    have hsrc := congrArg (fun f : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} ↦
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) hQ₂e
    rw [hpt, ← Category.assoc, ← hc, Category.assoc]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
      transformationEdge Q₂ (simplicialRightConeVertex KN)) = _
    rw [hsrc, ((Edge.id H).map _).δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  exact ⟨eqToIso (congrArg HomotopyCategory.mk h1.symm) ≪≫ i ≪≫
    eqToIso (congrArg HomotopyCategory.mk h2)⟩

/-- Generic pullback-pinching construction `F₀ = H ×_{i_* K_pt} (i_* 1)` at a closed point `y ∈ Y`:
given a sheaf `H ∈ Shv(Y)` whose stalk at `y` is nonempty, constructs `fH : F₀ ⟶ H` in `Shv(Y)`
such that `(F₀)_y` is final and `fH` is an equivalence on sections over every open `V ∌ y`. -/
private theorem exists_pinched_sheaf_at_closed_point {Y : Type (u + 1)} [TopologicalSpace Y]
    [Small.{u} Y] [T2Space Y] [LocallyCompactSpace Y]
    (H : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) (y : Y)
    (iy : C(PUnit.{u + 2}, Y)) (hy : iy PUnit.unit = y) (hiy : IsClosedEmbedding iy)
    (c₁ : spacesπ₀.obj (HomotopyCategory.mk ((pointOfSpace y).inverseImage.app (op ⦋0⦌) H))) :
    ∃ (F₀ : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) (fH : Edge F₀ H),
      IsFinal spaces.{u} ((pointOfSpace y).inverseImage.app (op ⦋0⦌) F₀) ∧
      ∀ V : Opens Y, y ∉ V → IsIso (homMk (fH.map (sheafEvaluation spaces.{u} V))) := by
  let iStar := sheafInverseImage.{u + 1, u} hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces hiy.injective
  let iPush := sheafDirectImage iy spaces.{u}
  have hAdj_i : IsQuasicategoryLeftAdjoint iStar iPush :=
    sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces hiy
  have hLex_i : IsLeftExact iStar := isLeftExact_sheafInverseImage hiy.injective
  obtain ⟨adj_i⟩ := hAdj_i.nonempty_adjunction
  let K_pt := iStar.app (op ⦋0⦌) H
  obtain ⟨tPt, htPt⟩ := exists_isFinal_sheavesOfSpace PUnit.{u + 2}
    isInfinityTopos_spaces.connectivityAmbient.exists_isFinal
  let Γ_pt := sheafGlobalSections PUnit.{u + 2} spaces.{u}
  have hΓ_equiv : SimplicialMap.IsCategoricalEquivalence Γ_pt :=
    isCategoricalEquivalence_sheafGlobalSections
  obtain ⟨isoStalk⟩ := nonempty_iso_globalSections_pointInverseImage H y iy hy hiy
  obtain ⟨v₀, -⟩ := π₀.mk_surjective (spacesπ₀.map isoStalk.inv c₁)
  obtain ⟨eOnePt, -⟩ := exists_edge_onePointSpace (Γ_pt.app (op ⦋0⦌) K_pt) v₀
  have hΓtPt_final : IsFinal spaces.{u} (Γ_pt.app (op ⦋0⦌) tPt) :=
    (isFinal_sheavesOfSpace_iff isInfinityTopos_spaces.connectivityAmbient.exists_isFinal _).1
      htPt ⊤
  obtain ⟨t1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hΓtPt_final).isTerminal_homotopyCategory
  obtain ⟨t2⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
    isFinal_onePointSpace.{u}).isTerminal_homotopyCategory
  let homΓ : (mapHomotopyCategory Γ_pt).obj (HomotopyCategory.mk tPt) ⟶
      (mapHomotopyCategory Γ_pt).obj (HomotopyCategory.mk K_pt) :=
    (t1.uniqueUpToIso t2).hom ≫ homMk eOnePt
  obtain ⟨ffΓ⟩ := ((SimplicialMap.isGeometricEquivalence_iff _).1 hΓ_equiv).1.ordinary
  obtain ⟨pt_K, -⟩ := exists_edge_of_homotopyCategory_hom (ffΓ.preimage homΓ)
  let g₁ : Edge (iPush.app (op ⦋0⦌) tPt) (iPush.app (op ⦋0⦌) K_pt) := pt_K.map iPush
  obtain ⟨g₂, hg₂⟩ := exists_edge_of_homotopyCategory_hom (adj_i.unit.app (HomotopyCategory.mk H))
  obtain ⟨F₀, fT, fH, sq, hsqPb, hsqSides⟩ := exists_isPullbackSquare_isSquareWithSides
    (isInfinityTopos_sheavesOfSpace Y).connectivityAmbient.isCartesianFibration g₁ g₂
  have hF₀_stalk_final : IsFinal spaces.{u} ((pointOfSpace y).inverseImage.app (op ⦋0⦌) F₀) := by
    have hsq_i : IsPullbackSquare (sq ≫ iStar) :=
      (isLeftExact_iff_preservesFiniteLimitDiagrams
        (admitsFiniteColimits_op_sheavesOfSpace Y admitsFiniteColimits_op_spaces) iStar).1
          hLex_i (horn 2 (2 : Fin 3) : SSet.{u + 1}) (horn22LeftConeIsoSquare.hom ≫ sq) hsqPb
    obtain ⟨eCounit⟩ := (areHomotopic_sheafDirectImage_sheafInverseImage.{u + 1, u}
      hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces hiy).nonempty_mapHomotopyCategory_iso
    have hcounit_i : IsIso adj_i.counit := adj_i.isIso_counit_of_iso
      (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm ≪≫ eCounit ≪≫
        eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)))
    have hg₂_i : IsIso (homMk (g₂.map iStar)) := by
      have htri : (mapHomotopyCategory iStar).map (adj_i.unit.app (HomotopyCategory.mk H)) ≫
          adj_i.counit.app ((mapHomotopyCategory iStar).obj (HomotopyCategory.mk H)) = 𝟙 _ :=
        adj_i.left_triangle_components (HomotopyCategory.mk H)
      have hcApp : IsIso (adj_i.counit.app ((mapHomotopyCategory iStar).obj (HomotopyCategory.mk H))) :=
        (NatTrans.isIso_iff_isIso_app adj_i.counit).1 hcounit_i _
      have hIso : IsIso ((mapHomotopyCategory iStar).map (homMk g₂)) := by
        rw [hg₂]
        exact isIso_left_of_comp_eq_id htri hcApp
      rwa [mapHomotopyCategory_map_homMk] at hIso
    have hfT_i : IsIso (homMk (fT.map iStar)) := by
      have hsq_swap := (isPullbackSquare_swap (sq ≫ iStar)).2 hsq_i
      exact isIso_top_of_isPullbackSquare (hsqSides.comp iStar).swap hsq_swap hg₂_i
    have htY_final : IsFinal (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})
        (iPush.app (op ⦋0⦌) tPt) :=
      isFinal_sheafDirectImage iy htPt
    have hfT_stalk : IsStalkEquivalence fT y :=
      (isIso_map_sheafInverseImage_iff hiy.injective fT PUnit.unit hy).1 hfT_i
    have hfT_pt : IsIso (homMk (fT.map (pointOfSpace y).inverseImage)) :=
      (isIso_map_pointOfSpace_iff fT y).2 hfT_stalk
    exact isFinal_of_iso (@asIso _ _ _ _ _ hfT_pt).symm
      ((pointOfSpace y).leftExact.isFinal_image htY_final)
  refine ⟨F₀, fH, hF₀_stalk_final, fun V hyV ↦ ?_⟩
  have hpreBot : preimageOpens iy V = ⊥ := by
    ext z
    exact ⟨fun hz ↦ hyV (hy ▸ hz), fun hz ↦ hz.elim⟩
  have hsqV : IsPullbackSquare (sq ≫ sheafEvaluation spaces.{u} V) :=
    isPullbackSquare_sheafEvaluation_of_isPullbackSquare hsqPb V
  have hfin1 := isFinal_sheafEvaluation_sheafDirectImage_of_preimage_eq_bot iy tPt hpreBot
  have hfin2 := isFinal_sheafEvaluation_sheafDirectImage_of_preimage_eq_bot iy K_pt hpreBot
  have hg₁V : IsIso (homMk (g₁.map (sheafEvaluation spaces.{u} V))) :=
    isIso_homMk_of_isFinal_spaces hfin1 hfin2 _
  exact isIso_top_of_isPullbackSquare (hsqSides.comp (sheafEvaluation spaces.{u} V)) hsqV hg₁V

/-- **Existence of the ordinary pullback coefficient `F₀ ∈ Shv(ULift Y)`**:
`F₀ = H ×_{i_* K} 1` has terminal stalk at `y = slabPointU`, agrees with `H = p_* G` away from `y`,
and its adjoint morphism `α : p^* F₀ ⟶ G` is `∞`-connective everywhere on `ULift (Q × [0, 1])`. -/
theorem exists_ordinary_pullbackCoeff :
    ∃ (F₀ : (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (α : Edge ((sheafPullback slabQuotientMapU.{u}).app (op ⦋0⦌) F₀) counterexampleSheaf.{u}),
      IsFinal spaces.{u} ((pointOfSpace slabPointU.{u}).inverseImage.app (op ⦋0⦌) F₀) ∧
      IsNConnective ⊤ α := by
  obtain ⟨c₁, -, -⟩ := exists_two_components_stalk_pushforwardCounterexampleSheaf.{u}
  obtain ⟨F₀, fH, hF₀_stalk_final, hfH_off⟩ := exists_pinched_sheaf_at_closed_point
    pushforwardCounterexampleSheaf.{u} slabPointU.{u} slabPointInclU.{u} rfl
    isClosedEmbedding_slabPointInclU.{u} c₁
  obtain ⟨adjp⟩ := (sheafPullback_isLeftAdjoint slabQuotientMapU.{u}).nonempty_adjunction
  obtain ⟨α, hα⟩ := exists_edge_of_homotopyCategory_hom
    ((adjp.homEquiv (HomotopyCategory.mk F₀) (HomotopyCategory.mk counterexampleSheaf.{u})).symm
      (homMk fH))
  refine ⟨F₀, α, hF₀_stalk_final, isNConnective_top_iff_forall_isIso_map.2 fun x ↦ ?_⟩
  by_cases hx : slabQuotientMapU.{u} x = slabPointU.{u}
  · have hSrcFinal : IsFinal spaces.{u}
        ((pointOfSpace x).inverseImage.app (op ⦋0⦌)
          ((sheafPullback slabQuotientMapU.{u}).app (op ⦋0⦌) F₀)) :=
      isFinal_pointOfSpace_sheafPullback slabQuotientMapU.{u} x (hx.symm ▸ hF₀_stalk_final)
    have hTgtFinal : IsFinal spaces.{u}
        ((pointOfSpace x).inverseImage.app (op ⦋0⦌) counterexampleSheaf.{u}) :=
      isFinal_stalk_counterexampleSheaf_of_mem_slabFiber x hx
    obtain ⟨t1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hSrcFinal).isTerminal_homotopyCategory
    obtain ⟨t2⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hTgtFinal).isTerminal_homotopyCategory
    have h := t2.hom_ext (homMk (α.map (pointOfSpace x).inverseImage)) (t1.uniqueUpToIso t2).hom
    exact h ▸ inferInstance
  · exact isIso_stalk_adjoint_off_slabPoint hfH_off adjp hα x hx

/-- The hypercompletion localization functor `R_Y : Shv(ULift Y) ⟶ Shv(ULift Y)^∧`. -/
private def hypercompletionReflectorY :
    (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} : SSet.{u + 1}) ⟶
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
        SSet.{u + 1}) : SSet.{u + 1}) :=
  (IsInfinityTopos.exists_accessibleLeftExactLocalization_hypercompletion
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}))).choose

private theorem isAccessibleLeftExactLocalization_hypercompletionReflectorY :
    IsAccessibleLeftExactLocalization
      (hypercompleteObjects (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
        SSet.{u + 1}))
      hypercompletionReflectorY.{u} :=
  (IsInfinityTopos.exists_accessibleLeftExactLocalization_hypercompletion
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}))).choose_spec

/-- **The hypercomplete pullback coefficient `F = F₀^∧ ∈ Shv(ULift Y)^∧`** realizing
`counterexampleSheafHyp` as `(p^*)^∧ F` for the slab quotient `p : Q × [0, 1] ⟶ Y`. -/
def pullbackCounterexampleSheaf :
    (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
      SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌ :=
  hypercompletionReflectorY.{u}.app (op ⦋0⦌) exists_ordinary_pullbackCoeff.{u}.choose

/-- The stalk of `F = F₀^∧` at the distinguished point `y = slabPointU` is final (contractible). -/
theorem isFinal_stalk_pullbackCounterexampleSheaf :
    IsFinal spaces.{u}
      ((hypercompletePointOfSpace slabPointU.{u}).inverseImage.app (op ⦋0⦌)
        pullbackCounterexampleSheaf.{u}) := by
  let ShY := (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} : SSet.{u + 1})
  let F₀ := exists_ordinary_pullbackCoeff.{u}.choose
  have hF₀_fin := exists_ordinary_pullbackCoeff.{u}.choose_spec.choose_spec.1
  let hRY := isAccessibleLeftExactLocalization_hypercompletionReflectorY.{u}
  obtain ⟨adjRY⟩ := hRY.adjunction.nonempty_adjunction
  obtain ⟨ffY⟩ := (isFullyFaithful_fullSubcategory_ι (C := ShY) (hypercompleteObjects ShY)).ordinary
  have := ffY.full
  have := ffY.faithful
  have : IsIso adjRY.counit := inferInstance
  obtain ⟨u₀, hu₀⟩ := exists_edge_of_homotopyCategory_hom (adjRY.unit.app (HomotopyCategory.mk F₀))
  have hRu₀ : IsIso (homMk (u₀.map hypercompletionReflectorY.{u})) := by
    have htri := adjRY.left_triangle_components (HomotopyCategory.mk F₀)
    have hcApp : IsIso (adjRY.counit.app ((mapHomotopyCategory hypercompletionReflectorY.{u}).obj
        (HomotopyCategory.mk F₀))) :=
      (NatTrans.isIso_iff_isIso_app adjRY.counit).1 inferInstance _
    have hIso : IsIso ((mapHomotopyCategory hypercompletionReflectorY.{u}).map (homMk u₀)) := by
      rw [hu₀]
      exact isIso_left_of_comp_eq_id htri hcApp
    rwa [mapHomotopyCategory_map_homMk] at hIso
  have hconn : IsNConnective ⊤ u₀ :=
    (hRY.isIso_homMk_map_iff_isNConnective_top (isInfinityTopos_sheavesOfSpace _) u₀).1 hRu₀
  have hStalkIso : IsIso (homMk (u₀.map (pointOfSpace slabPointU.{u}).inverseImage)) :=
    (isNConnective_top_iff_forall_isIso_map.1 hconn) slabPointU.{u}
  rw [hypercompletePointOfSpace_inverseImage]
  exact isFinal_of_iso (@asIso _ _ _ _ _ hStalkIso) hF₀_fin

/-- **Pullback identification `(p^*)^∧ F ≃ counterexampleSheafHyp`.** For every left adjoint `pL`
of `hypercompleteSheafDirectImage slabQuotientMapU`, `pL.obj F` is isomorphic in
`h(Shv(ULift (Q × [0, 1]))^∧)` to `counterexampleSheafHyp`. -/
theorem nonempty_iso_hypercompletePullback_counterexampleSheaf
    {pL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adjp : pL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u})) :
    Nonempty (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}) ≅
      HomotopyCategory.mk counterexampleSheafHyp.{u}) := by
  let ShX := (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1})
  let ShY := (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} : SSet.{u + 1})
  let iX := hypercompletionInclusion ShX
  let iY := hypercompletionInclusion ShY
  let : (hypercompletion ShX : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (hypercompletion ShY : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let F₀ := exists_ordinary_pullbackCoeff.{u}.choose
  let α := exists_ordinary_pullbackCoeff.{u}.choose_spec.choose
  have hα_conn : IsNConnective ⊤ α := exists_ordinary_pullbackCoeff.{u}.choose_spec.choose_spec.2
  let hRY := isAccessibleLeftExactLocalization_hypercompletionReflectorY.{u}
  obtain ⟨RX, hRX⟩ := IsInfinityTopos.exists_accessibleLeftExactLocalization_hypercompletion
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}))
  -- Compare `pL` with the standard hypercomplete pullback `iY ≫ p^* ≫ RX`.
  have hcomp0 : IsQuasicategoryLeftAdjoint (sheafPullback slabQuotientMapU.{u} ≫ RX)
      (iX ≫ sheafDirectImage slabQuotientMapU.{u} spaces.{u}) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (sheafPullback_isLeftAdjoint slabQuotientMapU.{u})
      hRX.adjunction
  have hcomp1 : IsQuasicategoryLeftAdjoint (iY ≫ (sheafPullback slabQuotientMapU.{u} ≫ RX))
      (hypercompleteSheafDirectImage slabQuotientMapU.{u}) :=
    ((hypercompleteSheafDirectImage_ι slabQuotientMapU.{u}).symm ▸ hcomp0).restrict
  obtain ⟨adjStd⟩ := hcomp1.nonempty_adjunction
  let θ : pL ≅ mapHomotopyCategory (iY ≫ (sheafPullback slabQuotientMapU.{u} ≫ RX)) :=
    adjp.leftAdjointUniq adjStd
  -- 1. `RX (p^* (u₀)) : RX (p^* F₀) ≅ (iY ≫ p^* ≫ RX) (F)`.
  obtain ⟨adjRY⟩ := hRY.adjunction.nonempty_adjunction
  obtain ⟨ffY⟩ := (isFullyFaithful_fullSubcategory_ι (C := ShY) (hypercompleteObjects ShY)).ordinary
  have := ffY.full
  have := ffY.faithful
  have : IsIso adjRY.counit := inferInstance
  obtain ⟨u₀, hu₀⟩ := exists_edge_of_homotopyCategory_hom (adjRY.unit.app (HomotopyCategory.mk F₀))
  have hRu₀ : IsIso (homMk (u₀.map hypercompletionReflectorY.{u})) := by
    have htri := adjRY.left_triangle_components (HomotopyCategory.mk F₀)
    have hcApp : IsIso (adjRY.counit.app ((mapHomotopyCategory hypercompletionReflectorY.{u}).obj
        (HomotopyCategory.mk F₀))) :=
      (NatTrans.isIso_iff_isIso_app adjRY.counit).1 inferInstance _
    have hIso : IsIso ((mapHomotopyCategory hypercompletionReflectorY.{u}).map (homMk u₀)) := by
      rw [hu₀]
      exact isIso_left_of_comp_eq_id htri hcApp
    rwa [mapHomotopyCategory_map_homMk] at hIso
  have hu₀_conn : IsNConnective ⊤ u₀ :=
    (hRY.isIso_homMk_map_iff_isNConnective_top (isInfinityTopos_sheavesOfSpace _) u₀).1 hRu₀
  have hpu₀_conn : IsNConnective ⊤ (u₀.map (sheafPullback slabQuotientMapU.{u})) :=
    isNConnective_top_map (isInfinityTopos_sheavesOfSpace _).connectivityAmbient
      (isInfinityTopos_sheavesOfSpace _).connectivityAmbient
      (sheafPullback_isLeftAdjoint slabQuotientMapU.{u})
      (isLeftExact_sheafPullback slabQuotientMapU.{u}) hu₀_conn
  have hIso1 : IsIso (homMk ((u₀.map (sheafPullback slabQuotientMapU.{u})).map RX)) :=
    (hRX.isIso_homMk_map_iff_isNConnective_top (isInfinityTopos_sheavesOfSpace _) _).2 hpu₀_conn
  -- 2. `RX (α) : RX (p^* F₀) ≅ RX (G)`.
  have hIso2 : IsIso (homMk (α.map RX)) :=
    (hRX.isIso_homMk_map_iff_isNConnective_top (isInfinityTopos_sheavesOfSpace _) α).2 hα_conn
  -- 3. `RX (G) = RX (iX counterexampleSheafHyp) ≅ counterexampleSheafHyp`.
  obtain ⟨adjRX⟩ := hRX.adjunction.nonempty_adjunction
  obtain ⟨ffX⟩ := (isFullyFaithful_fullSubcategory_ι (C := ShX) (hypercompleteObjects ShX)).ordinary
  have := ffX.full
  have := ffX.faithful
  have hcRX : IsIso adjRX.counit := inferInstance
  have hcRXApp : IsIso (adjRX.counit.app (HomotopyCategory.mk counterexampleSheafHyp.{u})) :=
    (NatTrans.isIso_iff_isIso_app adjRX.counit).1 hcRX _
  let iso3 : HomotopyCategory.mk (RX.app (op ⦋0⦌) counterexampleSheaf.{u}) ≅
      HomotopyCategory.mk counterexampleSheafHyp.{u} :=
    @asIso _ _ _ _ _ hcRXApp
  exact ⟨θ.app (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}) ≪≫
    (@asIso _ _ _ _ _ hIso1).symm ≪≫
    (@asIso _ _ _ _ _ hIso2) ≪≫ iso3⟩

/-! ### Section 4: Full HTT Remark 6.5.4.9 and the ordinary cell-like contrast -/

/-- Helper: `counterexampleSheafHyp ⟶ 1` becomes an isomorphism after hypercomplete pullback along
the collapsed slab fiber inclusion `slabFiberInclU : ULift A ↪ ULift (Q × [0, 1])`. -/
private theorem isFinal_hypercompleteFiberPullback_counterexampleSheaf
    {jL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adjA : jL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabFiberInclU.{u})) :
    IsFinal spaces.{u}
      ((hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
          SSet.{u + 1}) ≫ sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u}).app
        (op ⦋0⦌) (HomotopyCategory.objEquiv
          (jL.obj (HomotopyCategory.mk counterexampleSheafHyp.{u})))) := by
  let ShX := (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1})
  let ShA := (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} : SSet.{u + 1})
  let iX := hypercompletionInclusion ShX
  let iA := hypercompletionInclusion ShA
  let : (hypercompletion ShX : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (hypercompletion ShA : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨tX, htX⟩ := exists_isFinal_sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u})
    isInfinityTopos_spaces.connectivityAmbient.exists_isFinal
  obtain ⟨fRaw, h1, h0⟩ := htX.exists_hom counterexampleSheaf.{u}
  let tXHyp : (hypercompletion ShX : SSet.{u + 1}) _⦋0⦌ := ⟨tX, mem_hypercompletion_of_isFinal htX⟩
  let eX : Edge counterexampleSheaf.{u} tX := Edge.mk fRaw h1 h0
  let f : Edge counterexampleSheafHyp.{u} tXHyp :=
    Edge.mk ⟨eX.edge, (mem_fullSubcategory_obj _ eX.edge).2 fun v ↦ by
      match hv0 : v.toOrderHom 0 with
      | ⟨0, _⟩ =>
        have hv : v = SimplexCategory.δ (1 : Fin 2) := by
          ext i; fin_cases i; exact congrArg Fin.val hv0
        subst hv
        have hsrc : ShX.map (SimplexCategory.δ (1 : Fin 2)).op eX.edge = counterexampleSheaf.{u} := eX.src_eq
        change hypercompleteObjects ShX (HomotopyCategory.mk (ShX.map (SimplexCategory.δ (1 : Fin 2)).op eX.edge))
        rw [hsrc]
        exact (mem_hypercompletion_vertex_iff _).1 mem_hypercompletion_counterexampleSheaf.{u}
      | ⟨1, _⟩ =>
        have hv : v = SimplexCategory.δ (0 : Fin 2) := by
          ext i; fin_cases i; exact congrArg Fin.val hv0
        subst hv
        have htgt : ShX.map (SimplexCategory.δ (0 : Fin 2)).op eX.edge = tX := eX.tgt_eq
        change hypercompleteObjects ShX (HomotopyCategory.mk (ShX.map (SimplexCategory.δ (0 : Fin 2)).op eX.edge))
        rw [htgt]
        exact (mem_hypercompletion_vertex_iff _).1 (mem_hypercompletion_of_isFinal htX)⟩
      (Subtype.ext eX.src_eq) (Subtype.ext eX.tgt_eq)
  -- `jA^* eX` is `∞`-connective in `Shv(ULift A)` because `jA` factors through `Q × {0}`.
  let j'U := uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u}
  have hj'U : IsClosedEmbedding j'U := isClosedEmbedding_properBaseChangeFiberIncl.uliftMap
  let toQ : C(ULift.{u + 1} SlabFiberU.{u}, ULift.{u + 1} HilbertCubeU.{u}) :=
    uliftContinuousMap ⟨fun a ↦ a.1.1, continuous_fst.comp continuous_subtype_val⟩
  have hfacMap : j'U.comp toQ = slabFiberInclU.{u} :=
    ContinuousMap.ext fun a ↦ ULift.ext (Prod.ext rfl (ULift.ext a.down.2.2.2.symm))
  have hAdjComp : IsQuasicategoryLeftAdjoint
      (sheafPullback j'U ≫ sheafPullback toQ)
      (sheafDirectImage slabFiberInclU.{u} spaces.{u}) := by
    have hdir : sheafDirectImage toQ spaces.{u} ≫ sheafDirectImage j'U spaces.{u} =
        sheafDirectImage slabFiberInclU.{u} spaces.{u} := by
      rw [← sheafDirectImage_comp, hfacMap]
    rw [← hdir]
    exact isQuasicategoryLeftAdjoint_comp _ _ _ _ (sheafPullback_isLeftAdjoint j'U)
      (sheafPullback_isLeftAdjoint toQ)
  -- `eX.map (sheafPullback j'U)` is `∞`-connective on `ULift Q`.
  have hconnQ : IsNConnective ⊤ (eX.map (sheafPullback j'U)) := by
    have h1 := isNConnective_top_sheafInverseImage_counterexampleSheaf htX eX
    have hhom := (sheafPullback_isLeftAdjoint j'U).areHomotopic_of_commonRightAdjoint
      (sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces hj'U)
    refine isNConnective_top_iff_forall_isIso_map.2 fun q ↦ ?_
    exact ((hhom.comp_right (pointOfSpace q).inverseImage).isIso_homMk_map_iff eX).2
      ((isNConnective_top_iff_forall_isIso_map.1 h1) q)
  have hconnA : IsNConnective ⊤ ((eX.map (sheafPullback j'U)).map (sheafPullback toQ)) :=
    isNConnective_top_map (isInfinityTopos_sheavesOfSpace _).connectivityAmbient
      (isInfinityTopos_sheavesOfSpace _).connectivityAmbient
      (sheafPullback_isLeftAdjoint toQ) (isLeftExact_sheafPullback toQ) hconnQ
  obtain ⟨RA, hRA⟩ := IsInfinityTopos.exists_accessibleLeftExactLocalization_hypercompletion
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}))
  have hcomp0 : IsQuasicategoryLeftAdjoint ((sheafPullback j'U ≫ sheafPullback toQ) ≫ RA)
      (iA ≫ sheafDirectImage slabFiberInclU.{u} spaces.{u}) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjComp hRA.adjunction
  have hcomp1 : IsQuasicategoryLeftAdjoint (iX ≫ ((sheafPullback j'U ≫ sheafPullback toQ) ≫ RA))
      (hypercompleteSheafDirectImage slabFiberInclU.{u}) :=
    ((hypercompleteSheafDirectImage_ι slabFiberInclU.{u}).symm ▸ hcomp0).restrict
  obtain ⟨adjComp⟩ := hcomp1.nonempty_adjunction
  let θ : jL ≅ mapHomotopyCategory (iX ≫ ((sheafPullback j'U ≫ sheafPullback toQ) ≫ RA)) :=
    adjA.leftAdjointUniq adjComp
  have hIsoRA : IsIso (homMk (((eX.map (sheafPullback j'U)).map (sheafPullback toQ)).map RA)) :=
    (hRA.isIso_homMk_map_iff_isNConnective_top (isInfinityTopos_sheavesOfSpace _) _).2 hconnA
  have hIsoComp : IsIso ((mapHomotopyCategory
      (iX ≫ ((sheafPullback j'U ≫ sheafPullback toQ) ≫ RA))).map (homMk f)) := by
    rw [mapHomotopyCategory_map_homMk]
    exact isIso_homMk_of_edge_eq _ _ rfl hIsoRA
  have hIsojLf : IsIso (jL.map (homMk f)) := (NatIso.isIso_map_iff θ (homMk f)).2 hIsoComp
  -- `jL (tXHyp)` is final in `Shv(ULift A)^∧`, hence its global sections are final in `spaces`.
  have htXHyp : IsFinal (hypercompletion ShX : SSet.{u + 1}) tXHyp :=
    isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _) htX
  obtain ⟨L_hyp, hL_hyp, hLex_hyp⟩ := exists_inverseImage_hypercompleteSheafDirectImage slabFiberInclU.{u}
  obtain ⟨adj_hyp⟩ := hL_hyp.nonempty_adjunction
  let θ₂ : jL ≅ mapHomotopyCategory L_hyp := adjA.leftAdjointUniq adj_hyp
  have htL : IsFinal (hypercompletion ShA : SSet.{u + 1}) (L_hyp.app (op ⦋0⦌) tXHyp) :=
    hLex_hyp.isFinal_image htXHyp
  have htLiA : IsFinal ShA (iA.app (op ⦋0⦌) (L_hyp.app (op ⦋0⦌) tXHyp)) := by
    obtain ⟨L', hL'⟩ := IsInfinityTopos.exists_accessibleLeftExactLocalization_hypercompletion
      (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}))
    exact (hL'.adjunction.isLeftExact_right
      (IsInfinityTopos.isInfinityTopos_hypercompletion
        (isInfinityTopos_sheavesOfSpace _)).admitsFiniteColimits_op).isFinal_image htL
  have hGammaT : IsFinal spaces.{u}
      ((iA ≫ sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u}).app (op ⦋0⦌)
        (L_hyp.app (op ⦋0⦌) tXHyp)) :=
    (isFinal_sheavesOfSpace_iff isInfinityTopos_spaces.connectivityAmbient.exists_isFinal _).1
      htLiA ⊤
  let Γ := mapHomotopyCategory (iA ≫ sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u})
  let isoGamma :
      HomotopyCategory.mk ((iA ≫ sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u}).app
        (op ⦋0⦌) (HomotopyCategory.objEquiv
          (jL.obj (HomotopyCategory.mk counterexampleSheafHyp.{u})))) ≅
      HomotopyCategory.mk ((iA ≫ sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u}).app
        (op ⦋0⦌) (L_hyp.app (op ⦋0⦌) tXHyp)) :=
    Γ.mapIso (eqToIso (HomotopyCategory.objEquiv.symm_apply_apply _) ≪≫
      (@asIso _ _ _ _ _ hIsojLf) ≪≫ θ₂.app (HomotopyCategory.mk tXHyp))
  exact isFinal_of_iso isoGamma.symm hGammaT

/-- **Contractible hypercomplete fiber global sections for `(p^*)^∧ F`.**
For every choice of hypercomplete pullback `pL` along `slabQuotientMapU` and every choice of
hypercomplete fiber restriction `jL` along `slabFiberInclU`, the space of global sections
`Γ(A, ((p^*)^∧ F)|_A^∧)` is final (contractible), so its `π₀` is a subsingleton. -/
theorem isFinal_fiberGlobalSections_pullbackCounterexampleSheaf
    {pL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adjp : pL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u}))
    {jL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adjA : jL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabFiberInclU.{u})) :
    IsFinal spaces.{u}
      ((hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
          SSet.{u + 1}) ≫ sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u}).app
        (op ⦋0⦌) (HomotopyCategory.objEquiv
          (jL.obj (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))))) := by
  obtain ⟨ePull⟩ := nonempty_iso_hypercompletePullback_counterexampleSheaf adjp
  let Γ := mapHomotopyCategory
    (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
      SSet.{u + 1}) ≫ sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u})
  let iso :
      HomotopyCategory.mk ((hypercompletionInclusion
          (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} : SSet.{u + 1}) ≫
          sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u}).app (op ⦋0⦌)
        (HomotopyCategory.objEquiv
          (jL.obj (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))))) ≅
      HomotopyCategory.mk ((hypercompletionInclusion
          (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} : SSet.{u + 1}) ≫
          sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u}).app (op ⦋0⦌)
        (HomotopyCategory.objEquiv
          (jL.obj (HomotopyCategory.mk counterexampleSheafHyp.{u})))) :=
    Γ.mapIso (eqToIso (HomotopyCategory.objEquiv.symm_apply_apply _) ≪≫ jL.mapIso ePull ≪≫
      eqToIso (HomotopyCategory.objEquiv.symm_apply_apply _).symm)
  exact isFinal_of_iso iso.symm (isFinal_hypercompleteFiberPullback_counterexampleSheaf adjA)

/-- **Non-contractible direct-image stalk `(p_*^∧ (p^*)^∧ F)_y`.**
For every choice of hypercomplete pullback `pL`, the stalk `(p_*^∧ (p^*)^∧ F)_y` at `y = slabPointU`
is isomorphic in `h(𝒮)` to `K = (p_* G)_y` and hence has at least two path components. -/
theorem not_subsingleton_π₀_stalk_pushforward_pullbackCounterexampleSheaf
    {pL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adjp : pL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u})) :
    ¬ Subsingleton (spacesπ₀.obj
      ((SSet.mapHomotopyCategory (hypercompletePointOfSpace slabPointU.{u}).inverseImage).obj
        ((SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u})).obj
          (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))))) := by
  intro hsub
  obtain ⟨ePull⟩ := nonempty_iso_hypercompletePullback_counterexampleSheaf adjp
  let isoStalk :=
    (SSet.mapHomotopyCategory (hypercompletePointOfSpace slabPointU.{u}).inverseImage).mapIso
      ((SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u})).mapIso ePull)
  -- Identify the target of `isoStalk` with `(pointOfSpace slabPointU).inverseImage (p_* G)`.
  have htarget :
      (hypercompletePointOfSpace slabPointU.{u}).inverseImage.app (op ⦋0⦌)
        ((hypercompleteSheafDirectImage slabQuotientMapU.{u}).app (op ⦋0⦌)
          counterexampleSheafHyp.{u}) =
      (pointOfSpace slabPointU.{u}).inverseImage.app (op ⦋0⦌)
        pushforwardCounterexampleSheaf.{u} := by
    rw [hypercompletePointOfSpace_inverseImage]
    exact congrArg (fun k : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u})
          spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) ⟶ _ ↦
        (k ≫ (pointOfSpace slabPointU.{u}).inverseImage).app (op ⦋0⦌) counterexampleSheafHyp.{u})
      (hypercompleteSheafDirectImage_ι slabQuotientMapU.{u})
  let e : (SSet.mapHomotopyCategory (hypercompletePointOfSpace slabPointU.{u}).inverseImage).obj
        ((SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u})).obj
          (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))) ≅
      HomotopyCategory.mk ((pointOfSpace slabPointU.{u}).inverseImage.app (op ⦋0⦌)
        pushforwardCounterexampleSheaf.{u}) :=
    isoStalk ≪≫ eqToIso (congrArg HomotopyCategory.mk htarget)
  have hEquiv := spacesπ₀.mapIso e
  apply not_subsingleton_π₀_stalk_pushforwardCounterexampleSheaf.{u}
  refine ⟨fun a b ↦ ?_⟩
  have h := hsub.elim (hEquiv.inv a) (hEquiv.inv b)
  calc a = hEquiv.hom (hEquiv.inv a) := by
        exact (ConcreteCategory.congr_hom hEquiv.inv_hom_id a).symm
    _ = hEquiv.hom (hEquiv.inv b) := congrArg hEquiv.hom h
    _ = b := ConcreteCategory.congr_hom hEquiv.inv_hom_id b

/-- **HTT Remark 6.5.4.9 (pullback-coefficient stalk-vs-fiber-sections inequivalence).**
For `p = slabQuotientMapU : ULift (Q × [0, 1]) ⟶ ULift Y`, the hypercomplete sheaf
`F = pullbackCounterexampleSheaf ∈ Shv(ULift Y)^∧`, and every choice of hypercomplete pullback
`pL` and fiber restriction `jL`, there is **no** isomorphism in `h(𝒮)` between the stalk
`(p_*^∧ (p^*)^∧ F)_y` and the hypercomplete fiber global sections `Γ(X_y, ((p^*)^∧ F)|_{X_y}^∧)`. -/
theorem isEmpty_iso_stalk_fiberGlobalSections_pullbackCounterexampleSheaf
    {pL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adjp : pL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u}))
    {jL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adjA : jL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabFiberInclU.{u})) :
    IsEmpty
      ((SSet.mapHomotopyCategory (hypercompletePointOfSpace slabPointU.{u}).inverseImage).obj
          ((SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u})).obj
            (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))) ≅
        (SSet.mapHomotopyCategory
          (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
            SSet.{u + 1}) ≫ sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u})).obj
          (jL.obj (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u})))) := by
  refine ⟨fun e ↦ ?_⟩
  have hFibFin := isFinal_fiberGlobalSections_pullbackCounterexampleSheaf adjp adjA
  have hSubFib : Subsingleton (spacesπ₀.obj
      (HomotopyCategory.mk ((hypercompletionInclusion
          (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} : SSet.{u + 1}) ≫
          sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u}).app (op ⦋0⦌)
        (HomotopyCategory.objEquiv
          (jL.obj (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))))))) :=
    subsingleton_π₀_of_isFinal_spaces hFibFin
  let e' := spacesπ₀.mapIso (e ≪≫ (SSet.mapHomotopyCategory
    (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
      SSet.{u + 1}) ≫ sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u})).mapIso
    (eqToIso (HomotopyCategory.objEquiv.symm_apply_apply _).symm))
  apply not_subsingleton_π₀_stalk_pushforward_pullbackCounterexampleSheaf adjp
  refine ⟨fun a b ↦ ?_⟩
  exact ((CategoryTheory.isIso_iff_bijective _).1 e'.isIso_hom).1 (hSubFib.elim (e'.hom a) (e'.hom b))

/-- **Failure of the hypercomplete unit at `y = slabPointU`.**
For every choice of hypercomplete pullback `pL`, the stalk at `y` of the unit
`u_F : F ⟶ p_*^∧ (p^*)^∧ F` is not an isomorphism (indeed `F_y` is contractible while
`(p_*^∧ (p^*)^∧ F)_y` has at least two components). -/
theorem not_isIso_stalk_unit_pullbackCounterexampleSheaf
    {pL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adjp : pL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u})) :
    ¬ IsIso ((SSet.mapHomotopyCategory (hypercompletePointOfSpace slabPointU.{u}).inverseImage).map
      (adjp.unit.app (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))) := by
  intro hIso
  have hFin := isFinal_stalk_pullbackCounterexampleSheaf.{u}
  have hSubF : Subsingleton (spacesπ₀.obj
      ((SSet.mapHomotopyCategory (hypercompletePointOfSpace slabPointU.{u}).inverseImage).obj
        (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))) :=
    subsingleton_π₀_of_isFinal_spaces hFin
  let eU := spacesπ₀.mapIso (asIso
    ((SSet.mapHomotopyCategory (hypercompletePointOfSpace slabPointU.{u}).inverseImage).map
      (adjp.unit.app (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))))
  apply not_subsingleton_π₀_stalk_pushforward_pullbackCounterexampleSheaf adjp
  refine ⟨fun a b ↦ ?_⟩
  exact ((CategoryTheory.isIso_iff_bijective _).1 eU.isIso_inv).1 (hSubF.elim (eU.inv a) (eU.inv b))

/-- Consequently, the hypercomplete unit component `u_F : F ⟶ p_*^∧ (p^*)^∧ F` is not an
isomorphism, and the global hypercomplete unit `u : Id ⟶ p_*^∧ (p^*)^∧` is not an isomorphism. -/
theorem not_isIso_unit_app_pullbackCounterexampleSheaf
    {pL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adjp : pL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u})) :
    ¬ IsIso (adjp.unit.app (HomotopyCategory.mk pullbackCounterexampleSheaf.{u})) := by
  intro hIso
  exact not_isIso_stalk_unit_pullbackCounterexampleSheaf adjp
    ((isIso_unit_app_hypercomplete_iff_forall_stalk slabQuotientMapU.{u} adjp _).1 hIso
      slabPointU.{u})

theorem not_isIso_unit_hypercomplete_slabQuotientMap
    {pL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adjp : pL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u})) :
    ¬ IsIso adjp.unit := by
  intro hIso
  exact not_isIso_unit_app_pullbackCounterexampleSheaf adjp
    ((NatTrans.isIso_iff_isIso_app adjp.unit).1 hIso _)

/-- **Ordinary positive contrast (properness).** The ordinary geometric morphism
`p_* : Shv(ULift (Q × [0, 1])) ⟶ Shv(ULift Y)` is proper. -/
theorem isProperGeometricMorphism_slabQuotientMap :
    IsProperGeometricMorphism (sheafGeometricMorphism slabQuotientMapU.{u}) :=
  isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space isProperMap_slabQuotientMap.{u}

/-- **Ordinary positive contrast (full faithfulness / cell-likeness).** On this exact same proper
surjection `p : Q × [0, 1] ⟶ Y`, the **ordinary** (non-hypercomplete) inverse image
`p^* : Shv(ULift Y) ⟶ Shv(ULift (Q × [0, 1]))` IS fully faithful (so its unit `F' ⟶ p_* p^* F'`
is invertible for every `F' ∈ Shv(ULift Y)`), proved via open–closed recollement at `{y}`. -/
theorem isFullyFaithful_sheafPullback_slabQuotientMap :
    SimplicialMap.IsFullyFaithful (sheafPullback slabQuotientMapU.{u}) := by
  let X_U := ULift.{u + 1} TotalSpaceU.{u}
  let Y_U := ULift.{u + 1} SlabQuotientU.{u}
  let pU := slabQuotientMapU.{u}
  let yU := slabPointU.{u}
  let hY := isInfinityTopos_sheavesOfSpace Y_U
  obtain ⟨adjp⟩ := (sheafPullback_isLeftAdjoint pU).nonempty_adjunction
  refine ((sheafPullback_isLeftAdjoint pU).isFullyFaithful_iff_isIso_unit adjp).2 fun F ↦ ?_
  induction F using HomotopyCategory.rec with | mk F => ?_
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (adjp.unit.app (HomotopyCategory.mk F))
  rw [← he]
  let U_open : Opens Y_U := slabPointComplU.{u}
  let U := openSubterminal.{u} U_open
  have hU : IsTruncatedObject (-1) U := isTruncatedObject_openSubterminal U_open
  obtain ⟨π_U, hπ_U, -⟩ := hY.exists_geometricMorphism_slice U
  obtain ⟨jL, hjL, hjL_lex⟩ := isGeometricMorphism_closedSubtopos_ι hY U
  refine CellLikeArbitraryBaseConverse.isIso_of_open_and_closed_recollement hY hU hπ_U hjL e ?_ ?_
  · -- Open half: on `U_open = Y \ {y}`, `p` is a homeomorphism, so `sheafOpenRestriction U_open`
    -- sends the ordinary unit to an isomorphism; transfer to `π_U.inverseImage` via `OpenSubsetSlices`.
    let U_X : Opens X_U := preimageOpens pU U_open
    let j_Y : C(U_open, Y_U) := ⟨Subtype.val, continuous_subtype_val⟩
    let j_X : C(U_X, X_U) := ⟨Subtype.val, continuous_subtype_val⟩
    let p_open : C(U_X, U_open) := pU.restrictPreimage (U_open : Set Y_U)
    have hOpenBase := isLeftAdjointableSquare_sheafDirectImage_open_subset (p := pU) spaces.{u}
      U_open.isOpen
    obtain ⟨adj_jY⟩ := (sheafOpenRestriction_isLeftAdjoint (j := j_Y)
      U_open.isOpenEmbedding' spaces.{u}).nonempty_adjunction
    obtain ⟨adj_jX⟩ := (sheafOpenRestriction_isLeftAdjoint (j := j_X)
      U_X.isOpenEmbedding' spaces.{u}).nonempty_adjunction
    obtain ⟨adjp_open⟩ := (sheafPullback_isLeftAdjoint p_open).nonempty_adjunction
    have hSqIso := (isLeftAdjointable_iff_isIso_pushPullTransform adj_jY adj_jX
      (strictSquareIso (sheafDirectImage_square (p := pU) (i := j_Y) (p' := p_open) (i' := j_X)
        spaces.{u} fun _ ↦ rfl))).1 hOpenBase
    have : IsIso (pushPullTransform adj_jY adj_jX
      (strictSquareIso (sheafDirectImage_square (p := pU) (i := j_Y) (p' := p_open) (i' := j_X)
        spaces.{u} fun _ ↦ rfl)).hom) := hSqIso
    have hUnitOpen : IsIso adjp_open.unit :=
      (isIso_unit_counit_sheafPullback_of_homeomorph slabOpenComplHomeomorphU.{u}
        restrictPreimage_slabQuotientMapU_eq.{u} adjp_open).1
    have hRestIso : IsIso (homMk (e.map (sheafOpenRestriction (j := j_Y)
        U_open.isOpenEmbedding' spaces.{u}))) := by
      rw [← mapHomotopyCategory_map_homMk, he]
      refine (isIso_map_unit_app_iff_of_isIso_pushPullTransform adj_jY adj_jX adjp adjp_open
        (strictSquareIso (sheafDirectImage_square (p := pU) (i := j_Y) (p' := p_open) (i' := j_X)
          spaces.{u} fun _ ↦ rfl)) (HomotopyCategory.mk F)).2 ?_
      exact (NatTrans.isIso_iff_isIso_app adjp_open.unit).1 hUnitOpen _
    -- Transfer along the equivalence `Shv(Y)_{/U} ≃ Shv(U_open)`.
    have hHomSlice := areHomotopic_slicePullback_openSubterminal U_open hπ_U
    have hEqSlice := categoricalEquivalences_slice_openSubterminal U_open
    have hCompIso : IsIso (homMk (e.map (π_U.inverseImage ≫
        simplicialOvercategoryProjection _ ≫
        sheafOpenRestriction (j := j_Y) U_open.isOpenEmbedding' spaces.{u}))) :=
      (hHomSlice.isIso_homMk_map_iff e).2 hRestIso
    obtain ⟨ffSlice⟩ := ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hEqSlice)).1.ordinary
    have hMapIso : IsIso ((mapHomotopyCategory (simplicialOvercategoryProjection _ ≫
        sheafOpenRestriction (j := j_Y) U_open.isOpenEmbedding' spaces.{u})).map
        (homMk (e.map π_U.inverseImage))) := by
      rw [mapHomotopyCategory_map_homMk]
      exact isIso_homMk_of_edge_eq _ _ rfl hCompIso
    exact ffSlice.isIso_of_isIso_map (homMk (e.map π_U.inverseImage))
  · -- Closed half: on the closed subtopos `Shv(Y) \ U ≃ Shv({y})`, apply proper base change
    -- (`isFullyFaithful_closedSubtoposInverseImage_iff`) + `hasTrivialSheafShape_slabFiber`.
    have hProp : IsProperGeometricMorphism (sheafGeometricMorphism pU) :=
      isProperGeometricMorphism_slabQuotientMap.{u}
    have hRange : Set.range slabFiberInclU.{u} = pU ⁻¹' {yU} := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        exact ULift.ext ((slabQuotientMap_eq_slabPoint_iff a.down.1).2 a.down.2)
      · intro hx
        have hm : x.down ∈ slabSet.{u} :=
          (slabQuotientMap_eq_slabPoint_iff x.down).1 (congrArg ULift.down hx)
        exact ⟨ULift.up ⟨x.down, hm⟩, rfl⟩
    have hClosedFF : SimplicialMap.IsFullyFaithful
        (closedSubtoposInverseImage (isLeftExact_sheafPullback pU) U) :=
      (hasTrivialSheafShape_iff_closedSubtopos pU yU
        isClosedEmbedding_slabFiberIncl.{u}.uliftMap.isInducing hRange).1
        hasTrivialSheafShape_slabFiber.{u}
    have hClosedUnit := (isFullyFaithful_closedSubtoposInverseImage_iff (sheafGeometricMorphism pU)
      hProp U hjL hjL_lex adjp).1 hClosedFF (HomotopyCategory.mk F)
    rw [← mapHomotopyCategory_map_homMk, he]
    exact hClosedUnit

/-- **HTT Remark 6.5.4.9.**
Complete formalization of [HTT Remark 6.5.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=705)
(April 9, 2017, printed p. 687):

1. **Stalkwise detection in the hypercomplete setting (first half)**: for every small topological
   space `Y` and continuous map `p : X ⟶ Y`, `Shv(Y)^∧` has enough points and the unit
   `u : F ⟶ p_*^∧ (p^*)^∧ F` is an equivalence if and only if it is an equivalence on stalks at
   every `y ∈ Y` (via `HypercompleteStalkObstruction`).
2. **Pullback-coefficient stalk-vs-fiber-sections failure & hypercomplete unit failure (second
   half)**: for the proper surjection `p = slabQuotientMap : Q × [0, 1] ⟶ Y` of compact metrizable
   spaces with all fibers contractible (and of trivial sheaf shape), there exists a hypercomplete
   sheaf `F = pullbackCounterexampleSheaf ∈ Shv(Y)^∧` such that for every choice of hypercomplete
   pullback `pL` and hypercomplete fiber restriction `jL` to `X_y = p⁻¹({y})`:
   - `pL F ≅ counterexampleSheafHyp` in `h(Shv(Q × [0, 1])^∧)`;
   - the hypercomplete fiber global sections `Γ(X_y, (pL F)|_{X_y}^∧)` are contractible (`IsFinal`),
     whereas the direct-image stalk `(p_*^∧ (pL F))_y` has at least two path components;
   - there is **no** isomorphism in `h(𝒮)` between `(p_*^∧ (pL F))_y` and
     `Γ(X_y, (pL F)|_{X_y}^∧)`;
   - the hypercomplete unit `u_F : F ⟶ p_*^∧ (pL F)` fails to be an isomorphism on stalks at `y`
     (and fails globally, so `(p^*)^∧` is not fully faithful).
3. **Ordinary cell-like contrast on the exact same map `p`**: the ordinary geometric morphism
   `p_* : Shv(Q × [0, 1]) ⟶ Shv(Y)` IS proper and its ordinary inverse image `p^*` IS fully
   faithful. -/
theorem hypercompletePullbackStalkCounterexample :
    IsProperMap slabQuotientMap.{u} ∧
    Function.Surjective slabQuotientMap.{u} ∧
    (∀ y : SlabQuotientU.{u},
      ContractibleSpace (slabQuotientMap.{u} ⁻¹' {y} : Set TotalSpaceU.{u}) ∧
      HasTrivialSheafShape (ULift.{u + 1} (slabQuotientMap.{u} ⁻¹' {y} : Set TotalSpaceU.{u}))) ∧
    IsProperGeometricMorphism (sheafGeometricMorphism slabQuotientMapU.{u}) ∧
    SimplicialMap.IsFullyFaithful (sheafPullback slabQuotientMapU.{u}) ∧
    HasEnoughPoints (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
      SSet.{u + 1}) : SSet.{u + 1}) ∧
    (∃ pL, Nonempty (pL ⊣ SSet.mapHomotopyCategory
      (hypercompleteSheafDirectImage slabQuotientMapU.{u}))) ∧
    (∃ jL, Nonempty (jL ⊣ SSet.mapHomotopyCategory
      (hypercompleteSheafDirectImage slabFiberInclU.{u}))) ∧
    ∀ {pL}, (adjp : pL ⊣ SSet.mapHomotopyCategory
        (hypercompleteSheafDirectImage slabQuotientMapU.{u})) →
      (IsIso (adjp.unit.app (HomotopyCategory.mk pullbackCounterexampleSheaf.{u})) ↔
        ∀ y : ULift.{u + 1} SlabQuotientU.{u},
          IsIso ((SSet.mapHomotopyCategory (hypercompletePointOfSpace y).inverseImage).map
            (adjp.unit.app (HomotopyCategory.mk pullbackCounterexampleSheaf.{u})))) ∧
      Nonempty (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}) ≅
        HomotopyCategory.mk counterexampleSheafHyp.{u}) ∧
      ¬ IsIso ((SSet.mapHomotopyCategory (hypercompletePointOfSpace slabPointU.{u}).inverseImage).map
        (adjp.unit.app (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))) ∧
      ¬ IsIso (adjp.unit.app (HomotopyCategory.mk pullbackCounterexampleSheaf.{u})) ∧
      ¬ IsIso adjp.unit ∧
      ∀ {jL}, (jL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabFiberInclU.{u})) →
        IsEmpty
          ((SSet.mapHomotopyCategory (hypercompletePointOfSpace slabPointU.{u}).inverseImage).obj
              ((SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u})).obj
                (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))) ≅
            (SSet.mapHomotopyCategory
              (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
                SSet.{u + 1}) ≫ sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u})).obj
              (jL.obj (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u})))) := by
  let : (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
      SSet.{u + 1}) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
      SSet.{u + 1}) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
      SSet.{u + 1}) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨Lp, hLp, -⟩ := exists_inverseImage_hypercompleteSheafDirectImage slabQuotientMapU.{u}
  obtain ⟨Lj, hLj, -⟩ := exists_inverseImage_hypercompleteSheafDirectImage slabFiberInclU.{u}
  exact ⟨isProperMap_slabQuotientMap.{u},
    surjective_slabQuotientMap.{u},
    fun y ↦ ⟨contractibleSpace_slabQuotientMap_preimage y,
      hasTrivialSheafShape_slabQuotientMap_preimage y⟩,
    isProperGeometricMorphism_slabQuotientMap.{u},
    isFullyFaithful_sheafPullback_slabQuotientMap.{u},
    hasEnoughPoints_hypercompletion_sheavesOfSpace _,
    ⟨SSet.mapHomotopyCategory Lp, hLp.nonempty_adjunction⟩,
    ⟨SSet.mapHomotopyCategory Lj, hLj.nonempty_adjunction⟩,
    fun adjp ↦
      ⟨isIso_unit_app_hypercomplete_iff_forall_stalk slabQuotientMapU.{u} adjp _,
       nonempty_iso_hypercompletePullback_counterexampleSheaf adjp,
       not_isIso_stalk_unit_pullbackCounterexampleSheaf adjp,
       not_isIso_unit_app_pullbackCounterexampleSheaf adjp,
       not_isIso_unit_hypercomplete_slabQuotientMap adjp,
       fun adjA ↦ isEmpty_iso_stalk_fiberGlobalSections_pullbackCounterexampleSheaf adjp adjA⟩⟩

end

end HigherToposTheory.HypercompletePullbackStalkCounterexample
