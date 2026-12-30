module

public import HigherToposTheory.Chapter7.PostnikovDiagonalSteps
public import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.CanonicalTopologyEffectiveEpimorphisms
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.GiraudAxiomsFromDescent
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.TopologicalStronglySaturated
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Convergent Postnikov towers in ∞-topoi locally of finite homotopy dimension

We prove [HTT Proposition 7.2.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=738)
(April 9, 2017, PDF p. 738, printed p. 720) unconditionally: if an ∞-topos `X` is locally of
homotopy dimension `≤ n` for some `n ≥ -1`, then Postnikov towers in `X` are convergent
(`IsLocallyOfHomotopyDimensionLE.hasConvergentPostnikovTowers`).

This completes the proof begun in `PostnikovTowerLimits`, `PostnikovTowerShift`,
`PostnikovTowerLifts`, `PostnikovDiagonalTower`, `PostnikovDiagonalConnectivity`, and
`PostnikovDiagonalSteps` by discharging the two remaining hypotheses of
`IsInfinityTopos.hasConvergentPostnikovTowers_of_covers_of_parallelEquivalences`:

1. `PullbackOfParallelEquivalences X` holds in every quasicategory by
   `isPullbackSquare_of_isEquivalenceEdge_ι` (`Chapter6.EquivalencePullbackSquares`).
2. **Covers with lifts along `n`-connective morphisms**
   (`IsLocallyOfHomotopyDimensionLE.exists_effectiveEpimorphism_hasNConnectiveLifts`): given a
   small generating family `U : ι → X _⦋0⦌` whose slices have homotopy dimension `≤ n`, each `U i`
   has lifts along `n`-connective morphisms (`HasHomotopyDimensionLE.hasNConnectiveLifts`). For any
   object `y` of `X`, the index type `A = Σ i, (U i ⟶ y)` in the homotopy category is small because
   `X` is locally small (being presentable). The coproduct `W = ∐_{(i, f) : A} U i` admits a
   canonical morphism `c : W ⟶ y`, which is an effective epimorphism since every morphism from a
   generator `U i` into `y` factors through `c` (`IsEffectiveEpimorphism.isIso_of_forall_factors`).
   By the universal property of coproducts in the homotopy category
   (`IsCoproductDiagram.exists_leg_comp`, `IsCoproductDiagram.hom_ext`), `W` inherits
   `HasNConnectiveLifts` from the summands `U i` (`HasNConnectiveLifts.of_isCoproductDiagram`).

The case `n = -1` (`⊥ : WithBot ℕ`) is included via monotonicity of homotopy dimension bounds
(`HasHomotopyDimensionLE.mono`, `IsLocallyOfHomotopyDimensionLE.mono`).

## Main results

* `HasHomotopyDimensionLE.mono` and `IsLocallyOfHomotopyDimensionLE.mono`: monotonicity in the
  homotopy dimension bound.
* `pullbackOfParallelEquivalences`: every quasicategory satisfies `PullbackOfParallelEquivalences`.
* `HasNConnectiveLifts.of_isCoproductDiagram`: coproducts preserve lifts along `n`-connective
  morphisms.
* `IsLocallyOfHomotopyDimensionLE.exists_effectiveEpimorphism_hasNConnectiveLifts`: existence of
  effective epimorphism covers by objects with lifts along `n`-connective morphisms.
* `IsLocallyOfHomotopyDimensionLE.hasConvergentPostnikovTowers`: unconditional **HTT Proposition
  7.2.1.10**.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.PostnikovTowers (HasConvergentPostnikovTowers)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Monotonicity of homotopy dimension -/

/-- Homotopy dimension `≤ m` implies homotopy dimension `≤ n` for `m ≤ n`. -/
theorem HasHomotopyDimensionLE.mono {C : SSet.{u}} {t : C _⦋0⦌} {m n : WithBot ℕ}
    (hm : HasHomotopyDimensionLE C t m) (hmn : m ≤ n) : HasHomotopyDimensionLE C t n := by
  intro x f hf
  refine hm x f (hf.mono ?_)
  cases m with
  | bot => exact bot_le
  | coe m =>
    cases n with
    | bot => exact absurd hmn (by simp)
    | coe n => exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (WithBot.coe_le_coe.1 hmn))

/-- Being locally of homotopy dimension `≤ m` implies being locally of homotopy dimension `≤ n`
for `m ≤ n`. -/
theorem IsLocallyOfHomotopyDimensionLE.mono {C : SSet.{v}} {m n : WithBot ℕ}
    (hm : IsLocallyOfHomotopyDimensionLE.{u} C m) (hmn : m ≤ n) :
    IsLocallyOfHomotopyDimensionLE.{u} C n := by
  obtain ⟨ι, U, hgen, hdim⟩ := hm
  exact ⟨ι, U, hgen, fun i ↦ (hdim i).mono hmn⟩

/-! ### Parallel-equivalence pullback squares -/

/-- Squares with two parallel equivalences along the first factor are pullback squares in every
quasicategory (`isPullbackSquare_of_isEquivalenceEdge_ι`). -/
theorem pullbackOfParallelEquivalences (C : SSet.{u}) [C.Quasicategory] :
    PullbackOfParallelEquivalences C :=
  fun σ h₀ h₁ ↦ isPullbackSquare_of_isEquivalenceEdge_ι σ h₀ h₁

/-! ### Coproducts and covers with lifts along `n`-connective morphisms -/

/-- **Coproducts preserve lifts along `n`-connective morphisms.** Let `q` be a coproduct diagram in
a quasicategory `C`. If every summand of `q` has lifts along `n`-connective morphisms, then so does
the cone point `colimitConeApex q`. -/
theorem HasNConnectiveLifts.of_isCoproductDiagram {A : Type u} {C : SSet.{u}} [C.Quasicategory]
    {q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C} (hq : IsCoproductDiagram q)
    {n : WithBot (WithTop ℕ)}
    (h : ∀ a : A, HasNConnectiveLifts n ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a))) :
    HasNConnectiveLifts n (colimitConeApex q) := by
  intro x y s hs g
  choose l hl using fun a : A ↦
    h a s hs (homMk (colimitConeLeg q (discreteVertex a)) ≫ g)
  obtain ⟨χ, hχ⟩ := hq.exists_leg_comp l
  refine ⟨χ, hq.hom_ext fun a ↦ ?_⟩
  rw [← Category.assoc, hχ a, hl a]

/-- **Covers by coproducts of generators with lifts.** Let `X` be an ∞-topos generated under small
colimits by a small family `U : ι → X _⦋0⦌` of objects having lifts along `m`-connective morphisms.
Then every object `y` of `X` admits an effective epimorphism `W ⟶ y` from a small coproduct `W` of
copies of the generators `U i` which also has lifts along `m`-connective morphisms. -/
theorem GeneratesUnderSmallColimits.exists_effectiveEpimorphism_hasNConnectiveLifts
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {ι : Type u} {U : ι → X _⦋0⦌}
    (hgen : GeneratesUnderSmallColimits.{u} (Set.range U)) {m : WithBot (WithTop ℕ)}
    (hU : ∀ i : ι, HasNConnectiveLifts m (U i)) (y : X _⦋0⦌) :
    ∃ (W : X _⦋0⦌) (c : Edge W y), IsEffectiveEpimorphism c ∧ HasNConnectiveLifts m W := by
  let := hX.quasicategory_ambient
  have hloc : IsLocallySmallQuasicategory.{u, u + 1} X := hX.isPresentableQuasicategory.1.1
  let A : Type (u + 1) := Σ i : ι, (HomotopyCategory.mk (U i) ⟶ HomotopyCategory.mk y)
  have (i : ι) : Small.{u} (HomotopyCategory.mk (U i) ⟶ HomotopyCategory.mk y) :=
    small_hom_of_isEssentiallySmallSpace (hloc (U i) y)
  have : Small.{u} A := inferInstance
  have : FunctorToTypes.Small.{u} (nerve (Discrete A)) :=
    LocalMorphismClasses.small_nerve_discrete A
  obtain ⟨q₀, hq_diag, hq_colim⟩ := hX.admitsSmallColimits (discreteDiagram fun a : A ↦ U a.1)
  let q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}) ⟶ X := q₀
  have hq : IsCoproductDiagram q := hq_colim
  have hdiag (a : A) : (colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a) = U a.1 := by
    change (simplicialRightConeDiagram.app (nerve (Discrete A)) ≫ q₀).app (op ⦋0⦌)
      (discreteVertex a) = U a.1
    rw [hq_diag]
    exact discreteDiagram_app_zero (fun a : A ↦ U a.1) a
  obtain ⟨χ, hχ⟩ := hq.exists_leg_comp fun a : A ↦
    eqToHom (congrArg HomotopyCategory.mk (hdiag a)) ≫ a.2
  obtain ⟨c, hc⟩ : ∃ c : Edge (colimitConeApex q) y, homMk c = χ :=
    exists_edge_of_homotopyCategory_hom χ
  refine ⟨colimitConeApex q, c, ?_, ?_⟩
  · have := small_simplexCategoryNerve_op.{u, u + 1}
    have hUniv := hX.hasSmallUniversalColimits
    have hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
        ∃ v, IsInfinityColimit d v :=
      fun K _ d ↦ exists_isInfinityColimit_of_admitsSmallColimits hX.admitsSmallColimits K d
    refine (isEffectiveEpimorphism_iff_forall_isIso (hUniv (simplexCategoryNerve.{u + 1}).op)
      (fun d ↦ hColim _ d) c).2 fun mono ⟨k, hk⟩ ↦ ?_
    refine IsEffectiveEpimorphism.isIso_of_forall_factors hUniv hColim hgen
      (isEffectiveEpimorphism_id y) mono ?_
    rintro _ ⟨i, rfl⟩ f
    let a : A := ⟨i, f⟩
    refine ⟨eqToHom (congrArg HomotopyCategory.mk (hdiag a).symm) ≫
      homMk (colimitConeLeg q (discreteVertex a)) ≫ k, ?_⟩
    rw [Category.assoc, Category.assoc, hk, hc, hχ a, ← Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp, HomotopyCategory.homMk_id, Category.comp_id]
  · refine HasNConnectiveLifts.of_isCoproductDiagram hq fun a ↦ ?_
    rw [hdiag a]
    exact hU a.1

/-- **Covers with lifts along `n`-connective morphisms.** If an ∞-topos `X` is locally of homotopy
dimension `≤ n`, then every object `y` of `X` admits an effective epimorphism `W ⟶ y` from an
object `W` that has lifts along `n`-connective morphisms. -/
theorem IsLocallyOfHomotopyDimensionLE.exists_effectiveEpimorphism_hasNConnectiveLifts
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} X n) (y : X _⦋0⦌) :
    ∃ (W : X _⦋0⦌) (c : Edge W y), IsEffectiveEpimorphism c ∧
      HasNConnectiveLifts (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) W := by
  obtain ⟨ι, U, hgen, hdim⟩ := hn
  exact hgen.exists_effectiveEpimorphism_hasNConnectiveLifts hX
    (fun i ↦ (hdim i).hasNConnectiveLifts hX.connectivityAmbient) y

/-! ### HTT Proposition 7.2.1.10 -/

/-- Unconditional connectivity of the base legs of limit towers in an ∞-topos locally of homotopy
dimension `≤ n` (the claim "we can take `k = 0`" in the proof of HTT Proposition 7.2.1.10). -/
theorem IsLocallyOfHomotopyDimensionLE.limitTowerBaseConnective {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} X n) (m : ℕ) :
    LimitTowerBaseConnective X m := by
  let := hX.connectivityAmbient.quasicategory
  have hStep : DiagonalTowerStepsConnective X :=
    diagonalTowerStepsConnective hX.connectivityAmbient hX.exists_isLimitDiagram_horn22
      (pullbackOfParallelEquivalences X)
  cases n with
  | bot =>
    have h0 : IsLocallyOfHomotopyDimensionLE.{u} X (0 : ℕ) := hn.mono bot_le
    exact forall_limitTowerBaseConnective hX.connectivityAmbient hX.exists_isLimitDiagram_horn22
      hStep (limitTowerBaseConnective_zero_of_covers hX.connectivityAmbient 0
        (h0.exists_effectiveEpimorphism_hasNConnectiveLifts hX)) m
  | coe n =>
    exact forall_limitTowerBaseConnective hX.connectivityAmbient hX.exists_isLimitDiagram_horn22
      hStep (limitTowerBaseConnective_zero_of_covers hX.connectivityAmbient n
        (hn.exists_effectiveEpimorphism_hasNConnectiveLifts hX)) m

/-- Unconditional connectivity of the legs of limit towers in an ∞-topos locally of homotopy
dimension `≤ n` (criterion `(∗)` of HTT Remark 5.5.6.27). -/
theorem IsLocallyOfHomotopyDimensionLE.limitTowerLegsConnective {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} X n) :
    LimitTowerLegsConnective X :=
  let := hX.connectivityAmbient.quasicategory
  limitTowerLegsConnective_of_forall_limitTowerBaseConnective (hn.limitTowerBaseConnective hX)

/-- Unconditional equivalence of conditions `(1)` and `(2)` of HTT Proposition 5.5.6.26 in an
∞-topos locally of homotopy dimension `≤ n`. -/
theorem IsLocallyOfHomotopyDimensionLE.postnikovCriterion {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} X n) :
    PostnikovCriterion X :=
  hX.postnikovCriterion_of_forall hn fun _ hF hP ↦
    hX.isPostnikovTower_of_isLimitTower (hn.limitTowerLegsConnective hX) hF hP

/-- **HTT Proposition 7.2.1.10.** Let `X` be an ∞-topos which is locally of homotopy dimension
`≤ n` for some `n ≥ -1`. Then Postnikov towers in `X` are convergent. -/
theorem IsLocallyOfHomotopyDimensionLE.hasConvergentPostnikovTowers {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} X n) :
    letI := hX.connectivityAmbient.quasicategory
    HasConvergentPostnikovTowers X :=
  hX.hasConvergentPostnikovTowers_of_postnikovCriterion (hn.postnikovCriterion hX)

end

end HigherToposTheory
