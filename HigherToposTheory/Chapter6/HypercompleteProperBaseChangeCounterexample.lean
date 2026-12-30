module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.ClosedBaseChange
public import HigherToposTheory.Chapter7.CoveringDimensionSpheres
public import HigherToposTheory.Chapter7.HypercompleteSheaves
public import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf

import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.StrictArrowDiagrams
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeStageSheaves
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter7.ClosedSubspaceSheaves
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.CoveringDimensionEuclidean
import HigherToposTheory.Chapter7.DirectImageStalks
import HigherToposTheory.Chapter7.HomotopyDimension
import HigherToposTheory.Chapter7.HypercompletionInverseImages
import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import HigherToposTheory.Chapter7.LocalSurjectivityOnSections
import HigherToposTheory.Chapter7.OpenRestriction
import HigherToposTheory.Chapter7.PosetSquareFamilies
import HigherToposTheory.Chapter7.RelativeLocalFillers
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.SiftedColimitProducts
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Failure of proper base change for hypercomplete sheaves

[HTT Counterexample 6.5.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=700)
(April 9, 2017, printed p. 682).

Let `Q = [0, 1]^ℕ` be the Hilbert cube, `X = Q × [0, 1]`, `π : Q × [0, 1] ⟶ [0, 1]` the proper
projection onto the second factor, `ψ : * ↪ [0, 1]` the closed inclusion of the point `0`, and
`ψ' : Q ↪ Q × [0, 1]`, `π' : Q ⟶ *` the corresponding base-change maps. For ordinary sheaves of
spaces `Shv(-)`, the proper base change theorem (`isLeftAdjointableSquare_sheafDirectImage_spaces`)
asserts that the induced square of direct-image functors is left adjointable.

This module constructs an explicit hypercomplete sheaf `G ∈ Shv(Q × [0, 1])^` for which:
- `G(Q × [0, ε))` is empty for every `ε > 0`, so the stalk `ψ^* (π_* G)` at `0` is empty;
- `ψ'^* G ⟶ 1` is `∞`-connective in `Shv(Q)`, so the hypercomplete pullback `(ψ'^*)^∧ G` is
  terminal, and hence `π'_* ((ψ'^*)^∧ G)` is terminal (nonempty).

The failure of base change is the assertion for which the source gives the counterexample. The
printed item itself is only partly formalized: `G` is not the sheaf `F` which the source sketches.
There `F` is built from the empty stack by adjoining sections, paths and higher homotopies. Here `G`
is a countable product of direct images of hypercomplete sheaves on the finite-dimensional cubes
`[0, 1]^{n + 1} × {1 / (n + 1)}`. It is hypercomplete, it is `∞`-connective on `Q × {0}`
(`isNConnective_top_sheafInverseImage_counterexampleSheaf`), and it has no sections over any
neighborhood of `Q × {0}` (`isEmpty_sheafSections_counterexampleSheaf`). Not formalized are the
sheaf `F`, its `∞`-connectivity on `Q × {0}`, and the assertion that its hypercompletion has no
section over a neighborhood of `Q × {0}`.

## Main results

* `not_isIso_pushPullTransform_hypercompleteProperBaseChange`: the base change map
  `ψ^* π_* ⟶ π'_* ψ'^*` of hypercomplete sheaves is not an equivalence, for every choice of the left
  adjoints `ψ^*` and `ψ'^*`. These left adjoints exist
  (`exists_inverseImage_hypercompleteProperBaseChangeZeroIncl`,
  `exists_inverseImage_hypercompleteProperBaseChangeFiberIncl`), so the statement is not vacuous.
* `exists_hypercomplete_baseChange_not_isIso`: the failure at the object `G`.
* `not_isLeftAdjointableSquare_hypercompletion_sheafDirectImage`: the same result for the square of
  direct image functors.
* `hypercompletion_sheavesOfSpace_hilbertCube_ne_top`: `Shv(Q)` is not hypercomplete. This is a
  consequence of the counterexample; the source does not state it there.
-/

public section

open CategoryTheory Opposite SSet Set TopologicalSpace Topology
open LeanFormalizations.Quasicategories
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: The Hilbert cube and the proper base change square -/

/-- The Hilbert cube `Q = [0, 1]^ℕ`. -/
abbrev HilbertCube : Type := ℕ → unitInterval

/-- The finite-dimensional unit cube `[0, 1]^m`. -/
abbrev UnitCube (m : ℕ) : Type := Fin m → unitInterval

/-- Universe-lifted Hilbert cube in `Type u`. -/
abbrev HilbertCubeU : Type u := ULift.{u, 0} HilbertCube

/-- Universe-lifted unit interval `[0, 1]` in `Type u`. -/
abbrev IntervalU : Type u := ULift.{u, 0} unitInterval

/-- Total space `Q × [0, 1]` in `Type u`. -/
abbrev TotalSpaceU : Type u := HilbertCubeU.{u} × IntervalU.{u}

/-- One-point space `*` in `Type u`. -/
abbrev PointU : Type u := PUnit.{u + 1}

/-- Universe-lifted finite-dimensional cube `[0, 1]^m` in `Type u`. -/
abbrev UnitCubeU (m : ℕ) : Type u := ULift.{u, 0} (UnitCube m)

/-- Proper projection `π : Q × [0, 1] ⟶ [0, 1]`. -/
@[expose] def properBaseChangeProj : C(TotalSpaceU.{u}, IntervalU.{u}) :=
  ContinuousMap.snd

/-- Closed inclusion `ψ : * ↪ [0, 1]` of the point `0`. -/
@[expose] def properBaseChangeZeroIncl : C(PointU.{u}, IntervalU.{u}) :=
  ContinuousMap.const _ (ULift.up (0 : unitInterval))

/-- Proper projection `π' : Q ⟶ *`. -/
@[expose] def properBaseChangeFiberProj : C(HilbertCubeU.{u}, PointU.{u}) :=
  ContinuousMap.const _ PUnit.unit

/-- Closed inclusion `ψ' : Q ↪ Q × [0, 1]` of the fiber `Q × {0}`. -/
@[expose] def properBaseChangeFiberIncl : C(HilbertCubeU.{u}, TotalSpaceU.{u}) :=
  ⟨fun q ↦ (q, ULift.up (0 : unitInterval)), continuous_id.prodMk continuous_const⟩

theorem properBaseChange_comm (w : HilbertCubeU.{u}) :
    properBaseChangeProj (properBaseChangeFiberIncl w) =
      properBaseChangeZeroIncl (properBaseChangeFiberProj w) :=
  rfl

theorem properBaseChange_fiber_surj (x : TotalSpaceU.{u}) (z : PointU.{u})
    (h : properBaseChangeProj x = properBaseChangeZeroIncl z) :
    ∃ w : HilbertCubeU.{u},
      properBaseChangeFiberIncl w = x ∧ properBaseChangeFiberProj w = z :=
  ⟨x.1, Prod.ext rfl h.symm, Subsingleton.elim _ _⟩

theorem isProperMap_properBaseChangeProj : IsProperMap (properBaseChangeProj.{u}) :=
  properBaseChangeProj.continuous.isProperMap

theorem isProperMap_properBaseChangeFiberProj : IsProperMap (properBaseChangeFiberProj.{u}) :=
  properBaseChangeFiberProj.continuous.isProperMap

theorem isClosedEmbedding_properBaseChangeZeroIncl :
    IsClosedEmbedding (properBaseChangeZeroIncl.{u}) :=
  properBaseChangeZeroIncl.continuous.isClosedEmbedding fun _ _ _ ↦ Subsingleton.elim _ _

theorem isClosedEmbedding_properBaseChangeFiberIncl :
    IsClosedEmbedding (properBaseChangeFiberIncl.{u}) :=
  properBaseChangeFiberIncl.continuous.isClosedEmbedding fun _ _ h ↦ congrArg Prod.fst h

/-- Positive contrast: on non-hypercomplete sheaves of spaces `Shv(-)`, the proper base change
square for `Q × [0, 1] ⟶ [0, 1]` along `{0} ↪ [0, 1]` **is** left adjointable
(`isLeftAdjointableSquare_sheafDirectImage_spaces`). -/
theorem isLeftAdjointableSquare_nonHypercomplete_properBaseChange :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u})
      (i := uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u})
      (p' := uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})
      (i' := uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u})
      spaces.{u} fun w ↦ congrArg ULift.up (properBaseChange_comm w.down))) :=
  isLeftAdjointableSquare_sheafDirectImage_spaces
    isProperMap_properBaseChangeProj
    isProperMap_properBaseChangeFiberProj
    isClosedEmbedding_properBaseChangeZeroIncl
    isClosedEmbedding_properBaseChangeFiberIncl
    properBaseChange_comm
    properBaseChange_fiber_surj

/-! ### Section 2: Covering dimension of finite cubes and hypercompleteness of `Shv(D^m)` -/

/-- The cube `[0, 1]^m` has covering dimension at most `m`, as a subspace of `ℝ^m`. -/
theorem hasCoveringDimLE_unitCube (m : ℕ) : HasCoveringDimLE (UnitCube m) m := by
  simpa using hasCoveringDimLE_of_isEmbedding (E := Fin m → ℝ)
    (IsEmbedding.piMap fun _ : Fin m ↦ (IsEmbedding.subtypeVal : IsEmbedding ((↑) : unitInterval →
      ℝ)))

/-- Every finite-dimensional unit cube `[0, 1]^m` has hypercomplete sheaf `∞`-topos `Shv([0, 1]^m)`.
-/
theorem hypercompletion_sheavesOfSpace_unitCube_eq_top (m : ℕ) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} (UnitCubeU.{u} m)) spaces.{u} : SSet.{u + 1}) =
      ⊤ := by
  have hdim : HasCoveringDimLE (UnitCubeU.{u} m) m :=
    (hasCoveringDimLE_unitCube m).of_homeomorph (Homeomorph.ulift.{u, 0}).symm
  exact hdim.hypercompletion_eq_top_of_paracompactSpace

/-- The unit interval `[0, 1]` has hypercomplete sheaf `∞`-topos `Shv([0, 1])`. -/
theorem hypercompletion_sheavesOfSpace_interval_eq_top :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} : SSet.{u + 1}) =
      ⊤ := by
  have hdim : HasCoveringDimLE IntervalU.{u} 1 :=
    hasCoveringDimLE_one_unitInterval.of_homeomorph (Homeomorph.ulift.{u, 0}).symm
  exact hdim.hypercompletion_eq_top_of_paracompactSpace

/-- The one-point space `*` has hypercomplete sheaf `∞`-topos `Shv(*)`. -/
theorem hypercompletion_sheavesOfSpace_point_eq_top :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1}) = ⊤ := by
  have hdim : HasCoveringDimLE PointU.{u} 0 :=
    (hasCoveringDimLE_unitCube 0).of_homeomorph
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ Fin.elim0
        left_inv := fun f ↦ funext fun i ↦ Fin.elim0 i
        right_inv := fun _ ↦ rfl }
  exact hdim.hypercompletion_eq_top_of_paracompactSpace

/-! ### Section 3: Left exactness and `∞`-connectivity preservation of closed `sheafInverseImage` -/

section InverseImageConnectivity

open CategoryTheory.Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open HigherToposTheory.CompactOrOpen HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality
open SSet.HomotopyCategory (homMk)

set_option backward.isDefEq.respectTransparency false in
/-- For a locally compact Hausdorff space `Y` and any compact subset `K ⊆ Y`, the composite
`sheavesToKSheaves ≫ kSheafEvaluation K : Shv(Y; spaces) ⟶ spaces` preserves finite limit
diagrams. -/
private theorem isLimitDiagram_sheavesToKSheaves_eval {Y : Type (u + 1)} [TopologicalSpace Y]
    [T2Space Y] [LocallyCompactSpace Y] [Small.{u} Y] (K : CompactSubsets Y)
    {L : SSet.{u + 1}} [L.Finite]
    (c : simplicialLeftCone L ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}))
    (hc : IsLimitDiagram c) :
    IsLimitDiagram (c ≫ sheavesToKSheaves Y spaces.{u} hasLeftExactFilteredColimits_spaces ≫
      kSheafEvaluation spaces.{u} K) := by
  let Q (S : CompactOrOpen Y) : Prop := IsOpen S.1
  let J : SSet.{u + 1} := nerve (posetSubAbove Q (fromCompact K))ᵒᵖ
  have hSmall : FunctorToTypes.Small.{u} J := by
    have : Small.{u} (CompactOrOpen Y) := by
      have : Small.{u} (Set Y) := small_of_injective (β := Set (Shrink.{u} Y))
        (Set.image_injective.2 (equivShrink Y).injective)
      infer_instance
    exact small_nerve_op
  have hFilt : IsFiltered J := isFiltered_nerve_op_posetSubAbove
    (⟨⟨Set.univ, Or.inr isOpen_univ⟩, Set.subset_univ _, isOpen_univ⟩)
    fun a ha b hb ↦ ⟨⟨a.1 ∩ b.1, Or.inr (ha.2.inter hb.2)⟩,
      ⟨Set.subset_inter ha.1 hb.1, ha.2.inter hb.2⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩
  obtain ⟨Lcol⟩ := hasLeftExactFilteredColimits_spaces.{u} J hFilt
  -- Build the cone of functors `J▹ ⟶ Fun(Shv(Y), spaces)` from `sheafExtension` and `posetCocone`.
  let Shv := (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})
  let extF : Shv ⟶ (ihom (nerve (CompactOrOpen Y)ᵒᵖ)).obj spaces.{u} :=
    sheafExtension Y spaces.{u} hasLeftExactFilteredColimits_spaces ≫
      (compactOrOpenSheaves Y spaces.{u}).ι
  let g : Shv ⟶ (ihom (simplicialRightCone J)).obj spaces.{u} :=
    extF ≫ (pre (posetCocone Q (fromCompact K))).app spaces.{u}
  let q : simplicialRightCone J ⟶ (ihom Shv).obj spaces.{u} :=
    curry ((β_ Shv (simplicialRightCone J)).hom ≫ uncurry g)
  have hg : uncurry g = (posetCocone Q (fromCompact K) ▷ Shv) ≫ uncurry extF := by
    dsimp only [g]
    rw [uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange, Category.assoc]
    rfl
  have hq_eval (F : Shv _⦋0⦌) :
      q ≫ evalAtVertex F spaces.{u} =
        posetCocone Q (fromCompact K) ≫ (functionSpaceVertexEquiv _ spaces.{u}).symm
          (extF.app (op ⦋0⦌) F) := by
    rw [comp_evalAtVertex]
    dsimp only [q]
    rw [uncurry_curry, ← Category.assoc, lift_braiding_hom, hg, ← Category.assoc]
    have h1' : lift (𝟙 (simplicialRightCone J)) (SSet.const F) ≫
        (posetCocone Q (fromCompact K) ▷ Shv) =
        posetCocone Q (fromCompact K) ≫ lift (𝟙 _) (SSet.const F) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    have h2 : lift (𝟙 (nerve (CompactOrOpen Y)ᵒᵖ)) (SSet.const F) ≫ uncurry extF =
        (functionSpaceVertexEquiv _ spaces.{u}).symm (extF.app (op ⦋0⦌) F) := by
      let H := (functionSpaceVertexEquiv _ spaces.{u}).symm (extF.app (op ⦋0⦌) F)
      have hF : extF.app (op ⦋0⦌) F = functionSpaceVertexEquiv _ spaces.{u} H :=
        (Equiv.apply_symm_apply _ _).symm
      have hev : (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ Shv) ≫ extF =
          SSet.yonedaEquiv.symm (extF.app (op ⦋0⦌) F) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
      calc
        lift (𝟙 _) (SSet.const F) ≫ uncurry extF
          = lift (𝟙 _) (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))) ≫
              (_ ◁ (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ Shv)) ≫ uncurry extF := by
            rw [← Category.assoc, lift_whiskerLeft, SSet.const_comp]
            rfl
        _ = lift (𝟙 _) (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))) ≫
              uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ spaces.{u} H)) := by
            rw [← uncurry_natural_left, hev, hF]
        _ = H := by
            rw [uncurry_functionSpaceVertex, lift_fst_assoc, Category.id_comp]
    exact (congrArg (· ≫ uncurry extF) h1').trans (by rw [Category.assoc, h2])
  have hq_colim (x : (simplicialLeftCone L) _⦋0⦌) :
      IsColimitDiagram (q ≫ evalAtVertex (c.app (op ⦋0⦌) x) spaces.{u}) := by
    rw [hq_eval]
    let F := c.app (op ⦋0⦌) x
    let H := (functionSpaceVertexEquiv _ spaces.{u}).symm (extF.app (op ⦋0⦌) F)
    have hH : FullInclusionKanExtension.IsPointwiseLeftKan (posetObjProp Q) H := by
      have hmem : extF.app (op ⦋0⦌) F ∈ (compactOrOpenSheaves Y spaces.{u}).obj (op ⦋0⦌) :=
        ((sheafExtension Y spaces.{u} hasLeftExactFilteredColimits_spaces).app (op ⦋0⦌) F).2
      have hF : functionSpaceVertexEquiv _ spaces.{u} H = extF.app (op ⦋0⦌) F :=
        Equiv.apply_symm_apply _ _
      exact ((mem_compactOrOpenSheaves_iff_isSheaf H).1 (hF ▸ hmem)).2
    by_cases hK : IsOpen K.1
    · exact isColimitDiagram_posetCocone_of_prop H hK
    · exact (isPointwiseLeftKan_posetObjProp_iff Q H).1 hH _ hK
  -- Helper: evaluating `q` at a vertex `v` of `J▹` equals `extF ≫ evalAtVertex (posetCocone v)`.
  have hq_vert (v : (simplicialRightCone J) _⦋0⦌) :
      (functionSpaceVertexEquiv Shv spaces.{u}).symm (q.app (op ⦋0⦌) v) =
        extF ≫ evalAtVertex ((posetCocone Q (fromCompact K)).app (op ⦋0⦌) v) spaces.{u} := by
    apply (functionSpaceVertexEquiv Shv spaces.{u}).injective
    rw [Equiv.apply_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    rw [uncurry_functionSpaceVertex]
    have hv : SSet.yonedaEquiv.symm (q.app (op ⦋0⦌) v) =
        (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ q := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rw [hv, uncurry_natural_left]
    dsimp only [q]
    rw [uncurry_curry, ← Category.assoc]
    have h2 : (Shv ◁ SSet.const v) ≫ (β_ Shv (simplicialRightCone J)).hom ≫
        (posetCocone Q (fromCompact K) ▷ Shv) =
        fst Shv (Δ[0] : SSet.{u + 1}) ≫
          lift (SSet.const ((posetCocone Q (fromCompact K)).app (op ⦋0⦌) v)) (𝟙 Shv) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
      exact Prod.ext (congrArg (fun f : (Δ[0] : SSet.{u + 1}) ⟶ _ ↦ f.app d p.2)
        (SSet.const_comp v (posetCocone Q (fromCompact K)))) rfl
    rw [hg, ← Category.assoc, Category.assoc (Shv ◁ SSet.const v), h2, Category.assoc,
      ← comp_evalAtVertex, Category.assoc]
  -- Base vertices of `q` are open evaluations `sheafEvaluation spaces.{u} U`.
  have hbase (i : J _⦋0⦌) :
      IsLimitDiagram (c ≫ (functionSpaceVertexEquiv Shv spaces.{u}).symm
        ((simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) i)) := by
    obtain ⟨U, hU⟩ := nerveVertex_surjective i
    have hU' : IsOpen U.unop.1.1 := U.unop.2.2
    let V : Opens Y := ⟨U.unop.1.1, hU'⟩
    have hv : (functionSpaceVertexEquiv Shv spaces.{u}).symm
        ((simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) i) =
        sheafEvaluation spaces.{u} V := by
      change (functionSpaceVertexEquiv Shv spaces.{u}).symm
        (q.app (op ⦋0⦌) ((simplicialRightConeDiagram.app J).app (op ⦋0⦌) i)) = _
      rw [hq_vert]
      have hp : (posetCocone Q (fromCompact K)).app (op ⦋0⦌)
          ((simplicialRightConeDiagram.app J).app (op ⦋0⦌) i) =
          (iU Y).app (op ⦋0⦌) (posetOpVertex V) := by
        rw [← hU]
        exact (ConcreteCategory.congr_hom (congr_app (posetCocone_inl Q (fromCompact K)) (op ⦋0⦌))
          (posetOpVertex U.unop)).trans (ComposableArrows.ext₀ rfl)
      rw [hp, ← pre_app_comp_evalAtVertex (iU Y) (posetOpVertex V) spaces.{u}]
      dsimp only [extF]
      rw [Category.assoc, ← Category.assoc ((compactOrOpenSheaves Y spaces.{u}).ι),
        ← restrictionToSheaves_ι Y spaces.{u}, ← Category.assoc, ← Category.assoc,
        sheafExtension_restrictionToSheaves, Category.id_comp]
      rfl
    rw [hv]
    exact (isLimitDiagram_sheavesOfSpace_iff_of_finite admitsFiniteColimits_op_spaces c).1 hc V
  -- Apex of `q` is `sheavesToKSheaves ≫ kSheafEvaluation K`.
  have hapex : (functionSpaceVertexEquiv Shv spaces.{u}).symm (colimitConeApex q) =
      sheavesToKSheaves Y spaces.{u} hasLeftExactFilteredColimits_spaces ≫
        kSheafEvaluation spaces.{u} K := by
    have hv : colimitConeApex q = q.app (op ⦋0⦌) (simplicialRightConeVertex J) := rfl
    rw [hv, hq_vert]
    have hp : (posetCocone Q (fromCompact K)).app (op ⦋0⦌) (simplicialRightConeVertex J) =
        (iK Y).app (op ⦋0⦌) (compactVertex K) := by
      have h1 : (posetCocone Q (fromCompact K)).app (op ⦋0⦌) (simplicialRightConeVertex J) =
          posetOpVertex (fromCompact K) := by
        have h := congrArg SSet.yonedaEquiv (posetCocone_inr Q (fromCompact K))
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
        exact h
      exact h1.trans (iK_compactVertex K).symm
    rw [hp, ← pre_app_comp_evalAtVertex (iK Y) (compactVertex K) spaces.{u}]
    dsimp only [extF]
    rw [Category.assoc, ← Category.assoc ((compactOrOpenSheaves Y spaces.{u}).ι),
      ← restrictionToKSheaves_ι Y spaces.{u} hasLeftExactFilteredColimits_spaces,
      kSheafEvaluation, sheavesToKSheaves]
    simp only [Category.assoc]
  rw [← hapex]
  exact Lcol.isLimitDiagram_comp_of_pointwise_colimitDiagram c q hq_colim hbase

set_option backward.isDefEq.respectTransparency false in
/-- For any continuous injective map `i : Z ⟶ Y` of locally compact Hausdorff spaces, the sheaf
restriction `sheafInverseImage` is left exact (preserves all finite limits). -/
theorem isLeftExact_sheafInverseImage {Z Y : Type (u + 1)} [TopologicalSpace Z] [TopologicalSpace Y]
    [T2Space Z] [T2Space Y] [LocallyCompactSpace Z] [LocallyCompactSpace Y]
    [Small.{u} Z] [Small.{u} Y] {i : C(Z, Y)} (hi : Function.Injective i) :
    IsLeftExact (sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
      admitsSmallLimits_spaces hi) := by
  let L := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces hi
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_sheavesOfSpace Y admitsFiniteColimits_op_spaces) L).2 fun K _ q hq ↦ ?_
  have hcat := CompactOrOpen.categoricalEquivalences_sheavesToKSheaves Z spaces.{u}
    hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
  refine (isLimitDiagram_comp_iff_of_categoricalEquivalences hcat _).1 ?_
  have hhom := (areHomotopic_sheafInverseImage_sheavesToKSheaves (C := spaces.{u})
    hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces hi).comp_left q
  rw [Category.assoc]
  refine (isLimitDiagram_iff_of_areHomotopic hhom).2 ?_
  rw [← Category.assoc]
  let : ((ihom (nerve (CompactSubsets Z)).op).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  refine isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) _
    (isLimitDiagram_functor_of_pointwise _ fun x ↦ ?_)
  obtain ⟨K_Z, rfl⟩ := compactVertex_surjective x
  change IsLimitDiagram ((q ≫ sheavesToKSheaves Y spaces.{u} hasLeftExactFilteredColimits_spaces ≫
    kSheafRestriction hi spaces.{u}) ≫ kSheafEvaluation spaces.{u} K_Z)
  rw [Category.assoc, Category.assoc, kSheafRestriction_kSheafEvaluation]
  exact isLimitDiagram_sheavesToKSheaves_eval (imageCompacts i K_Z) q hq

/-! #### Stalkwise `π₀`-surjectivity and `∞`-connectivity preservation -/

/-- `π₀` commutes with arbitrary small colimits of simplicial sets. -/
private def piZeroColimitEquiv {J : Type u} [SmallCategory J] (D : J ⥤ SSet.{u}) :
    π₀ (colimit D) ≃ colimit (D ⋙ π₀Functor.{u}) :=
  let c0 := isColimitOfPreserves (SSet.evaluation.obj (op ⦋0⦌)) (colimit.isColimit D)
  let c1 := isColimitOfPreserves (SSet.evaluation.obj (op ⦋1⦌)) (colimit.isColimit D)
  let cocone0 : Cocone (D ⋙ SSet.evaluation.obj (op ⦋0⦌)) :=
    { pt := colimit (D ⋙ π₀Functor.{u})
      ι :=
        { app j := TypeCat.ofHom fun x ↦ colimit.ι (D ⋙ π₀Functor.{u}) j (π₀.mk x)
          naturality j k u := by
            ext x
            change colimit.ι (D ⋙ π₀Functor.{u}) k (π₀.mk ((D.map u).app (op ⦋0⦌) x)) =
              colimit.ι (D ⋙ π₀Functor.{u}) j (π₀.mk x)
            exact ConcreteCategory.congr_hom (colimit.w (D ⋙ π₀Functor.{u}) u) (π₀.mk x) } }
  let f0 : (colimit D) _⦋0⦌ ⟶ colimit (D ⋙ π₀Functor.{u}) := c0.desc cocone0
  have hf0 (j : J) (x0 : (D.obj j) _⦋0⦌) :
      f0 ((colimit.ι D j).app (op ⦋0⦌) x0) = colimit.ι (D ⋙ π₀Functor.{u}) j (π₀.mk x0) :=
    ConcreteCategory.congr_hom (c0.fac cocone0 j) x0
  let coconeInv : Cocone (D ⋙ π₀Functor.{u}) :=
    { pt := π₀ (colimit D)
      ι :=
        { app j := π₀Functor.map (colimit.ι D j)
          naturality j k u := by
            change π₀Functor.map (D.map u) ≫ π₀Functor.map (colimit.ι D k) =
              π₀Functor.map (colimit.ι D j) ≫ 𝟙 _
            rw [← π₀Functor.map_comp, colimit.w, Category.comp_id] } }
  { toFun := SSet.π₀.lift f0 fun x₀ x₁ e ↦ by
      obtain ⟨j, e0, he0⟩ := Types.jointly_surjective_of_isColimit c1 e.edge
      have hsrc : x₀ = (colimit.ι D j).app (op ⦋0⦌) ((D.obj j).δ 1 e0) := by
        rw [← e.src_eq, ← he0]
        exact (ConcreteCategory.congr_hom ((colimit.ι D j).naturality _) e0).symm
      have htgt : x₁ = (colimit.ι D j).app (op ⦋0⦌) ((D.obj j).δ 0 e0) := by
        rw [← e.tgt_eq, ← he0]
        exact (ConcreteCategory.congr_hom ((colimit.ι D j).naturality _) e0).symm
      rw [hsrc, htgt, hf0, hf0]
      exact congrArg (colimit.ι (D ⋙ π₀Functor.{u}) j)
        (SSet.π₀.sound (Edge.mk e0 rfl rfl))
    invFun := colimit.desc (D ⋙ π₀Functor.{u}) coconeInv
    left_inv c := by
      obtain ⟨x, rfl⟩ := π₀.mk_surjective c
      obtain ⟨j, x0, hx0⟩ := Types.jointly_surjective_of_isColimit c0 x
      change (colimit.ι D j).app (op ⦋0⦌) x0 = x at hx0
      subst hx0
      change colimit.desc (D ⋙ π₀Functor.{u}) coconeInv (f0 ((colimit.ι D j).app (op ⦋0⦌) x0)) = _
      rw [hf0]
      exact ConcreteCategory.congr_hom (colimit.ι_desc coconeInv j) (π₀.mk x0)
    right_inv c := by
      obtain ⟨j, cj, hcj⟩ := Types.jointly_surjective_of_isColimit
        (colimit.isColimit (D ⋙ π₀Functor.{u})) c
      change colimit.ι (D ⋙ π₀Functor.{u}) j cj = c at hcj
      subst hcj
      obtain ⟨x0, rfl⟩ := π₀.mk_surjective cj
      have hdesc : colimit.desc (D ⋙ π₀Functor.{u}) coconeInv
          (colimit.ι (D ⋙ π₀Functor.{u}) j (π₀.mk x0)) =
          π₀.mk ((colimit.ι D j).app (op ⦋0⦌) x0) :=
        ConcreteCategory.congr_hom (colimit.ι_desc coconeInv j) (π₀.mk x0)
      change SSet.π₀.lift f0 _ (colimit.desc (D ⋙ π₀Functor.{u}) coconeInv
        (colimit.ι (D ⋙ π₀Functor.{u}) j (π₀.mk x0))) = _
      rw [hdesc, SSet.π₀.lift_mk, hf0] }

private theorem piZeroColimitEquiv_natural {J : Type u} [SmallCategory J] {D₀ D₁ : J ⥤ SSet.{u}}
    (α : D₀ ⟶ D₁) (c : π₀ (colimit D₀)) :
    piZeroColimitEquiv D₁ (mapπ₀ (colimMap α) c) =
      colimMap (Functor.whiskerRight α π₀Functor.{u}) (piZeroColimitEquiv D₀ c) := by
  let c0 := isColimitOfPreserves (SSet.evaluation.obj (op ⦋0⦌)) (colimit.isColimit D₀)
  let c1 := isColimitOfPreserves (SSet.evaluation.obj (op ⦋0⦌)) (colimit.isColimit D₁)
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  obtain ⟨j, x0, hx0⟩ := Types.jointly_surjective_of_isColimit c0 x
  change (colimit.ι D₀ j).app (op ⦋0⦌) x0 = x at hx0
  subst hx0
  have h0 : (colimMap α).app (op ⦋0⦌) ((colimit.ι D₀ j).app (op ⦋0⦌) x0) =
      (colimit.ι D₁ j).app (op ⦋0⦌) ((α.app j).app (op ⦋0⦌) x0) :=
    ConcreteCategory.congr_hom (congr_app (ι_colimMap α j) (op ⦋0⦌)) x0
  have hfac0 : piZeroColimitEquiv D₀ (π₀.mk ((colimit.ι D₀ j).app (op ⦋0⦌) x0)) =
      colimit.ι (D₀ ⋙ π₀Functor.{u}) j (π₀.mk x0) :=
    ConcreteCategory.congr_hom (c0.fac _ j) x0
  have hfac1 : piZeroColimitEquiv D₁ (π₀.mk ((colimit.ι D₁ j).app (op ⦋0⦌)
      ((α.app j).app (op ⦋0⦌) x0))) =
      colimit.ι (D₁ ⋙ π₀Functor.{u}) j (π₀.mk ((α.app j).app (op ⦋0⦌) x0)) :=
    ConcreteCategory.congr_hom (c1.fac _ j) _
  rw [mapπ₀_mk, h0, hfac1, hfac0]
  exact (ConcreteCategory.congr_hom
    (ι_colimMap (Functor.whiskerRight α π₀Functor.{u}) j) (π₀.mk x0)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Transformations between colimit cones of spaces with homotopic bases have homotopic apex
edges. -/
private theorem areHomotopic_transformationEdge_of_isColimitDiagram {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K]
    {Q Q' : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (h : AreHomotopic (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q)
      (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q'))
    (h₀ : IsColimitDiagram (ι₀ ≫ Q)) (h₁ : IsColimitDiagram (ι₁ ≫ Q))
    (h₀' : IsColimitDiagram (ι₀ ≫ Q')) (h₁' : IsColimitDiagram (ι₁ ≫ Q')) :
    AreHomotopic (transformationEdge Q (simplicialRightConeVertex K))
      (transformationEdge Q' (simplicialRightConeVertex K)) := by
  have : Mono (simplicialRightConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1})) :=
    have : Mono (simplicialRightConeDiagram.app K) := mono_inl K (Δ[0] : SSet.{u + 1})
    (tensorRight (Δ[1] : SSet.{u + 1})).map_mono (simplicialRightConeDiagram.app K)
  obtain ⟨R, hR, hQR⟩ := exists_homotopic_extension
    (simplicialRightConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1})) Q h
  refine (hQR.comp_left _).trans ?_
  replace h₀ := (isColimitDiagram_iff_of_areHomotopic (hQR.comp_left _)).1 h₀
  replace h₁ := (isColimitDiagram_iff_of_areHomotopic (hQR.comp_left _)).1 h₁
  let T (S : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
      simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫ S)
  have hT (S : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
      (hS₀ : IsColimitDiagram (ι₀ ≫ S)) (hS₁ : IsColimitDiagram (ι₁ ≫ S)) :
      IsColimitDiagram (T S) := by
    refine (isColimitDiagram_functorSpaces_iff _).2 fun i ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    have hi : T S ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) spaces.{u} =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ S := by
      refine (comp_evalAtVertex _ _).trans ?_
      rw [uncurry_curry, ← Category.assoc, lift_braiding_hom]
    fin_cases i
    · exact hi ▸ hS₀
    · exact hi ▸ hS₁
  have hbase :
      simplicialRightConeDiagram.app K ≫ T R = simplicialRightConeDiagram.app K ≫ T Q' := by
    refine (curry_natural_left _ _).symm.trans
      (Eq.trans (congrArg curry ?_) (curry_natural_left _ _))
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
    exact congrArg (_ ≫ ·) hR
  have hapex (S : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
      SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ T S) = SSet.functionSpaceVertexEquiv _ _
        (transformationEdge S (simplicialRightConeVertex K)) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply uncurry_injective
    refine Eq.trans ?_ (uncurry_functionSpaceVertex _).symm
    rw [uncurry_natural_left, uncurry_curry, transformationEdge, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ S) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, braiding_hom_fst, whiskerLeft_snd, Category.assoc, lift_fst,
        SSet.comp_const]
      have hpt : simplicialRightConePoint.app K = SSet.const (simplicialRightConeVertex K) :=
        SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
      exact (congrArg (snd _ _ ≫ ·) hpt).trans (SSet.comp_const _ _)
    · rw [Category.assoc, braiding_hom_snd, whiskerLeft_fst, Category.assoc, lift_snd,
        Category.comp_id]
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨i⟩ := colimit_apices_iso hbase (hT R h₀ h₁) (hT Q' h₀' h₁')
  rw [hapex, hapex] at i
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨i⟩

/-- Homotopic edges in `spaces` have the same `π₀`-surjectivity. -/
private theorem surjective_mapπ₀_iff_of_areHomotopic {a b a' b' : spaces.{u} _⦋0⦌}
    {e : Edge a b} {e' : Edge a' b'}
    (h : AreHomotopic (SSet.yonedaEquiv.symm e.edge) (SSet.yonedaEquiv.symm e'.edge)) :
    Function.Surjective (mapπ₀ (spacesHom e).hom) ↔
      Function.Surjective (mapπ₀ (spacesHom e').hom) := by
  rw [← isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀,
    ← isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀]
  exact isEffectiveEpimorphism_iff_of_areHomotopic h

/-- Local surjectivity on path components of sections for a morphism of sheaves of spaces. -/
private def IsLocallySurjectivePiZero {X : Type (u + 1)} [TopologicalSpace X]
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G) : Prop :=
  ∀ (V : Opens X) (x : X), x ∈ V → ∀ c : π₀ (sheafSections G V),
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      mapπ₀ (sheafSectionsRestriction G hWV) c ∈ Set.range (mapπ₀ (sheafSectionsMap f W))

/-- `π₀` as a functor on the homotopy category `spaces.HomotopyCategory`. -/
private def spacesHoPiZero : spaces.{u}.HomotopyCategory ⥤ Type u where
  obj x := π₀ (spaces.vertexEquiv (SSet.HomotopyCategory.objEquiv x)).obj
  map {x y} g := TypeCat.ofHom fun c ↦
    let e : Edge (SSet.HomotopyCategory.objEquiv x) (SSet.HomotopyCategory.objEquiv y) :=
      (exists_edge_of_homotopyCategory_hom g).choose
    mapπ₀ (spacesHom e).hom c
  map_id x := by
    ext c
    change mapπ₀ (spacesHom (exists_edge_of_homotopyCategory_hom (𝟙 x)).choose).hom c = c
    let e := (exists_edge_of_homotopyCategory_hom (𝟙 x)).choose
    have he : homMk e = 𝟙 x := (exists_edge_of_homotopyCategory_hom (𝟙 x)).choose_spec
    have hid : homMk e = homMk (Edge.id (SSet.HomotopyCategory.objEquiv x)) :=
      he.trans (SSet.HomotopyCategory.homMk_id _).symm
    exact (congrFun (mapπ₀_spacesHom_eq_of_homMk_eq hid) c).trans
      (by rw [spacesHom_id]; exact SSet.mapπ₀_id_apply c)
  map_comp {x y z} g h := by
    ext c
    change mapπ₀ (spacesHom (exists_edge_of_homotopyCategory_hom (g ≫ h)).choose).hom c =
      mapπ₀ (spacesHom (exists_edge_of_homotopyCategory_hom h).choose).hom
        (mapπ₀ (spacesHom (exists_edge_of_homotopyCategory_hom g).choose).hom c)
    let eg := (exists_edge_of_homotopyCategory_hom g).choose
    have heg : homMk eg = g := (exists_edge_of_homotopyCategory_hom g).choose_spec
    let eh := (exists_edge_of_homotopyCategory_hom h).choose
    have heh : homMk eh = h := (exists_edge_of_homotopyCategory_hom h).choose_spec
    let egh := (exists_edge_of_homotopyCategory_hom (g ≫ h)).choose
    have hegh : homMk egh = g ≫ h := (exists_edge_of_homotopyCategory_hom (g ≫ h)).choose_spec
    let comp := eg.comp eh
    have hcs : Edge.CompStruct eg eh comp := Edge.compStruct eg eh
    have hcomp_eq : homMk egh = homMk comp := by
      rw [hegh, ← heg, ← heh]
      exact SSet.HomotopyCategory.homMk_comp_homMk hcs
    exact (congrFun (mapπ₀_spacesHom_eq_of_homMk_eq hcomp_eq) c).trans
      ((congrFun (mapπ₀_spacesHom_comp hcs) c).symm.trans (SSet.mapπ₀_comp_apply _ _ c))

private theorem spacesHoPiZero_map_homMk {a b : spaces.{u} _⦋0⦌} (e : Edge a b)
    (c : π₀ (spaces.vertexEquiv a).obj) :
    spacesHoPiZero.map (homMk e) c = mapπ₀ (spacesHom e).hom c :=
  congrFun (mapπ₀_spacesHom_eq_of_homMk_eq
    (exists_edge_of_homotopyCategory_hom (homMk e)).choose_spec) c

private theorem spacesHoPiZero_map_mapHomotopyCategory_homMk {A : SSet.{u + 1}}
    (F : A ⟶ spaces.{u}) {x y : A _⦋0⦌} (e : Edge x y)
    (c : π₀ (spaces.vertexEquiv (F.app (op ⦋0⦌) x)).obj) :
    spacesHoPiZero.map ((SSet.mapHomotopyCategory F).map (homMk e)) c =
      mapπ₀ (spacesHom (e.map F)).hom c := by
  rw [SSet.mapHomotopyCategory_map_homMk]
  exact spacesHoPiZero_map_homMk (e.map F) c

/-- Strict Kan arrow model for a morphism of sheaves on `ULift X`. -/
private abbrev nhdsOrderIsoLocal {X : Type u} [TopologicalSpace X] (x : ULift.{u + 1} X) :
    {V : Opens (ULift.{u + 1} X) // x ∈ V} ≃o {V : Opens X // x.down ∈ V} where
  toFun V := ⟨(Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V.1, V.2⟩
  invFun V := ⟨(Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm V.1, V.2⟩
  left_inv V := Subtype.ext ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm_apply_apply V.1)
  right_inv V := Subtype.ext ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.apply_symm_apply
    V.1)
  map_rel_iff' := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.le_iff_le

private theorem small_nhds_local {X : Type u} [TopologicalSpace X] (x : ULift.{u + 1} X) :
    FunctorToTypes.Small.{u} (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V}ᵒᵖ) := fun n ↦
  have : Small.{u}
      ((SSet.uliftFunctor.{u + 1, u}.obj (nerve {V : Opens X // x.down ∈ V}ᵒᵖ)).obj n) :=
    inferInstanceAs (Small.{u} (ULift.{u + 1} _))
  small_of_injective (((nerveOpLiftIso (nhdsOrderIsoLocal x)).app n).toEquiv.injective)

private abbrev strictSheafTrans {X : Type u} [TopologicalSpace X]
    (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex) :
    nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  (nerveOpLiftIso (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr).hom ▷ (Δ[1] : SSet.{u + 1}) ≫
    strictKanArrowDiagram K hK

private abbrev strictStalkConeLocal {X : Type u} [TopologicalSpace X]
    (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)
    (x : ULift.{u + 1} X) :
    simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V}ᵒᵖ) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      spaces.{u} :=
  simplicialRightConeFunctor.map (nerveOpLiftIso (nhdsOrderIsoLocal x)).hom ▷
    (Δ[1] : SSet.{u + 1}) ≫
    strictKanArrowCone ((openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _

private theorem strictStalkConeLocal_base {X : Type u} [TopologicalSpace X]
    (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)
    (x : ULift.{u + 1} X) :
    simplicialRightConeDiagram.app _ ▷ (Δ[1] : SSet.{u + 1}) ≫ strictStalkConeLocal K hK x =
      openNhdsNerve x ▷ (Δ[1] : SSet.{u + 1}) ≫ strictSheafTrans K hK := by
  dsimp only [strictStalkConeLocal, strictSheafTrans]
  rw [← Category.assoc, ← comp_whiskerRight, ← simplicialRightConeDiagram.naturality,
    comp_whiskerRight, Category.assoc, strictKanArrowCone_base,
    ← strictKanArrowDiagram_restrict, ← Category.assoc, ← Category.assoc,
    ← comp_whiskerRight, ← comp_whiskerRight]
  rfl

private theorem strictStalkConeLocal_apex {X : Type u} [TopologicalSpace X]
    (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)
    (x : ULift.{u + 1} X) :
    transformationEdge (strictStalkConeLocal K hK x) (simplicialRightConeVertex _) =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom
        (X := ⟨_, kanComplex_colimit_of_filtered
          (prodIntervalIncl _ 0 ⋙ (openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K)
          fun _ ↦ hK _⟩)
        (Y := ⟨_, kanComplex_colimit_of_filtered
          (prodIntervalIncl _ 1 ⋙ (openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K)
          fun _ ↦ hK _⟩)
        (ObjectProperty.homMk (colimMap (prodIntervalTransformation
          ((openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K))))).edge := by
  let K' := (openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K
  have h1 : transformationEdge (strictStalkConeLocal K hK x) (simplicialRightConeVertex _) =
      lift (SSet.const (simplicialRightConeVertex _)) (𝟙 _) ≫
        strictKanArrowCone K' fun _ ↦ hK _ := by
    dsimp only [transformationEdge, strictStalkConeLocal]
    rw [← Category.assoc, lift_whiskerRight, SSet.const_comp, simplicialRightConeVertex_map]
  exact h1.trans (lift_apex_strictKanArrowCone K' fun _ ↦ hK _)

/-- Step 1a: Compare the stalk map with the strict Kan colimit map on `π₀`. -/
private theorem stalk_surj_iff_strict_kan {X : Type u} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G)
    (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)
    (hST : AreHomotopic (sheafTransformation f) (strictSheafTrans K hK))
    (x : ULift.{u + 1} X) :
    Function.Surjective (mapπ₀ (spacesHom
      (f.map (sheavesToKSheaves (ULift.{u + 1} X) spaces.{u}
        hasLeftExactFilteredColimits_spaces ≫
          kSheafEvaluation spaces.{u} (pointCompact x)))).hom) ↔
    Function.Surjective (mapπ₀ (colimMap (prodIntervalTransformation
      ((openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K)))) := by
  have := small_nhds_local x
  obtain ⟨Q, hQ, hQapex⟩ :=
    exists_isStalkTransformation_kSheafEvaluation hasLeftExactFilteredColimits_spaces f x
  let K' := (openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K
  have hSC0 : IsColimitDiagram (ι₀ ≫ strictStalkConeLocal K hK x) := by
    have h0 : ι₀ ≫ strictStalkConeLocal K hK x =
        simplicialRightConeFunctor.map (nerveOpLiftIso (nhdsOrderIsoLocal x)).hom ≫
          (ι₀ ≫ strictKanArrowCone K' fun _ ↦ hK _) :=
      SSet.ι₀_comp_assoc _ _
    exact Eq.mp (congrArg IsColimitDiagram h0.symm)
      (((isCofinal_of_isIso (nerveOpLiftIso (nhdsOrderIsoLocal x)).hom).isColimitDiagram_reindex_iff
        _).2 (isColimitDiagram_ι₀_strictKanArrowCone K' fun _ ↦ hK _))
  have hSC1 : IsColimitDiagram (ι₁ ≫ strictStalkConeLocal K hK x) := by
    have h1 : ι₁ ≫ strictStalkConeLocal K hK x =
        simplicialRightConeFunctor.map (nerveOpLiftIso (nhdsOrderIsoLocal x)).hom ≫
          (ι₁ ≫ strictKanArrowCone K' fun _ ↦ hK _) :=
      SSet.ι₁_comp_assoc _ _
    exact Eq.mp (congrArg IsColimitDiagram h1.symm)
      (((isCofinal_of_isIso (nerveOpLiftIso (nhdsOrderIsoLocal x)).hom).isColimitDiagram_reindex_iff
        _).2 (isColimitDiagram_ι₁_strictKanArrowCone K' fun _ ↦ hK _))
  have hbase : AreHomotopic
      (simplicialRightConeDiagram.app _ ▷ (Δ[1] : SSet.{u + 1}) ≫ Q)
      (simplicialRightConeDiagram.app _ ▷ (Δ[1] : SSet.{u + 1}) ≫ strictStalkConeLocal K hK x) := by
    rw [hQ.1, strictStalkConeLocal_base]
    exact hST.comp_left _
  have hapex := areHomotopic_transformationEdge_of_isColimitDiagram hbase hQ.2 hQ.3 hSC0 hSC1
  rw [hQapex, strictStalkConeLocal_apex] at hapex
  have hsurj := surjective_mapπ₀_iff_of_areHomotopic hapex
  rw [spacesHom_spacesEdgeOfHom] at hsurj
  exact hsurj

/-- Step 1: Identify stalkwise `π₀`-surjectivity with `π₀`-surjectivity of the strict colimit. -/
private theorem stalk_surj_iff_strict {X : Type u} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G)
    (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)
    (hST : AreHomotopic (sheafTransformation f) (strictSheafTrans K hK))
    (x : ULift.{u + 1} X) :
    Function.Surjective (mapπ₀ (spacesHom
      (f.map (sheavesToKSheaves (ULift.{u + 1} X) spaces.{u}
        hasLeftExactFilteredColimits_spaces ≫
          kSheafEvaluation spaces.{u} (pointCompact x)))).hom) ↔
    Function.Surjective (colimMap (Functor.whiskerRight
      (prodIntervalTransformation ((openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K))
      π₀Functor.{u})) := by
  refine (stalk_surj_iff_strict_kan f K hK hST x).trans ?_
  let K' := (openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K
  let D₀ := prodIntervalIncl _ 0 ⋙ K'
  let D₁ := prodIntervalIncl _ 1 ⋙ K'
  let α := prodIntervalTransformation K'
  have hnat : piZeroColimitEquiv D₁ ∘ mapπ₀ (colimMap α) =
      colimMap (Functor.whiskerRight α π₀Functor.{u}) ∘ piZeroColimitEquiv D₀ :=
    funext (piZeroColimitEquiv_natural α)
  constructor
  · intro hs y
    obtain ⟨z, hz⟩ := hs ((piZeroColimitEquiv D₁).symm y)
    refine ⟨piZeroColimitEquiv D₀ z, ?_⟩
    have := congrFun hnat z
    simp only [Function.comp_apply] at this
    exact this.symm.trans (by rw [hz, Equiv.apply_symm_apply])
  · intro hs y
    obtain ⟨z', hz'⟩ := hs (piZeroColimitEquiv D₁ y)
    obtain ⟨z, rfl⟩ := (piZeroColimitEquiv D₀).surjective z'
    refine ⟨z, (piZeroColimitEquiv D₁).injective ?_⟩
    have := congrFun hnat z
    simp only [Function.comp_apply] at this
    exact this.trans hz'

private theorem cast_mapπ₀_spacesHom {a b a' b' : spaces.{u} _⦋0⦌}
    (ha : a = a') (hb : b = b') (eA : Edge a b) (eB : Edge a' b') (hed : eA.edge = eB.edge)
    (x : π₀ (spaces.vertexEquiv a').obj) :
    cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hb)
      (mapπ₀ (spacesHom eA).hom
        (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) ha).symm x)) =
    mapπ₀ (spacesHom eB).hom x := by
  subst ha hb
  obtain rfl : eA = eB := Edge.ext hed
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Helper for `loc_surj_iff_strict`: naturality of the `π₀`-isomorphism along a single edge. -/
private theorem loc_surj_edge_nat {X : Type u} [TopologicalSpace X]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G)
    (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)
    (θ : SSet.mapHomotopyCategory (sheafTransformation f) ≅
      SSet.mapHomotopyCategory (strictSheafTrans K hK))
    {p q : (nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌}
    (ed : Edge p q)
    {aS bS aT bT : spaces.{u} _⦋0⦌}
    (haS : (sheafTransformation f).app (op ⦋0⦌) p = aS)
    (hbS : (sheafTransformation f).app (op ⦋0⦌) q = bS)
    (haT : (strictSheafTrans K hK).app (op ⦋0⦌) p = aT)
    (hbT : (strictSheafTrans K hK).app (op ⦋0⦌) q = bT)
    (eS : Edge aS bS) (eT : Edge aT bT)
    (hedS : (ed.map (sheafTransformation f)).edge = eS.edge)
    (hedT : (ed.map (strictSheafTrans K hK)).edge = eT.edge)
    (x : π₀ (spaces.vertexEquiv aS).obj) :
    let η := Functor.isoWhiskerRight θ spacesHoPiZero
    cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hbT)
      ((η.app (SSet.HomotopyCategory.mk q)).hom
        (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hbS).symm
          (mapπ₀ (spacesHom eS).hom x))) =
    mapπ₀ (spacesHom eT).hom
      (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) haT)
        ((η.app (SSet.HomotopyCategory.mk p)).hom
          (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) haS).symm x))) := by
  intro η
  have hnat := ConcreteCategory.congr_hom (η.hom.naturality (homMk ed))
    (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) haS).symm x)
  change η.hom.app (SSet.HomotopyCategory.mk q)
      (spacesHoPiZero.map ((SSet.mapHomotopyCategory (sheafTransformation f)).map (homMk ed))
        (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) haS).symm x)) =
    spacesHoPiZero.map ((SSet.mapHomotopyCategory (strictSheafTrans K hK)).map (homMk ed))
      (η.hom.app (SSet.HomotopyCategory.mk p)
        (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) haS).symm x)) at hnat
  rw [spacesHoPiZero_map_mapHomotopyCategory_homMk,
    spacesHoPiZero_map_mapHomotopyCategory_homMk] at hnat
  have hL := cast_mapπ₀_spacesHom haS hbS (ed.map (sheafTransformation f)) eS hedS x
  have hR := cast_mapπ₀_spacesHom haT hbT (ed.map (strictSheafTrans K hK)) eT hedT
    (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) haT)
      ((η.app (SSet.HomotopyCategory.mk p)).hom
        (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) haS).symm x)))
  calc cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hbT)
        ((η.app (SSet.HomotopyCategory.mk q)).hom
          (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hbS).symm
            (mapπ₀ (spacesHom eS).hom x)))
      = cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hbT)
          (η.hom.app (SSet.HomotopyCategory.mk q)
            (mapπ₀ (spacesHom (ed.map (sheafTransformation f))).hom
              (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) haS).symm x))) := by
        rw [← hL, cast_cast, cast_eq]; rfl
    _ = cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hbT)
          (mapπ₀ (spacesHom (ed.map (strictSheafTrans K hK))).hom
            (η.hom.app (SSet.HomotopyCategory.mk p)
              (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) haS).symm x))) :=
        congrArg (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hbT)) hnat
    _ = _ := (congrArg (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hbT))
          (congrArg (mapπ₀ (spacesHom (ed.map (strictSheafTrans K hK))).hom)
            (by rw [cast_cast, cast_eq]; rfl))).symm.trans hR

/-- Helper for `loc_surj_iff_strict`: arrow naturality for the strict Kan model. -/
private theorem loc_surj_arr_nat {X : Type u} [TopologicalSpace X]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G)
    (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)
    (θ : SSet.mapHomotopyCategory (sheafTransformation f) ≅
      SSet.mapHomotopyCategory (strictSheafTrans K hK))
    (V : Opens (ULift.{u + 1} X)) (a : π₀ (sheafSections F V)) :
    let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
    let η := Functor.isoWhiskerRight θ spacesHoPiZero
    let p0 : (nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌ :=
      (posetOpVertex V, stdSimplex.obj₀Equiv.symm 0)
    let p1 : (nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌ :=
      (posetOpVertex V, stdSimplex.obj₀Equiv.symm 1)
    have hS0 : (sheafTransformation f).app (op ⦋0⦌) p0 = sheafValue F V := by
      change (ι₀ ≫ sheafTransformation f).app (op ⦋0⦌) (posetOpVertex V) = _
      rw [ι₀_sheafTransformation]; rfl
    have hS1 : (sheafTransformation f).app (op ⦋0⦌) p1 = sheafValue G V := by
      change (ι₁ ≫ sheafTransformation f).app (op ⦋0⦌) (posetOpVertex V) = _
      rw [ι₁_sheafTransformation]; rfl
    have hT0 : (strictSheafTrans K hK).app (op ⦋0⦌) p0 =
        spaces.ofKan ⟨K.obj (op (φ V), ULift.up 0), hK _⟩ := by
      change (ι₀ ≫ strictSheafTrans K hK).app (op ⦋0⦌) (posetOpVertex V) = _
      dsimp only [strictSheafTrans]
      rw [SSet.ι₀_comp_assoc, ι₀_strictKanArrowDiagram]
      exact strictPresheafDiagram_vertex φ (prodIntervalIncl (Opens X)ᵒᵖ 0 ⋙ K) (fun _ ↦ hK _) V
    have hT1 : (strictSheafTrans K hK).app (op ⦋0⦌) p1 =
        spaces.ofKan ⟨K.obj (op (φ V), ULift.up 1), hK _⟩ := by
      change (ι₁ ≫ strictSheafTrans K hK).app (op ⦋0⦌) (posetOpVertex V) = _
      dsimp only [strictSheafTrans]
      rw [SSet.ι₁_comp_assoc, ι₁_strictKanArrowDiagram]
      exact strictPresheafDiagram_vertex φ (prodIntervalIncl (Opens X)ᵒᵖ 1 ⋙ K) (fun _ ↦ hK _) V
    cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hT1)
      ((η.app (SSet.HomotopyCategory.mk p1)).hom
        (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hS1).symm
          (mapπ₀ (sheafSectionsMap f V) a))) =
    mapπ₀ ((prodIntervalTransformation K).app (op (φ V)))
      (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hT0)
        ((η.app (SSet.HomotopyCategory.mk p0)).hom
          (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hS0).symm a))) := by
  intro φ η p0 p1 hS0 hS1 hT0 hT1
  let arrEdge : Edge p0 p1 :=
    Edge.mk (X := nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1}))
      (SSet.yonedaEquiv (lift (SSet.const (posetOpVertex V)) (𝟙 (Δ[1] : SSet.{u + 1}))))
      (Prod.ext rfl (stdSimplex.obj₀Equiv.injective rfl))
      (Prod.ext rfl (stdSimplex.obj₀Equiv.injective rfl))
  have hshv_ed : (arrEdge.map (sheafTransformation f)).edge = (sheafValueMap f V).edge := by
    have h1 : (arrEdge.map (sheafTransformation f)).edge =
        SSet.yonedaEquiv (transformationEdge (sheafTransformation f) (posetOpVertex V)) := by
      rw [transformationEdge, SSet.yonedaEquiv_comp]; rfl
    rw [h1, transformationEdge_sheafTransformation, Equiv.apply_symm_apply]
  have hST_ed : (arrEdge.map (strictSheafTrans K hK)).edge =
      (spacesEdgeOfHom (ObjectProperty.homMk
        (X := ⟨K.obj (op (φ V), ULift.up 0), hK _⟩)
        (Y := ⟨K.obj (op (φ V), ULift.up 1), hK _⟩)
        ((prodIntervalTransformation K).app (op (φ V))))).edge := by
    have h1 : (arrEdge.map (strictSheafTrans K hK)).edge =
        SSet.yonedaEquiv (transformationEdge (strictSheafTrans K hK) (posetOpVertex V)) := by
      rw [transformationEdge, SSet.yonedaEquiv_comp]; rfl
    rw [h1]
    have h2 : transformationEdge (strictSheafTrans K hK) (posetOpVertex V) =
        SSet.yonedaEquiv.symm (spacesEdgeOfHom
          ((strictKanDiagram K hK).map (prodIntervalArrow (op (φ V))))).edge := by
      rw [← lift_vertex_strictKanArrowDiagram, transformationEdge]
      dsimp only [strictSheafTrans]
      rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]; rfl
    rw [h2, Equiv.apply_symm_apply]; rfl
  have h := loc_surj_edge_nat f K hK θ arrEdge hS0 hS1 hT0 hT1 (sheafValueMap f V)
    (spacesEdgeOfHom (ObjectProperty.homMk
      (X := ⟨K.obj (op (φ V), ULift.up 0), hK _⟩)
      (Y := ⟨K.obj (op (φ V), ULift.up 1), hK _⟩)
      ((prodIntervalTransformation K).app (op (φ V))))) hshv_ed hST_ed a
  rw [spacesHom_spacesEdgeOfHom] at h
  exact h

/-- Helper for `loc_surj_iff_strict`: restriction naturality for the strict Kan model. -/
private theorem loc_surj_rest_nat {X : Type u} [TopologicalSpace X]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G)
    (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)
    (θ : SSet.mapHomotopyCategory (sheafTransformation f) ≅
      SSet.mapHomotopyCategory (strictSheafTrans K hK))
    {W V : Opens (ULift.{u + 1} X)} (hWV : W ≤ V) (b : π₀ (sheafSections G V)) :
    let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
    let η := Functor.isoWhiskerRight θ spacesHoPiZero
    let pV : (nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌ :=
      (posetOpVertex V, stdSimplex.obj₀Equiv.symm 1)
    let pW : (nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌ :=
      (posetOpVertex W, stdSimplex.obj₀Equiv.symm 1)
    have hSV : (sheafTransformation f).app (op ⦋0⦌) pV = sheafValue G V := by
      change (ι₁ ≫ sheafTransformation f).app (op ⦋0⦌) (posetOpVertex V) = _
      rw [ι₁_sheafTransformation]; rfl
    have hSW : (sheafTransformation f).app (op ⦋0⦌) pW = sheafValue G W := by
      change (ι₁ ≫ sheafTransformation f).app (op ⦋0⦌) (posetOpVertex W) = _
      rw [ι₁_sheafTransformation]; rfl
    have hTV : (strictSheafTrans K hK).app (op ⦋0⦌) pV =
        spaces.ofKan ⟨K.obj (op (φ V), ULift.up 1), hK _⟩ := by
      change (ι₁ ≫ strictSheafTrans K hK).app (op ⦋0⦌) (posetOpVertex V) = _
      dsimp only [strictSheafTrans]
      rw [SSet.ι₁_comp_assoc, ι₁_strictKanArrowDiagram]
      exact strictPresheafDiagram_vertex φ (prodIntervalIncl (Opens X)ᵒᵖ 1 ⋙ K) (fun _ ↦ hK _) V
    have hTW : (strictSheafTrans K hK).app (op ⦋0⦌) pW =
        spaces.ofKan ⟨K.obj (op (φ W), ULift.up 1), hK _⟩ := by
      change (ι₁ ≫ strictSheafTrans K hK).app (op ⦋0⦌) (posetOpVertex W) = _
      dsimp only [strictSheafTrans]
      rw [SSet.ι₁_comp_assoc, ι₁_strictKanArrowDiagram]
      exact strictPresheafDiagram_vertex φ (prodIntervalIncl (Opens X)ᵒᵖ 1 ⋙ K) (fun _ ↦ hK _) W
    cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hTW)
      ((η.app (SSet.HomotopyCategory.mk pW)).hom
        (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hSW).symm
          (mapπ₀ (sheafSectionsRestriction G hWV) b))) =
    mapπ₀ (K.map ((homOfLE (φ.monotone hWV)).op, 𝟙 (ULift.up (1 : Fin 2))))
      (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hTV)
        ((η.app (SSet.HomotopyCategory.mk pV)).hom
          (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hSV).symm b))) := by
  intro φ η pV pW hSV hSW hTV hTW
  let restEdge : Edge pV pW :=
    Edge.mk (X := nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1}))
      (ComposableArrows.mk₁ (homOfLE hWV).op,
        (Δ[1] : SSet.{u + 1}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm 1))
      (Prod.ext (ComposableArrows.ext₀ rfl) (stdSimplex.obj₀Equiv.injective rfl))
      (Prod.ext (ComposableArrows.ext₀ rfl) (stdSimplex.obj₀Equiv.injective rfl))
  have hshv_ed : (restEdge.map (sheafTransformation f)).edge = (sheafRestriction G hWV).edge := by
    have h1 : (restEdge.map (sheafTransformation f)).edge =
        (ι₁ ≫ sheafTransformation f).app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE hWV).op) := rfl
    rw [h1, ι₁_sheafTransformation]
    change (sheafDiagram G).app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE hWV).op) =
      (sheafDiagram G).app (op ⦋1⦌) (nerve.edgeMk (homOfLE hWV).op).edge
    congr 1
  have hST_ed : (restEdge.map (strictSheafTrans K hK)).edge =
      (spacesEdgeOfHom (ObjectProperty.homMk
        (X := ⟨K.obj (op (φ V), ULift.up 1), hK _⟩)
        (Y := ⟨K.obj (op (φ W), ULift.up 1), hK _⟩)
        (K.map ((homOfLE (φ.monotone hWV)).op, 𝟙 (ULift.up (1 : Fin 2)))))).edge := by
    have h1 : (restEdge.map (strictSheafTrans K hK)).edge =
        (ι₁ ≫ strictSheafTrans K hK).app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE hWV).op) := rfl
    rw [h1]
    dsimp only [strictSheafTrans]
    rw [SSet.ι₁_comp_assoc, ι₁_strictKanArrowDiagram]
    refine (strictPresheafDiagram_edge φ (prodIntervalIncl (Opens X)ᵒᵖ 1 ⋙ K)
      (fun _ ↦ hK _) hWV).trans ?_
    exact congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl rfl)
  have h := loc_surj_edge_nat f K hK θ restEdge hSV hSW hTV hTW (sheafRestriction G hWV)
    (spacesEdgeOfHom (ObjectProperty.homMk
      (X := ⟨K.obj (op (φ V), ULift.up 1), hK _⟩)
      (Y := ⟨K.obj (op (φ W), ULift.up 1), hK _⟩)
      (K.map ((homOfLE (φ.monotone hWV)).op, 𝟙 (ULift.up (1 : Fin 2)))))) hshv_ed hST_ed b
  rw [spacesHom_spacesEdgeOfHom] at h
  exact h

/-- Step 2 (pointwise): Transfer local `π₀`-surjectivity at a single point `x` to the strict Kan
arrow model `K`. -/
private theorem loc_surj_at_iff_strict {X : Type u} [TopologicalSpace X]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G)
    (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)
    (hST : AreHomotopic (sheafTransformation f) (strictSheafTrans K hK)) (x : X) :
    (∀ (V : Opens (ULift.{u + 1} X)), ULift.up x ∈ V → ∀ c : π₀ (sheafSections G V),
        ∃ (W : Opens (ULift.{u + 1} X)) (hWV : W ≤ V), ULift.up x ∈ W ∧
          ∃ a : π₀ (sheafSections F W),
            mapπ₀ (sheafSectionsMap f W) a = mapπ₀ (sheafSectionsRestriction G hWV) c) ↔
      ∀ (V : Opens X), x ∈ V → ∀ c : π₀ (K.obj (op V, ULift.up 1)),
        ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
          mapπ₀ (K.map ((homOfLE hWV).op, 𝟙 (ULift.up (1 : Fin 2)))) c ∈
            Set.range (mapπ₀ ((prodIntervalTransformation K).app (op W))) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  let ST := strictSheafTrans K hK
  obtain ⟨θ⟩ := hST.nonempty_mapHomotopyCategory_iso
  let η := Functor.isoWhiskerRight θ spacesHoPiZero
  let pairVtx (V : Opens (ULift.{u + 1} X)) (j : Fin 2) :
      (nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌ :=
    (posetOpVertex V, stdSimplex.obj₀Equiv.symm j)
  have hobj_shv0 (V : Opens (ULift.{u + 1} X)) :
      (sheafTransformation f).app (op ⦋0⦌) (pairVtx V 0) = sheafValue F V := by
    change (ι₀ ≫ sheafTransformation f).app (op ⦋0⦌) (posetOpVertex V) = _
    rw [ι₀_sheafTransformation]; rfl
  have hobj_shv1 (V : Opens (ULift.{u + 1} X)) :
      (sheafTransformation f).app (op ⦋0⦌) (pairVtx V 1) = sheafValue G V := by
    change (ι₁ ≫ sheafTransformation f).app (op ⦋0⦌) (posetOpVertex V) = _
    rw [ι₁_sheafTransformation]; rfl
  have hobj_ST0 (V : Opens (ULift.{u + 1} X)) :
      ST.app (op ⦋0⦌) (pairVtx V 0) =
        spaces.ofKan ⟨K.obj (op (φ V), ULift.up 0), hK _⟩ := by
    change (ι₀ ≫ ST).app (op ⦋0⦌) (posetOpVertex V) = _
    dsimp only [ST, strictSheafTrans]
    rw [SSet.ι₀_comp_assoc, ι₀_strictKanArrowDiagram]
    exact strictPresheafDiagram_vertex φ (prodIntervalIncl (Opens X)ᵒᵖ 0 ⋙ K) (fun _ ↦ hK _) V
  have hobj_ST1 (V : Opens (ULift.{u + 1} X)) :
      ST.app (op ⦋0⦌) (pairVtx V 1) =
        spaces.ofKan ⟨K.obj (op (φ V), ULift.up 1), hK _⟩ := by
    change (ι₁ ≫ ST).app (op ⦋0⦌) (posetOpVertex V) = _
    dsimp only [ST, strictSheafTrans]
    rw [SSet.ι₁_comp_assoc, ι₁_strictKanArrowDiagram]
    exact strictPresheafDiagram_vertex φ (prodIntervalIncl (Opens X)ᵒᵖ 1 ⋙ K) (fun _ ↦ hK _) V
  let e0 (V : Opens (ULift.{u + 1} X)) :
      π₀ (sheafSections F V) ≃ π₀ (K.obj (op (φ V), ULift.up 0)) :=
    (Equiv.cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) (hobj_shv0 V)).symm).trans
      ((Iso.toEquiv (η.app (SSet.HomotopyCategory.mk (pairVtx V 0)))).trans
        (Equiv.cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) (hobj_ST0 V))))
  let e1 (V : Opens (ULift.{u + 1} X)) :
      π₀ (sheafSections G V) ≃ π₀ (K.obj (op (φ V), ULift.up 1)) :=
    (Equiv.cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) (hobj_shv1 V)).symm).trans
      ((Iso.toEquiv (η.app (SSet.HomotopyCategory.mk (pairVtx V 1)))).trans
        (Equiv.cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) (hobj_ST1 V))))
  have hnat_arr (V : Opens (ULift.{u + 1} X)) (a : π₀ (sheafSections F V)) :
      e1 V (mapπ₀ (sheafSectionsMap f V) a) =
        mapπ₀ ((prodIntervalTransformation K).app (op (φ V))) (e0 V a) :=
    loc_surj_arr_nat f K hK θ V a
  have hnat_rest1 {W V : Opens (ULift.{u + 1} X)} (hWV : W ≤ V)
      (b : π₀ (sheafSections G V)) :
      e1 W (mapπ₀ (sheafSectionsRestriction G hWV) b) =
        mapπ₀ (K.map ((homOfLE (φ.monotone hWV)).op, 𝟙 (ULift.up (1 : Fin 2)))) (e1 V b) :=
    loc_surj_rest_nat f K hK θ hWV b
  constructor
  · intro hloc V hx c
    obtain ⟨V', rfl⟩ := φ.surjective V
    obtain ⟨W', hW'V', hxW', a, ha⟩ := hloc V' hx ((e1 V').symm c)
    refine ⟨φ W', φ.monotone hW'V', hxW', e0 W' a, ?_⟩
    exact (hnat_arr W' a).symm.trans (by rw [ha, hnat_rest1 hW'V', Equiv.apply_symm_apply]; rfl)
  · intro hloc V' hx c
    obtain ⟨W, hWV, hxW, a, ha⟩ := hloc (φ V') hx (e1 V' c)
    obtain ⟨W', rfl⟩ := φ.surjective W
    have hW'V' : W' ≤ V' := φ.le_iff_le.1 hWV
    let a' : π₀ (K.obj (op (φ W'), ULift.up 0)) := a
    refine ⟨W', hW'V', hxW, (e0 W').symm a', ?_⟩
    apply (e1 W').injective
    exact (hnat_arr W' ((e0 W').symm a')).trans
      (by rw [Equiv.apply_symm_apply, hnat_rest1 hW'V']; exact ha)

set_option backward.isDefEq.respectTransparency false in
/-- Step 3 (pointwise): Local surjectivity on `π₀` at `x` equals stalk surjectivity at `x`. -/
private theorem strict_loc_at_iff_strict_colim {X : Type u} [TopologicalSpace X]
    (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (x : X) :
    (∀ (V : Opens X), x ∈ V → ∀ c : π₀ (K.obj (op V, ULift.up 1)),
        ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
          mapπ₀ (K.map ((homOfLE hWV).op, 𝟙 (ULift.up (1 : Fin 2)))) c ∈
            Set.range (mapπ₀ ((prodIntervalTransformation K).app (op W)))) ↔
      Function.Surjective (colimMap (Functor.whiskerRight
        (prodIntervalTransformation ((openNhdsInclusion x).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K))
        π₀Functor.{u})) := by
  let K' := (openNhdsInclusion x).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K
  let D₀ := prodIntervalIncl _ 0 ⋙ K'
  let D₁ := prodIntervalIncl _ 1 ⋙ K'
  let α := prodIntervalTransformation K'
  constructor
  · intro hloc y
    obtain ⟨V, cV, hcV⟩ := Types.jointly_surjective_of_isColimit
      (colimit.isColimit (D₁ ⋙ π₀Functor.{u})) y
    change colimit.ι (D₁ ⋙ π₀Functor.{u}) V cV = y at hcV
    subst hcV
    obtain ⟨W, hWV, hxW, aW, haW⟩ := hloc V.unop.1 V.unop.2 cV
    let W' : {U : Opens X // x ∈ U}ᵒᵖ := op ⟨W, hxW⟩
    let u : V ⟶ W' := (homOfLE (show (⟨W, hxW⟩ : {U : Opens X // x ∈ U}) ≤ V.unop from hWV)).op
    refine ⟨colimit.ι (D₀ ⋙ π₀Functor.{u}) W' aW, ?_⟩
    have hw : colimMap (Functor.whiskerRight α π₀Functor.{u})
        (colimit.ι (D₀ ⋙ π₀Functor.{u}) W' aW) =
        colimit.ι (D₁ ⋙ π₀Functor.{u}) W'
          (mapπ₀ ((prodIntervalTransformation K).app (op W)) aW) :=
      ConcreteCategory.congr_hom (ι_colimMap (Functor.whiskerRight α π₀Functor.{u}) W') aW
    have hw' : colimit.ι (D₁ ⋙ π₀Functor.{u}) W'
        (mapπ₀ (K.map ((homOfLE hWV).op, 𝟙 (ULift.up (1 : Fin 2)))) cV) =
        colimit.ι (D₁ ⋙ π₀Functor.{u}) V cV :=
      ConcreteCategory.congr_hom (colimit.w (D₁ ⋙ π₀Functor.{u}) u) cV
    rw [hw, haW]
    exact hw'
  · intro hs V hx c
    let V' : {U : Opens X // x ∈ U}ᵒᵖ := op ⟨V, hx⟩
    obtain ⟨z, hz⟩ := hs (colimit.ι (D₁ ⋙ π₀Functor.{u}) V' c)
    obtain ⟨W₁, a₁, ha₁⟩ := Types.jointly_surjective_of_isColimit
      (colimit.isColimit (D₀ ⋙ π₀Functor.{u})) z
    change colimit.ι (D₀ ⋙ π₀Functor.{u}) W₁ a₁ = z at ha₁
    subst ha₁
    have hw : colimMap (Functor.whiskerRight α π₀Functor.{u})
        (colimit.ι (D₀ ⋙ π₀Functor.{u}) W₁ a₁) =
        colimit.ι (D₁ ⋙ π₀Functor.{u}) W₁
          (mapπ₀ ((prodIntervalTransformation K).app (op W₁.unop.1)) a₁) :=
      ConcreteCategory.congr_hom (ι_colimMap (Functor.whiskerRight α π₀Functor.{u}) W₁) a₁
    rw [hw] at hz
    have hfilt : CategoryTheory.IsFiltered {U : Opens X // x ∈ U}ᵒᵖ :=
      { cocone_objs U₁ U₂ :=
          ⟨op ⟨U₁.unop.1 ⊓ U₂.unop.1, ⟨U₁.unop.2, U₂.unop.2⟩⟩,
            (homOfLE (show (U₁.unop.1 ⊓ U₂.unop.1 : Opens X) ≤ U₁.unop.1 from inf_le_left)).op,
            (homOfLE (show (U₁.unop.1 ⊓ U₂.unop.1 : Opens X) ≤ U₂.unop.1 from inf_le_right)).op,
            trivial⟩
        cocone_maps U₁ U₂ f g := ⟨U₂, 𝟙 U₂, Subsingleton.elim _ _⟩
        nonempty := ⟨V'⟩ }
    obtain ⟨W, u₁, u₂, heq⟩ := (Types.FilteredColimit.colimit_eq_iff (D₁ ⋙ π₀Functor.{u})).1 hz
    let hW₁ : W.unop.1 ≤ W₁.unop.1 := leOfHom u₁.unop
    let hWV : W.unop.1 ≤ V := leOfHom u₂.unop
    refine ⟨W.unop.1, hWV, W.unop.2, mapπ₀ (K.map ((homOfLE hW₁).op, 𝟙 (ULift.up (0 : Fin 2)))) a₁,
      ?_⟩
    have hnat : mapπ₀ ((prodIntervalTransformation K).app (op W.unop.1))
        (mapπ₀ (K.map ((homOfLE hW₁).op, 𝟙 (ULift.up (0 : Fin 2)))) a₁) =
        mapπ₀ (K.map ((homOfLE hW₁).op, 𝟙 (ULift.up (1 : Fin 2))))
          (mapπ₀ ((prodIntervalTransformation K).app (op W₁.unop.1)) a₁) := by
      rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply]
      congr 1
      exact (prodIntervalTransformation K).naturality (homOfLE hW₁).op
    exact hnat.trans heq

/-- **Pointwise stalk `π₀`-surjectivity criterion**: `f : F ⟶ G` is `π₀`-surjective on the stalk
at a point `x` if and only if every `π₀`-class of `G(V)` (`x ∈ V`) lifts to `F(W)` on some smaller
open neighborhood `W ∋ x`. -/
private theorem surjective_mapπ₀_stalk_iff_local {X : Type u} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G)
    (x : ULift.{u + 1} X) :
    Function.Surjective (mapπ₀ (spacesHom
      (f.map (sheavesToKSheaves (ULift.{u + 1} X) spaces.{u}
        hasLeftExactFilteredColimits_spaces ≫
          kSheafEvaluation spaces.{u} (pointCompact x)))).hom) ↔
      ∀ (V : Opens (ULift.{u + 1} X)), x ∈ V → ∀ c : π₀ (sheafSections G V),
        ∃ (W : Opens (ULift.{u + 1} X)) (hWV : W ≤ V), x ∈ W ∧
          ∃ a : π₀ (sheafSections F W),
            mapπ₀ (sheafSectionsMap f W) a = mapπ₀ (sheafSectionsRestriction G hWV) c := by
  let eL := nerveOpLiftIso (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  obtain ⟨K, hK, h⟩ := exists_strictKanArrowDiagram_areHomotopic
    (eL.inv ▷ (Δ[1] : SSet.{u + 1}) ≫ sheafTransformation f)
  have hST : AreHomotopic (sheafTransformation f) (strictSheafTrans K hK) := by
    have h' := h.comp_left (eL.hom ▷ (Δ[1] : SSet.{u + 1}))
    rwa [← Category.assoc, ← comp_whiskerRight, eL.hom_inv_id, id_whiskerRight,
      Category.id_comp] at h'
  exact (stalk_surj_iff_strict f K hK hST x).trans
    ((strict_loc_at_iff_strict_colim K x.down).symm.trans
      (loc_surj_at_iff_strict f K hK hST x.down).symm)

/-- **Stalkwise `π₀`-surjectivity characterizes local surjectivity on `π₀`.**
For any locally compact Hausdorff space `X` and morphism `f : F ⟶ G` of sheaves of spaces on
`ULift X`, `f` is locally surjective on `π₀` of sections if and only if its stalk map
`F_K({x}) ⟶ G_K({x})` is surjective on `π₀` at every point `x`. -/
private theorem isLocallySurjectivePiZero_iff_forall_stalk {X : Type u} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G) :
    IsLocallySurjectivePiZero f ↔
      ∀ x : ULift.{u + 1} X, Function.Surjective (mapπ₀ (spacesHom
        (f.map (sheavesToKSheaves (ULift.{u + 1} X) spaces.{u}
          hasLeftExactFilteredColimits_spaces ≫
            kSheafEvaluation spaces.{u} (pointCompact x)))).hom) := by
  constructor
  · intro h x
    exact (surjective_mapπ₀_stalk_iff_local f x).2 fun V hx c ↦ h V x hx c
  · intro h V x hx c
    exact (surjective_mapπ₀_stalk_iff_local f x).1 (h x) V hx c

/-- For a closed embedding `j : Z ↪ Y` of locally compact Hausdorff spaces, if `f : F ⟶ G` is
`π₀`-surjective on stalks at every point `j(z)` in the image of `j`, then `j^* f` is locally
surjective on `π₀`. -/
private theorem isLocallySurjectivePiZero_map_sheafInverseImage_of_stalks {Z Y : Type u}
    [TopologicalSpace Z] [TopologicalSpace Y] [T2Space Z] [T2Space Y] [LocallyCompactSpace Z]
    [LocallyCompactSpace Y] {j : C(Z, Y)} (hj : IsClosedEmbedding j)
    {F G : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : ∀ z : ULift.{u + 1} Z, Function.Surjective (mapπ₀ (spacesHom
      (f.map (sheavesToKSheaves (ULift.{u + 1} Y) spaces.{u}
        hasLeftExactFilteredColimits_spaces ≫
          kSheafEvaluation spaces.{u}
            (pointCompact (uliftContinuousMap.{u, u + 1} j z))))).hom)) :
    IsLocallySurjectivePiZero (f.map (sheafInverseImage (C := spaces.{u})
      hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      (show Function.Injective (uliftContinuousMap.{u, u + 1} j) from hj.uliftMap.injective))) := by
  let jU := uliftContinuousMap.{u, u + 1} j
  have hjU : IsClosedEmbedding jU := hj.uliftMap
  let L := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces hjU.injective
  rw [isLocallySurjectivePiZero_iff_forall_stalk]
  intro z
  have hhom : AreHomotopic
      (L ≫ sheavesToKSheaves (ULift.{u + 1} Z) spaces.{u} hasLeftExactFilteredColimits_spaces ≫
        kSheafEvaluation spaces.{u} (pointCompact z))
      (sheavesToKSheaves (ULift.{u + 1} Y) spaces.{u} hasLeftExactFilteredColimits_spaces ≫
        kSheafEvaluation spaces.{u} (pointCompact (jU z))) := by
    have h1 := (areHomotopic_sheafInverseImage_sheavesToKSheaves (C := spaces.{u})
      hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces hjU.injective).comp_right
      (kSheafEvaluation spaces.{u} (pointCompact z))
    rw [Category.assoc, Category.assoc, kSheafRestriction_kSheafEvaluation] at h1
    have hpt : imageCompacts jU (pointCompact z) = pointCompact (jU z) :=
      Subtype.ext (Set.image_singleton)
    rwa [hpt] at h1
  have hedge := hhom.comp_left (SSet.yonedaEquiv.symm f.edge)
  have hL : SSet.yonedaEquiv.symm f.edge ≫
      (L ≫ sheavesToKSheaves (ULift.{u + 1} Z) spaces.{u} hasLeftExactFilteredColimits_spaces ≫
        kSheafEvaluation spaces.{u} (pointCompact z)) =
      SSet.yonedaEquiv.symm ((f.map L).map (sheavesToKSheaves (ULift.{u + 1} Z) spaces.{u}
        hasLeftExactFilteredColimits_spaces ≫
        kSheafEvaluation spaces.{u} (pointCompact z))).edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hR : SSet.yonedaEquiv.symm f.edge ≫
      (sheavesToKSheaves (ULift.{u + 1} Y) spaces.{u} hasLeftExactFilteredColimits_spaces ≫
        kSheafEvaluation spaces.{u} (pointCompact (jU z))) =
      SSet.yonedaEquiv.symm (f.map (sheavesToKSheaves (ULift.{u + 1} Y) spaces.{u}
        hasLeftExactFilteredColimits_spaces ≫
        kSheafEvaluation spaces.{u} (pointCompact (jU z)))).edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  rw [hL, hR] at hedge
  exact (surjective_mapπ₀_iff_of_areHomotopic hedge).2 (hf z)

/-- For a closed embedding `j : Z ↪ Y` of locally compact Hausdorff spaces, `sheafInverseImage`
preserves local surjectivity on `π₀` of sections. -/
private theorem isLocallySurjectivePiZero_map_sheafInverseImage {Z Y : Type u} [TopologicalSpace Z]
    [TopologicalSpace Y] [T2Space Z] [T2Space Y] [LocallyCompactSpace Z] [LocallyCompactSpace Y]
    {j : C(Z, Y)} (hj : IsClosedEmbedding j)
    {F G : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : IsLocallySurjectivePiZero f) :
    IsLocallySurjectivePiZero (f.map (sheafInverseImage (C := spaces.{u})
      hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      (show Function.Injective (uliftContinuousMap.{u, u + 1} j) from hj.uliftMap.injective))) :=
  isLocallySurjectivePiZero_map_sheafInverseImage_of_stalks hj fun _ ↦
    (isLocallySurjectivePiZero_iff_forall_stalk f).1 hf _

/-- A `(-1)`-truncated morphism of sheaves of spaces that admits a section factoring through a
locally `π₀`-surjective morphism is an equivalence. -/
private theorem isIso_homMk_of_truncated_of_section_locallySurjective {Z : Type u}
    [TopologicalSpace Z]
    {A B C : (sheavesOfSpace (ULift.{u + 1} Z) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {s : Edge A B} {m : Edge B C} {e : Edge A C}
    (hm : IsTruncatedMorphism (-1) m) (he : IsLocallySurjectivePiZero e)
    (hsm : homMk s ≫ homMk m = homMk e) : IsIso (homMk m) := by
  refine isIso_homMk_of_surjective_mapπ₀ hm fun V c ↦ ?_
  refine hm.mem_range_mapπ₀_of_local c fun z hz ↦ ?_
  obtain ⟨W, hWV, hzW, a, ha⟩ := he V z hz c
  refine ⟨W, hWV, hzW, mapπ₀ (sheafSectionsMap s W) a, ?_⟩
  rw [← ha]
  exact mapπ₀_sheafSectionsMap_comp hsm W a

/-- **Closed sheaf restriction preserves `n`-connective morphisms.**
Let `j : Z ↪ Y` be a closed embedding of locally compact Hausdorff spaces and `f : F ⟶ G` an
`n`-connective morphism in `Shv(ULift Y)`. Then `j^* f` is `n`-connective in `Shv(ULift Z)`. -/
theorem isNConnective_sheafInverseImage {Z Y : Type u} [TopologicalSpace Z]
    [TopologicalSpace Y] [T2Space Z] [T2Space Y] [LocallyCompactSpace Z] [LocallyCompactSpace Y]
    {j : C(Z, Y)} (hj : IsClosedEmbedding j)
    {F G : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    {n : WithBot (WithTop ℕ)} (hf : IsNConnective n f) :
    IsNConnective n (f.map (sheafInverseImage (C := spaces.{u})
      hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      (show Function.Injective (uliftContinuousMap.{u, u + 1} j) from hj.uliftMap.injective))) := by
  cases n with
  | bot => exact isNConnective_bot _
  | coe m =>
    let jU := uliftContinuousMap.{u, u + 1} j
    have hjU : IsClosedEmbedding jU := hj.uliftMap
    let L := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
      admitsSmallLimits_spaces hjU.injective
    have hAdj : IsQuasicategoryLeftAdjoint L (sheafDirectImage jU spaces.{u}) :=
      sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
        hjU
    have hLex : IsLeftExact L := isLeftExact_sheafInverseImage hjU.injective
    have ⟨hf_epi, hf_pi⟩ := (isNConnective_coe_iff f m).1 hf
    refine (isNConnective_coe_iff (f.map L) m).2
      ⟨hf_epi.map_of_isLeftExact hLex fun q hq ↦ hAdj.isColimitDiagram_comp q hq, fun k hk ↦ ?_⟩
    let : (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶
        (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (SSet.const (L.app (op ⦋0⦌) G) : (Δ[0] : SSet.{u + 1}) ⟶
        (sheavesOfSpace (ULift.{u + 1} Z) spaces.{u} : SSet.{u + 1}))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    obtain ⟨q, κ, -, hlim, hκ⟩ := (hf_pi k hk).exists_isConstantConeMorphism
    let Ψ := pointSliceMap L G
    have hlim' : IsLimitDiagram (q ≫ Ψ) :=
      isLimitDiagram_comp_pointSliceMap L G hlim fun r hr ↦
        hLex.isLimitDiagram_postcomp (finite_rightCone (∂Δ[k + 1] : SSet.{u + 1})) hr
    have hκ0 : IsConstantConeMorphism (Ψ.app (op ⦋0⦌) (overcategoryVertex f)) (q ≫ Ψ) (κ ≫ Ψ) :=
      hκ.comp Ψ
    have hκ' : IsConstantConeMorphism (overcategoryVertex (f.map L)) (q ≫ Ψ) (κ ≫ Ψ) := by
      rwa [pointSliceMap_overcategoryVertex L f] at hκ0
    have hκ'_edge : hκ'.apexEdge.edge = (hκ.apexEdge.map Ψ).edge := by
      have hv : Ψ.app (op ⦋0⦌) (overcategoryVertex f) = overcategoryVertex (f.map L) :=
        pointSliceMap_overcategoryVertex L f
      have heq : ∀ {v₁ v₂ : _} (hv : v₁ = v₂)
          (h₁ : IsConstantConeMorphism v₁ (q ≫ Ψ) (κ ≫ Ψ))
          (h₂ : IsConstantConeMorphism v₂ (q ≫ Ψ) (κ ≫ Ψ)),
          h₁.apexEdge.edge = h₂.apexEdge.edge := by
        rintro v₁ _ rfl h₁ h₂; rfl
      exact (heq hv hκ0 hκ').symm.trans (hκ.apexEdge_comp_edge Ψ)
    let πY := simplicialOvercategoryProjection
      (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} :
        SSet.{u + 1}))
    let πZ := simplicialOvercategoryProjection
      (SSet.const (L.app (op ⦋0⦌) G) : (Δ[0] : SSet.{u + 1}) ⟶
        (sheavesOfSpace (ULift.{u + 1} Z) spaces.{u} : SSet.{u + 1}))
    let ev := sphereEvaluation (q ≫ Ψ) hκ'.inr_comp_target
    have hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge k ≫ (q ≫ Ψ) :=
      yonedaEquiv_symm_sphereEvaluation_edge (q ≫ Ψ) hκ'.inr_comp_target
    have hs : homMk hκ'.apexEdge ≫ homMk ev = 𝟙 _ := hκ'.homMk_apexEdge_comp
      (LeanFormalizations.Quasicategories.boundaryLastVertex k)
      (hev.trans ((congrArg (· ≫ (q ≫ Ψ)) (sphereEvaluationEdge_eq k)).trans (Category.assoc _ _
        _)))
    obtain ⟨e, he⟩ := exists_edge_overcategoryVertex (f := Edge.id (overcategoryVertex (f.map L)))
      (g := ev) (h := hκ'.apexEdge) (hs.trans (SSet.HomotopyCategory.homMk_id _).symm)
    let aY := (hκ.apexEdge.map πY).ofEq (simplicialOvercategoryProjection_overcategoryVertex f) rfl
    have hlocY : IsLocallySurjectivePiZero aY := fun V y hy c ↦
      hf.exists_restriction_mem_range_constantSpheres (WithBot.coe_lt_coe.2 hk)
        hκ.inr_comp_target hlim hκ hy c
    have hlocZ : IsLocallySurjectivePiZero (aY.map L) :=
      isLocallySurjectivePiZero_map_sheafInverseImage hj hlocY
    let πZ' := simplicialOvercategoryProjection
      (SSet.const (overcategoryVertex (f.map L)) : (Δ[0] : SSet.{u + 1}) ⟶ _)
    have he_hom : AreHomotopic
        (SSet.yonedaEquiv.symm ((e.map πZ').map πZ).edge)
        (SSet.yonedaEquiv.symm (aY.map L).edge) := by
      have h1 := (he.comp_right πZ)
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at h1
      have h2 : (hκ'.apexEdge.map πZ).edge = (aY.map L).edge := by
        change πZ.app (op ⦋1⦌) hκ'.apexEdge.edge = _
        rw [hκ'_edge]
        exact ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection L G) (op ⦋1⦌))
          hκ.apexEdge.edge
      exact h1.trans (h2 ▸ AreHomotopic.refl _)
    have hloc_e : IsLocallySurjectivePiZero ((e.map πZ').map πZ) := by
      rw [isLocallySurjectivePiZero_iff_forall_stalk] at hlocZ ⊢
      intro z'
      let evZ := sheavesToKSheaves (ULift.{u + 1} Z) spaces.{u} hasLeftExactFilteredColimits_spaces
        ≫ kSheafEvaluation spaces.{u} (pointCompact z')
      have he_st : AreHomotopic
          (SSet.yonedaEquiv.symm (((e.map πZ').map πZ).map evZ).edge)
          (SSet.yonedaEquiv.symm ((aY.map L).map evZ).edge) := by
        have h := he_hom.comp_right evZ
        rwa [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at h
      exact (surjective_mapπ₀_iff_of_areHomotopic he_st).2 (hlocZ z')
    refine hasTrivialHomotopyGroup_of_forall_isIso
      (isCartesianFibration_arrowTarget_simplicialOvercategory
        isCartesianFibration_arrowTarget_sheavesOfSpace_spaces (L.app (op ⦋0⦌) G))
      hκ'.inr_comp_target hlim' hev (homMk e) fun M m hm ⟨s, hs⟩ ↦ ?_
    have hπZ : IsRightFibration πZ := isRightFibration_simplicialOvercategoryProjection _
    have hmZ : IsTruncatedMorphism (-1) ((m.map πZ').map πZ) :=
      (hπZ.isTruncatedMorphism_map_iff (-1) _).1 hm
    obtain ⟨sEdge, hsEdge⟩ := exists_edge_of_homotopyCategory_hom s
    let sEdge' : Edge (overcategoryVertex (Edge.id (overcategoryVertex (f.map L)))) M := sEdge
    let : (simplicialOvercategory (SSet.const (overcategoryVertex (f.map L)) :
        (Δ[0] : SSet.{u + 1}) ⟶ _)).Quasicategory := quasicategory_simplicialOvercategory _
    have hcomp : homMk (sEdge'.comp m) = homMk e :=
      (SSet.HomotopyCategory.homMk_comp_homMk (Edge.compStruct sEdge' m)).symm.trans
        ((congrArg (· ≫ homMk m) hsEdge).trans hs)
    have hsm_hom : homMk (((sEdge'.comp m).map πZ').map πZ) = homMk ((e.map πZ').map πZ) := by
      have h1 := congrArg (SSet.mapHomotopyCategory (πZ' ≫ πZ)).map hcomp
      rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at h1
      exact h1
    have hsm : homMk ((sEdge'.map πZ').map πZ) ≫ homMk ((m.map πZ').map πZ) =
        homMk ((e.map πZ').map πZ) :=
      (SSet.HomotopyCategory.homMk_comp_homMk (((Edge.compStruct sEdge' m).map πZ').map πZ)).trans
        hsm_hom
    have hisoZ : IsIso (homMk ((m.map πZ').map πZ)) :=
      isIso_homMk_of_truncated_of_section_locallySurjective hmZ hloc_e hsm
    rw [← isTruncatedMorphism_neg_two_iff_isIso, ← hπZ.isTruncatedMorphism_map_iff] at hisoZ
    exact (isTruncatedMorphism_neg_two_iff_isIso _).1 hisoZ

/-- **Closed sheaf restriction preserves `∞`-connective morphisms.**
Let `j : Z ↪ Y` be a closed embedding of locally compact Hausdorff spaces and `f : F ⟶ G` an
`∞`-connective morphism in `Shv(ULift Y)`. Then `j^* f` is `∞`-connective in `Shv(ULift Z)`. -/
theorem isNConnective_top_sheafInverseImage {Z Y : Type u} [TopologicalSpace Z]
    [TopologicalSpace Y] [T2Space Z] [T2Space Y] [LocallyCompactSpace Z] [LocallyCompactSpace Y]
    {j : C(Z, Y)} (hj : IsClosedEmbedding j)
    {F G : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : IsNConnective ⊤ f) :
    IsNConnective ⊤ (f.map (sheafInverseImage (C := spaces.{u})
      hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      (show Function.Injective (uliftContinuousMap.{u, u + 1} j) from hj.uliftMap.injective))) :=
  isNConnective_sheafInverseImage hj hf

end InverseImageConnectivity

/-! ### Section 4: Hypercompleteness of closed pushforwards and limits -/

section HypercompletionStability

open CategoryTheory.EnrichedCategory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed CategoryTheory.CartesianMonoidalCategory
open HigherToposTheory.FunctorFilteredColimits HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map)
open SSet.HomotopyCategory (homMk)

/-- A map of simplicial sets becomes an isomorphism in `SimplicialGeometricHomotopyCategory`
if and only if it is a geometric weak equivalence. -/
private theorem isIso_toSimplicialGeometricHomotopyCategory_map_iff {A B : SSet.{u}} (f : A ⟶ B) :
    IsIso (toSimplicialGeometricHomotopyCategory.map f) ↔
      simplicialGeometricWeakEquivalences f := by
  constructor
  · intro h
    let E := Localization.uniq toSimplicialGeometricHomotopyCategory toKanHomotopyCategory
      simplicialGeometricWeakEquivalences
    let e := Localization.compUniqFunctor toSimplicialGeometricHomotopyCategory
      toKanHomotopyCategory
      simplicialGeometricWeakEquivalences
    have h1 : IsIso (E.functor.map (toSimplicialGeometricHomotopyCategory.map f)) := inferInstance
    have hnat : e.hom.app A ≫ toKanHomotopyCategory.map f =
        E.functor.map (toSimplicialGeometricHomotopyCategory.map f) ≫ e.hom.app B :=
      (e.hom.naturality f).symm
    have h2 : IsIso (toKanHomotopyCategory.map f) := by
      rw [← isIso_comp_left_iff (e.hom.app A), hnat]
      infer_instance
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 h2
  · intro hf
    exact Localization.inverts toSimplicialGeometricHomotopyCategory
      simplicialGeometricWeakEquivalences f hf

/-- An edge of `spaces` is an equivalence if and only if its underlying map of Kan complexes is a
geometric weak equivalence. -/
private theorem isEquivalenceEdge_spacesEdgeOfHom_iff_local {A B : KanCat.{u}} (f : A ⟶ B) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge) ↔
      simplicialGeometricWeakEquivalences f.hom := by
  have := A.property
  have := B.property
  have h : IsEquivalenceEdge (SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge) ↔
      IsIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom f)) :=
    ⟨isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _),
      isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm⟩
  rw [h, simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    isIso_toKanHomotopyCategory_map_iff_of_kan, ← isTruncatedKanMap_neg_two_iff,
    ← isTruncatedMorphism_spacesEdge_iff, isTruncatedMorphism_neg_two_iff_isIso,
    spacesEdge_eq_spacesEdgeOfHom]
  rfl

/-- Applying `toSimplicialGeometricHomotopyCategory` to simplicial postcomposition in a simplicial
category yields enriched postcomposition in its geometric homotopy enrichment. -/
private theorem toSimplicialGeometricHomotopyCategory_map_postcomp
    {B : Type u} [EnrichedCategory SSet.{u} B] (a b c : B)
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    toSimplicialGeometricHomotopyCategory.map
        ((ρ_ (a ⟶[SSet.{u}] b)).inv ≫ (a ⟶[SSet.{u}] b) ◁ u ≫ eComp SSet.{u} a b c) =
      homotopyHomPostcompose (C := simplicialGeometricHomotopyEnrichment B) a (b := b) (c := c)
        (Functor.LaxMonoidal.ε toSimplicialGeometricHomotopyCategory ≫
          toSimplicialGeometricHomotopyCategory.map u) := by
  let Q := toSimplicialGeometricHomotopyCategory.{u}
  let X := a ⟶[SSet.{u}] b
  let Y := b ⟶[SSet.{u}] c
  change Q.map ((ρ_ X).inv ≫ X ◁ u ≫ eComp SSet.{u} a b c) =
    (ρ_ (Q.obj X)).inv ≫ (Q.obj X) ◁ (Functor.LaxMonoidal.ε Q ≫ Q.map u) ≫
      Functor.LaxMonoidal.μ Q X Y ≫ Q.map (eComp SSet.{u} a b c)
  rw [Q.map_comp, Q.map_comp, whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc, Functor.LaxMonoidal.right_unitality_inv_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Helper for `isEquivalenceEdge_representedEdge_iff_isIso_homotopyHomPrecompose`:
the 1-simplex `e1` of `coherentRealization Δ[1]` maps its endpoints to the canonical vertices
and its edge to `homotopyEnrichmentEdge e_op` after functoriality along `g`. -/
private theorem realizationEdgePoint_eq_homotopyEnrichmentEdge
    {A : SSet.{u}} [A.Quasicategory] {a b : A _⦋0⦌} (e : Edge a b) :
    let g : (Δ[1] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm e.edge
    let Q := toSimplicialGeometricHomotopyCategory.{u}
    let H := SimplicialGeometricHomotopyCategory.{u}
    let F_R : cosimplicialThickening.obj ⦋1⦌ ⟶ coherentRealization.obj A :=
      (g ≫ coherentRealizationAdjunction.unit.app A).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1]))
    let u_R : 𝟙_ SSet.{u} ⟶ (F_R.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] F_R.obj ⟨⟨1⟩⟩) :=
      eHomEquiv SSet.{u} thickenedIntervalPath ≫ F_R.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩
    ∃ (h0 : (F_R.obj ⟨⟨0⟩⟩ : SimplicialMap.homotopyEnrichment A) =
          SimplicialMap.homotopyEnrichmentVertex A a)
      (h1 : (F_R.obj ⟨⟨1⟩⟩ : SimplicialMap.homotopyEnrichment A) =
          SimplicialMap.homotopyEnrichmentVertex A b),
      (Functor.LaxMonoidal.ε Q ≫ Q.map u_R) ≫
        eqToHom (congrArg₂ (fun p q : SimplicialMap.homotopyEnrichment A ↦ p ⟶[H] q) h0 h1) =
        homotopyEnrichmentEdge e := by
  intro g Q H F_R u_R
  let e1 : cosimplicialThickening.obj ⦋1⦌ ⟶ coherentRealization.obj (Δ[1] : SSet.{u}) :=
    (coherentRealizationAdjunction.unit.app Δ[1]).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1]))
  have hFR_eq : F_R = e1.comp SSet.{u} (coherentRealization.map g) := by
    have hnat : g ≫ coherentRealizationAdjunction.unit.app A =
        coherentRealizationAdjunction.unit.app Δ[1] ≫
          simplicialNerveFunctor.map (coherentRealization.map g) :=
      coherentRealizationAdjunction.unit.naturality g
    change (g ≫ coherentRealizationAdjunction.unit.app A).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) =
      _
    rw [hnat]
    rfl
  have he1_obj (i : Fin 2) :
      e1.obj ⟨⟨i⟩⟩ = SimplicialMap.homotopyEnrichmentVertex (Δ[1] : SSet.{u})
        (stdSimplex.obj₀Equiv.symm i) := by
    have h0 : (coherentRealizationAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋0⦌)
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
            (SSet.yonedaEquiv (𝟙 Δ[1]))) =
        ((simplicialNerveFunctor.obj (coherentRealization.obj (Δ[1] : SSet.{u}))).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) e1 :=
      ConcreteCategory.congr_hom
        ((coherentRealizationAdjunction.unit.app (Δ[1] : SSet.{u})).naturality
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) (SSet.yonedaEquiv (𝟙 Δ[1]))
    have hLHS : ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
        (SSet.yonedaEquiv (𝟙 Δ[1])) = stdSimplex.obj₀Equiv.symm i := by
      apply stdSimplex.obj₀Equiv.injective; rfl
    rw [hLHS] at h0
    have hv : ((coherentRealizationAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm i)).obj ⟨⟨0⟩⟩ =
        SimplicialMap.homotopyEnrichmentVertex (Δ[1] : SSet.{u}) (stdSimplex.obj₀Equiv.symm i) := by
      have hpu := printedYonedaObject_unit (A := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm i)
      rw [show topologicalCoherentRealizationAdjunction.unit.app (Δ[1] : SSet.{u}) =
        coherentRealizationAdjunction.unit.app Δ[1] ≫
          simplicialNerveFunctor.map (cgEnrichmentAdjunction.unit.app (coherentRealization.obj
            Δ[1]))
        from Adjunction.comp_unit_app coherentRealizationAdjunction cgEnrichmentAdjunction Δ[1],
        coherentNerveVertexEquiv_eval] at hpu
      exact hpu
    rw [← hv, h0]
    rfl
  have hsrc : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := edgeYoneda_source e
  have htgt : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := edgeYoneda_target e
  have h0 : (F_R.obj ⟨⟨0⟩⟩ : SimplicialMap.homotopyEnrichment A) =
      SimplicialMap.homotopyEnrichmentVertex A a := by
    rw [hFR_eq]
    change (coherentRealization.map g).obj (e1.obj ⟨⟨0⟩⟩) = _
    rw [he1_obj 0]
    exact (vertex_map coherentRealization coherentRealizationObjectsIso g
      (stdSimplex.obj₀Equiv.symm 0)).trans (congrArg (vertex _ _) hsrc)
  have h1 : (F_R.obj ⟨⟨1⟩⟩ : SimplicialMap.homotopyEnrichment A) =
      SimplicialMap.homotopyEnrichmentVertex A b := by
    rw [hFR_eq]
    change (coherentRealization.map g).obj (e1.obj ⟨⟨1⟩⟩) = _
    rw [he1_obj 1]
    exact (vertex_map coherentRealization coherentRealizationObjectsIso g
      (stdSimplex.obj₀Equiv.symm 1)).trans (congrArg (vertex _ _) htgt)
  refine ⟨h0, h1, ?_⟩
  rw [homotopyEnrichmentEdge_formula e, geometricIntervalEdgePoint, homotopyHomMap_normalize g hsrc
    htgt]
  let pI : 𝟙_ H ⟶ (SimplicialMap.homotopyEnrichmentVertex (Δ[1] : SSet.{u})
        (stdSimplex.obj₀Equiv.symm 0) ⟶[H]
      SimplicialMap.homotopyEnrichmentVertex (Δ[1] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 1)) :=
    (Functor.LaxMonoidal.ε Q ≫
      Q.map (eHomEquiv SSet.{u} thickenedIntervalPath ≫ e1.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)) ≫
    eqToHom (congrArg₂ (fun p q : SimplicialMap.homotopyEnrichment (Δ[1] : SSet.{u}) ↦ p ⟶[H] q)
      (he1_obj 0) (he1_obj 1))
  have hpt : geometricIntervalPoint.{u} = pI :=
    (isTerminal_geometricIntervalHom 0 1 (by decide)).hom_ext _ _
  rw [hpt]
  have hF_map_eq : ∀ {K : cosimplicialThickening.obj ⦋1⦌ ⟶ coherentRealization.obj A}
      (hK : K = e1.comp SSet.{u} (coherentRealization.map g)),
      (eHomEquiv SSet.{u} thickenedIntervalPath ≫ K.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ≫
        eqToHom (congrArg₂ (fun p q : coherentRealization.obj A ↦ p ⟶[SSet.{u}] q)
          (congrArg (fun M : cosimplicialThickening.obj ⦋1⦌ ⟶ coherentRealization.obj A ↦
            M.obj ⟨⟨0⟩⟩) hK)
          (congrArg (fun M : cosimplicialThickening.obj ⦋1⦌ ⟶ coherentRealization.obj A ↦
            M.obj ⟨⟨1⟩⟩) hK)) =
      (eHomEquiv SSet.{u} thickenedIntervalPath ≫ e1.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ≫
        (coherentRealization.map g).map (e1.obj ⟨⟨0⟩⟩) (e1.obj ⟨⟨1⟩⟩) := by
    rintro _ rfl
    simp only [eqToHom_refl, Category.comp_id, Category.assoc]; rfl
  have hmap_cast : ∀ {v₀ v₁ : coherentRealization.obj (Δ[1] : SSet.{u})}
      (hv₀ : e1.obj ⟨⟨0⟩⟩ = v₀) (hv₁ : e1.obj ⟨⟨1⟩⟩ = v₁)
      (t₀ : (coherentRealization.map g).obj v₀ = SimplicialMap.homotopyEnrichmentVertex A a)
      (t₁ : (coherentRealization.map g).obj v₁ = SimplicialMap.homotopyEnrichmentVertex A b)
      (s₀ : (coherentRealization.map g).obj (e1.obj ⟨⟨0⟩⟩) =
        SimplicialMap.homotopyEnrichmentVertex A a)
      (s₁ : (coherentRealization.map g).obj (e1.obj ⟨⟨1⟩⟩) =
        SimplicialMap.homotopyEnrichmentVertex A b),
      Q.map ((coherentRealization.map g).map (e1.obj ⟨⟨0⟩⟩) (e1.obj ⟨⟨1⟩⟩)) ≫
        eqToHom (congrArg₂ (fun p q : SimplicialMap.homotopyEnrichment A ↦ p ⟶[H] q) s₀ s₁) =
      eqToHom (congrArg₂ (fun p q : SimplicialMap.homotopyEnrichment (Δ[1] : SSet.{u}) ↦ p ⟶[H] q)
          hv₀ hv₁) ≫
        (SimplicialMap.homotopyEnrichedFunctor g).map v₀ v₁ ≫
        eqToHom (congrArg₂ (fun p q : SimplicialMap.homotopyEnrichment A ↦ p ⟶[H] q) t₀ t₁) := by
    rintro _ _ rfl rfl t₀ t₁ s₀ s₁
    simp only [eqToHom_refl, Category.id_comp]; rfl
  have ht₀ : (coherentRealization.map g).obj
      (SimplicialMap.homotopyEnrichmentVertex (Δ[1] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0)) =
      SimplicialMap.homotopyEnrichmentVertex A a :=
    (vertex_map coherentRealization coherentRealizationObjectsIso g
      (stdSimplex.obj₀Equiv.symm 0)).trans (congrArg (vertex _ _) hsrc)
  have ht₁ : (coherentRealization.map g).obj
      (SimplicialMap.homotopyEnrichmentVertex (Δ[1] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 1)) =
      SimplicialMap.homotopyEnrichmentVertex A b :=
    (vertex_map coherentRealization coherentRealizationObjectsIso g
      (stdSimplex.obj₀Equiv.symm 1)).trans (congrArg (vertex _ _) htgt)
  have hs₀ : (coherentRealization.map g).obj (e1.obj ⟨⟨0⟩⟩) =
      SimplicialMap.homotopyEnrichmentVertex A a :=
    (congrArg (coherentRealization.map g).obj (he1_obj 0)).trans ht₀
  have hs₁ : (coherentRealization.map g).obj (e1.obj ⟨⟨1⟩⟩) =
      SimplicialMap.homotopyEnrichmentVertex A b :=
    (congrArg (coherentRealization.map g).obj (he1_obj 1)).trans ht₁
  have hQ_uR : Q.map u_R ≫
      eqToHom (congrArg₂ (fun p q : SimplicialMap.homotopyEnrichment A ↦ p ⟶[H] q) h0 h1) =
      Q.map (eHomEquiv SSet.{u} thickenedIntervalPath ≫ e1.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ≫
      Q.map ((coherentRealization.map g).map (e1.obj ⟨⟨0⟩⟩) (e1.obj ⟨⟨1⟩⟩)) ≫
      eqToHom (congrArg₂ (fun p q : SimplicialMap.homotopyEnrichment A ↦ p ⟶[H] q) hs₀ hs₁) := by
    have hfm0 := congrArg Q.map (hF_map_eq hFR_eq)
    have hfm : Q.map u_R ≫
        eqToHom (congrArg₂ (fun p q : SimplicialMap.homotopyEnrichment A ↦ p ⟶[H] q)
          (congrArg (fun M : cosimplicialThickening.obj ⦋1⦌ ⟶ coherentRealization.obj A ↦
            M.obj ⟨⟨0⟩⟩) hFR_eq)
          (congrArg (fun M : cosimplicialThickening.obj ⦋1⦌ ⟶ coherentRealization.obj A ↦
            M.obj ⟨⟨1⟩⟩) hFR_eq)) =
        Q.map (eHomEquiv SSet.{u} thickenedIntervalPath ≫ e1.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ≫
          Q.map ((coherentRealization.map g).map (e1.obj ⟨⟨0⟩⟩) (e1.obj ⟨⟨1⟩⟩)) := by
      have hL := (Q.map_comp u_R (eqToHom (congrArg₂
          (fun p q : coherentRealization.obj A ↦ p ⟶[SSet.{u}] q)
          (congrArg (fun M : cosimplicialThickening.obj ⦋1⦌ ⟶ coherentRealization.obj A ↦
            M.obj ⟨⟨0⟩⟩) hFR_eq)
          (congrArg (fun M : cosimplicialThickening.obj ⦋1⦌ ⟶ coherentRealization.obj A ↦
            M.obj ⟨⟨1⟩⟩) hFR_eq)))).trans (congrArg (Q.map u_R ≫ ·) (eqToHom_map Q _))
      have hR : Q.map ((eHomEquiv SSet.{u} thickenedIntervalPath ≫ e1.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ≫
          (coherentRealization.map g).map (e1.obj ⟨⟨0⟩⟩) (e1.obj ⟨⟨1⟩⟩)) =
          Q.map (eHomEquiv SSet.{u} thickenedIntervalPath ≫ e1.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ≫
            Q.map ((coherentRealization.map g).map (e1.obj ⟨⟨0⟩⟩) (e1.obj ⟨⟨1⟩⟩)) :=
        Q.map_comp _ _
      exact hL.symm.trans (hfm0.trans hR)
    calc Q.map u_R ≫ eqToHom _
        = (Q.map u_R ≫ eqToHom _) ≫
            eqToHom (congrArg₂ (fun p q : SimplicialMap.homotopyEnrichment A ↦ p ⟶[H] q) hs₀ hs₁) :=
              by
          rw [Category.assoc, eqToHom_trans]
      _ = (Q.map (eHomEquiv SSet.{u} thickenedIntervalPath ≫ e1.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ≫
            Q.map ((coherentRealization.map g).map (e1.obj ⟨⟨0⟩⟩) (e1.obj ⟨⟨1⟩⟩))) ≫
            eqToHom _ := congrArg (· ≫ eqToHom _) hfm
      _ = _ := Category.assoc _ _ _
  dsimp only [pI]
  rw [Category.assoc, hQ_uR, hmap_cast (he1_obj 0) (he1_obj 1) ht₀ ht₁ hs₀ hs₁]
  simp only [Category.assoc]

/-- The range of a direct image functor restricted to hypercomplete sheaves lies in hypercomplete
sheaves. -/
private theorem range_hypercompletion_sheafDirectImage_le {Z Y : Type u} [TopologicalSpace Z]
    [TopologicalSpace Y] (j : C(Z, Y)) :
    SSet.Subcomplex.range
        (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} Z) spaces.{u} : SSet.{u + 1}) ≫
          sheafDirectImage (uliftContinuousMap.{u, u + 1} j) spaces.{u}) ≤
      hypercompletion (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) :=
  range_le_fullSubcategory_of_vertices _ _ fun F ↦
    (mem_hypercompletion_vertex_iff _).1 (mem_hypercompletion_sheafDirectImage _ F.property)

/-! #### Limits and final objects preserve local objects / hypercompleteness -/

private theorem uncurry_functionSpaceVertex_local {A B : SSet.{u}} (f : A ⟶ B) :
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A B f)) =
      fst A (Δ[0] : SSet.{u}) ≫ f := by
  have h1 : SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A B f) =
      MonoidalClosed.curry (fst A (Δ[0] : SSet.{u}) ≫ f) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h1, uncurry_curry]

private theorem limit_apices_iso_local {K X : SSet.{u}} [X.Quasicategory]
    {a b : simplicialLeftCone K ⟶ X}
    (he : simplicialLeftConeDiagram.app K ≫ a = simplicialLeftConeDiagram.app K ≫ b)
    (ha : IsLimitDiagram a) (hb : IsLimitDiagram b) :
    Nonempty (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ a)) ≅
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ b))) := by
  let p := simplicialLeftConeDiagram.app K ≫ a
  let va := (simplicialOvercategoryVertexEquiv p).symm ⟨a, rfl⟩
  let vb := (simplicialOvercategoryVertexEquiv p).symm ⟨b, he.symm⟩
  have ha' : SimplicialMap.IsHFinal va := (isInfinityLimit_iff_isHFinal _ _).1 ha
  have hb' : SimplicialMap.IsHFinal vb := (isInfinityLimit_iff_isHFinal _ _).1
    ((isInfinityLimit_iff_isLimitDiagram _ _).2 (by
      change IsLimitDiagram (simplicialOvercategoryVertexEquiv p
        ((simplicialOvercategoryVertexEquiv p).symm ⟨b, he.symm⟩)).val
      rw [Equiv.apply_symm_apply]
      exact hb))
  obtain ⟨ia⟩ := ha'.isTerminal_homotopyCategory
  obtain ⟨ib⟩ := hb'.isTerminal_homotopyCategory
  let F := SSet.mapHomotopyCategory (simplicialOvercategoryProjection p)
  have eq (d : simplicialLeftCone K ⟶ X) (hd : simplicialLeftConeDiagram.app K ≫ d = p) :
      F.obj (SSet.HomotopyCategory.mk ((simplicialOvercategoryVertexEquiv p).symm ⟨d, hd⟩)) =
        SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ d)) := by
    change SSet.HomotopyCategory.mk ((simplicialOvercategoryProjection p).app _
      ((simplicialOvercategoryVertexEquiv p).symm ⟨d, hd⟩)) = _
    congr 1
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryProjection_homEquiv, ← simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply]
    rfl
  exact ⟨(eqToIso (eq a rfl)).symm ≪≫ F.mapIso (ia.uniqueUpToIso ib) ≪≫ eqToIso (eq b he.symm)⟩

private theorem edge_const_eq_id_local {C : SSet.{u}} (v : C _⦋0⦌) :
    (Edge.mk' (SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u}) ⟶ C))).edge =
      (Edge.id v).edge := by
  have h : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 : ⦋1⦌ ⟶ ⦋0⦌) = SimplexCategory.σ 0 := by
    ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ C.map φ.op v) h

private def intervalMinMapLocal :
    (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) where
  app d := TypeCat.ofHom fun p ↦
    stdSimplex.objMk
      { toFun := fun i ↦ min ((stdSimplex.objEquiv p.1) i) ((stdSimplex.objEquiv p.2) i)
        monotone' := fun i j hij ↦
          min_le_min ((stdSimplex.objEquiv p.1).toOrderHom.monotone hij)
            ((stdSimplex.objEquiv p.2).toOrderHom.monotone hij) }
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    stdSimplex.objEquiv.injective (by ext i; rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_const_of_forall_isEquivalenceEdge_local {K : SSet.{u + 1}}
    (B : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (hK : ∀ k : K _⦋0⦌, IsEquivalenceEdge (transformationEdge B k)) :
    AreHomotopic (fst K (Δ[1] : SSet.{u + 1}) ≫ (ι₀ ≫ B)) B := by
  let B' : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := fst K (Δ[1] : SSet.{u + 1}) ≫ (ι₀ ≫ B)
  let M : (K ⊗ (Δ[1] : SSet.{u + 1})) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (α_ K (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
      (K ◁ intervalMinMapLocal.{u}) ≫ B
  let eM : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (K ⊗ (Δ[1] : SSet.{u + 1}))).obj spaces.{u} :=
    curry M
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ eM =
      SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ B') := by
    refine (curry_uncurry _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
    rw [uncurry_natural_left, uncurry_curry]
    refine Eq.trans ?_ (uncurry_functionSpaceVertex_local _).symm
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    have hmin0 : intervalMinMapLocal.{u}.app d (x.1.2, (stdSimplex.δ (1 : Fin 2)).app d x.2) =
        stdSimplex.objMk (OrderHom.const _ (0 : Fin 2)) := by
      apply stdSimplex.objEquiv.injective; ext i
      change (min ((stdSimplex.objEquiv x.1.2) i)
        ((1 : Fin 2).succAbove ((stdSimplex.objEquiv x.2) i))).1 = 0
      rw [Fin.eq_zero ((stdSimplex.objEquiv x.2) i)]
      have h10 : (1 : Fin 2).succAbove 0 = 0 := rfl
      rw [h10, min_eq_right (Fin.zero_le _)]; rfl
    change B.app d (x.1.1, intervalMinMapLocal.{u}.app d
        (x.1.2, (stdSimplex.δ (1 : Fin 2)).app d x.2)) =
      B.app d (x.1.1, stdSimplex.objMk (OrderHom.const _ (0 : Fin 2)))
    rw [hmin0]
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ eM =
      SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ B) := by
    refine (curry_uncurry _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
    rw [uncurry_natural_left, uncurry_curry]
    refine Eq.trans ?_ (uncurry_functionSpaceVertex_local _).symm
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    have hmin1 : intervalMinMapLocal.{u}.app d (x.1.2, (stdSimplex.δ (0 : Fin 2)).app d x.2) =
        x.1.2 := by
      apply stdSimplex.objEquiv.injective; ext i
      change (min ((stdSimplex.objEquiv x.1.2) i)
        ((0 : Fin 2).succAbove ((stdSimplex.objEquiv x.2) i))).1 = ((stdSimplex.objEquiv x.1.2) i).1
      rw [Fin.eq_zero ((stdSimplex.objEquiv x.2) i)]
      have h01 : (0 : Fin 2).succAbove 0 = (1 : Fin 2) := rfl
      have hle : (stdSimplex.objEquiv x.1.2) i ≤ (1 : Fin 2) := Fin.le_last _
      rw [h01, min_eq_left hle]
    change B.app d (x.1.1, intervalMinMapLocal.{u}.app d
        (x.1.2, (stdSimplex.δ (0 : Fin 2)).app d x.2)) =
      B.app d (x.1.1, x.1.2)
    rw [hmin1]
  have hpt : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv eM))) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2 fun p ↦ ?_
    obtain ⟨k, j⟩ := p
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    let pt : (K ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌ := (k, stdSimplex.obj₀Equiv.symm j)
    have heval : eM ≫ evalAtVertex pt spaces.{u} = lift (SSet.const pt) (𝟙 _) ≫ M := by
      rw [comp_evalAtVertex, uncurry_curry]
    refine isIso_homMk_of_edge_eq
      (Edge.mk' (SSet.yonedaEquiv (eM ≫ evalAtVertex pt spaces.{u}))) _
      (SSet.yonedaEquiv_comp eM _) ?_
    rw [heval]
    fin_cases j
    · let v := B.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0)
      have hconst : lift (SSet.const pt) (𝟙 _) ≫ M = SSet.const v := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
        have hmin0 : intervalMinMapLocal.{u}.app d
            (stdSimplex.objMk (OrderHom.const _ (0 : Fin 2)), t) =
            stdSimplex.objMk (OrderHom.const _ (0 : Fin 2)) := by
          apply stdSimplex.objEquiv.injective; ext i
          change (min (0 : Fin 2) ((stdSimplex.objEquiv t) i)).1 = 0
          rw [min_eq_left (Fin.zero_le _)]; rfl
        change B.app d (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k,
          intervalMinMapLocal.{u}.app d (stdSimplex.objMk (OrderHom.const _ (0 : Fin 2)), t)) =
          spaces.{u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
            (B.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0))
        rw [hmin0]
        have hnat := ConcreteCategory.congr_hom
          (B.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op)
          (show (K ⊗ (Δ[1] : SSet.{u + 1})).obj (op ⦋0⦌) from (k, stdSimplex.obj₀Equiv.symm 0))
        have h0map : ((Δ[1] : SSet.{u + 1}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op)
            (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.objMk (OrderHom.const _ (0 : Fin 2)) := by
          apply stdSimplex.objEquiv.injective; ext i; rfl
        have hnat' : B.app d (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k,
            ((Δ[1] : SSet.{u + 1}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op)
              (stdSimplex.obj₀Equiv.symm 0)) =
            spaces.{u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
              (B.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0)) := hnat
        rwa [h0map] at hnat'
      rw [hconst]
      exact isIso_homMk_of_edge_eq (Edge.id v) _ (edge_const_eq_id_local v).symm (by
        rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
    · have heq1 : lift (SSet.const pt) (𝟙 _) ≫ M = transformationEdge B k := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
        have hmin1 : intervalMinMapLocal.{u}.app d
            (stdSimplex.objMk (OrderHom.const _ (1 : Fin 2)), t) = t := by
          apply stdSimplex.objEquiv.injective; ext i
          change (min (1 : Fin 2) ((stdSimplex.objEquiv t) i)).1 = ((stdSimplex.objEquiv t) i).1
          have hle : (stdSimplex.objEquiv t) i ≤ (1 : Fin 2) := Fin.le_last _
          rw [min_eq_right hle]
        change B.app d (K.map _ k, intervalMinMapLocal.{u}.app d
          (stdSimplex.objMk (OrderHom.const _ (1 : Fin 2)), t)) =
          B.app d (K.map _ k, t)
        rw [hmin1]
      rw [heq1]
      exact hK k
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  have hsrc0 : ((ihom (K ⊗ (Δ[1] : SSet.{u + 1}))).obj spaces.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv eM) = SSet.functionSpaceVertexEquiv _ _ B' := by
    have h1 := congrArg SSet.yonedaEquiv hsrc
    rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp] at h1
    exact h1
  have htgt0 : ((ihom (K ⊗ (Δ[1] : SSet.{u + 1}))).obj spaces.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv eM) = SSet.functionSpaceVertexEquiv _ _ B := by
    have h1 := congrArg SSet.yonedaEquiv htgt
    rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp] at h1
    exact h1
  let eEq : Edge (SSet.functionSpaceVertexEquiv _ _ B') (SSet.functionSpaceVertexEquiv _ _ B) :=
    Edge.mk (SSet.yonedaEquiv eM) hsrc0 htgt0
  have hIso : IsIso (homMk eEq) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv eM)) eEq rfl hpt
  exact ⟨@asIso _ _ _ _ (homMk eEq) hIso⟩

private theorem isLimitDiagram_arrowCone_local {K : SSet.{u + 1}}
    (S : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (hS₀ : IsLimitDiagram (ι₀ ≫ S)) (hS₁ : IsLimitDiagram (ι₁ ≫ S)) :
    IsLimitDiagram (curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialLeftCone K)).hom ≫ S)) := by
  refine isLimitDiagram_functor_of_pointwise _ fun i ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  have h : curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialLeftCone K)).hom ≫ S) ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm i) spaces.{u} =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ S := by
    refine (comp_evalAtVertex _ _).trans ?_
    rw [uncurry_curry, ← Category.assoc, lift_braiding_hom]
  fin_cases i
  · exact h ▸ hS₀
  · exact h ▸ hS₁

private theorem yonedaEquiv_leftConePoint_arrowCone_local {K : SSet.{u + 1}}
    (S : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫
      curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialLeftCone K)).hom ≫ S)) =
      SSet.functionSpaceVertexEquiv _ _ (transformationEdge S (simplicialLeftConeVertex K)) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  refine Eq.trans ?_ (uncurry_functionSpaceVertex_local _).symm
  rw [uncurry_natural_left, uncurry_curry, transformationEdge, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ S) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, braiding_hom_fst, whiskerLeft_snd, Category.assoc, lift_fst,
      SSet.comp_const]
    have h : simplicialLeftConePoint.app K = SSet.const (simplicialLeftConeVertex K) :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
    exact (congrArg (snd _ _ ≫ ·) h).trans (SSet.comp_const _ _)
  · rw [Category.assoc, braiding_hom_snd, whiskerLeft_fst, Category.assoc, lift_snd,
      Category.comp_id]

private theorem isEquivalenceEdge_transformationEdge_iff_of_isLimitDiagram_local {K : SSet.{u + 1}}
    {Q Q' : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (h : AreHomotopic (simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}) ≫ Q)
      (simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}) ≫ Q'))
    (h₀ : IsLimitDiagram (ι₀ ≫ Q)) (h₁ : IsLimitDiagram (ι₁ ≫ Q))
    (h₀' : IsLimitDiagram (ι₀ ≫ Q')) (h₁' : IsLimitDiagram (ι₁ ≫ Q')) :
    IsEquivalenceEdge (transformationEdge Q (simplicialLeftConeVertex K)) ↔
      IsEquivalenceEdge (transformationEdge Q' (simplicialLeftConeVertex K)) := by
  have : Mono (simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1})) :=
    have : Mono (simplicialLeftConeDiagram.app K) :=
      LeanFormalizations.Quasicategories.mono_inr (Δ[0] : SSet.{u + 1}) K
    (tensorRight (Δ[1] : SSet.{u + 1})).map_mono (simplicialLeftConeDiagram.app K)
  obtain ⟨R, hR, hQR⟩ := exists_homotopic_extension
    (simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1})) Q h
  refine (isEquivalenceEdge_iff_of_areHomotopic (hQR.comp_left _)).trans ?_
  replace h₀ := (isLimitDiagram_iff_of_areHomotopic (hQR.comp_left _)).1 h₀
  replace h₁ := (isLimitDiagram_iff_of_areHomotopic (hQR.comp_left _)).1 h₁
  let T (S : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
      simplicialLeftCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialLeftCone K)).hom ≫ S)
  have hbase : simplicialLeftConeDiagram.app K ≫ T R = simplicialLeftConeDiagram.app K ≫ T Q' := by
    refine (curry_natural_left _ _).symm.trans
      (Eq.trans (congrArg curry ?_) (curry_natural_left _ _))
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
    exact congrArg (_ ≫ ·) hR
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨i⟩ := limit_apices_iso_local hbase
    (isLimitDiagram_arrowCone_local R h₀ h₁) (isLimitDiagram_arrowCone_local Q' h₀' h₁')
  rw [yonedaEquiv_leftConePoint_arrowCone_local R,
    yonedaEquiv_leftConePoint_arrowCone_local Q'] at i
  refine isEquivalenceEdge_iff_of_areHomotopic ?_
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨i⟩

private theorem isEquivalenceEdge_transformationEdge_of_isLimitDiagram_local {K : SSet.{u + 1}}
    {Q : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (h₀ : IsLimitDiagram (ι₀ ≫ Q)) (h₁ : IsLimitDiagram (ι₁ ≫ Q))
    (hK : ∀ k : K _⦋0⦌,
      IsEquivalenceEdge (transformationEdge Q ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k))) :
    IsEquivalenceEdge (transformationEdge Q (simplicialLeftConeVertex K)) := by
  let Q' : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    fst (simplicialLeftCone K) (Δ[1] : SSet.{u + 1}) ≫ (ι₀ ≫ Q)
  have h₀' : IsLimitDiagram (ι₀ ≫ Q') := by
    have hEq : ι₀ ≫ Q' = ι₀ ≫ Q := by
      change (ι₀ : simplicialLeftCone K ⟶ _) ≫ fst _ _ ≫ (ι₀ ≫ Q) = ι₀ ≫ Q
      rw [← Category.assoc, show (ι₀ : simplicialLeftCone K ⟶ _) ≫ fst _ _ = 𝟙 _ from lift_fst _ _,
        Category.id_comp]
    exact Eq.mp (congrArg IsLimitDiagram hEq.symm) h₀
  have h₁' : IsLimitDiagram (ι₁ ≫ Q') := by
    have hEq : ι₁ ≫ Q' = ι₀ ≫ Q := by
      change (ι₁ : simplicialLeftCone K ⟶ _) ≫ fst _ _ ≫ (ι₀ ≫ Q) = ι₀ ≫ Q
      rw [← Category.assoc, show (ι₁ : simplicialLeftCone K ⟶ _) ≫ fst _ _ = 𝟙 _ from lift_fst _ _,
        Category.id_comp]
    exact Eq.mp (congrArg IsLimitDiagram hEq.symm) h₀
  have hQ'_apex : IsEquivalenceEdge (transformationEdge Q' (simplicialLeftConeVertex K)) := by
    let v := (ι₀ ≫ Q).app (op ⦋0⦌) (simplicialLeftConeVertex K)
    have hconst : transformationEdge Q' (simplicialLeftConeVertex K) = SSet.const v := by
      dsimp only [transformationEdge, Q']
      rw [← Category.assoc, lift_fst, SSet.const_comp]
    rw [hconst]
    exact isIso_homMk_of_edge_eq (Edge.id v) _ (edge_const_eq_id_local v).symm (by
      rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
  have hbase_hom : AreHomotopic
      (simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}) ≫ Q')
      (simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}) ≫ Q) := by
    let B : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
      simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}) ≫ Q
    have hEq' : simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}) ≫ Q' =
        fst K (Δ[1] : SSet.{u + 1}) ≫ (ι₀ ≫ B) := by
      change ((simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1})) ≫
        fst (simplicialLeftCone K) (Δ[1] : SSet.{u + 1}) ≫ ι₀) ≫ Q =
        (fst K (Δ[1] : SSet.{u + 1}) ≫ ι₀ ≫
          (simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}))) ≫ Q
      refine congrArg (· ≫ Q) ?_
      rw [← Category.assoc, whiskerRight_fst, Category.assoc, ← SSet.ι₀_comp, ← Category.assoc]
      rfl
    rw [hEq']
    refine areHomotopic_const_of_forall_isEquivalenceEdge_local B fun k ↦ ?_
    have htr : transformationEdge B k =
        transformationEdge Q ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k) := by
      dsimp only [transformationEdge, B]
      rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    rw [htr]
    exact hK k
  exact (isEquivalenceEdge_transformationEdge_iff_of_isLimitDiagram_local
    hbase_hom h₀' h₁' h₀ h₁).1 hQ'_apex

set_option backward.isDefEq.respectTransparency false in
private theorem isEquivalenceEdge_representedEdge_iff_printedYonedaPresheaf_local
    {C : SSet.{u}} [C.Quasicategory] (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsEquivalenceEdge (representedEdge z f) ↔
      IsEquivalenceEdge
        (((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map (edgeOp f)) ≫
          printedYonedaPresheaf z) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let g : (Δ[1] : SSet.{u + 1}) ⟶ L.obj C.op :=
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (edgeOp f)
  let : C.op.Quasicategory := quasicategory_op
  let : (L.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  have h1 : IsEquivalenceEdge (representedEdge z f) ↔
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
          (simplicialUndercategoryProjection
            (SSet.const (printedYonedaEvaluationVertex z) : Δ[0] ⟶ L.obj C.op)) g) :=
    (geometric_evaluation_sections (opObjEquiv.symm z) g).symm
  let B := realizationSingularCategory C
  let a := printedYonedaObject z
  let h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex := fun b ↦
    singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj C) b a
  let j := printedYonedaPresheafPresentation C
  let D := (simplicialNerveFunctor.obj (coherentYonedaLift B)).op
  have hD : ∀ b c : coherentYonedaLift B, (b ⟶[SSet.{u + 1}] c).KanComplex := fun b c ↦
    (kanComplex_ulift_iff _).2
      (singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj C) b.down c.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift B)) _ _ hD
  let : D.Quasicategory := quasicategory_op
  have hjCat : SimplicialMap.IsCategoricalEquivalence j :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences j
      (SSet.categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map
          ((categoricalEquivalences_op_iff (topologicalCoherentRealizationAdjunction.unit.app C)).2
            (topologicalCoherentRealizationUnit_isCategoricalEquivalence
              C).categoricalEquivalences))
        (MorphismProperty.of_isIso _ _))
  let d := stdSimplex.δ.{u + 1} (0 : Fin 2)
  let b := coherentCovariantYonedaDiagram (g ≫ j) a h
  let p := simplicialUndercategoryProjection
    (SSet.const (coherentCovariantYonedaVertex a) : Δ[0] ⟶ D)
  let P := Over.mk (pullback.snd p (g ≫ j))
  let Q := Over.mk (pullback.snd pointedSpacesProjection b)
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hP : leftFibrations P.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p (g ≫ j)) hp
  have hQ : leftFibrations Q.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection b)
      leftFibrations_pointedSpacesProjection
  have e : P ≅ Q := coherentCovariantYonedaDiagramIso (g ≫ j) a h
  have h₀ := geometric_underSections_iff_presentation j hjCat (printedYonedaEvaluationVertex z) g d
  rw [printedYonedaPresheafPresentation_vertex] at h₀
  have hb : g ≫ printedYonedaPresheaf z = b :=
    (congrArg (g ≫ ·) (printedYonedaPresheaf_eq z)).trans (covariantYoneda_precomp g j a h)
  refine h1.trans (h₀.trans ?_)
  rw [hb, isEquivalenceEdge_iff_pointedSections,
    geometric_restrict_iff_of_left leftFibrations_pointedSpacesProjection]
  change simplicialGeometricWeakEquivalences (sectionSpaceRestriction d p (g ≫ j)) ↔
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction d pointedSpacesProjection b)
  exact (geometric_restrict_of_pullback p (g ≫ j) d).symm.trans
    ((geometric_restrict_of_leftZigzag hP hQ (LeftFibrationCovariantZigzag.of_iso e hQ) (𝟙 _)
      d).trans
      (geometric_restrict_of_pullback pointedSpacesProjection b d))

/-- **Limits of local objects are local**: in any quasicategory `C`, if `q : K◃ ⟶ C` is a limit
diagram whose base vertices are all `IsLocal S`, then the limit vertex is `IsLocal S`. -/
private theorem isLocal_of_isLimitDiagram_local {C K : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (q : simplicialLeftCone K ⟶ C) (hq : IsLimitDiagram q)
    (hK : ∀ k : K _⦋0⦌, IsLocal S ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) :
    IsLocal S (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
  intro f hf
  let L := SSet.uliftFunctor.{u + 1, u}
  let K' := L.obj K
  let emb : L.obj C ⟶ (ihom (L.obj C.op)).obj spaces.{u} := printedYonedaEmbedding C
  let q' : simplicialLeftCone K' ⟶ (ihom (L.obj C.op)).obj spaces.{u} :=
    (printedYonedaLiftedConeIso K).inv ≫ L.map q ≫ emb
  have hqL : IsLimitDiagram ((printedYonedaLiftedConeIso K).inv ≫ L.map q) :=
    isLimitDiagram_printedYonedaLiftedCone q hq
  let ef : (Δ[1] : SSet.{u + 1}) ⟶ L.obj C.op :=
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (edgeOp f)
  let Q : simplicialLeftCone K' ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (β_ (simplicialLeftCone K') (Δ[1] : SSet.{u + 1})).hom ≫
      (ef ▷ simplicialLeftCone K') ≫ uncurry q'
  have hEval (i : Fin 2) :
      lift (𝟙 (simplicialLeftCone K')) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Q =
        q' ≫ evalAtVertex (ef.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) spaces.{u} := by
    rw [comp_evalAtVertex]
    dsimp only [Q]
    rw [← Category.assoc, lift_braiding_hom, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
  have h₀ : IsLimitDiagram (ι₀ ≫ Q) := by
    have h0 : ι₀ ≫ Q =
        q' ≫ evalAtVertex (ef.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) spaces.{u} := hEval 0
    exact Eq.mp (congrArg IsLimitDiagram h0.symm)
      (isLimitDiagram_printedYoneda_evaluation _ hqL _)
  have h₁ : IsLimitDiagram (ι₁ ≫ Q) := by
    have h1 : ι₁ ≫ Q =
        q' ≫ evalAtVertex (ef.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) spaces.{u} := hEval 1
    exact Eq.mp (congrArg IsLimitDiagram h1.symm)
      (isLimitDiagram_printedYoneda_evaluation _ hqL _)
  have hedge (x : (simplicialLeftCone K') _⦋0⦌) :
      transformationEdge Q x =
        ef ≫ (functionSpaceVertexEquiv (L.obj C.op) spaces.{u}).symm (q'.app (op ⦋0⦌) x) := by
    dsimp only [transformationEdge, Q]
    rw [← Category.assoc, lift_braiding_hom, ← Category.assoc, lift_whiskerRight, Category.id_comp]
    let g := (functionSpaceVertexEquiv (L.obj C.op) spaces.{u}).symm (q'.app (op ⦋0⦌) x)
    have h2 : ef ≫ g = lift ef (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        uncurry (SSet.yonedaEquiv.symm (q'.app (op ⦋0⦌) x)) := by
      have hg : q'.app (op ⦋0⦌) x = functionSpaceVertexEquiv (L.obj C.op) spaces.{u} g :=
        (Equiv.apply_symm_apply _ _).symm
      rw [hg, uncurry_functionSpaceVertex_local, lift_fst_assoc]
    have hpair : lift ef (SSet.const x) =
        lift ef (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          (L.obj C.op ◁ SSet.yonedaEquiv.symm x) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc, SSet.yonedaEquiv_symm_zero,
          SSet.comp_const]
    rw [hpair, Category.assoc, ← uncurry_natural_left, SSet.yonedaEquiv_symm_comp, ← h2]
  have hv_apex : ((printedYonedaLiftedConeIso K).inv ≫ L.map q).app (op ⦋0⦌)
      (simplicialLeftConeVertex K') = ULift.up (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
    have hinl : simplicialLeftConePoint.app (L.obj K) ≫ (printedYonedaLiftedConeIso K).inv =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ L.map (simplicialLeftConePoint.app K) := by
      apply (Iso.comp_inv_eq _).2
      rw [Category.assoc]
      exact (Iso.eq_inv_comp _).2 (uliftStdJoinIso_inl.{u, u + 1} ⦋0⦌ K).symm
    change SSet.yonedaEquiv (simplicialLeftConePoint.app (L.obj K) ≫
      (printedYonedaLiftedConeIso K).inv ≫ L.map q) =
      ULift.up (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q))
    rw [← Category.assoc, hinl, Category.assoc, ← Functor.map_comp]
    rfl
  have hv_base (k : K _⦋0⦌) : ((printedYonedaLiftedConeIso K).inv ≫ L.map q).app (op ⦋0⦌)
      ((simplicialLeftConeDiagram.app K').app (op ⦋0⦌) (ULift.up k)) =
      ULift.up ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k) := by
    have hcomp : simplicialLeftConeDiagram.app (L.obj K) ≫
        (printedYonedaLiftedConeIso K).inv ≫ L.map q =
        L.map (simplicialLeftConeDiagram.app K ≫ q) := by
      rw [← Category.assoc, printedYonedaLiftedConeIso_diagram K, Functor.map_comp]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌))
      (show ((𝟭 SSet.{u + 1}).obj (L.obj K)) _⦋0⦌ from ULift.up k)
  have hmain := isEquivalenceEdge_transformationEdge_of_isLimitDiagram_local h₀ h₁ (fun k' ↦ by
    obtain ⟨k⟩ := k'
    rw [hedge]
    change IsEquivalenceEdge (ef ≫ (functionSpaceVertexEquiv _ _).symm
      (emb.app (op ⦋0⦌) (((printedYonedaLiftedConeIso K).inv ≫ L.map q).app (op ⦋0⦌)
        ((simplicialLeftConeDiagram.app K').app (op ⦋0⦌) (ULift.up k : K' _⦋0⦌)))))
    rw [hv_base k]
    exact (isEquivalenceEdge_representedEdge_iff_printedYonedaPresheaf_local _ f).1 (hK k f hf))
  rw [hedge] at hmain
  change IsEquivalenceEdge (ef ≫ (functionSpaceVertexEquiv _ _).symm
    (emb.app (op ⦋0⦌) (((printedYonedaLiftedConeIso K).inv ≫ L.map q).app (op ⦋0⦌)
      (simplicialLeftConeVertex K')))) at hmain
  rw [hv_apex] at hmain
  exact (isEquivalenceEdge_representedEdge_iff_printedYonedaPresheaf_local _ f).2 hmain

/-- **Limits of hypercomplete objects are hypercomplete.** -/
theorem mem_hypercompletion_of_isLimitDiagram {C K : SSet.{u}} [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ C) (hq : IsLimitDiagram q)
    (hK : ∀ k : K _⦋0⦌,
      (simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k ∈ (hypercompletion C).obj (op ⦋0⦌)) :
    q.app (op ⦋0⦌) (simplicialLeftConeVertex K) ∈ (hypercompletion C).obj (op ⦋0⦌) :=
  (mem_hypercompletion_vertex_iff _).2
    (isLocal_of_isLimitDiagram_local q hq fun k ↦ (mem_hypercompletion_vertex_iff _).1 (hK k))

/-! #### The proper base change square for hypercomplete sheaves -/

/-- The direct image functor `π_*^∧ : Shv(Q × [0, 1])^ ⟶ Shv([0, 1])^`. -/
def hypercompleteProperBaseChangeProj :
    (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
      SSet.{u + 1})).toSSet ⟶
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet :=
  SSet.Subcomplex.lift
    (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
      SSet.{u + 1}) ≫
      sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u})
    (by rw [hypercompletion_sheavesOfSpace_interval_eq_top]; exact le_top)

/-- The direct image functor `ψ_*^∧ : Shv(*)^ ⟶ Shv([0, 1])^`. -/
def hypercompleteProperBaseChangeZeroIncl :
    (hypercompletion (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1})).toSSet ⟶
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet :=
  SSet.Subcomplex.lift
    (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1})
      ≫ sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u}) spaces.{u})
    (by rw [hypercompletion_sheavesOfSpace_interval_eq_top]; exact le_top)

/-- The direct image functor `π'_*^∧ : Shv(Q)^ ⟶ Shv(*)^`. -/
def hypercompleteProperBaseChangeFiberProj :
    (hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
      SSet.{u + 1})).toSSet ⟶
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1})).toSSet
        :=
  SSet.Subcomplex.lift
    (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
      SSet.{u + 1}) ≫
      sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u}) spaces.{u})
    (by rw [hypercompletion_sheavesOfSpace_point_eq_top]; exact le_top)

/-- The direct image functor `ψ'_*^∧ : Shv(Q)^ ⟶ Shv(Q × [0, 1])^`, well-defined because the
closed pushforward `ψ'_*` preserves hypercomplete sheaves. -/
def hypercompleteProperBaseChangeFiberIncl :
    (hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
      SSet.{u + 1})).toSSet ⟶
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet :=
  SSet.Subcomplex.lift
    (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
      SSet.{u + 1}) ≫
      sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u}) spaces.{u})
    (range_hypercompletion_sheafDirectImage_le properBaseChangeFiberIncl)

/-- The functor `π_*^∧` is the direct image functor of sheaves, restricted to hypercomplete
sheaves. -/
@[reassoc]
theorem hypercompleteProperBaseChangeProj_ι :
    hypercompleteProperBaseChangeProj.{u} ≫ hypercompletionInclusion _ =
      hypercompletionInclusion _ ≫
        sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u} :=
  SSet.Subcomplex.lift_ι _ _

/-- The functor `ψ_*^∧` is the direct image functor of sheaves, restricted to hypercomplete
sheaves. -/
@[reassoc]
theorem hypercompleteProperBaseChangeZeroIncl_ι :
    hypercompleteProperBaseChangeZeroIncl.{u} ≫ hypercompletionInclusion _ =
      hypercompletionInclusion _ ≫
        sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u}) spaces.{u} :=
  SSet.Subcomplex.lift_ι _ _

/-- The functor `π'_*^∧` is the direct image functor of sheaves, restricted to hypercomplete
sheaves. -/
@[reassoc]
theorem hypercompleteProperBaseChangeFiberProj_ι :
    hypercompleteProperBaseChangeFiberProj.{u} ≫ hypercompletionInclusion _ =
      hypercompletionInclusion _ ≫
        sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u}) spaces.{u} :=
  SSet.Subcomplex.lift_ι _ _

/-- The functor `ψ'_*^∧` is the direct image functor of sheaves, restricted to hypercomplete
sheaves. -/
@[reassoc]
theorem hypercompleteProperBaseChangeFiberIncl_ι :
    hypercompleteProperBaseChangeFiberIncl.{u} ≫ hypercompletionInclusion _ =
      hypercompletionInclusion _ ≫
        sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u}) spaces.{u} :=
  SSet.Subcomplex.lift_ι _ _

/-- The direct-image square on hypercomplete sheaves commutes strictly. -/
theorem hypercompleteProperBaseChange_square :
    hypercompleteProperBaseChangeFiberIncl.{u} ≫ hypercompleteProperBaseChangeProj.{u} =
      hypercompleteProperBaseChangeFiberProj.{u} ≫ hypercompleteProperBaseChangeZeroIncl.{u} := by
  apply (cancel_mono (hypercompletionInclusion
    (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} : SSet.{u + 1}))).1
  rw [Category.assoc, Category.assoc, hypercompleteProperBaseChangeProj_ι,
    hypercompleteProperBaseChangeZeroIncl_ι, hypercompleteProperBaseChangeFiberIncl_ι_assoc,
    hypercompleteProperBaseChangeFiberProj_ι_assoc]
  have hcomp : (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}).comp
        (uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u}) =
      (uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u}).comp
        (uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u}) := by
    ext q; rfl
  rw [← sheafDirectImage_comp, ← sheafDirectImage_comp, hcomp]

/-- The functor `ψ_*^∧` has a left exact left adjoint, the inverse image of hypercomplete sheaves
along the point `0` of `[0, 1]`. -/
theorem exists_inverseImage_hypercompleteProperBaseChangeZeroIncl :
    ∃ L, IsQuasicategoryLeftAdjoint L hypercompleteProperBaseChangeZeroIncl.{u} ∧ IsLeftExact L :=
  (geometricMorphismOfContinuousMap (uliftContinuousMap.{u, u + 1}
    properBaseChangeZeroIncl.{u})).exists_inverseImage_hypercompletion
      hypercompleteProperBaseChangeZeroIncl_ι

/-- The functor `ψ'_*^∧` has a left exact left adjoint, the inverse image of hypercomplete sheaves
along the inclusion of `Q × {0}` into `Q × [0, 1]`. -/
theorem exists_inverseImage_hypercompleteProperBaseChangeFiberIncl :
    ∃ L, IsQuasicategoryLeftAdjoint L hypercompleteProperBaseChangeFiberIncl.{u} ∧ IsLeftExact L :=
  (geometricMorphismOfContinuousMap (uliftContinuousMap.{u, u + 1}
    properBaseChangeFiberIncl.{u})).exists_inverseImage_hypercompletion
      hypercompleteProperBaseChangeFiberIncl_ι

end HypercompletionStability

/-! ### Section 5: The counterexample sheaf and failure of proper base change (HTT 6.5.4.2) -/

section Counterexample

open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open HigherToposTheory.CompactOrOpen HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality HigherToposTheory.LocalEquivalences
open HigherToposTheory.ProperBaseChangeCounterexample
open SSet.HomotopyCategory (homMk)

/-! #### Countable discrete products in `spaces` -/

/-- Discrete simplicial set on `ℕ`, universe-lifted to `SSet.{u + 1}`. -/
private def discreteNatSSet : SSet.{u + 1} where
  obj _ := ULift.{u + 1} ℕ
  map _ := 𝟙 _

private instance : FunctorToTypes.Small.{u} discreteNatSSet.{u} := fun _ ↦
  ⟨ULift.{u} ℕ, ⟨{
    toFun := fun x ↦ ULift.up x.down
    invFun := fun x ↦ ULift.up x.down
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }⟩⟩

/-- Build a diagram `discreteNatSSet ⟶ C` from an arbitrary family of vertices `ℕ → C _⦋0⦌`. -/
private def discreteNatDiagram {C : SSet.{u + 1}} (f : ℕ → C _⦋0⦌) :
    discreteNatSSet.{u} ⟶ C where
  app d := TypeCat.ofHom fun n ↦
    C.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (f n.down)
  naturality d₁ d₂ φ := ConcreteCategory.hom_ext _ _ fun n ↦ by
    change C.map (SimplexCategory.const d₂.unop ⦋0⦌ 0).op (f n.down) =
      C.map φ (C.map (SimplexCategory.const d₁.unop ⦋0⦌ 0).op (f n.down))
    have hcomp : (SimplexCategory.const d₁.unop ⦋0⦌ 0).op ≫ φ =
        (SimplexCategory.const d₂.unop ⦋0⦌ 0).op := by
      apply Quiver.Hom.unop_inj
      ext i
      exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    rw [← hcomp, C.map_comp]
    rfl

/-- Strict countable Cartesian product of simplicial sets `∏_{n : ℕ} F n`. -/
private def strictNatPi (F : ℕ → SSet.{u + 1}) : SSet.{u + 1} where
  obj d := ∀ n : ℕ, (F n).obj d
  map φ := TypeCat.ofHom fun x n ↦ (F n).map φ (x n)

private def strictNatPiProj (F : ℕ → SSet.{u + 1}) (n : ℕ) : strictNatPi F ⟶ F n where
  app _ := TypeCat.ofHom fun x ↦ x n

private def strictNatPiLift {A : SSet.{u + 1}} {F : ℕ → SSet.{u + 1}}
    (f : ∀ n : ℕ, A ⟶ F n) : A ⟶ strictNatPi F where
  app d := TypeCat.ofHom fun a n ↦ (f n).app d a
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun a ↦ funext fun n ↦
    ConcreteCategory.congr_hom ((f n).naturality φ) a

private theorem strictNatPiLift_proj {A : SSet.{u + 1}} {F : ℕ → SSet.{u + 1}}
    (f : ∀ n : ℕ, A ⟶ F n) (n : ℕ) :
    strictNatPiLift f ≫ strictNatPiProj F n = f n := rfl

private theorem strictNatPi_hom_ext {A : SSet.{u + 1}} {F : ℕ → SSet.{u + 1}}
    {g₁ g₂ : A ⟶ strictNatPi F} (h : ∀ n, g₁ ≫ strictNatPiProj F n = g₂ ≫ strictNatPiProj F n) :
    g₁ = g₂ := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; funext n
  exact ConcreteCategory.congr_hom (congr_app (h n) d) a

/-- For any diagram `b : discreteNatSSet ⟶ spaces`, `sectionSpace pointedSpacesProjection b` is
strictly isomorphic in `SSet.{u + 1}` to the product of the pointed fibers at each `n : ℕ`. -/
private def sectionSpaceDiscreteNatIso (b : discreteNatSSet.{u} ⟶ spaces.{u}) :
    sectionSpace pointedSpacesProjection b ≅
      strictNatPi (fun n : ℕ ↦ pointedSpaceFiber (b.app (op ⦋0⦌) (ULift.up n))) := by
  let p := pointedSpacesProjection.{u}
  let ιn (n : ℕ) : (Δ[0] : SSet.{u + 1}) ⟶ discreteNatSSet.{u} :=
    SSet.const (ULift.up n : discreteNatSSet.{u} _⦋0⦌)
  have hιn_b (n : ℕ) : ιn n ≫ b = SSet.const (b.app (op ⦋0⦌) (ULift.up n)) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _
    exact ConcreteCategory.congr_hom
      (b.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op)
      (ULift.up n : discreteNatSSet.{u} _⦋0⦌)
  let toN (n : ℕ) :
      sectionSpace p b ⟶ pointedSpaceFiber (b.app (op ⦋0⦌) (ULift.up n)) :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
      (lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ιn n) (𝟙 _) ≫
        (sectionSpaceHomEquiv p b (sectionSpace p b) (𝟙 _)).1)
      (by
        rw [Category.assoc, (sectionSpaceHomEquiv p b (sectionSpace p b) (𝟙 _)).2,
          lift_fst_assoc, Category.assoc, hιn_b n, SSet.comp_const])
  let hom : sectionSpace p b ⟶
      strictNatPi (fun n ↦ pointedSpaceFiber (b.app (op ⦋0⦌) (ULift.up n))) :=
    strictNatPiLift toN
  let invFamily :
      discreteNatSSet.{u} ⊗ strictNatPi (fun n ↦ pointedSpaceFiber (b.app (op ⦋0⦌) (ULift.up n))) ⟶
        _ :=
    { app := fun d ↦ TypeCat.ofHom fun pt ↦
        (pullback.snd (SSet.const (b.app (op ⦋0⦌) (ULift.up pt.1.down)) :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) p).app d (pt.2 pt.1.down)
      naturality := fun d₁ d₂ φ ↦ ConcreteCategory.hom_ext _ _ fun pt ↦
        ConcreteCategory.congr_hom ((pullback.snd
          (SSet.const (b.app (op ⦋0⦌) (ULift.up pt.1.down)) :
            (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) p).naturality φ) (pt.2 pt.1.down) }
  have hinvFamily : invFamily ≫ p = fst _ _ ≫ b := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨n⟩, y⟩
    have hcond := ConcreteCategory.congr_hom (congr_app
      (pullback.condition (f := (SSet.const (b.app (op ⦋0⦌) (ULift.up n)) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) (g := p)) d) (y n)
    have hbnat := ConcreteCategory.congr_hom
      (b.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op)
      (ULift.up n : discreteNatSSet.{u} _⦋0⦌)
    have hconst : (SSet.const (b.app (op ⦋0⦌) (ULift.up n)) : (Δ[0] : SSet.{u + 1}) ⟶
      spaces.{u}).app d
        ((pullback.fst _ p).app d (y n)) =
        spaces.{u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (b.app (op ⦋0⦌) (ULift.up n)) := by
      have : (pullback.fst _ p).app d (y n) =
          (Δ[0] : SSet.{u + 1}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
            (SSet.stdSimplex.obj₀Equiv.symm 0) := by
        apply ULift.ext
        change (_ : d.unop ⟶ ⦋0⦌) = _
        ext i
        exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      rw [this]; rfl
    exact hcond.symm.trans (hconst.trans hbnat.symm)
  let inv : strictNatPi (fun n ↦ pointedSpaceFiber (b.app (op ⦋0⦌) (ULift.up n))) ⟶
      sectionSpace p b :=
    (sectionSpaceHomEquiv p b _).symm ⟨invFamily, hinvFamily⟩
  refine { hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (sectionSpaceHomEquiv p b _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    have hinv_val : (sectionSpaceHomEquiv p b _ inv).1 = invFamily :=
      congrArg Subtype.val (Equiv.apply_symm_apply (sectionSpaceHomEquiv p b _) _)
    rw [hinv_val]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨n⟩, s⟩
    change (pullback.snd _ p).app d ((toN n).app d s) =
      (sectionSpaceHomEquiv p b (sectionSpace p b) (𝟙 _)).1.app d (ULift.up n, s)
    exact ConcreteCategory.congr_hom (congr_app
      (pullback.lift_snd
        (f := (SSet.const (b.app (op ⦋0⦌) (ULift.up n)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        (g := p) (SSet.stdSimplex.isTerminalObj₀.from _)
        (lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ιn n) (𝟙 _) ≫
          (sectionSpaceHomEquiv p b (sectionSpace p b) (𝟙 _)).1) _) d) s
  · apply strictNatPi_hom_ext; intro n
    rw [Category.assoc, strictNatPiLift_proj]
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, pullback.lift_snd]
      have hinv_val : (sectionSpaceHomEquiv p b _ inv).1 = invFamily :=
        congrArg Subtype.val (Equiv.apply_symm_apply (sectionSpaceHomEquiv p b _) _)
      have hcomp : invFamily =
          (discreteNatSSet.{u} ◁ inv) ≫ (sectionSpaceHomEquiv p b (sectionSpace p b) (𝟙 _)).1 := by
        have h := sectionSpaceHomEquiv_comp_parameter p b (𝟙 (sectionSpace p b)) inv
        rw [Category.comp_id, hinv_val] at h
        exact h
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      have h1 := ConcreteCategory.congr_hom (congr_app hcomp d)
        ((ULift.up n, x) : (discreteNatSSet.{u} ⊗ strictNatPi _).obj d)
      exact h1.symm

/-- Extract a simplicial homotopy equivalence between Kan complexes from an isomorphism in
`KanHomotopyCategory`. -/
private theorem exists_homotopyEquiv_of_toKanHomotopyCategory_iso {A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex]
    (e : toKanHomotopyCategory.obj A ≅ toKanHomotopyCategory.obj B) :
    ∃ f : A ⟶ B, HasSimplicialHomotopyInverse f := by
  let : ((𝟭 SSet).obj A).KanComplex := inferInstanceAs A.KanComplex
  let : ((𝟭 SSet).obj B).KanComplex := inferInstanceAs B.KanComplex
  let : (toKanHomotopyCategory.obj A).obj.KanComplex := (toKanHomotopyCategory.obj A).isKan
  let : (toKanHomotopyCategory.obj B).obj.KanComplex := (toKanHomotopyCategory.obj B).isKan
  let uA : A ⟶ (toKanHomotopyCategory.obj A).obj := kanReplacementUnit.app A
  let uB : B ⟶ (toKanHomotopyCategory.obj B).obj := kanReplacementUnit.app B
  have huA : HasSimplicialHomotopyInverse uA :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan uA).1
      (isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit
        A))
  have huB : HasSimplicialHomotopyInverse uB :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan uB).1
      (isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit
        B))
  obtain ⟨rB, hrB1, hrB2⟩ := huB
  have hrB : HasSimplicialHomotopyInverse rB := ⟨uB, hrB2, hrB1⟩
  obtain ⟨g, hg_class⟩ := Quot.mk_surjective e.hom
  have hg_iso : IsIso (KanHomotopyCategory.classOf g) := by
    have hEq : KanHomotopyCategory.classOf g = e.hom := hg_class
    rw [hEq]
    infer_instance
  have hg : HasSimplicialHomotopyInverse g :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse g).1 hg_iso
  refine ⟨uA ≫ g ≫ rB, ?_⟩
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan uA).2 huA
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan g).2 hg
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan rB).2 hrB
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan (uA ≫ g ≫ rB)).1
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Local copy of boundary extension transfer along a simplicial homotopy equivalence of Kan
complexes. -/
private theorem exists_extension_of_homotopyEquiv {A B X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (i : A ⟶ B) [Mono i] {e : X ⟶ Y} (he : HasSimplicialHomotopyInverse e)
    (a : A ⟶ X) (b : B ⟶ Y) (hb : i ≫ b = a ≫ e) :
    ∃ c : B ⟶ X, i ≫ c = a := by
  have he_cat : categoricalEquivalences e :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan e).2 he
  obtain ⟨P, _, s, r, t, hsr, hst, _, ht⟩ := he_cat.exists_brownFactorization
  have sq : CommSq (a ≫ s) i t b := ⟨by rw [Category.assoc, hst, hb]⟩
  obtain ⟨l⟩ := ((ht i (MorphismProperty.monomorphisms.infer_property _)).sq_hasLift sq).exists_lift
  exact ⟨l.l ≫ r, by rw [← Category.assoc, l.fac_left, Category.assoc, hsr, Category.comp_id]⟩

/-- For a countable discrete product in `spaces`, if any factor has empty 0-simplices then the
product has empty 0-simplices. -/
private theorem isEmpty_apex_of_exists_isEmpty_factor
    (q : simplicialLeftCone discreteNatSSet.{u} ⟶ spaces.{u}) (hq : IsLimitDiagram q)
    (n : ℕ)
    (hempty : IsEmpty ((spaces.vertexEquiv
      ((simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫ q).app (op ⦋0⦌) (ULift.up n))).obj
        _⦋0⦌)) :
    IsEmpty ((spaces.vertexEquiv (q.app (op ⦋0⦌) (simplicialLeftConeVertex _))).obj _⦋0⦌) := by
  let b := simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫ q
  let A := spaces.vertexEquiv (q.app (op ⦋0⦌) (simplicialLeftConeVertex _))
  let : A.obj.KanComplex := A.property
  let : ((SSet.uliftFunctor.{u + 1, u}).obj A.obj).KanComplex := inferInstance
  let : (sectionSpace pointedSpacesProjection b).KanComplex :=
    kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection b
  have hApexEq : liftedLimitApex q = (SSet.uliftFunctor.{u + 1, u}).obj A.obj := rfl
  obtain ⟨e, _⟩ := exists_homotopyEquiv_of_toKanHomotopyCategory_iso
    (hApexEq ▸ (canonicalLimitSectionsIso q hq).symm)
  let Bn := spaces.vertexEquiv (b.app (op ⦋0⦌) (ULift.up n))
  let : Bn.obj.KanComplex := Bn.property
  let : ((SSet.uliftFunctor.{u + 1, u}).obj Bn.obj).KanComplex := inferInstance
  let : (pointedSpaceFiber (b.app (op ⦋0⦌) (ULift.up n))).KanComplex := pointedSpaceFiber_kan _
  obtain ⟨rBn, -, -⟩ := liftedSpaceToPointedFiber_inverse Bn
  let toBn : pointedSpaceFiber (b.app (op ⦋0⦌) (ULift.up n)) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj Bn.obj :=
    eqToHom (congrArg pointedSpaceFiber (spaces.ofKan_vertexEquiv _).symm) ≫ rBn
  refine ⟨fun x ↦ ?_⟩
  let y := (e ≫ (sectionSpaceDiscreteNatIso b).hom ≫ strictNatPiProj _ n ≫ toBn).app (op ⦋0⦌)
    (ULift.up x)
  exact hempty.false y.down

/-- An object isomorphic in the homotopy category to a final object is final. -/
private theorem isFinal_of_homotopyIso {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hy : IsFinal C y) (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) :
    IsFinal C x :=
  (SimplicialMap.isHFinal_iff_isFinal x).1
    ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e).2
      ((SimplicialMap.isHFinal_iff_isFinal y).2 hy))

/-- Given a morphism `f : x ⟶ y` to a final object `y`, `x` is final iff `f` is an equivalence. -/
private theorem isFinal_iff_isIso_homMk_of_isFinal {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (hy : IsFinal C y) (f : Edge x y) :
    IsFinal C x ↔ IsIso (homMk f) := by
  constructor
  · intro hx
    obtain ⟨tx⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
    obtain ⟨ty⟩ := ((SimplicialMap.isHFinal_iff_isFinal y).2 hy).isTerminal_homotopyCategory
    have h := ty.hom_ext (homMk f) (tx.uniqueUpToIso ty).hom
    exact h ▸ inferInstance
  · intro hf
    exact isFinal_of_homotopyIso hy (asIso (homMk f))

/-- A final object of `spaces` has a simplicial homotopy equivalence to `onePointSpace`. -/
private theorem exists_homotopyEquiv_onePointSpace_of_isFinal_spaces {Y : spaces.{u} _⦋0⦌}
    (hY : IsFinal spaces.{u} Y) :
    ∃ p : (spaces.vertexEquiv Y).obj ⟶ onePointSpace.{u}.obj, HasSimplicialHomotopyInverse p := by
  let A := spaces.vertexEquiv Y
  let : A.obj.KanComplex := A.property
  let : onePointSpace.{u}.obj.KanComplex := onePointSpace.{u}.property
  have hterm : IsFinal spaces.{u} (spaces.ofKan onePointSpace.{u}) := isFinal_onePointSpace
  obtain ⟨eRaw, h1, h0⟩ := hterm.exists_hom Y
  let eEdge : Edge Y (spaces.ofKan onePointSpace.{u}) := Edge.mk eRaw h1 h0
  have heIso : IsIso (homMk eEdge) :=
    (isFinal_iff_isIso_homMk_of_isFinal hterm eEdge).1 hY
  have hofEq : ∀ {x y x' y' : spaces.{u} _⦋0⦌} (e : Edge x y) (hx : x = x') (hy : y = y'),
      IsIso (homMk e) → IsIso (homMk (e.ofEq hx hy)) := by
    rintro _ _ _ _ e rfl rfl h; exact h
  let eEdge' : Edge (spaces.ofKan A) (spaces.ofKan onePointSpace.{u}) :=
    eEdge.ofEq (spaces.ofKan_vertexEquiv Y).symm rfl
  have heIso' : IsIso (homMk eEdge') := hofEq eEdge _ rfl heIso
  let : (spaces.vertexEquiv (spaces.ofKan A)).obj.KanComplex := (spaces.vertexEquiv _).property
  let : (spaces.vertexEquiv (spaces.ofKan onePointSpace.{u})).obj.KanComplex :=
    (spaces.vertexEquiv _).property
  have h1 : simplicialGeometricWeakEquivalences (spacesHom eEdge').hom := by
    rw [← isEquivalenceEdge_spacesEdgeOfHom_iff_local (spacesHom eEdge'),
      spacesEdgeOfHom_spacesHom eEdge']
    exact (isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm) heIso'
  have hIso : HasSimplicialHomotopyInverse (spacesHom eEdge').hom :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 h1)
  have hA : (spaces.vertexEquiv (spaces.ofKan A)).obj = A.obj :=
    congrArg (fun K : KanCat.{u} ↦ K.obj) (spaces.vertexEquiv_ofKan A)
  have hP : (spaces.vertexEquiv (spaces.ofKan onePointSpace.{u})).obj = onePointSpace.{u}.obj :=
    congrArg (fun K : KanCat.{u} ↦ K.obj) (spaces.vertexEquiv_ofKan onePointSpace.{u})
  refine ⟨eqToHom hA.symm ≫ (spacesHom eEdge').hom ≫ eqToHom hP, ?_⟩
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hIso
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Every boundary `∂Δ[k]` extends to `Δ[k]` in a final object of `spaces`. -/
private theorem exists_boundary_filler_of_isFinal_spaces {Y : spaces.{u} _⦋0⦌}
    (hY : IsFinal spaces.{u} Y) (k : ℕ)
    (g : (∂Δ[k] : SSet.{u}) ⟶ (spaces.vertexEquiv Y).obj) :
    ∃ h : (Δ[k] : SSet.{u}) ⟶ (spaces.vertexEquiv Y).obj, (SSet.boundary k).ι ≫ h = g := by
  let : (spaces.vertexEquiv Y).obj.KanComplex := (spaces.vertexEquiv Y).property
  let : onePointSpace.{u}.obj.KanComplex := onePointSpace.{u}.property
  obtain ⟨p, hp⟩ := exists_homotopyEquiv_onePointSpace_of_isFinal_spaces hY
  let toPt : (Δ[k] : SSet.{u}) ⟶ onePointSpace.{u}.obj :=
    { app := fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit }
  refine exists_extension_of_homotopyEquiv (SSet.boundary k).ι hp g toPt ?_
  apply SSet.hom_ext; intro _; apply ConcreteCategory.hom_ext; intro _
  exact PUnit.ext _ _

/-- For a countable discrete product in `spaces`, if every factor admits boundary fillers in
degree `k`, then the product admits boundary fillers in degree `k`. -/
private theorem exists_boundary_filler_apex_of_forall_factor
    (q : simplicialLeftCone discreteNatSSet.{u} ⟶ spaces.{u}) (hq : IsLimitDiagram q) (k : ℕ)
    (hfill : ∀ (n : ℕ)
      (g : (∂Δ[k] : SSet.{u}) ⟶ (spaces.vertexEquiv
        ((simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫ q).app (op ⦋0⦌) (ULift.up n))).obj),
      ∃ h : (Δ[k] : SSet.{u}) ⟶ (spaces.vertexEquiv
        ((simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫ q).app (op ⦋0⦌) (ULift.up n))).obj,
        (SSet.boundary k).ι ≫ h = g)
    (g : (∂Δ[k] : SSet.{u}) ⟶
      (spaces.vertexEquiv (q.app (op ⦋0⦌) (simplicialLeftConeVertex _))).obj) :
    ∃ h : (Δ[k] : SSet.{u}) ⟶
      (spaces.vertexEquiv (q.app (op ⦋0⦌) (simplicialLeftConeVertex _))).obj,
      (SSet.boundary k).ι ≫ h = g := by
  let b := simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫ q
  let A := spaces.vertexEquiv (q.app (op ⦋0⦌) (simplicialLeftConeVertex _))
  let : A.obj.KanComplex := A.property
  let : ((SSet.uliftFunctor.{u + 1, u}).obj A.obj).KanComplex := inferInstance
  let : (sectionSpace pointedSpacesProjection b).KanComplex :=
    kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection b
  have hApexEq : liftedLimitApex q = (SSet.uliftFunctor.{u + 1, u}).obj A.obj := rfl
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_toKanHomotopyCategory_iso
    (hApexEq ▸ (canonicalLimitSectionsIso q hq).symm)
  let UL := SSet.uliftFunctor.{u + 1, u}
  let ιU : UL.obj (∂Δ[k] : SSet.{u}) ⟶ UL.obj (Δ[k] : SSet.{u}) := UL.map (SSet.boundary k).ι
  have : Mono ιU := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro x y hxy
    exact congrArg ULift.up (Subtype.ext (congrArg (fun z : ULift _ ↦ z.down) hxy))
  let gU : UL.obj (∂Δ[k] : SSet.{u}) ⟶ UL.obj A.obj := UL.map g
  let gSec : UL.obj (∂Δ[k] : SSet.{u}) ⟶
      strictNatPi (fun n ↦ pointedSpaceFiber (b.app (op ⦋0⦌) (ULift.up n))) :=
    gU ≫ e ≫ (sectionSpaceDiscreteNatIso b).hom
  have hfactor (n : ℕ) :
      ∃ h : UL.obj (Δ[k] : SSet.{u}) ⟶ pointedSpaceFiber (b.app (op ⦋0⦌) (ULift.up n)),
        ιU ≫ h = gSec ≫ strictNatPiProj _ n := by
    let Bn := spaces.vertexEquiv (b.app (op ⦋0⦌) (ULift.up n))
    let : Bn.obj.KanComplex := Bn.property
    let : (UL.obj Bn.obj).KanComplex := inferInstance
    let : (pointedSpaceFiber (spaces.ofKan Bn)).KanComplex := pointedSpaceFiber_kan _
    let : (pointedSpaceFiber (b.app (op ⦋0⦌) (ULift.up n))).KanComplex := pointedSpaceFiber_kan _
    let φn : UL.obj Bn.obj ⟶ pointedSpaceFiber (b.app (op ⦋0⦌) (ULift.up n)) :=
      liftedSpaceToPointedFiber Bn ≫ eqToHom (congrArg pointedSpaceFiber (spaces.ofKan_vertexEquiv
        _))
    have hφn : HasSimplicialHomotopyInverse φn := by
      have h1 := liftedSpaceToPointedFiber_inverse Bn
      have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h1
      apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      rw [Functor.map_comp]
      infer_instance
    obtain ⟨rn, hrn1, hrn2⟩ := hφn
    have hrn : HasSimplicialHomotopyInverse rn := ⟨φn, hrn2, hrn1⟩
    let gnU : UL.obj (∂Δ[k] : SSet.{u}) ⟶ UL.obj Bn.obj := gSec ≫ strictNatPiProj _ n ≫ rn
    let gn : (∂Δ[k] : SSet.{u}) ⟶ Bn.obj :=
      { app := fun d ↦ TypeCat.ofHom fun x ↦ (gnU.app d (ULift.up x : (UL.obj _).obj d)).down
        naturality := fun d₁ d₂ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦
          congrArg ULift.down
            (ConcreteCategory.congr_hom (gnU.naturality f) (ULift.up x : (UL.obj _).obj d₁)) }
    obtain ⟨hn, hhn⟩ := hfill n gn
    have hhnU : ιU ≫ UL.map hn = gSec ≫ strictNatPiProj _ n ≫ rn := by
      rw [← UL.map_comp, hhn]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x⟩
      rfl
    exact exists_extension_of_homotopyEquiv ιU hrn (gSec ≫ strictNatPiProj _ n) (UL.map hn)
      (by rw [hhnU]; simp [gSec, Category.assoc])
  choose hN hhN using hfactor
  let hPi : UL.obj (Δ[k] : SSet.{u}) ⟶ sectionSpace pointedSpacesProjection b :=
    strictNatPiLift hN ≫ (sectionSpaceDiscreteNatIso b).inv
  have hhPi : ιU ≫ hPi = gU ≫ e := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    apply strictNatPi_hom_ext; intro n
    rw [Category.assoc, Category.assoc, strictNatPiLift_proj, hhN n]
    simp [gSec]
  obtain ⟨hU, hhU⟩ := exists_extension_of_homotopyEquiv ιU he gU hPi hhPi
  refine ⟨{ app := fun d ↦ TypeCat.ofHom fun x ↦ (hU.app d (ULift.up x : (UL.obj _).obj d)).down
            naturality := fun d₁ d₂ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦
              congrArg ULift.down
                (ConcreteCategory.congr_hom (hU.naturality f) (ULift.up x : (UL.obj _).obj d₁)) },
    ?_⟩
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  exact congrArg ULift.down
    (ConcreteCategory.congr_hom (congr_app hhU d) (ULift.up x : (UL.obj _).obj d))

/-! #### Closed stage embeddings and the countable product sheaf `G` -/

/-- Closed embedding of `[0, 1]^{n + 1}` into `Q × {1 / (n + 1)} ⊆ Q × [0, 1]`. -/
def stageEmbedding (n : ℕ) : C(UnitCubeU.{u} (n + 1), TotalSpaceU.{u}) :=
  ⟨fun x ↦ (ULift.up fun i : ℕ ↦ if h : i < n + 1 then x.down ⟨i, h⟩ else 0,
      ULift.up (⟨1 / (n + 1 : ℝ), ⟨by positivity, by
        rw [div_le_one (by positivity : (0 : ℝ) < (n + 1 : ℝ))]
        exact_mod_cast Nat.succ_pos n⟩⟩ : unitInterval)),
    (continuous_uliftUp.comp (continuous_pi fun i : ℕ ↦ by
      by_cases h : i < n + 1
      · have heq : (fun x : UnitCubeU.{u} (n + 1) ↦
            if h' : i < n + 1 then x.down ⟨i, h'⟩ else (0 : unitInterval)) =
            fun x ↦ x.down ⟨i, h⟩ := by
          funext x; simp only [h, ↓reduceDIte]
        rw [heq]
        exact (continuous_apply (⟨i, h⟩ : Fin (n + 1))).comp continuous_uliftDown
      · have heq : (fun x : UnitCubeU.{u} (n + 1) ↦
            if h' : i < n + 1 then x.down ⟨i, h'⟩ else (0 : unitInterval)) =
            fun _ ↦ (0 : unitInterval) := by
          funext x; simp only [h, ↓reduceDIte]
        rw [heq]
        exact continuous_const)).prodMk continuous_const⟩

theorem isClosedEmbedding_stageEmbedding (n : ℕ) :
    IsClosedEmbedding (stageEmbedding.{u} n) := by
  refine (stageEmbedding.{u} n).continuous.isClosedEmbedding ?_
  intro x y hxy
  apply ULift.ext; funext i
  have h1 := congrFun (congrArg (fun p : TotalSpaceU.{u} ↦ p.1.down) hxy) i.1
  change (if h : i.1 < n + 1 then x.down ⟨i.1, h⟩ else 0) =
    (if h : i.1 < n + 1 then y.down ⟨i.1, h⟩ else 0) at h1
  simp only [i.2, ↓reduceDIte] at h1
  exact h1

/-- The `n`-th hypercomplete pushforward sheaf `G_n := (stageEmbedding n)_* (stageSheaf n)` on
`Q × [0, 1]`. -/
def stagePushforward (n : ℕ) :
    (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  (sheafDirectImage (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n)) spaces.{u}).app
    (op ⦋0⦌) (stageSheaf.{u} n)

theorem mem_hypercompletion_stagePushforward (n : ℕ) :
    stagePushforward.{u} n ∈
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).obj (op ⦋0⦌) :=
  mem_hypercompletion_sheafDirectImage _
    (by rw [hypercompletion_sheavesOfSpace_unitCube_eq_top (n + 1)]; trivial)

/-- Limit cone defining the countable product `G = ∏_{n : ℕ} (stageEmbedding n)_* (stageSheaf n)`
in `Shv(ULift (Q × [0, 1]))`. -/
private def counterexampleLimitCone :
    simplicialLeftCone discreteNatSSet.{u} ⟶
      (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) :=
  (exists_limitDiagram_sheavesOfSpace_spaces (discreteNatDiagram stagePushforward.{u})).choose

private theorem counterexampleLimitCone_base :
    simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫ counterexampleLimitCone.{u} =
      discreteNatDiagram stagePushforward.{u} :=
  (exists_limitDiagram_sheavesOfSpace_spaces (discreteNatDiagram
    stagePushforward.{u})).choose_spec.1

private theorem isLimitDiagram_counterexampleLimitCone :
    IsLimitDiagram counterexampleLimitCone.{u} :=
  (exists_limitDiagram_sheavesOfSpace_spaces (discreteNatDiagram
    stagePushforward.{u})).choose_spec.2.1

/-- **The counterexample sheaf `G = ∏_{n : ℕ} (stageEmbedding n)_* (stageSheaf n)`** in
`Shv(ULift (Q × [0, 1]))` for HTT Counterexample 6.5.4.2. -/
def counterexampleSheaf :
    (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  counterexampleLimitCone.{u}.app (op ⦋0⦌) (simplicialLeftConeVertex discreteNatSSet.{u})

/-- `counterexampleSheaf` is hypercomplete (as a countable product of closed pushforwards of
sheaves on finite-dimensional cubes). -/
theorem mem_hypercompletion_counterexampleSheaf :
    counterexampleSheaf.{u} ∈
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).obj (op ⦋0⦌) := by
  refine mem_hypercompletion_of_isLimitDiagram counterexampleLimitCone.{u}
    isLimitDiagram_counterexampleLimitCone.{u} fun k ↦ ?_
  rw [counterexampleLimitCone_base]
  change (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (stagePushforward.{u} k.down) ∈ _
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  exact mem_hypercompletion_stagePushforward k.down

/-- Evaluating the product limit cone at any open `U ⊆ Q × [0, 1]` yields a limit cone in `spaces`.
-/
private theorem isLimitDiagram_counterexample_eval
    (U : Opens (ULift.{u + 1} TotalSpaceU.{u})) :
    IsLimitDiagram (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U) :=
  (isLimitDiagram_sheavesOfSpace_spaces_iff counterexampleLimitCone.{u}).1
    isLimitDiagram_counterexampleLimitCone.{u} U

/-! #### Property 1: Empty sections over `Q × [0, ε)` and non-finality of `ψ^* (π_* G)` -/

/-- The open strip `Q × [0, ε)` in `ULift (Q × [0, 1])`. -/
private def stripOpen (ε : ℝ) : Opens (ULift.{u + 1} TotalSpaceU.{u}) :=
  ⟨Set.ofPred fun p ↦ (p.down.2.down : ℝ) < ε,
    isOpen_lt (continuous_subtype_val.comp (continuous_uliftDown.comp
      (continuous_snd.comp continuous_uliftDown))) continuous_const⟩

/-- For every `ε > 0`, `counterexampleSheaf` has no sections over `Q × [0, ε)`. -/
private theorem isEmpty_counterexampleSheaf_strip {ε : ℝ} (hε : 0 < ε) :
    IsEmpty ((sheafSections counterexampleSheaf.{u} (stripOpen.{u} ε)) _⦋0⦌) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hpre : preimageOpens (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n))
      (stripOpen.{u} ε) = ⊤ := by
    ext x
    change (1 / (n + 1 : ℝ)) < ε ↔ True
    exact iff_true_intro hn
  have hfac : (simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫
      (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} (stripOpen.{u} ε))).app (op ⦋0⦌)
        (ULift.up n) =
      sheafValue (stageSheaf.{u} n) ⊤ := by
    rw [← Category.assoc, counterexampleLimitCone_base]
    change (sheafEvaluation spaces.{u} (stripOpen.{u} ε)).app (op ⦋0⦌)
      ((sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}).map
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (stagePushforward.{u} n)) = _
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    change (sheafEvaluation spaces.{u} (stripOpen.{u} ε)).app (op ⦋0⦌) (stagePushforward.{u} n) = _
    rw [sheafEvaluation_app_vertex]
    change sheafValue (stagePushforward.{u} n) (stripOpen.{u} ε) = _
    rw [stagePushforward, sheafValue_sheafDirectImage, hpre]
  have hempty : IsEmpty ((spaces.vertexEquiv
      ((simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫
        (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} (stripOpen.{u} ε))).app
          (op ⦋0⦌) (ULift.up n))).obj _⦋0⦌) := by
    rw [hfac]
    exact isEmpty_stageSheaf_globalSections n
  have hlimEmpty := isEmpty_apex_of_exists_isEmpty_factor
    (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} (stripOpen.{u} ε))
    (isLimitDiagram_counterexample_eval (stripOpen.{u} ε)) n hempty
  have hapex : (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} (stripOpen.{u} ε)).app
      (op ⦋0⦌) (simplicialLeftConeVertex discreteNatSSet.{u}) =
      sheafValue counterexampleSheaf.{u} (stripOpen.{u} ε) :=
    sheafEvaluation_app_vertex counterexampleSheaf.{u} (stripOpen.{u} ε)
  rwa [hapex] at hlimEmpty

/-- `counterexampleSheaf` has no sections over any open neighborhood of `Q × {0}`. Its restriction
to
`Q × {0}` is `∞`-connective by `isNConnective_top_sheafInverseImage_counterexampleSheaf`. -/
theorem isEmpty_sheafSections_counterexampleSheaf (U : Opens (ULift.{u + 1} TotalSpaceU.{u}))
    (hU : ∀ q, uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} q ∈ U) :
    IsEmpty ((sheafSections counterexampleSheaf.{u} U) _⦋0⦌) := by
  -- By compactness of `Q`, the neighborhood contains a strip.
  let K : Set TotalSpaceU.{u} := (ULift.up ⁻¹' (U : Set (ULift.{u + 1} TotalSpaceU.{u})))ᶜ
  have hK : IsClosed K := (U.isOpen.preimage continuous_uliftUp).isClosed_compl
  have hπ := isProperMap_properBaseChangeProj.{u}.isClosedMap K hK
  have hopen : IsOpen (Set.ofPred fun t : unitInterval ↦
      ULift.up t ∉ properBaseChangeProj.{u} '' K) :=
    hπ.isOpen_compl.preimage continuous_uliftUp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (0 : unitInterval) <| by
    rintro ⟨⟨q, t⟩, hx, ht⟩
    obtain rfl : t = ULift.up 0 := ht
    exact hx (hU (ULift.up q))
  have hle : stripOpen.{u} ε ≤ U := by
    intro p hp
    by_contra h
    have hb : p.down.2.down ∈ Metric.ball (0 : unitInterval) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, abs_of_nonneg p.down.2.down.2.1]
      exact hp
    exact hball hb ⟨p.down, h, rfl⟩
  exact ⟨fun s ↦ (isEmpty_counterexampleSheaf_strip.{u} hε).false
    ((sheafSectionsRestriction counterexampleSheaf.{u} hle).app (op ⦋0⦌) s)⟩

/-- Every open neighborhood `V` of `0` in `[0, 1]` yields empty sections of `π_* G` over `V`. -/
private theorem isEmpty_pushforward_counterexampleSheaf_nhds
    (V : Opens (ULift.{u + 1} IntervalU.{u}))
    (h0 : ULift.up (ULift.up (0 : unitInterval)) ∈ V) :
    IsEmpty ((sheafSections
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u}).app
        (op ⦋0⦌) counterexampleSheaf.{u}) V) _⦋0⦌) := by
  have hopen0 : IsOpen (Set.ofPred fun t : unitInterval ↦ ULift.up (ULift.up t) ∈ V) :=
    V.isOpen.preimage (continuous_uliftUp.comp continuous_uliftUp)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen0 (0 : unitInterval) h0
  have hle : stripOpen.{u} ε ≤
      preimageOpens (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) V := by
    intro p hp
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, abs_of_nonneg p.down.2.down.2.1]
    exact hp
  have hval : sheafValue
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u}).app
        (op ⦋0⦌) counterexampleSheaf.{u}) V =
      sheafValue counterexampleSheaf.{u}
        (preimageOpens (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) V) :=
    sheafValue_sheafDirectImage _ _ _
  refine ⟨fun s ↦ ?_⟩
  let s' : (sheafSections counterexampleSheaf.{u}
      (preimageOpens (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) V)) _⦋0⦌ :=
    cast (congrArg (fun z ↦ (spaces.vertexEquiv z).obj _⦋0⦌) hval) s
  exact (isEmpty_counterexampleSheaf_strip.{u} hε).false
    ((sheafSectionsRestriction counterexampleSheaf.{u} hle).app (op ⦋0⦌) s')

/-- Universe-uniform wrapper for `sheavesToKSheaves` on `ULift.{u + 1} Y` (`Y : Type u`). -/
private def toKSheavesU (Y : Type u) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] :
    (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶
      (kSheaves (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) :=
  sheavesToKSheaves (ULift.{u + 1} Y) spaces.{u} hasLeftExactFilteredColimits_spaces

/-- The sheaf `ψ^* (π_* G)` on `*` is **not** final in `Shv(ULift *)`. -/
private theorem not_isFinal_sheafInverseImage_zero_pushforward :
    ¬ IsFinal (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1})
      ((sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces
        (show Function.Injective (uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u}) from
          isClosedEmbedding_properBaseChangeZeroIncl.uliftMap.injective)).app (op ⦋0⦌)
        ((sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u}).app
          (op ⦋0⦌) counterexampleSheaf.{u})) := by
  intro hfin
  let j0 := properBaseChangeZeroIncl.{u}
  have hj0 : IsClosedEmbedding j0 := isClosedEmbedding_properBaseChangeZeroIncl
  let j0U := uliftContinuousMap.{u, u + 1} j0
  let L0 := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces (show Function.Injective j0U from hj0.uliftMap.injective)
  let pG := (sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u})
    spaces.{u}).app
    (op ⦋0⦌) counterexampleSheaf.{u}
  obtain ⟨tI, htI⟩ := exists_isFinal_sheavesOfSpace (ULift.{u + 1} IntervalU.{u})
    ⟨_, isFinal_onePointSpace⟩
  obtain ⟨fIRaw, h1I, h0I⟩ := htI.exists_hom pG
  let fI : Edge pG tI := Edge.mk fIRaw h1I h0I
  have hLex0 : IsLeftExact L0 :=
    isLeftExact_sheafInverseImage (show Function.Injective j0U from hj0.uliftMap.injective)
  have ht0 : IsFinal (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1})
      (L0.app (op ⦋0⦌) tI) := hLex0.isFinal_image htI
  -- Since both `L0 pG` and `L0 tI` are final in `Shv(ULift *)`, `fI.map L0` is an equivalence edge!
  have hisoL0 : IsIso (homMk (fI.map L0)) :=
    (isFinal_iff_isIso_homMk_of_isFinal ht0 (fI.map L0)).1 hfin
  -- Hence `(fI.map L0)` is `π₀`-surjective on the stalk at `*`.
  let ptU : ULift.{u + 1} PointU.{u} := ULift.up PUnit.unit
  have hsurj_pt : Function.Surjective (mapπ₀ (spacesHom
      ((fI.map L0).map (toKSheavesU PointU.{u} ≫
        kSheafEvaluation spaces.{u} (pointCompact ptU)))).hom) := by
    let evPt := toKSheavesU PointU.{u} ≫ kSheafEvaluation spaces.{u} (pointCompact ptU)
    have hiso : IsIso (homMk ((fI.map L0).map evPt)) := by
      have h := (SSet.mapHomotopyCategory evPt).map_isIso (homMk (fI.map L0))
      rwa [SSet.mapHomotopyCategory_map_homMk] at h
    have hiso_pi : IsIso (spacesπ₀.map (homMk ((fI.map L0).map evPt))) := inferInstance
    intro y
    obtain ⟨x, hx⟩ := ((CategoryTheory.isIso_iff_bijective _).1 hiso_pi).2 y
    exact ⟨x, (spacesπ₀_map_homMk _ x).symm.trans hx⟩
  -- By stalk naturality of `sheafInverseImage`, `fI` is `π₀`-surjective on the stalk at `0`.
  let zeroU : ULift.{u + 1} IntervalU.{u} := ULift.up (ULift.up (0 : unitInterval))
  have hhom : AreHomotopic
      (L0 ≫ toKSheavesU PointU.{u} ≫ kSheafEvaluation spaces.{u} (pointCompact ptU))
      (toKSheavesU IntervalU.{u} ≫ kSheafEvaluation spaces.{u} (pointCompact zeroU)) := by
    have h1 := (areHomotopic_sheafInverseImage_sheavesToKSheaves (C := spaces.{u})
      hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      (show Function.Injective j0U from hj0.uliftMap.injective)).comp_right
      (kSheafEvaluation spaces.{u} (pointCompact ptU))
    rw [Category.assoc, Category.assoc, kSheafRestriction_kSheafEvaluation] at h1
    have hpt : imageCompacts j0U (pointCompact ptU) = pointCompact zeroU :=
      Subtype.ext Set.image_singleton
    rwa [hpt] at h1
  have hedge := hhom.comp_left (SSet.yonedaEquiv.symm fI.edge)
  have hL : SSet.yonedaEquiv.symm fI.edge ≫
      (L0 ≫ toKSheavesU PointU.{u} ≫ kSheafEvaluation spaces.{u} (pointCompact ptU)) =
      SSet.yonedaEquiv.symm ((fI.map L0).map (toKSheavesU PointU.{u} ≫
        kSheafEvaluation spaces.{u} (pointCompact ptU))).edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  have hR : SSet.yonedaEquiv.symm fI.edge ≫
      (toKSheavesU IntervalU.{u} ≫ kSheafEvaluation spaces.{u} (pointCompact zeroU)) =
      SSet.yonedaEquiv.symm (fI.map (toKSheavesU IntervalU.{u} ≫
        kSheafEvaluation spaces.{u} (pointCompact zeroU))).edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  rw [hL, hR] at hedge
  have hsurj_0 := (surjective_mapπ₀_iff_of_areHomotopic hedge).1 hsurj_pt
  -- Contradict `isEmpty_pushforward_counterexampleSheaf_nhds` via
  -- `surjective_mapπ₀_stalk_iff_local`!
  have hfinTop : IsFinal spaces.{u} (sheafValue tI ⊤) := by
    have h := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ tI).1 htI ⊤
    rwa [sheafEvaluation_app_vertex] at h
  let emptyBdry : (∂Δ[0] : SSet.{u}) ⟶ sheafSections tI ⊤ :=
    (SSet.boundary_zero.{u} ▸ SSet.Subcomplex.isInitialBot :
      IsInitial ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).to _
  obtain ⟨s0, -⟩ := exists_boundary_filler_of_isFinal_spaces hfinTop 0 emptyBdry
  obtain ⟨W, -, h0W, a, -⟩ := (surjective_mapπ₀_stalk_iff_local fI _).1 hsurj_0 ⊤ trivial
    (π₀.mk (SSet.yonedaEquiv s0))
  obtain ⟨v, -⟩ := π₀.mk_surjective a
  exact (isEmpty_pushforward_counterexampleSheaf_nhds W h0W).false v

/-! #### Property 2: Uniform local boundary fillers along `Q × {0}` and `∞`-connectivity of `ψ'^* G`
-/

/-- Every open neighborhood of `(z, 0)` in `Q × [0, 1]` contains a product box
`(∏_{i < M} J_i × ∏_{i ≥ M} [0, 1]) × [0, ε)` with `k + 1 ≤ M` and `0 < ε < 1 / (M + 1)`. -/
private theorem exists_box_strip_subset (k : ℕ) (z : ULift.{u + 1} HilbertCubeU.{u})
    (U : Opens (ULift.{u + 1} TotalSpaceU.{u}))
    (hzU : uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} z ∈ U) :
    ∃ (M : ℕ) (_ : k + 1 ≤ M) (J : Fin M → BasicUnitInterval) (ε : ℝ) (_ : 0 < ε)
      (_ : ε < 1 / (M + 1 : ℝ)),
      (∀ i : Fin M, z.down.down i.1 ∈ (J i).set) ∧
      ∀ p : ULift.{u + 1} TotalSpaceU.{u},
        (∀ i : Fin M, p.down.1.down i.1 ∈ (J i).set) → (p.down.2.down : ℝ) < ε → p ∈ U := by
  let U0 : Set (HilbertCube × unitInterval) :=
    {p | ULift.up (ULift.up p.1, ULift.up p.2) ∈ U}
  have hU0 : IsOpen U0 :=
    U.isOpen.preimage (continuous_uliftUp.comp
      ((continuous_uliftUp.comp continuous_fst).prodMk (continuous_uliftUp.comp continuous_snd)))
  have hz0 : (z.down.down, (0 : unitInterval)) ∈ U0 := hzU
  rw [isOpen_prod_iff] at hU0
  obtain ⟨W₁, W₂, hW₁, hW₂, hzW₁, h0W₂, hWsub⟩ := hU0 z.down.down 0 hz0
  rw [isOpen_pi_iff] at hW₁
  obtain ⟨S, u, hu_open, hSu⟩ := hW₁ z.down.down hzW₁
  let M : ℕ := max (k + 1) (S.sup id + 1)
  have hkM : k + 1 ≤ M := le_max_left _ _
  have hSM : ∀ i ∈ S, i < M := fun i hi ↦ by
    have hle : i ≤ S.sup id := Finset.le_sup (f := id) hi
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hJ_exists (i : Fin M) :
      ∃ J : BasicUnitInterval, z.down.down i.1 ∈ J.set ∧
        (i.1 ∈ S → J.set ⊆ u i.1) := by
    by_cases hi : i.1 ∈ S
    · obtain ⟨J, hzJ, hJu⟩ := exists_basicUnitInterval_subset (hu_open i.1 hi).1 (hu_open i.1 hi).2
      exact ⟨J, hzJ, fun _ ↦ hJu⟩
    · obtain ⟨J, hzJ, _⟩ := exists_basicUnitInterval_subset isOpen_univ (Set.mem_univ (z.down.down
        i.1))
      exact ⟨J, hzJ, fun h ↦ (hi h).elim⟩
  choose J hzJ hJu using hJ_exists
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW₂ (0 : unitInterval) h0W₂
  let ε : ℝ := min δ (1 / (M + 2 : ℝ))
  have hε_pos : 0 < ε := lt_min hδ (by positivity)
  have hε_lt : ε < 1 / (M + 1 : ℝ) := by
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine ⟨M, hkM, J, ε, hε_pos, hε_lt, hzJ, fun p hpJ hpε ↦ ?_⟩
  have hp1 : p.down.1.down ∈ W₁ := by
    apply hSu
    intro i hi
    exact hJu ⟨i, hSM i hi⟩ hi (hpJ ⟨i, hSM i hi⟩)
  have hp2 : p.down.2.down ∈ W₂ := by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, abs_of_nonneg p.down.2.down.2.1]
    exact lt_of_lt_of_le hpε (min_le_left _ _)
  exact hWsub (Set.mk_mem_prod hp1 hp2)

/-- Helper transporting boundary fillers on the apex of `counterexampleLimitCone ≫ sheafEvaluation
U'`
directly to `sheafSections counterexampleSheaf U'`. -/
private theorem exists_counterexampleSheaf_boundary_filler_of_factors (k : ℕ)
    (U' : Opens (ULift.{u + 1} TotalSpaceU.{u}))
    (hfill : ∀ (n : ℕ)
      (gn : (∂Δ[k] : SSet.{u}) ⟶ (spaces.vertexEquiv
        ((simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫
          (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U')).app (op ⦋0⦌) (ULift.up
            n))).obj),
      ∃ h : (Δ[k] : SSet.{u}) ⟶ (spaces.vertexEquiv
        ((simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫
          (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U')).app (op ⦋0⦌) (ULift.up
            n))).obj,
        (SSet.boundary k).ι ≫ h = gn)
    (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections counterexampleSheaf.{u} U') :
    ∃ h : (Δ[k] : SSet.{u}) ⟶ sheafSections counterexampleSheaf.{u} U',
      (SSet.boundary k).ι ≫ h = g := by
  have hapex : (spaces.vertexEquiv
      ((counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U').app (op ⦋0⦌)
        (simplicialLeftConeVertex discreteNatSSet.{u}))).obj =
      sheafSections counterexampleSheaf.{u} U' :=
    congrArg (fun z ↦ (spaces.vertexEquiv z).obj)
      (sheafEvaluation_app_vertex counterexampleSheaf.{u} U')
  obtain ⟨h, hh⟩ := exists_boundary_filler_apex_of_forall_factor
    (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U')
    (isLimitDiagram_counterexample_eval U') k hfill (g ≫ eqToHom hapex.symm)
  exact ⟨h ≫ eqToHom hapex, by
    rw [← Category.assoc, hh, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]⟩

/-- **Uniform local boundary fillers of `counterexampleSheaf` along `Q × {0}`**:
For every `k : ℕ`, every `z ∈ Q`, every open `U ∋ (z, 0)` in `Q × [0, 1]`, and every
`g : ∂Δ[k] ⟶ G(U)`, there exists an open `U' ≤ U` with `(z, 0) ∈ U'` over which `g` extends to
`Δ[k] ⟶ G(U')`. -/
private theorem exists_counterexampleSheaf_local_boundary_filler (k : ℕ)
    (z : ULift.{u + 1} HilbertCubeU.{u}) (U : Opens (ULift.{u + 1} TotalSpaceU.{u}))
    (hzU : uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} z ∈ U)
    (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections counterexampleSheaf.{u} U) :
    ∃ (U' : Opens (ULift.{u + 1} TotalSpaceU.{u})) (hU'U : U' ≤ U),
      uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} z ∈ U' ∧
      ∃ h : (Δ[k] : SSet.{u}) ⟶ sheafSections counterexampleSheaf.{u} U',
        (SSet.boundary k).ι ≫ h = g ≫ sheafSectionsRestriction counterexampleSheaf.{u} hU'U := by
  obtain ⟨M, hkM, J, ε, hε_pos, hε_lt, hzJ, hbox_sub⟩ := exists_box_strip_subset k z U hzU
  let U' : Opens (ULift.{u + 1} TotalSpaceU.{u}) :=
    ⟨Set.ofPred fun p ↦ (∀ i : Fin M, p.down.1.down i.1 ∈ (J i).set) ∧ (p.down.2.down : ℝ) < ε, by
      have heq : (Set.ofPred fun p : ULift.{u + 1} TotalSpaceU.{u} ↦
          (∀ i : Fin M, p.down.1.down i.1 ∈ (J i).set) ∧ (p.down.2.down : ℝ) < ε) =
          (⋂ i : Fin M, (fun p : ULift.{u + 1} TotalSpaceU.{u} ↦ p.down.1.down i.1) ⁻¹' (J i).set) ∩
            (stripOpen.{u} ε : Set _) := by
        ext p
        simp [stripOpen]
      rw [heq]
      exact (isOpen_iInter_of_finite fun i ↦ (J i).isOpen.preimage
        ((continuous_apply i.1).comp (continuous_uliftDown.comp
          (continuous_fst.comp continuous_uliftDown)))).inter (stripOpen.{u} ε).isOpen⟩
  have hU'U : U' ≤ U := fun p hp ↦ hbox_sub p hp.1 hp.2
  have hzU' : uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} z ∈ U' :=
    ⟨hzJ, hε_pos⟩
  refine ⟨U', hU'U, hzU', ?_⟩
  refine exists_counterexampleSheaf_boundary_filler_of_factors k U' (fun n gn ↦ ?_)
    (g ≫ sheafSectionsRestriction counterexampleSheaf.{u} hU'U)
  have hfac : (simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫
      (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U')).app (op ⦋0⦌) (ULift.up n) =
      sheafValue (stageSheaf.{u} n)
        (preimageOpens (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n)) U') := by
    rw [← Category.assoc, counterexampleLimitCone_base]
    change (sheafEvaluation spaces.{u} U').app (op ⦋0⦌)
      ((sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}).map
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (stagePushforward.{u} n)) = _
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    change (sheafEvaluation spaces.{u} U').app (op ⦋0⦌) (stagePushforward.{u} n) = _
    rw [sheafEvaluation_app_vertex]
    change sheafValue (stagePushforward.{u} n) U' = _
    rw [stagePushforward, sheafValue_sheafDirectImage]
  by_cases hn : 1 / (n + 1 : ℝ) < ε
  · have hM_lt : (M + 1 : ℝ) < (n + 1 : ℝ) := by
      have hlt : 1 / (n + 1 : ℝ) < 1 / (M + 1 : ℝ) := lt_trans hn hε_lt
      exact (one_div_lt_one_div (by positivity) (by positivity)).1 hlt
    have hM : M ≤ n + 1 := by
      have : M + 1 < n + 1 := by exact_mod_cast hM_lt
      omega
    have hpre : preimageOpens (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n)) U' =
        liftedCubeOpenBox.{u} hM J := by
      ext x
      change x ∈ preimageOpens (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n)) U' ↔
        x ∈ liftedCubeOpenBox.{u} hM J
      rw [mem_liftedCubeOpenBox_iff]
      change ((∀ i : Fin M, (if h : i.1 < n + 1 then x.down.down ⟨i.1, h⟩ else 0) ∈ (J i).set) ∧
          (1 / (n + 1 : ℝ)) < ε) ↔
        ∀ i : Fin M, x.down.down (Fin.castLE hM i) ∈ (J i).set
      constructor
      · intro ⟨h1, _⟩ i
        have hi := h1 i
        simp only [show i.1 < n + 1 from lt_of_lt_of_le i.2 hM, ↓reduceDIte] at hi
        exact hi
      · intro h1
        refine ⟨fun i ↦ ?_, hn⟩
        simp only [show i.1 < n + 1 from lt_of_lt_of_le i.2 hM, ↓reduceDIte]
        exact h1 i
    have hsecEq : (spaces.vertexEquiv
        ((simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫
          (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U')).app (op ⦋0⦌) (ULift.up
            n))).obj =
        sheafSections (stageSheaf.{u} n) (liftedCubeOpenBox.{u} hM J) := by
      rw [hfac, hpre]
    obtain ⟨h', hh'⟩ := exists_stageSheaf_box_filler hM hkM J (gn ≫ eqToHom hsecEq)
    refine ⟨h' ≫ eqToHom hsecEq.symm, ?_⟩
    calc (SSet.boundary k).ι ≫ h' ≫ eqToHom hsecEq.symm
        = ((SSet.boundary k).ι ≫ h') ≫ eqToHom hsecEq.symm := (Category.assoc _ _ _).symm
      _ = (gn ≫ eqToHom hsecEq) ≫ eqToHom hsecEq.symm := by rw [hh']
      _ = gn := by rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · have hpre : preimageOpens (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n)) U' = ⊥ := by
      ext x
      change ((∀ i : Fin M, (if h : i.1 < n + 1 then x.down.down ⟨i.1, h⟩ else 0) ∈ (J i).set) ∧
          (1 / (n + 1 : ℝ)) < ε) ↔ False
      refine iff_false_intro ?_
      rintro ⟨_, hlt⟩
      exact hn hlt
    have hfin : IsFinal spaces.{u}
        ((simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫
          (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U')).app (op ⦋0⦌) (ULift.up n))
            := by
      rw [hfac, hpre]
      exact (isSheaf_sheafDiagram (stageSheaf.{u} n)).isFinal_bot
    exact exists_boundary_filler_of_isFinal_spaces hfin k gn

/-- Diagram identity for open restriction `sheafOpenRestriction`. -/
private theorem sheafDiagram_sheafOpenRestriction {V Y : Type (u + 1)} [TopologicalSpace V]
    [TopologicalSpace Y] {j : C(V, Y)} (hj : IsOpenEmbedding j) {C : SSet.{u + 1}}
    [C.Quasicategory] (F : (sheavesOfSpace Y C : SSet.{u + 1}) _⦋0⦌) :
    sheafDiagram ((sheafOpenRestriction hj C).app (op ⦋0⦌) F) =
      nerveMap (imageOpens hj).monotone.functor.op ≫ sheafDiagram F := by
  rw [sheafDiagram, Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_pre, sheafDiagram,
    Equiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (congr_app (sheafOpenRestriction_ι hj C) (op ⦋0⦌)) F

private theorem sheafValue_sheafOpenRestriction {V Y : Type (u + 1)} [TopologicalSpace V]
    [TopologicalSpace Y] {j : C(V, Y)} (hj : IsOpenEmbedding j) {C : SSet.{u + 1}}
    [C.Quasicategory] (F : (sheavesOfSpace Y C : SSet.{u + 1}) _⦋0⦌) (O : Opens V) :
    sheafValue ((sheafOpenRestriction hj C).app (op ⦋0⦌) F) O =
      sheafValue F (imageOpens hj O) := by
  rw [sheafValue, sheafDiagram_sheafOpenRestriction]
  exact congrArg ((sheafDiagram F).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

private theorem sheafSectionsRestriction_sheafOpenRestriction {V Y : Type (u + 1)}
    [TopologicalSpace V] [TopologicalSpace Y] {j : C(V, Y)} (hj : IsOpenEmbedding j)
    (F : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) {O' O : Opens V} (h : O' ≤ O) :
    sheafSectionsRestriction ((sheafOpenRestriction hj spaces.{u}).app (op ⦋0⦌) F) h ≫
        eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj)
          (sheafValue_sheafOpenRestriction hj F O')) =
      eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj)
          (sheafValue_sheafOpenRestriction hj F O)) ≫
        sheafSectionsRestriction F ((imageOpens hj).monotone h) := by
  have hedge : (sheafRestriction ((sheafOpenRestriction hj spaces.{u}).app (op ⦋0⦌) F) h).ofEq
      (sheafValue_sheafOpenRestriction hj F O) (sheafValue_sheafOpenRestriction hj F O') =
      sheafRestriction F ((imageOpens hj).monotone h) := by
    apply Edge.ext
    change (sheafDiagram ((sheafOpenRestriction hj spaces.{u}).app (op ⦋0⦌) F)).app (op ⦋1⦌)
        (nerve.edgeMk (homOfLE h).op).edge =
      (sheafDiagram F).app (op ⦋1⦌) (nerve.edgeMk (homOfLE ((imageOpens hj).monotone h)).op).edge
    rw [sheafDiagram_sheafOpenRestriction]
    exact congrArg ((sheafDiagram F).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  have hofEq : ∀ {x y x' y' : spaces.{u} _⦋0⦌} (e : Edge x y) (hx : x = x') (hy : y = y'),
      (spacesHom e).hom ≫ eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hy) =
        eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hx) ≫
          (spacesHom (e.ofEq hx hy)).hom := by
    rintro x y _ _ e rfl rfl
    change (spacesHom e).hom ≫ 𝟙 _ = 𝟙 _ ≫ (spacesHom e).hom
    simp
  exact (hofEq _ _ _).trans (congrArg (eqToHom _ ≫ ·) (congrArg (fun e ↦ (spacesHom e).hom) hedge))

/-- **Local boundary fillers of `counterexampleSheaf` throughout the open strip `Q × [0,
1/(k+2))`**:
For any `k : ℕ`, any `r ≤ k`, any point `x ∈ Q × [0, 1/(k+2))`, any open `U ∋ x`, and any
`g : ∂Δ[r] ⟶ G(U)`, there is an open `U' ≤ U` containing `x` over which `g` extends to `Δ[r]`. -/
private theorem exists_counterexampleSheaf_local_boundary_filler_strip {k r : ℕ} (hrk : r ≤ k)
    (x : ULift.{u + 1} TotalSpaceU.{u})
    (hx_lt : (x.down.2.down : ℝ) < 1 / (k + 2 : ℝ))
    (U : Opens (ULift.{u + 1} TotalSpaceU.{u})) (hxU : x ∈ U)
    (g : (∂Δ[r] : SSet.{u}) ⟶ sheafSections counterexampleSheaf.{u} U) :
    ∃ (U' : Opens (ULift.{u + 1} TotalSpaceU.{u})) (hU'U : U' ≤ U),
      x ∈ U' ∧
      ∃ h : (Δ[r] : SSet.{u}) ⟶ sheafSections counterexampleSheaf.{u} U',
        (SSet.boundary r).ι ≫ h = g ≫ sheafSectionsRestriction counterexampleSheaf.{u} hU'U := by
  by_cases ht0 : (x.down.2.down : ℝ) = 0
  · have hx_eq : x = uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} (ULift.up x.down.1)
      := by
      apply ULift.ext
      refine Prod.ext rfl (ULift.ext (Subtype.ext ht0))
    rw [hx_eq] at hxU ⊢
    exact exists_counterexampleSheaf_local_boundary_filler r (ULift.up x.down.1) U hxU g
  · have ht0_pos : 0 < (x.down.2.down : ℝ) := lt_of_le_of_ne x.down.2.down.2.1 (Ne.symm ht0)
    -- Isolate `t₀ := x.down.2.down` from all other points `1 / (n + 1)`.
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos ht0_pos)
    let badNat : Set ℕ :=
      Set.ofPred (fun n : ℕ ↦ n < N ∧ 1 / (n + 1 : ℝ) ≠ (x.down.2.down : ℝ))
    let badSet : Set ℝ := (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) '' badNat
    have hbad_fin : badSet.Finite :=
      ((Set.finite_lt_nat N).subset (show badNat ⊆ Set.ofPred (fun n : ℕ ↦ n < N) from
        fun _ hn ↦ hn.1)).image _
    have hbad_open : IsOpen (badSetᶜ ∩ Set.Ioi ((x.down.2.down : ℝ) / 2)) :=
      hbad_fin.isClosed.isOpen_compl.inter isOpen_Ioi
    have ht0_mem : (x.down.2.down : ℝ) ∈ badSetᶜ ∩ Set.Ioi ((x.down.2.down : ℝ) / 2) := by
      refine ⟨?_, half_lt_self ht0_pos⟩
      rintro ⟨n, ⟨_, hne⟩, heq⟩
      exact hne heq
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.isOpen_iff.1 hbad_open (x.down.2.down : ℝ) ht0_mem
    have hδ₀_iso : ∀ n : ℕ, abs (1 / (n + 1 : ℝ) - (x.down.2.down : ℝ)) < δ₀ →
        1 / (n + 1 : ℝ) = (x.down.2.down : ℝ) := by
      intro n hn
      have hmem : 1 / (n + 1 : ℝ) ∈ badSetᶜ ∩ Set.Ioi ((x.down.2.down : ℝ) / 2) :=
        hδ₀_ball (by rw [Metric.mem_ball, Real.dist_eq]; exact hn)
      have hgt : (x.down.2.down : ℝ) / 2 < 1 / (n + 1 : ℝ) := hmem.2
      have hn_lt : n < N := by
        by_contra hge
        have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast not_lt.1 hge
        have hle : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      by_contra hne
      exact hmem.1 ⟨n, ⟨hn_lt, hne⟩, rfl⟩
    by_cases hhit : ∃ n₀ : ℕ, 1 / (n₀ + 1 : ℝ) = (x.down.2.down : ℝ) ∧
        ∀ i : ℕ, n₀ + 1 ≤ i → x.down.1.down i = 0
    · obtain ⟨n₀, hn₀_t, hn₀_tail⟩ := hhit
      have hM_gt : k + 2 < n₀ + 1 := by
        have hlt : 1 / (n₀ + 1 : ℝ) < 1 / (k + 2 : ℝ) := hn₀_t.symm ▸ hx_lt
        have hreal : (k + 2 : ℝ) < (n₀ + 1 : ℝ) :=
          (one_div_lt_one_div (by positivity) (by positivity)).1 hlt
        exact_mod_cast hreal
      have hrM : r + 1 ≤ n₀ + 1 := by omega
      -- Decompose `U` around `x = (q₀, t₀)` into a product neighborhood.
      let U0 : Set (HilbertCube × unitInterval) :=
        Set.ofPred fun p ↦ ULift.up (ULift.up p.1, ULift.up p.2) ∈ U
      have hU0 : IsOpen U0 :=
        U.isOpen.preimage (continuous_uliftUp.comp
          ((continuous_uliftUp.comp continuous_fst).prodMk (continuous_uliftUp.comp
            continuous_snd)))
      rw [isOpen_prod_iff] at hU0
      obtain ⟨W₁, W₂, hW₁, hW₂, hxW₁, hxW₂, hWsub⟩ := hU0 x.down.1.down x.down.2.down hxU
      rw [isOpen_pi_iff] at hW₁
      obtain ⟨S, u, hu_open, hSu⟩ := hW₁ x.down.1.down hxW₁
      have hJ_exists (i : Fin (n₀ + 1)) :
          ∃ J : BasicUnitInterval, x.down.1.down i.1 ∈ J.set ∧
            (i.1 ∈ S → J.set ⊆ u i.1) := by
        by_cases hi : i.1 ∈ S
        · obtain ⟨J, hxJ, hJu⟩ :=
            exists_basicUnitInterval_subset (hu_open i.1 hi).1 (hu_open i.1 hi).2
          exact ⟨J, hxJ, fun _ ↦ hJu⟩
        · obtain ⟨J, hxJ, _⟩ :=
            exists_basicUnitInterval_subset isOpen_univ (Set.mem_univ (x.down.1.down i.1))
          exact ⟨J, hxJ, fun h ↦ (hi h).elim⟩
      choose J hxJ hJu using hJ_exists
      obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.isOpen_iff.1 hW₂ x.down.2.down hxW₂
      let δ : ℝ := min δ₀ δ₁
      have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
      let Stail : Finset ℕ := S.filter (fun i ↦ n₀ + 1 ≤ i)
      let U' : Opens (ULift.{u + 1} TotalSpaceU.{u}) :=
        ⟨(⋂ i : Fin (n₀ + 1),
            (fun p : ULift.{u + 1} TotalSpaceU.{u} ↦ p.down.1.down i.1) ⁻¹' (J i).set) ∩
          (⋂ i : {i // i ∈ Stail},
            (fun p : ULift.{u + 1} TotalSpaceU.{u} ↦ p.down.1.down i.1) ⁻¹' (u i.1)) ∩
          Set.ofPred (fun p : ULift.{u + 1} TotalSpaceU.{u} ↦
            abs ((p.down.2.down : ℝ) - (x.down.2.down : ℝ)) < δ), by
          refine ((isOpen_iInter_of_finite fun i : Fin (n₀ + 1) ↦ (J i).isOpen.preimage
            ((continuous_apply i.1).comp (continuous_uliftDown.comp
              (continuous_fst.comp continuous_uliftDown)))).inter
            (isOpen_iInter_of_finite fun i : {i // i ∈ Stail} ↦
              (hu_open i.1 (Finset.mem_filter.1 i.2).1).1.preimage
                ((continuous_apply i.1).comp (continuous_uliftDown.comp
                  (continuous_fst.comp continuous_uliftDown))))).inter ?_
          exact isOpen_lt
            (continuous_abs.comp ((continuous_subtype_val.comp (continuous_uliftDown.comp
              (continuous_snd.comp continuous_uliftDown))).sub continuous_const))
            continuous_const⟩
      have hU'U : U' ≤ U := fun p ⟨⟨hpJ, hpTail⟩, hpδ⟩ ↦ by
        have hp1 : p.down.1.down ∈ W₁ := by
          apply hSu
          intro i hi
          by_cases hlt : i < n₀ + 1
          · exact hJu ⟨i, hlt⟩ hi (Set.mem_iInter.1 hpJ ⟨i, hlt⟩)
          · exact Set.mem_iInter.1 hpTail ⟨i, Finset.mem_filter.2 ⟨hi, not_lt.1 hlt⟩⟩
        have hp2 : p.down.2.down ∈ W₂ := by
          apply hδ₁_ball
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          exact lt_of_lt_of_le hpδ (min_le_right _ _)
        exact hWsub (Set.mk_mem_prod hp1 hp2)
      have hxU' : x ∈ U' := by
        refine ⟨⟨Set.mem_iInter.2 fun i ↦ hxJ i,
          Set.mem_iInter.2 fun i ↦ (hu_open i.1 (Finset.mem_filter.1 i.2).1).2⟩, ?_⟩
        change abs ((x.down.2.down : ℝ) - (x.down.2.down : ℝ)) < δ
        rw [sub_self, abs_zero]
        exact hδ_pos
      refine ⟨U', hU'U, hxU', ?_⟩
      refine exists_counterexampleSheaf_boundary_filler_of_factors r U' (fun n gn ↦ ?_)
        (g ≫ sheafSectionsRestriction counterexampleSheaf.{u} hU'U)
      have hfac : (simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫
          (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U')).app (op ⦋0⦌) (ULift.up n) =
          sheafValue (stageSheaf.{u} n)
            (preimageOpens (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n)) U') := by
        rw [← Category.assoc, counterexampleLimitCone_base]
        change (sheafEvaluation spaces.{u} U').app (op ⦋0⦌)
          ((sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}).map
            (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (stagePushforward.{u} n)) = _
        rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
        change (sheafEvaluation spaces.{u} U').app (op ⦋0⦌) (stagePushforward.{u} n) = _
        rw [sheafEvaluation_app_vertex]
        change sheafValue (stagePushforward.{u} n) U' = _
        rw [stagePushforward, sheafValue_sheafDirectImage]
      by_cases hnn₀ : n = n₀
      · subst hnn₀
        have hpre : preimageOpens (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n)) U' =
            liftedCubeOpenBox.{u} (le_refl (n + 1)) J := by
          ext y
          change y ∈ preimageOpens (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n)) U' ↔
            y ∈ liftedCubeOpenBox.{u} (le_refl (n + 1)) J
          rw [mem_liftedCubeOpenBox_iff]
          change ((uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n) y ∈
              ⋂ i : Fin (n + 1), _) ∧ (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n) y ∈
              ⋂ i : {i // i ∈ Stail}, _)) ∧
              abs (1 / (n + 1 : ℝ) - (x.down.2.down : ℝ)) < δ ↔
            ∀ i : Fin (n + 1), y.down.down i ∈ (J i).set
          simp only [Set.mem_iInter, Set.mem_preimage]
          change ((∀ i : Fin (n + 1),
              (if h : i.1 < n + 1 then y.down.down ⟨i.1, h⟩ else 0) ∈ (J i).set) ∧
              (∀ i : {i // i ∈ Stail},
                (if h : i.1 < n + 1 then y.down.down ⟨i.1, h⟩ else 0) ∈ u i.1)) ∧
              abs (1 / (n + 1 : ℝ) - (x.down.2.down : ℝ)) < δ ↔
            ∀ i : Fin (n + 1), y.down.down i ∈ (J i).set
          constructor
          · intro ⟨⟨h1, _⟩, _⟩ i
            have hi := h1 i
            simp only [i.2, ↓reduceDIte] at hi
            exact hi
          · intro h1
            refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
            · simp only [i.2, ↓reduceDIte]
              exact h1 i
            · have hge : n + 1 ≤ i.1 := (Finset.mem_filter.1 i.2).2
              simp only [not_lt.2 hge, ↓reduceDIte]
              have h0 : x.down.1.down i.1 = 0 := hn₀_tail i.1 hge
              rw [← h0]
              exact (hu_open i.1 (Finset.mem_filter.1 i.2).1).2
            · rw [hn₀_t, sub_self, abs_zero]
              exact hδ_pos
        have hsecEq : (spaces.vertexEquiv
            ((simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫
              (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U')).app (op ⦋0⦌) (ULift.up
                n))).obj =
            sheafSections (stageSheaf.{u} n) (liftedCubeOpenBox.{u} (le_refl (n + 1)) J) := by
          rw [hfac, hpre]
        obtain ⟨h', hh'⟩ := exists_stageSheaf_box_filler (le_refl (n + 1)) hrM J (gn ≫ eqToHom
          hsecEq)
        refine ⟨h' ≫ eqToHom hsecEq.symm, ?_⟩
        calc (SSet.boundary r).ι ≫ h' ≫ eqToHom hsecEq.symm
            = ((SSet.boundary r).ι ≫ h') ≫ eqToHom hsecEq.symm := (Category.assoc _ _ _).symm
          _ = (gn ≫ eqToHom hsecEq) ≫ eqToHom hsecEq.symm := by rw [hh']
          _ = gn := by rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      · have hpre : preimageOpens (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n)) U' = ⊥ :=
          by
          ext y
          change ((_ ∧ _) ∧ abs (1 / (n + 1 : ℝ) - (x.down.2.down : ℝ)) < δ) ↔ False
          refine iff_false_intro ?_
          rintro ⟨_, hlt⟩
          have heq : 1 / (n + 1 : ℝ) = (x.down.2.down : ℝ) :=
            hδ₀_iso n (lt_of_lt_of_le hlt (min_le_left _ _))
          rw [← hn₀_t] at heq
          have hreal : (n + 1 : ℝ) = (n₀ + 1 : ℝ) := by
            have := congrArg Inv.inv heq
            simpa only [one_div, inv_inv] using this
          have hnat : n + 1 = n₀ + 1 := by exact_mod_cast hreal
          exact hnn₀ (Nat.succ.inj hnat)
        have hfin : IsFinal spaces.{u}
            ((simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫
              (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U')).app (op ⦋0⦌) (ULift.up
                n)) := by
          rw [hfac, hpre]
          exact (isSheaf_sheafDiagram (stageSheaf.{u} n)).isFinal_bot
        exact exists_boundary_filler_of_isFinal_spaces hfin r gn
    · -- `x` is disjoint from every `range (stageEmbedding n)`, so some `U' ≤ U` around `x`
      -- has empty preimage under every `stageEmbedding n`.
      have hdisj : ∃ (U' : Opens (ULift.{u + 1} TotalSpaceU.{u})), U' ≤ U ∧ x ∈ U' ∧
          ∀ n : ℕ, preimageOpens (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n)) U' = ⊥ := by
        let Vδ : Opens (ULift.{u + 1} TotalSpaceU.{u}) :=
          ⟨Set.ofPred fun p ↦ abs ((p.down.2.down : ℝ) - (x.down.2.down : ℝ)) < δ₀,
            isOpen_lt
              (continuous_abs.comp ((continuous_subtype_val.comp (continuous_uliftDown.comp
                (continuous_snd.comp continuous_uliftDown))).sub continuous_const))
              continuous_const⟩
        by_cases hn_ex : ∃ n₀ : ℕ, 1 / (n₀ + 1 : ℝ) = (x.down.2.down : ℝ)
        · obtain ⟨n₀, hn₀⟩ := hn_ex
          have htail : ¬ ∀ i : ℕ, n₀ + 1 ≤ i → x.down.1.down i = 0 :=
            fun h ↦ hhit ⟨n₀, hn₀, h⟩
          push Not at htail
          obtain ⟨i₀, hi₀_ge, hi₀_ne⟩ := htail
          let Vne : Opens (ULift.{u + 1} TotalSpaceU.{u}) :=
            ⟨Set.ofPred fun p ↦ p.down.1.down i₀ ≠ 0,
              isOpen_ne.preimage ((continuous_apply i₀).comp (continuous_uliftDown.comp
                (continuous_fst.comp continuous_uliftDown)))⟩
          refine ⟨U ⊓ (Vδ ⊓ Vne), inf_le_left, ⟨hxU, ?_, hi₀_ne⟩, fun n ↦ ?_⟩
          · change abs ((x.down.2.down : ℝ) - (x.down.2.down : ℝ)) < δ₀
            rw [sub_self, abs_zero]
            exact hδ₀_pos
          · ext y
            change (_ ∧ abs (1 / (n + 1 : ℝ) - (x.down.2.down : ℝ)) < δ₀ ∧
              (if h : i₀ < n + 1 then y.down.down ⟨i₀, h⟩ else 0) ≠ 0) ↔ False
            refine iff_false_intro ?_
            rintro ⟨_, hlt, hne⟩
            have heq : 1 / (n + 1 : ℝ) = (x.down.2.down : ℝ) := hδ₀_iso n hlt
            rw [← hn₀] at heq
            have hreal : (n + 1 : ℝ) = (n₀ + 1 : ℝ) := by
              have := congrArg Inv.inv heq
              simpa only [one_div, inv_inv] using this
            have hnn₀ : n = n₀ := Nat.succ.inj (by exact_mod_cast hreal)
            subst hnn₀
            simp only [not_lt.2 hi₀_ge, ↓reduceDIte] at hne
            exact hne rfl
        · refine ⟨U ⊓ Vδ, inf_le_left, ⟨hxU, ?_⟩, fun n ↦ ?_⟩
          · change abs ((x.down.2.down : ℝ) - (x.down.2.down : ℝ)) < δ₀
            rw [sub_self, abs_zero]
            exact hδ₀_pos
          · ext y
            change (_ ∧ abs (1 / (n + 1 : ℝ) - (x.down.2.down : ℝ)) < δ₀) ↔ False
            refine iff_false_intro ?_
            rintro ⟨_, hlt⟩
            exact hn_ex ⟨n, hδ₀_iso n hlt⟩
      obtain ⟨U', hU'U, hxU', hpre_bot⟩ := hdisj
      refine ⟨U', hU'U, hxU', ?_⟩
      refine exists_counterexampleSheaf_boundary_filler_of_factors r U' (fun n gn ↦ ?_)
        (g ≫ sheafSectionsRestriction counterexampleSheaf.{u} hU'U)
      have hfac : (simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫
          (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U')).app (op ⦋0⦌) (ULift.up n) =
          sheafValue (stageSheaf.{u} n)
            (preimageOpens (uliftContinuousMap.{u, u + 1} (stageEmbedding.{u} n)) U') := by
        rw [← Category.assoc, counterexampleLimitCone_base]
        change (sheafEvaluation spaces.{u} U').app (op ⦋0⦌)
          ((sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}).map
            (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (stagePushforward.{u} n)) = _
        rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
        change (sheafEvaluation spaces.{u} U').app (op ⦋0⦌) (stagePushforward.{u} n) = _
        rw [sheafEvaluation_app_vertex]
        change sheafValue (stagePushforward.{u} n) U' = _
        rw [stagePushforward, sheafValue_sheafDirectImage]
      have hfin : IsFinal spaces.{u}
          ((simplicialLeftConeDiagram.app discreteNatSSet.{u} ≫
            (counterexampleLimitCone.{u} ≫ sheafEvaluation spaces.{u} U')).app (op ⦋0⦌) (ULift.up
              n)) := by
        rw [hfac, hpre_bot n]
        exact (isSheaf_sheafDiagram (stageSheaf.{u} n)).isFinal_bot
      exact exists_boundary_filler_of_isFinal_spaces hfin r gn

/-- **Key connectivity theorem**: the pullback `ψ'^* counterexampleSheaf ⟶ 1` to the Hilbert cube
`Q` is `∞`-connective in `Shv(ULift Q)`. -/
theorem isNConnective_top_sheafInverseImage_counterexampleSheaf
    {t : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) t)
    (f : Edge counterexampleSheaf.{u} t) :
    IsNConnective ⊤ (f.map (sheafInverseImage (C := spaces.{u})
      hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      (show Function.Injective (uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u}) from
        isClosedEmbedding_properBaseChangeFiberIncl.uliftMap.injective))) := by
  let j' := properBaseChangeFiberIncl.{u}
  have hj' : IsClosedEmbedding j' := isClosedEmbedding_properBaseChangeFiberIncl
  let j'U := uliftContinuousMap.{u, u + 1} j'
  let L' := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces (show Function.Injective j'U from hj'.uliftMap.injective)
  have hAdj' : IsQuasicategoryLeftAdjoint L' (sheafDirectImage j'U spaces.{u}) :=
    sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      hj'.uliftMap
  have hLex' : IsLeftExact L' :=
    isLeftExact_sheafInverseImage (show Function.Injective j'U from hj'.uliftMap.injective)
  have htL' : IsFinal (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1})
      (L'.app (op ⦋0⦌) t) := hLex'.isFinal_image ht
  -- Show `f.map L'` is `k`-connective for every `k : ℕ`, by restricting to the open strip
  -- `W_k := Q × [0, 1 / (k + 2))` first and then applying closed restriction `Q ↪ W_k`.
  have hconn_k (k : ℕ) : IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) (f.map L') := by
    let WkSet : Set TotalSpaceU.{u} := Set.ofPred fun p ↦ (p.2.down : ℝ) < 1 / (k + 2 : ℝ)
    have hWk_open : IsOpen WkSet :=
      isOpen_lt (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))
        continuous_const
    let Wk : Type u := {p : TotalSpaceU.{u} // p ∈ WkSet}
    have : LocallyCompactSpace Wk := hWk_open.locallyCompactSpace
    let uk : C(Wk, TotalSpaceU.{u}) := ⟨Subtype.val, continuous_subtype_val⟩
    have huk : IsOpenEmbedding uk := hWk_open.isOpenEmbedding_subtypeVal
    let ukU := uliftContinuousMap.{u, u + 1} uk
    have hukU : IsOpenEmbedding ukU := huk.uliftMap
    let jk : C(HilbertCubeU.{u}, Wk) :=
      ⟨fun q ↦ ⟨j' q, by change (0 : ℝ) < 1 / (k + 2 : ℝ); positivity⟩,
        j'.continuous.subtype_mk (fun _ ↦ by change (0 : ℝ) < 1 / (k + 2 : ℝ); positivity)⟩
    have hjk : IsClosedEmbedding jk :=
      jk.continuous.isClosedEmbedding fun q₁ q₂ hq ↦ hj'.injective (congrArg Subtype.val hq)
    let jkU := uliftContinuousMap.{u, u + 1} jk
    have hcomp_maps : ukU.comp jkU = j'U := ContinuousMap.ext fun _ ↦ rfl
    let Rk := sheafOpenRestriction hukU spaces.{u}
    let Lk := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
      admitsSmallLimits_spaces (show Function.Injective jkU from hjk.uliftMap.injective)
    have hAdj_uk : IsQuasicategoryLeftAdjoint Rk (sheafDirectImage ukU spaces.{u}) :=
      sheafOpenRestriction_isLeftAdjoint hukU spaces.{u}
    have hAdj_jk : IsQuasicategoryLeftAdjoint Lk (sheafDirectImage jkU spaces.{u}) :=
      sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
        hjk.uliftMap
    have hLex_jk : IsLeftExact Lk :=
      isLeftExact_sheafInverseImage (show Function.Injective jkU from hjk.uliftMap.injective)
    -- `Rk t` is final in `Shv(ULift Wk)`.
    have htWk : IsFinal (sheavesOfSpace (ULift.{u + 1} Wk) spaces.{u} : SSet.{u + 1})
        (Rk.app (op ⦋0⦌) t) := by
      refine (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ _).2 fun O ↦ ?_
      rw [sheafEvaluation_app_vertex]
      change IsFinal spaces.{u} (sheafValue (Rk.app (op ⦋0⦌) t) O)
      rw [sheafValue_sheafOpenRestriction]
      have h := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ t).1 ht (imageOpens hukU O)
      rwa [sheafEvaluation_app_vertex] at h
    -- `f.map Rk` is `k`-connective on `ULift Wk` via `isNConnective_of_local_boundary_fillers`.
    have hconn_Wk : IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) (f.map Rk) := by
      refine isNConnective_of_local_boundary_fillers htWk (f.map Rk) fun r hr V g w hw ↦ ?_
      have hrk : r ≤ k := WithTop.coe_le_coe.1 (WithBot.coe_le_coe.1 hr)
      have hsecV : sheafSections (Rk.app (op ⦋0⦌) counterexampleSheaf.{u}) V =
          sheafSections counterexampleSheaf.{u} (imageOpens hukU V) :=
        congrArg (fun z ↦ (spaces.vertexEquiv z).obj)
          (sheafValue_sheafOpenRestriction hukU counterexampleSheaf.{u} V)
      obtain ⟨U', hU'V, hwU', h', hh'⟩ :=
        exists_counterexampleSheaf_local_boundary_filler_strip hrk (ukU w) w.down.2
          (imageOpens hukU V) ⟨w, hw, rfl⟩ (g ≫ eqToHom hsecV)
      let O' : Opens (ULift.{u + 1} Wk) := preimageOpens ukU U'
      have hO'V : O' ≤ V := by
        intro y hy
        have hy' : ukU y ∈ imageOpens hukU V := hU'V hy
        obtain ⟨y', hy'V, hyy'⟩ := hy'
        rwa [hukU.injective hyy'.symm]
      have hwO' : w ∈ O' := hwU'
      have himO' : imageOpens hukU O' = U' := imageOpens_preimageOpens_of_le hukU hU'V
      have hsecO' : sheafSections (Rk.app (op ⦋0⦌) counterexampleSheaf.{u}) O' =
          sheafSections counterexampleSheaf.{u} U' := by
        rw [← himO']
        exact congrArg (fun z ↦ (spaces.vertexEquiv z).obj)
          (sheafValue_sheafOpenRestriction hukU counterexampleSheaf.{u} O')
      refine ⟨O', hO'V, hwO', h' ≫ eqToHom hsecO'.symm, ?_⟩
      have hrest := sheafSectionsRestriction_sheafOpenRestriction hukU counterexampleSheaf.{u} hO'V
      have hrest_eq : ∀ {A B C : Opens (ULift.{u + 1} TotalSpaceU.{u})}
          (h1 : A ≤ C) (h2 : B ≤ C) (heq : A = B),
          sheafSectionsRestriction counterexampleSheaf.{u} h1 ≫
              eqToHom (congrArg (sheafSections counterexampleSheaf.{u}) heq) =
            sheafSectionsRestriction counterexampleSheaf.{u} h2 := by
        rintro A _ C h1 h2 rfl; simp
      have hcancel : g ≫ sheafSectionsRestriction (Rk.app (op ⦋0⦌) counterexampleSheaf.{u}) hO'V ≫
          eqToHom hsecO' = g ≫ eqToHom hsecV ≫ sheafSectionsRestriction counterexampleSheaf.{u} hU'V
            := by
        have h1 : eqToHom hsecO' =
            eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj)
              (sheafValue_sheafOpenRestriction hukU counterexampleSheaf.{u} O')) ≫
            eqToHom (congrArg (sheafSections counterexampleSheaf.{u}) himO') := by
          rw [eqToHom_trans]
        rw [h1, ← Category.assoc (sheafSectionsRestriction _ hO'V), hrest, Category.assoc,
          hrest_eq ((imageOpens hukU).monotone hO'V) hU'V himO']
      calc (SSet.boundary r).ι ≫ h' ≫ eqToHom hsecO'.symm
          = ((SSet.boundary r).ι ≫ h') ≫ eqToHom hsecO'.symm := (Category.assoc _ _ _).symm
        _ = (g ≫ eqToHom hsecV ≫ sheafSectionsRestriction counterexampleSheaf.{u} hU'V) ≫
              eqToHom hsecO'.symm := by rw [hh']; simp only [Category.assoc]
        _ = (g ≫ sheafSectionsRestriction (Rk.app (op ⦋0⦌) counterexampleSheaf.{u}) hO'V ≫
              eqToHom hsecO') ≫ eqToHom hsecO'.symm := by rw [← hcancel]
        _ = g ≫ sheafSectionsRestriction (Rk.app (op ⦋0⦌) counterexampleSheaf.{u}) hO'V := by
              rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    -- Apply closed restriction `Lk` to obtain `k`-connectivity of `(f.map Rk).map Lk`.
    have hconn_Lk : IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ((f.map Rk).map Lk) :=
      isNConnective_sheafInverseImage hjk hconn_Wk
    -- Uniqueness of left adjoints gives `(Lk ∘ Rk) G ≅ L' G` in `hShv(ULift Q)`.
    obtain ⟨adj_uk⟩ := hAdj_uk.nonempty_adjunction
    obtain ⟨adj_jk⟩ := hAdj_jk.nonempty_adjunction
    obtain ⟨adj'⟩ := hAdj'.nonempty_adjunction
    have hdir_comp :
        SSet.mapHomotopyCategory (sheafDirectImage jkU spaces.{u}) ⋙
          SSet.mapHomotopyCategory (sheafDirectImage ukU spaces.{u}) ≅
        SSet.mapHomotopyCategory (sheafDirectImage j'U spaces.{u}) :=
      eqToIso ((congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp
        (sheafDirectImage jkU spaces.{u}) (sheafDirectImage ukU spaces.{u}))).symm.trans
        (congrArg SSet.mapHomotopyCategory
          ((sheafDirectImage_comp (p := jkU) spaces.{u} ukU).symm.trans
            (congrArg (fun m ↦ sheafDirectImage m spaces.{u}) hcomp_maps))))
    let adj_comp :
        (SSet.mapHomotopyCategory Rk ⋙ SSet.mapHomotopyCategory Lk) ⊣
          SSet.mapHomotopyCategory (sheafDirectImage j'U spaces.{u}) :=
      (adj_uk.comp adj_jk).ofNatIsoRight hdir_comp
    let eQ : SSet.HomotopyCategory.mk (Lk.app (op ⦋0⦌) (Rk.app (op ⦋0⦌) counterexampleSheaf.{u})) ≅
        SSet.HomotopyCategory.mk (L'.app (op ⦋0⦌) counterexampleSheaf.{u}) :=
      (adj_comp.leftAdjointUniq adj').app (SSet.HomotopyCategory.mk counterexampleSheaf.{u})
    have htLk : IsFinal (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1})
        (Lk.app (op ⦋0⦌) (Rk.app (op ⦋0⦌) t)) := hLex_jk.isFinal_image htWk
    exact (isNConnective_iff_of_isFinal htLk htL' eQ ((f.map Rk).map Lk) (f.map L')
      ((k : WithTop ℕ) : WithBot (WithTop ℕ))).1 hconn_Lk
  refine (isNConnective_coe_iff (f.map L') ⊤).2 ⟨((isNConnective_coe_iff (f.map L') 0).1 (hconn_k
    0)).1,
    fun k _ ↦ ?_⟩
  exact ((isNConnective_coe_iff (f.map L') (k + 1 : ℕ)).1 (hconn_k (k + 1))).2 k
    (WithTop.coe_lt_coe.2 (Nat.lt_succ_self k))

/-! #### Main Theorem (HTT Counterexample 6.5.4.2) and Corollary -/

private theorem isNConnective_mk'_yonedaEquiv_symm {C : SSet.{u}} {x y : C _⦋0⦌}
    (e : Edge x y) {n : WithBot (WithTop ℕ)} (he : IsNConnective n e) :
    IsNConnective n (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))) := by
  have h : ∀ {a b : C _⦋0⦌} (e' : Edge a b) (s : C _⦋1⦌) (hs : s = e'.edge),
      IsNConnective n e' → IsNConnective n (Edge.mk' s) := by
    rintro _ _ ⟨s, rfl, rfl⟩ _ rfl h; exact h
  exact h e _ (Equiv.apply_symm_apply _ _) he

/-- An isomorphism of simplicial sets induces an equivalence of homotopy categories. -/
private def equivalenceOfIsIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    X.HomotopyCategory ≌ Y.HomotopyCategory := by
  have hidX : 𝟭 X.HomotopyCategory = SSet.mapHomotopyCategory (𝟙 X) :=
    (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id X)).symm
  have hidY : SSet.mapHomotopyCategory (𝟙 Y) = 𝟭 Y.HomotopyCategory :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id Y)
  have h1 : 𝟭 X.HomotopyCategory = SSet.mapHomotopyCategory f ⋙ SSet.mapHomotopyCategory (inv f) :=
    hidX.trans ((congrArg SSet.mapHomotopyCategory (IsIso.hom_inv_id f).symm).trans
      (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f (inv f))))
  have h2 : SSet.mapHomotopyCategory (inv f) ⋙ SSet.mapHomotopyCategory f = 𝟭 Y.HomotopyCategory :=
    (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp (inv f) f)).symm.trans
      ((congrArg SSet.mapHomotopyCategory (IsIso.inv_hom_id f)).trans hidY)
  exact
    { functor := SSet.mapHomotopyCategory f
      inverse := SSet.mapHomotopyCategory (inv f)
      unitIso := eqToIso h1
      counitIso := eqToIso h2
      functor_unitIso_comp := fun A ↦ by
        simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_refl] }

/-- Failure of base change (HTT Counterexample 6.5.4.2) at one object. There is a hypercomplete
sheaf `G` on `Q × [0, 1]` with a universal morphism `v : G ⟶ ψ'_* E`, so that `E` is the inverse
image `ψ'^* G` of hypercomplete sheaves, such that the base change map `ψ^* π_* G ⟶ π'_* E` is not
an equivalence. The statement does not use the existence of `ψ'^*` on all objects. -/
theorem exists_hypercomplete_baseChange_not_isIso :
    ∃ (G : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
          SSet.{u + 1})).toSSet.HomotopyCategory)
      (E : (hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
          SSet.{u + 1})).toSSet.HomotopyCategory)
      (v : G ⟶ (SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}).obj E),
      (∀ H, Function.Bijective fun w : E ⟶ H ↦
        v ≫ (SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}).map w) ∧
      (∃ qL, Nonempty (qL ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeZeroIncl.{u})) ∧
      ∀ (qL) (adj : qL ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeZeroIncl.{u}),
        ¬ IsIso ((adj.homEquiv _ _).symm
          ((SSet.mapHomotopyCategory hypercompleteProperBaseChangeProj.{u}).map v ≫
            (strictSquareIso hypercompleteProperBaseChange_square.{u}).hom.app E)) := by
  let ShX := (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1})
  let ShI := (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} : SSet.{u + 1})
  let ShQ := (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1})
  let ShP := (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1})
  let iX := hypercompletionInclusion ShX
  let iI := hypercompletionInclusion ShI
  let iQ := hypercompletionInclusion ShQ
  let iP := hypercompletionInclusion ShP
  let G_hyp : (hypercompletion ShX).toSSet _⦋0⦌ :=
    ⟨counterexampleSheaf.{u}, mem_hypercompletion_counterexampleSheaf.{u}⟩
  -- Step 1: Show `q'L (G_hyp)` is final in `hShv(Q)^`, hence `π'_*^∧ (q'L (G_hyp))` is final in
  -- `hShv(*)`.
  obtain ⟨tX, htX⟩ := exists_isFinal_sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u})
    ⟨_, isFinal_onePointSpace⟩
  obtain ⟨fGRaw, h1G, h0G⟩ := htX.exists_hom counterexampleSheaf.{u}
  let fG : Edge counterexampleSheaf.{u} tX := Edge.mk fGRaw h1G h0G
  let j' := properBaseChangeFiberIncl.{u}
  have hj' : IsClosedEmbedding j' := isClosedEmbedding_properBaseChangeFiberIncl
  let L' := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces
    (show Function.Injective (uliftContinuousMap.{u, u + 1} j') from hj'.uliftMap.injective)
  have hAdj' : IsQuasicategoryLeftAdjoint L'
      (sheafDirectImage (uliftContinuousMap.{u, u + 1} j') spaces.{u}) :=
    sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      hj'.uliftMap
  obtain ⟨adj'_ord⟩ := hAdj'.nonempty_adjunction
  have hLex' : IsLeftExact L' :=
    isLeftExact_sheafInverseImage
      (show Function.Injective (uliftContinuousMap.{u, u + 1} j') from hj'.uliftMap.injective)
  let tQ : ShQ _⦋0⦌ := L'.app (op ⦋0⦌) tX
  have htQ : IsFinal ShQ tQ := hLex'.isFinal_image htX
  let tQ_hyp : (hypercompletion ShQ).toSSet _⦋0⦌ := ⟨tQ, mem_hypercompletion_of_isFinal htQ⟩
  have hconn : IsNConnective ⊤ (fG.map L') :=
    isNConnective_top_sheafInverseImage_counterexampleSheaf htX fG
  -- `mapHomotopyCategory iX` and `mapHomotopyCategory iQ` are fully faithful.
  obtain ⟨ffX0⟩ := (isFullyFaithful_fullSubcategory_ι (C := ShX)
    (fun x ↦ IsLocal (infinityConnectiveEdges ShX) (SSet.HomotopyCategory.objEquiv x))).ordinary
  obtain ⟨ffQ0⟩ := (isFullyFaithful_fullSubcategory_ι (C := ShQ)
    (fun x ↦ IsLocal (infinityConnectiveEdges ShQ) (SSet.HomotopyCategory.objEquiv x))).ordinary
  let ffX : (SSet.mapHomotopyCategory iX).FullyFaithful := ffX0
  let ffQ : (SSet.mapHomotopyCategory iQ).FullyFaithful := ffQ0
  -- Construct a natural equivalence `Hom_{hShv(Q)^}(q'L G_hyp, H) ≃ Hom_{hShv(Q)^}(tQ_hyp, H)`
  -- for every `H : (hypercompletion ShQ).toSSet.HomotopyCategory`.
  have hcomm_ψ' : hypercompleteProperBaseChangeFiberIncl.{u} ≫ iX =
      iQ ≫ sheafDirectImage (uliftContinuousMap.{u, u + 1} j') spaces.{u} :=
    SSet.Subcomplex.lift_ι _ _
  have hcomm_ψ'_ho :
      SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u} ⋙
        SSet.mapHomotopyCategory iX ≅
      SSet.mapHomotopyCategory iQ ⋙
        SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} j') spaces.{u}) :=
    strictSquareIso hcomm_ψ'
  let vOf (H : (hypercompletion ShQ).toSSet.HomotopyCategory) : (hypercompletion ShQ).toSSet _⦋0⦌ :=
    SSet.HomotopyCategory.objEquiv H
  have hH_eq (H : (hypercompletion ShQ).toSSet.HomotopyCategory) :
      (SSet.mapHomotopyCategory iQ).obj H = SSet.HomotopyCategory.mk (vOf H).1 := by
    have hmk : H = SSet.HomotopyCategory.mk (vOf H) :=
      (SSet.HomotopyCategory.objEquiv.symm_apply_apply H).symm
    rw [hmk]; rfl
  have hpre_iso (H : (hypercompletion ShQ).toSSet.HomotopyCategory) :
      IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge (fG.map L'))
        (SimplicialMap.homotopyEnrichmentVertex ShQ (vOf H).1)) := by
    have hloc : IsLocal (infinityConnectiveEdges ShQ) (vOf H).1 :=
      (mem_hypercompletion_vertex_iff (vOf H).1).1 (vOf H).2
    have h := hloc (SSet.yonedaEquiv.symm (fG.map L').edge)
      (isNConnective_mk'_yonedaEquiv_symm (fG.map L') hconn)
    rwa [isEquivalenceEdge_representedEdge_iff_isIso_homotopyHomPrecompose] at h
  let preIso (H : (hypercompletion ShQ).toSSet.HomotopyCategory) :
      (SSet.HomotopyCategory.mk tQ ⟶ (SSet.mapHomotopyCategory iQ).obj H) ≃
        (SSet.HomotopyCategory.mk (L'.app (op ⦋0⦌) counterexampleSheaf.{u}) ⟶
          (SSet.mapHomotopyCategory iQ).obj H) :=
    letI := hpre_iso H
    let hpre := homotopyHomPrecompose (homotopyEnrichmentEdge (fG.map L'))
      (SimplicialMap.homotopyEnrichmentVertex ShQ (vOf H).1)
    let eH : (𝟙_ SimplicialGeometricHomotopyCategory.{u + 1} ⟶ _) ≃
        (𝟙_ SimplicialGeometricHomotopyCategory.{u + 1} ⟶ _) :=
      ⟨(· ≫ hpre), (· ≫ inv hpre), fun p ↦ by simp, fun p ↦ by simp⟩
    (Iso.homCongr (Iso.refl _) (eqToIso (hH_eq H))).trans
      (((pointOrdinary tQ (vOf H).1).symm.trans (eH.trans
        (pointOrdinary (L'.app (op ⦋0⦌) counterexampleSheaf.{u}) (vOf H).1))).trans
        (Iso.homCongr (Iso.refl _) (eqToIso (hH_eq H).symm)))
  have hpreIso_apply (H : (hypercompletion ShQ).toSSet.HomotopyCategory)
      (g : SSet.HomotopyCategory.mk tQ ⟶ (SSet.mapHomotopyCategory iQ).obj H) :
      preIso H g = homMk (fG.map L') ≫ g := by
    simp only [preIso, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, eqToIso.hom,
      Category.id_comp]
    change (pointOrdinary (L'.app (op ⦋0⦌) counterexampleSheaf.{u}) (vOf H).1
        ((pointOrdinary tQ (vOf H).1).symm (g ≫ eqToHom (hH_eq H)) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge (fG.map L'))
            (SimplicialMap.homotopyEnrichmentVertex ShQ (vOf H).1))) ≫
        eqToHom (hH_eq H).symm = homMk (fG.map L') ≫ g
    rw [pointOrdinary_precompose, pointOrdinary_edge, Equiv.apply_symm_apply,
      Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  -- Step 3: Since `Shv([0, 1])^ = ⊤` and `Shv(*)^ = ⊤`, `iI` and `iP` are simplicial isomorphisms,
  -- so `qL` identifies with the ordinary pullback `L0 := sheafInverseImage ψ`!
  have hiI : IsIso iI := by
    change IsIso (SSet.Subcomplex.ι (hypercompletion ShI))
    rw [hypercompletion_sheavesOfSpace_interval_eq_top]
    exact inferInstanceAs (IsIso (SSet.Subcomplex.topIso ShI).hom)
  have hiP : IsIso iP := by
    change IsIso (SSet.Subcomplex.ι (hypercompletion ShP))
    rw [hypercompletion_sheavesOfSpace_point_eq_top]
    exact inferInstanceAs (IsIso (SSet.Subcomplex.topIso ShP).hom)
  let eqI : (hypercompletion ShI).toSSet.HomotopyCategory ≌ ShI.HomotopyCategory :=
    equivalenceOfIsIso iI
  let eqP : (hypercompletion ShP).toSSet.HomotopyCategory ≌ ShP.HomotopyCategory :=
    equivalenceOfIsIso iP
  let j0 := properBaseChangeZeroIncl.{u}
  have hj0 : IsClosedEmbedding j0 := isClosedEmbedding_properBaseChangeZeroIncl
  let L0 := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces
    (show Function.Injective (uliftContinuousMap.{u, u + 1} j0) from hj0.uliftMap.injective)
  have hAdj0 : IsQuasicategoryLeftAdjoint L0
      (sheafDirectImage (uliftContinuousMap.{u, u + 1} j0) spaces.{u}) :=
    sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      hj0.uliftMap
  obtain ⟨adj0_ord⟩ := hAdj0.nonempty_adjunction
  have hcomm_ψ : hypercompleteProperBaseChangeZeroIncl.{u} ≫ iI =
      iP ≫ sheafDirectImage (uliftContinuousMap.{u, u + 1} j0) spaces.{u} :=
    SSet.Subcomplex.lift_ι _ _
  have hcomm_ψ_ho :
      SSet.mapHomotopyCategory hypercompleteProperBaseChangeZeroIncl.{u} ⋙
        SSet.mapHomotopyCategory iI ≅
      SSet.mapHomotopyCategory iP ⋙
        SSet.mapHomotopyCategory
          (sheafDirectImage (uliftContinuousMap.{u, u + 1} j0) spaces.{u}) :=
    strictSquareIso hcomm_ψ
  have hψ_conj :
      eqP.inverse ⋙ SSet.mapHomotopyCategory hypercompleteProperBaseChangeZeroIncl.{u} ⋙
        eqI.functor ≅
      SSet.mapHomotopyCategory
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} j0) spaces.{u}) :=
    (Functor.isoWhiskerLeft eqP.inverse hcomm_ψ_ho) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eqP.counitIso _ ≪≫ Functor.leftUnitor _

  let hψ := hcomm_ψ'_ho
  let v0 := adj'_ord.homEquiv (SSet.HomotopyCategory.mk counterexampleSheaf.{u})
    (SSet.HomotopyCategory.mk tQ) (homMk (fG.map L'))
  let v : SSet.HomotopyCategory.mk G_hyp ⟶
      (SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}).obj
        (SSet.HomotopyCategory.mk tQ_hyp) :=
    ffX.preimage (X := SSet.HomotopyCategory.mk G_hyp)
      (Y := (SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}).obj
        (SSet.HomotopyCategory.mk tQ_hyp))
      (v0 ≫ hψ.inv.app (SSet.HomotopyCategory.mk tQ_hyp))
  have hv : (SSet.mapHomotopyCategory iX).map v =
      v0 ≫ hψ.inv.app (SSet.HomotopyCategory.mk tQ_hyp) := ffX.map_preimage _
  refine ⟨SSet.HomotopyCategory.mk G_hyp, SSet.HomotopyCategory.mk tQ_hyp, v, fun H ↦ ?_, ?_, ?_⟩
  · let e : (SSet.HomotopyCategory.mk tQ_hyp ⟶ H) ≃ (SSet.HomotopyCategory.mk G_hyp ⟶
        (SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}).obj H) :=
      (ffQ.homEquiv (X := SSet.HomotopyCategory.mk tQ_hyp) (Y := H)).trans
        ((preIso H).trans
          ((adj'_ord.homEquiv (SSet.HomotopyCategory.mk counterexampleSheaf.{u})
              ((SSet.mapHomotopyCategory iQ).obj H)).trans
            ((Iso.homCongr (Iso.refl _) (hψ.app H).symm).trans
              (ffX.homEquiv (X := SSet.HomotopyCategory.mk G_hyp)
                (Y := (SSet.mapHomotopyCategory
                  hypercompleteProperBaseChangeFiberIncl.{u}).obj H)).symm)))
    convert e.bijective using 1
    funext w
    apply ffX.map_injective
    have h1 : (SSet.mapHomotopyCategory iX).map (e w) =
        𝟙 _ ≫ (adj'_ord.homEquiv (SSet.HomotopyCategory.mk counterexampleSheaf.{u})
          ((SSet.mapHomotopyCategory iQ).obj H)
          (preIso H ((SSet.mapHomotopyCategory iQ).map w))) ≫ hψ.inv.app H :=
      ffX.map_preimage _
    refine Eq.trans ?_ h1.symm
    rw [Category.id_comp]
    refine Eq.trans ?_ (congrArg (fun z ↦ adj'_ord.homEquiv
      (SSet.HomotopyCategory.mk counterexampleSheaf.{u})
      ((SSet.mapHomotopyCategory iQ).obj H) z ≫ hψ.inv.app H)
      (hpreIso_apply H ((SSet.mapHomotopyCategory iQ).map w)).symm)
    refine ((SSet.mapHomotopyCategory iX).map_comp _ _).trans ?_
    refine (congrArg (· ≫ _) hv).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (v0 ≫ ·) (hψ.inv.naturality w).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ hψ.inv.app H) ?_)
    exact (adj'_ord.homEquiv_naturality_right
      (X := SSet.HomotopyCategory.mk counterexampleSheaf.{u}) (Y := SSet.HomotopyCategory.mk tQ)
      (homMk (fG.map L'))
      ((SSet.mapHomotopyCategory iQ).map w)).symm

  · let β : SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} j0)
      spaces.{u}) ≅
        eqP.inverse ⋙ SSet.mapHomotopyCategory hypercompleteProperBaseChangeZeroIncl.{u} ⋙
          eqI.functor := hψ_conj.symm
    let γ : (eqP.functor ⋙ SSet.mapHomotopyCategory
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} j0) spaces.{u})) ⋙ eqI.inverse ≅
        SSet.mapHomotopyCategory hypercompleteProperBaseChangeZeroIncl.{u} :=
      Functor.isoWhiskerRight hcomm_ψ_ho.symm eqI.inverse ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ eqI.unitIso.symm ≪≫ Functor.rightUnitor _
    exact ⟨_, ⟨(eqI.toAdjunction.comp (adj0_ord.comp eqP.symm.toAdjunction)).ofNatIsoRight γ⟩⟩
  · intro qL adj hIso
    have hcomm_π' : hypercompleteProperBaseChangeFiberProj.{u} ≫ iP =
        iQ ≫ sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})
          spaces.{u} :=
      SSet.Subcomplex.lift_ι _ _
    have hcomm_π'_ho :
        SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberProj.{u} ⋙
          SSet.mapHomotopyCategory iP ≅
        SSet.mapHomotopyCategory iQ ⋙
          SSet.mapHomotopyCategory
            (sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})
              spaces.{u}) :=
      strictSquareIso hcomm_π'
    let tP : ShP _⦋0⦌ :=
      (sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})
        spaces.{u}).app
        (op ⦋0⦌) tQ
    have htP : IsFinal ShP tP := by
      refine (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ tP).2 fun V ↦ ?_
      rw [sheafEvaluation_app_vertex]
      change IsFinal spaces.{u} (sheafValue tP V)
      rw [sheafValue_sheafDirectImage]
      have h := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ tQ).1 htQ
        (preimageOpens (uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u}) V)
      rwa [sheafEvaluation_app_vertex] at h
    let eRHS : (SSet.mapHomotopyCategory iP).obj
          ((SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberProj.{u}).obj
            (SSet.HomotopyCategory.mk tQ_hyp)) ≅ SSet.HomotopyCategory.mk tP :=
      hcomm_π'_ho.app (SSet.HomotopyCategory.mk tQ_hyp)

    let adj_qL_ord : (eqI.inverse ⋙ qL ⋙ eqP.functor) ⊣
        SSet.mapHomotopyCategory
          (sheafDirectImage (uliftContinuousMap.{u, u + 1} j0) spaces.{u}) :=
      ((eqI.symm.toAdjunction.comp (adj.comp eqP.toAdjunction)).ofNatIsoRight hψ_conj)
    let eAdj : (eqI.inverse ⋙ qL ⋙ eqP.functor) ≅ SSet.mapHomotopyCategory L0 :=
      adj_qL_ord.leftAdjointUniq adj0_ord
    -- Step 4: Combine with `pushPullTransform adj adj'` at `G_hyp` to get `L0 (π_* G) ≅ tP`,
    -- contradicting `not_isFinal_sheafInverseImage_zero_pushforward`!
    have hcomm_π : hypercompleteProperBaseChangeProj.{u} ≫ iI =
        iX ≫ sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u} :=
      SSet.Subcomplex.lift_ι _ _
    have hcomm_π_ho :
        SSet.mapHomotopyCategory hypercompleteProperBaseChangeProj.{u} ⋙
          SSet.mapHomotopyCategory iI ≅
        SSet.mapHomotopyCategory iX ⋙
          SSet.mapHomotopyCategory
            (sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u})
              :=
      strictSquareIso hcomm_π
    let pG_hyp := (SSet.mapHomotopyCategory hypercompleteProperBaseChangeProj.{u}).obj
      (SSet.HomotopyCategory.mk G_hyp)
    let pG := (sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u})
      spaces.{u}).app
      (op ⦋0⦌) counterexampleSheaf.{u}
    let eLHS1 : SSet.HomotopyCategory.mk (L0.app (op ⦋0⦌) pG) ≅
        (SSet.mapHomotopyCategory iP).obj (qL.obj pG_hyp) :=
      (eAdj.app (SSet.HomotopyCategory.mk pG)).symm ≪≫
        (qL ⋙ eqP.functor).mapIso
          ((eqI.inverse.mapIso (hcomm_π_ho.app (SSet.HomotopyCategory.mk G_hyp)).symm) ≪≫
            (eqI.unitIso.app pG_hyp).symm)
    let eMate := (SSet.mapHomotopyCategory iP).mapIso (@asIso _ _ _ _ _ hIso)
    exact not_isFinal_sheafInverseImage_zero_pushforward.{u}
      (isFinal_of_homotopyIso htP (eLHS1 ≪≫ eMate ≪≫ eRHS))

/-- Let `v : G ⟶ q'(E)` exhibit `E` as the value at `G` of a left adjoint of `q'`. If the base
change
map of a square is an equivalence, then so is the map `qL (p G) ⟶ p' E` induced by `v`. -/
private theorem isIso_homEquiv_symm_of_isIso_pushPullTransform {C' D' C D : Type*} [Category C']
    [Category D'] [Category C] [Category D] {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q') (η : q' ⋙ p ⟶ p' ⋙ q)
    {G : D'} {E : C'} (v : G ⟶ q'.obj E)
    (hv : ∀ H, Function.Bijective fun w : E ⟶ H ↦ v ≫ q'.map w)
    (h : IsIso (pushPullTransform adj adj' η)) :
    IsIso ((adj.homEquiv (p.obj G) (p'.obj E)).symm (p.map v ≫ η.app E)) := by
  let e : q'L.obj G ⟶ E := (adj'.homEquiv G E).symm v
  have he : adj'.unit.app G ≫ q'.map e = v :=
    (adj'.homEquiv_unit G E e).symm.trans (Equiv.apply_symm_apply (adj'.homEquiv G E) v)
  have : IsIso e := (isIso_iff_coyoneda_map_bijective e).2 fun H ↦ by
    refine (Function.Bijective.of_comp_iff' (adj'.homEquiv G H).bijective _).1 ?_
    convert hv H using 1
    funext w
    exact (adj'.homEquiv_naturality_right e w).trans
      (congrArg (· ≫ q'.map w) (Equiv.apply_symm_apply _ v))
  have key : (adj.homEquiv (p.obj G) (p'.obj E)).symm (p.map v ≫ η.app E) =
      (pushPullTransform adj adj' η).app G ≫ p'.map e := by
    rw [Equiv.symm_apply_eq]
    refine Eq.symm ((adj.homEquiv_naturality_right _ _).trans ?_)
    refine (congrArg (· ≫ q.map (p'.map e)) (adj_homEquiv_pushPullTransform adj adj' η G)).trans ?_
    have hn : p.map (q'.map e) ≫ η.app E = η.app (q'L.obj G) ≫ q.map (p'.map e) :=
      η.naturality e
    rw [Category.assoc, ← hn, ← Category.assoc, ← p.map_comp, he]
  rw [key]
  infer_instance

/-- **Failure of proper base change for hypercomplete sheaves**, the assertion behind HTT
Counterexample 6.5.4.2. The base change map `ψ^* π_* ⟶ π'_* ψ'^*` of hypercomplete sheaves of spaces
is not an equivalence, for all choices of left adjoints `ψ^*` of `ψ_*^∧` and `ψ'^*` of `ψ'_*^∧`.
Here `ψ` is the inclusion of the point `0` into `[0, 1]` and `π` is the projection
`Q × [0, 1] ⟶ [0, 1]`. The left adjoints exist by
`exists_inverseImage_hypercompleteProperBaseChangeZeroIncl` and
`exists_inverseImage_hypercompleteProperBaseChangeFiberIncl`. -/
theorem not_isIso_pushPullTransform_hypercompleteProperBaseChange {qL} {q'L}
    (adj : qL ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeZeroIncl.{u})
    (adj' : q'L ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}) :
    ¬ IsIso (pushPullTransform adj adj'
      (strictSquareIso hypercompleteProperBaseChange_square.{u}).hom) := fun h ↦ by
  obtain ⟨G, E, v, hv, -, hmate⟩ := exists_hypercomplete_baseChange_not_isIso.{u}
  exact hmate qL adj (isIso_homEquiv_symm_of_isIso_pushPullTransform adj adj' _ v hv h)

/-- The square of direct images on hypercomplete sheaves is **not** left adjointable. The left
adjoints exist (`exists_inverseImage_hypercompleteProperBaseChangeZeroIncl`,
`exists_inverseImage_hypercompleteProperBaseChangeFiberIncl`), so this says that the base change map
is not an equivalence. -/
theorem not_isLeftAdjointableSquare_hypercompletion_sheafDirectImage :
    ¬ IsLeftAdjointableSquare (strictSquareIso hypercompleteProperBaseChange_square.{u}) := by
  rintro ⟨qL, q'L, adj, adj', hIso⟩
  exact not_isIso_pushPullTransform_hypercompleteProperBaseChange adj adj' hIso

/-- The ∞-topos `Shv(Q)` of sheaves of spaces on the Hilbert cube `Q = [0, 1]^ℕ` is not
hypercomplete. This is a consequence of the construction for HTT Counterexample 6.5.4.2; it is not
part of the printed statement. -/
theorem hypercompletion_sheavesOfSpace_hilbertCube_ne_top :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1}) ≠ ⊤
      := by
  intro htop
  obtain ⟨tX, htX⟩ := exists_isFinal_sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u})
    ⟨_, isFinal_onePointSpace⟩
  obtain ⟨fGRaw, h1G, h0G⟩ := htX.exists_hom counterexampleSheaf.{u}
  let fG : Edge counterexampleSheaf.{u} tX := Edge.mk fGRaw h1G h0G
  let j' := properBaseChangeFiberIncl.{u}
  have hj' : IsClosedEmbedding j' := isClosedEmbedding_properBaseChangeFiberIncl
  let L' := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces
    (show Function.Injective (uliftContinuousMap.{u, u + 1} j') from hj'.uliftMap.injective)
  have hconn : IsNConnective ⊤ (fG.map L') :=
    isNConnective_top_sheafInverseImage_counterexampleSheaf htX fG
  have hequiv : IsEquivalenceEdge (SSet.yonedaEquiv.symm (fG.map L').edge) :=
    (hypercompletion_eq_top_iff.1 htop) (SSet.yonedaEquiv.symm (fG.map L').edge)
      (isNConnective_mk'_yonedaEquiv_symm (fG.map L') hconn)
  -- Hence `L' G ≅ L' tX` is final in `Shv(ULift Q)`.
  have hLex' : IsLeftExact L' :=
    isLeftExact_sheafInverseImage
      (show Function.Injective (uliftContinuousMap.{u, u + 1} j') from hj'.uliftMap.injective)
  have htQ : IsFinal (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1})
      (L'.app (op ⦋0⦌) tX) := hLex'.isFinal_image htX
  have hfin_L'G : IsFinal (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
    SSet.{u + 1})
      (L'.app (op ⦋0⦌) counterexampleSheaf.{u}) :=
    (isFinal_iff_isIso_homMk_of_isFinal htQ (fG.map L')).2
      (isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _) hequiv)
  -- By non-hypercomplete proper base change
  -- (`isLeftAdjointableSquare_nonHypercomplete_properBaseChange`),
  -- `ψ^* (π_* G) ≅ π'_* (ψ'^* G)` in `hShv(ULift *)`, and `π'_* (ψ'^* G)` is final!
  have hPB := isLeftAdjointableSquare_nonHypercomplete_properBaseChange.{u}
  let j0 := properBaseChangeZeroIncl.{u}
  have hj0 : IsClosedEmbedding j0 := isClosedEmbedding_properBaseChangeZeroIncl
  let L0 := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces
    (show Function.Injective (uliftContinuousMap.{u, u + 1} j0) from hj0.uliftMap.injective)
  have hAdj0 : IsQuasicategoryLeftAdjoint L0
      (sheafDirectImage (uliftContinuousMap.{u, u + 1} j0) spaces.{u}) :=
    sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      hj0.uliftMap
  have hAdj' : IsQuasicategoryLeftAdjoint L'
      (sheafDirectImage (uliftContinuousMap.{u, u + 1} j') spaces.{u}) :=
    sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      hj'.uliftMap
  obtain ⟨adj0_ord⟩ := hAdj0.nonempty_adjunction
  obtain ⟨adj'_ord⟩ := hAdj'.nonempty_adjunction
  rw [IsLeftAdjointableSquare, isLeftAdjointable_iff_isIso_pushPullTransform
    adj0_ord adj'_ord] at hPB
  let γ := (asIso (pushPullTransform adj0_ord adj'_ord
    (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u})
      (i := uliftContinuousMap.{u, u + 1} j0)
      (p' := uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})
      (i' := uliftContinuousMap.{u, u + 1} j')
      spaces.{u} (fun _ ↦ rfl))).hom)).app
      (SSet.HomotopyCategory.mk counterexampleSheaf.{u})
  have hfin_pi' : IsFinal (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1})
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})
        spaces.{u}).app
        (op ⦋0⦌) (L'.app (op ⦋0⦌) counterexampleSheaf.{u})) := by
    refine (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ _).2 fun V ↦ ?_
    rw [sheafEvaluation_app_vertex]
    change IsFinal spaces.{u} (sheafValue _ V)
    rw [sheafValue_sheafDirectImage]
    have h := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ _).1 hfin_L'G
      (preimageOpens (uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u}) V)
    rwa [sheafEvaluation_app_vertex] at h
  exact not_isFinal_sheafInverseImage_zero_pushforward.{u} (isFinal_of_homotopyIso hfin_pi' γ)

end Counterexample

end

end HigherToposTheory
