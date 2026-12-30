module

import HigherToposTheory.Chapter7.GerbeObstructionConstruction
import HigherToposTheory.Chapter7.ClassicalSheafCohomologyComplete
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim
import HigherToposTheory.Chapter6.EtalePropositionComplete
import HigherToposTheory.Chapter6.TruncationConnectivityDescent
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import Mathlib.Data.ZMod.Basic
import all Examples.GerbesCohomologicalDimension
import all Examples.EilenbergMacLaneObjects
import all Examples.SpacesEffectiveEpimorphisms
import all Examples.ConnectiveMorphisms

/-!
# Unconditional gerbe obstruction classes and HTT Theorem 7.2.2.29

Exercises the unconditional public theorems of
`HigherToposTheory.Chapter7.GerbeObstructionConstruction` on non-trivial Book `∞`-topoi and
non-final gerbes, including both vanishing and **nonvanishing** obstruction classes:

1. **Non-final `2`-gerbe `K(ℤ/2, 2)` in `spaces.{0}` (vanishing obstruction / section exists)**:
   - `isInfinityTopos_spaces.gerbeObstructionClasses isFinal_pt` directly produces a degree-`3`
     Eilenberg–MacLane object `p` and global section `c` classifying global sections of `xK2`
     without any ad-hoc `GerbeObstructionClasses` hypothesis.
   - `isInfinityTopos_spaces.hasCohomologicalDimensionLE_iff_hasTruncatedConnectiveGlobalSections_unconditional`
     (unconditional HTT Theorem 7.2.2.29 for `n = 2`) deduces a global section of `xK2`.
   - `isInfinityTopos_spaces.hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE_unconditional`
     gives the unconditional Corollary 7.2.2.30 equivalence for `n = 2`.
2. **Nonvanishing obstruction class — zero-point `2`-gerbe in `spaces.{0}_{/K(ℤ/2, 3)}`**:
   - In the slice `∞`-topos `spaces.{0}_{/K(ℤ/2, 3)}` over `K(ℤ/2, 3) := emKanSpace (ZMod 2) 3`,
     the zero-point object `zeroPointOverK3 := overcategoryVertex (spacesEdgeOfHom (emKanBasepoint (ZMod 2) 3))`
     is a `2`-gerbe (`isGerbe_two_zeroPointOverK3`, the universal `2`-gerbe classified by the
     identity on `K(ℤ/2, 3)`).
   - A global section of `zeroPointOverK3` in the slice would make `K(ℤ/2, 3)` final in
     `spaces.{0}`, contradicting `π₃(K(ℤ/2, 3), 0) ≃* Multiplicative (ZMod 2)`
     (`not_isFinal_xK3`, `not_nonempty_globalSection_zeroPointOverK3`).
   - Applying `gerbeObstructionClasses` on `spaces.{0}_{/K(ℤ/2, 3)}` to `zeroPointOverK3` returns a
     degree-`3` Eilenberg–MacLane object `p` and a **nonvanishing** obstruction class `c` that does
     not factor through `p` (`nonvanishing_obstructionClass_zeroPointOverK3`).
   - Consequently, `¬ HasTruncatedConnectiveGlobalSections _ _ 2` and (via unconditional HTT
     Theorem 7.2.2.29) `¬ HasCohomologicalDimensionLE _ _ 2` on `spaces.{0}_{/K(ℤ/2, 3)}`
     (`not_hasCohomologicalDimensionLE_two_sliceOverK3`).
3. **Non-trivial slice `∞`-topos `spaces.{0}_{/K(ℤ/2, 2)}` over the non-final base `xK2`**:
   - Applies `gerbeObstructionClasses` and unconditional HTT Theorem 7.2.2.29 to the slice
     `∞`-topos `simplicialOvercategory (SSet.const xK2)` with final object
     `overcategoryVertex (Edge.id xK2)`.
4. **Negative controls**:
   - `¬ IsFinal spaces.{0} xK2`, `¬ IsFinal spaces.{0} xB2`, and `¬ IsFinal spaces.{0} xK3` confirm
     that `K(ℤ/2, 2)`, `B(ℤ/2)`, and `K(ℤ/2, 3)` are all genuinely non-final.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge
  exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open HigherToposTheory.ClassicalSheafCohomologyComplete
  (doldKanSSet emKanBasepoint emKanSpace emKanSpaceHomotopyGroupMulEquiv
    isEilenbergMacLaneObject_emKanSpace kanComplex_doldKanSSet singleChainObj)
open HigherToposTheory.GerbeCohomologyClassification
  (isRelativeNGerbe_of_isEilenbergMacLaneObject)
open HigherToposTheory.HomotopyVsCohomologicalDim
  (HasTruncatedConnectiveGlobalSections HasEilenbergMacLaneCohomologicalDimLE)
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
  (IsGerbe isGerbe_overcategoryVertex_iff nonempty_edge_overcategoryVertex_iff_section)
open HigherToposTheory.Examples.GerbesCohomologicalDimension
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms (spacesAmbient)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.GerbeObstructionConstruction

noncomputable section

attribute [local instance] LeanFormalizations.Quasicategories.kanComplex_standardPoint

/-- Unconditional `GerbeObstructionClasses` in `spaces.{0}` applied to the non-final `2`-gerbe
`K(ℤ/2, 2)` yields a degree-`3` Eilenberg–MacLane object `p` and obstruction class `c`
characterizing global sections of `K(ℤ/2, 2)`. -/
theorem obstructionClass_xK2 :
    letI := spacesAmbient.quasicategory
    ∃ (p : ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) _⦋0⦌)
      (c : HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶
        HomotopyCategory.mk ((arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) p)),
      IsEilenbergMacLaneObject 3 p ∧
        (Nonempty (HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶
          HomotopyCategory.mk xK2) ↔
          ∃ e : HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶
              HomotopyCategory.mk ((arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) p),
            c = e ≫ homMk (evaluatedEdge p)) :=
  isInfinityTopos_spaces.gerbeObstructionClasses isFinal_pt 2 le_rfl xK2 isGerbe_two_xK2

/-- Unconditional HTT Theorem 7.2.2.29 (`n = 2`) on `spaces.{0}` yields a global section of the
non-final `2`-gerbe `K(ℤ/2, 2)` directly from `hasCohomologicalDimensionLE_spaces 2`, with no
`GerbeObstructionClasses` hypothesis. -/
theorem nonempty_globalSection_xK2_unconditional :
    Nonempty (Edge (spaces.ofKan (KanCat.of pt)) xK2) :=
  (isInfinityTopos_spaces.hasCohomologicalDimensionLE_iff_hasTruncatedConnectiveGlobalSections_unconditional
    isFinal_pt le_rfl).1 (hasCohomologicalDimensionLE_spaces 2)
    xK2 isGerbe_two_xK2.2 ⟨_, isGerbe_two_xK2.1⟩

/-- Unconditional HTT Corollary 7.2.2.30 converse on `spaces.{0}` for `n = 2`. -/
example : HasHomotopyDimensionLE spaces.{0} (spaces.ofKan (KanCat.of pt)) (2 : ℕ) ↔
    HasEilenbergMacLaneCohomologicalDimLE spaces.{0} (spaces.ofKan (KanCat.of pt)) (2 : ℕ) :=
  isInfinityTopos_spaces.hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE_unconditional
    isFinal_pt le_rfl ⟨0, hasHomotopyDimensionLE_zero_spaces isFinal_pt⟩

/-- Non-trivial slice `∞`-topos over the non-final `2`-gerbe `K(ℤ/2, 2)`: unconditional
`GerbeObstructionClasses` and HTT Theorem 7.2.2.29 (`n = 2`) hold on `spaces.{0}_{/K(ℤ/2, 2)}`. -/
theorem slice_xK2_gerbeObstruction_and_theorem72229 :
    let Y := simplicialOvercategory (SSet.const xK2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
    let tY : Y _⦋0⦌ := overcategoryVertex (Edge.id xK2)
    GerbeObstructionClasses Y tY ∧
      (HasCohomologicalDimensionLE Y tY 2 ↔ HasTruncatedConnectiveGlobalSections Y tY 2) := by
  have := spacesAmbient.quasicategory
  have hY := isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces xK2
  have htY := isFinal_overcategoryVertex_id xK2
  exact ⟨hY.gerbeObstructionClasses htY,
    hY.hasCohomologicalDimensionLE_iff_hasTruncatedConnectiveGlobalSections_unconditional htY le_rfl⟩

/-- Negative controls: `K(ℤ/2, 2)` (the `2`-gerbe and slice base above) and `B(ℤ/2)` (a
`1`-gerbe) are genuinely non-final, while `K(ℤ/2, 2)` admits an unconditional global section via
Theorem 7.2.2.29. -/
example : ¬ IsFinal spaces.{0} xK2 ∧ ¬ IsFinal spaces.{0} xB2 ∧
    IsGerbe 2 xK2 ∧ Nonempty (Edge (spaces.ofKan (KanCat.of pt)) xK2) :=
  ⟨not_isFinal_xK2, not_isFinal_xB2, isGerbe_two_xK2, nonempty_globalSection_xK2_unconditional⟩

/-! ### Nonvanishing obstruction class: zero-point `2`-gerbe over `K(ℤ/2, 3)` -/

/-- `K(ℤ/2, 3)` as an object of `spaces.{0}`, built via Dold–Kan (`emKanSpace`). -/
abbrev xK3 : spaces.{0} _⦋0⦌ := spaces.ofKan (emKanSpace (AddCommGrpCat.of (ZMod 2)) 3)

/-- The canonical zero-point morphism `* ⟶ K(ℤ/2, 3)` as an edge in `spaces.{0}`. -/
abbrev zeroPointEdgeK3 : Edge (spaces.ofKan onePointSpace.{0}) xK3 :=
  spacesEdgeOfHom (emKanBasepoint (AddCommGrpCat.of (ZMod 2)) 3)

/-- The slice `∞`-topos `spaces.{0}_{/K(ℤ/2, 3)}`. -/
abbrev sliceOverK3 : SSet.{1} :=
  simplicialOvercategory (SSet.const xK3 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})

/-- The zero-point object `(* ⟶ K(ℤ/2, 3))` in the slice `∞`-topos `spaces.{0}_{/K(ℤ/2, 3)}`. -/
abbrev zeroPointOverK3 : sliceOverK3 _⦋0⦌ :=
  overcategoryVertex zeroPointEdgeK3

/-- In `spaces.{0}_{/K(ℤ/2, 3)}`, the zero-point object `* ⟶ K(ℤ/2, 3)` is a `2`-gerbe (the
universal `2`-gerbe classified by the identity on `K(ℤ/2, 3)`). -/
theorem isGerbe_two_zeroPointOverK3 :
    letI := quasicategory_simplicialOvercategory (SSet.const xK3 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
    IsGerbe 2 zeroPointOverK3 := by
  have := spacesAmbient.quasicategory
  have hEM3 : IsEilenbergMacLaneObject 3 (arrowVertexOfEdge zeroPointEdgeK3) :=
    isEilenbergMacLaneObject_emKanSpace (AddCommGrpCat.of (ZMod 2)) 3
  have hRel := isRelativeNGerbe_of_isEilenbergMacLaneObject isInfinityTopos_spaces 2
    zeroPointEdgeK3 hEM3
  have hedge : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm zeroPointEdgeK3.edge))).edge =
      zeroPointEdgeK3.edge := SSet.yonedaEquiv.apply_symm_apply _
  exact (isGerbe_overcategoryVertex_iff isInfinityTopos_spaces zeroPointEdgeK3 2).2
    ⟨(isTruncatedMorphism_iff_of_edge_eq hedge).1 hRel.2,
     (isNConnective_iff_of_edge_eq hedge _).1 hRel.1⟩

/-- `K(ℤ/2, 3)` is not final in `spaces.{0}`: finality would make `K(ℤ/2, 3) ⟶ Δ[0]` a trivial
Kan fibration, forcing `π₃(K(ℤ/2, 3), 0)` to be subsingleton, contradicting
`π₃(K(ℤ/2, 3), 0) ≃* Multiplicative (ZMod 2)`. -/
theorem not_isFinal_xK3 : ¬ IsFinal spaces.{0} xK3 := by
  intro hfin
  let M : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)
  let _ : (doldKanSSet (singleChainObj M 3)).KanComplex := kanComplex_doldKanSSet _
  have htrunc : IsHomotopyTruncated (-2 : ℤ) (emKanSpace M 3).obj :=
    (isTruncatedObject_spaces_iff (-2) _).1 ((isTruncatedObject_neg_two_iff_isFinal _).2 hfin)
  let q : (emKanSpace M 3).obj ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from _
  have htriv : trivialKanFibrations q := (trivialKanFibrations_iff q).2 fun m ↦
    ⟨fun {a b} _ ↦ by
      obtain ⟨l, hl⟩ := (isHomotopyTruncated_iff_exists_simplex_extension (-2 : ℤ)).1 htrunc m
        (by omega) a
      exact ⟨⟨⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩⟩
  let x₀ : (doldKanSSet (singleChainObj M 3)) _⦋0⦌ := 0
  have hbij := SimplicialHomotopyGroup.map_bijective_of_trivialKanFibrations (n := 2) htriv
    (q.app (op ⦋0⦌) x₀) rfl
  have hsubPt : Subsingleton (SimplicialHomotopyGroup (Δ[0] : SSet.{0}) 3 (q.app (op ⦋0⦌) x₀)) := by
    refine ⟨fun a b ↦ ?_⟩
    induction a using SimplicialHomotopyGroup.induction_on with | h p₁ =>
    induction b using SimplicialHomotopyGroup.induction_on with | h p₂ =>
    congr 1
    ext1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hsub : Subsingleton (SimplicialHomotopyGroup (emKanSpace M 3).obj 3 x₀) :=
    hbij.1.subsingleton
  have hnontriv : Nontrivial (SimplicialHomotopyGroup (emKanSpace M 3).obj 3 x₀) :=
    (emKanSpaceHomotopyGroupMulEquiv M 2).symm.injective.nontrivial
  obtain ⟨a, b, hab⟩ := hnontriv
  exact hab (Subsingleton.elim a b)

/-- The zero-point `2`-gerbe in `spaces.{0}_{/K(ℤ/2, 3)}` admits no global section: a section of
`* ⟶ K(ℤ/2, 3)` in `h(spaces.{0})` would make `K(ℤ/2, 3)` isomorphic to `*`, hence final,
contradicting `not_isFinal_xK3`. -/
theorem not_nonempty_globalSection_zeroPointOverK3 :
    letI := quasicategory_simplicialOvercategory (SSet.const xK3 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
    ¬ Nonempty (HomotopyCategory.mk (overcategoryVertex (Edge.id xK3)) ⟶
      HomotopyCategory.mk zeroPointOverK3) := by
  have := spacesAmbient.quasicategory
  have := quasicategory_simplicialOvercategory (SSet.const xK3 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
  rintro ⟨φ⟩
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨s, hs⟩ := (nonempty_edge_overcategoryVertex_iff_section zeroPointEdgeK3).1 ⟨e⟩
  obtain ⟨h₀⟩ := isTerminal_mk isFinal_onePointSpace
  let iso : HomotopyCategory.mk xK3 ≅ HomotopyCategory.mk (spaces.ofKan onePointSpace.{0}) :=
    ⟨s, homMk zeroPointEdgeK3, hs, h₀.hom_ext _ _⟩
  exact not_isFinal_xK3 ((SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso iso).2
      ((SimplicialMap.isHFinal_iff_isFinal _).2 isFinal_onePointSpace)))

/-- **Nonvanishing obstruction class witness.** Applying the unconditional `gerbeObstructionClasses`
construction on `spaces.{0}_{/K(ℤ/2, 3)}` to the zero-point `2`-gerbe `zeroPointOverK3` yields a
degree-`3` Eilenberg–MacLane object `p` and an obstruction class `c` that genuinely does **not**
factor through the basepoint `p`. -/
theorem nonvanishing_obstructionClass_zeroPointOverK3 :
    letI := quasicategory_simplicialOvercategory (SSet.const xK3 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
    ∃ (p : ((ihom (Δ[1] : SSet.{1})).obj sliceOverK3) _⦋0⦌)
      (c : HomotopyCategory.mk (overcategoryVertex (Edge.id xK3)) ⟶
        HomotopyCategory.mk ((arrowEndpoint sliceOverK3 1).app (op ⦋0⦌) p)),
      IsEilenbergMacLaneObject 3 p ∧
        (Nonempty (HomotopyCategory.mk (overcategoryVertex (Edge.id xK3)) ⟶
          HomotopyCategory.mk zeroPointOverK3) ↔
          ∃ e : HomotopyCategory.mk (overcategoryVertex (Edge.id xK3)) ⟶
              HomotopyCategory.mk ((arrowEndpoint sliceOverK3 0).app (op ⦋0⦌) p),
            c = e ≫ homMk (evaluatedEdge p)) ∧
        ¬ ∃ e : HomotopyCategory.mk (overcategoryVertex (Edge.id xK3)) ⟶
            HomotopyCategory.mk ((arrowEndpoint sliceOverK3 0).app (op ⦋0⦌) p),
          c = e ≫ homMk (evaluatedEdge p) := by
  have := spacesAmbient.quasicategory
  have hY := isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces xK3
  have htY := isFinal_overcategoryVertex_id xK3
  obtain ⟨p, c, hp, hiff⟩ :=
    hY.gerbeObstructionClasses htY 2 le_rfl zeroPointOverK3 isGerbe_two_zeroPointOverK3
  exact ⟨p, c, hp, hiff, fun hfac ↦ not_nonempty_globalSection_zeroPointOverK3 (hiff.2 hfac)⟩

/-- Discriminating negative witness for unconditional HTT Theorem 7.2.2.29: the slice `∞`-topos
`spaces.{0}_{/K(ℤ/2, 3)}` has neither the `2`-connective truncated global-section property nor
cohomological dimension `≤ 2`. -/
theorem not_hasCohomologicalDimensionLE_two_sliceOverK3 :
    let tY : sliceOverK3 _⦋0⦌ := overcategoryVertex (Edge.id xK3)
    ¬ HasTruncatedConnectiveGlobalSections sliceOverK3 tY 2 ∧
      ¬ HasCohomologicalDimensionLE sliceOverK3 tY 2 := by
  have := spacesAmbient.quasicategory
  have := quasicategory_simplicialOvercategory (SSet.const xK3 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
  have hY := isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces xK3
  have htY := isFinal_overcategoryVertex_id xK3
  have hNoSec : ¬ HasTruncatedConnectiveGlobalSections sliceOverK3
      (overcategoryVertex (Edge.id xK3)) 2 := by
    intro h
    obtain ⟨e⟩ := h zeroPointOverK3 isGerbe_two_zeroPointOverK3.2 ⟨2, isGerbe_two_zeroPointOverK3.1⟩
    exact not_nonempty_globalSection_zeroPointOverK3 ⟨homMk e⟩
  exact ⟨hNoSec, fun hCD ↦
    hNoSec ((hY.hasCohomologicalDimensionLE_iff_hasTruncatedConnectiveGlobalSections_unconditional
      htY le_rfl).1 hCD)⟩

end

end HigherToposTheory.Examples.GerbeObstructionConstruction
