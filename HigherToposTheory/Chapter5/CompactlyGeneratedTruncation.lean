module

public import HigherToposTheory.Chapter5.AdjointKappaContinuity
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.CompactObjectRetracts
public import HigherToposTheory.Chapter5.PresentableTruncationPresentability
public import HigherToposTheory.Chapter5.TruncatedObjects
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.Order.Closure

import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.MappingSpaces
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.IndNCategories
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.TruncationReflection
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Truncations of κ-compactly generated ∞-categories (corrected HTT Corollary 5.5.7.4)

Formalization of the corrected form of
[HTT Corollary 5.5.7.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=520)
(April 9, 2017 edition, printed p. 502, PDF p. 520), addressing Hub source erratum
[#3300](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3300).

## Source erratum (#3300) and attribution

In the printed text of HTT Corollary 5.5.7.4, clauses (3) and (5) write unqualified "compact"
(`ω`-compact in HTT Definition 5.3.4.5) instead of `κ`-compact, while the printed proof deduces
(2)–(5) from (1) via Corollary 5.5.7.3 (itself corrected to `κ`-compact in
[#3298](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3298)).

- **Counterexamples at `κ = ℵ₁`, `n = -1`**: discovered and documented by `@ochachacha` in
  [Hub #3300](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3300)
  (using two infinitary algebraic theories on sorts `X₀, X₁, …, Y`).
- **Stronger ordinary-category obstructions and compact-support characterizations**:
  formulated and checked by `@Yonoha` in
  [Hub #3300#issuecomment-7940611811](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3300#issuecomment-7940611811)
  (Clause (5): for every finite `S ⊆ ℕ` and `y : Bool`, the subterminal algebra `D_(S, y)` is a
  retract of the support reflection of an ordinary `ω`-compact ambient algebra iff `y = false`) and
  [Hub #3300#issuecomment-7943207481](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3300#issuecomment-7943207481)
  (Clause (3): in the closure lattice of subterminal supports of the involution-and-mark theory, a
  closed support is compact iff `Y` is absent and its `X`-support is finite, while the fixed-point
  singleton probe is `ω`-compact in the ambient category and has non-compact support `{Y}`).

## Main results

### Part I: Compact-object truncation detection and Clause (1) (arbitrary universes)
- `IsColimitDiagram.isHomotopyTruncated_rightMappingSpace`: if `c : K▹ ⟶ C` is a colimit cone and
  `Hom^R_C(c(k), y)` is `n`-truncated for every vertex `k ∈ K`, then `Hom^R_C(colimitConeApex c, y)`
  is `n`-truncated.
- `IsKappaAccessibleQuasicategory.isTruncatedObject_iff_forall_isKappaCompactObject`: in a
  `κ`-accessible quasicategory `C`, an object `c` is `n`-truncated iff `Hom^R_C(d, c)` is
  `n`-truncated for every `κ`-compact object `d`.
- `IsKappaAccessibleQuasicategory.isTruncatedObject_colimitConeApex_of_isKappaFiltered`,
  `IsKappaAccessibleQuasicategory.hasSmallKappaFilteredColimits_truncatedObjects`,
  `IsKappaAccessibleQuasicategory.isSmallKappaContinuous_truncatedObjects_ι`: **Clause (1)** —
  `τ≤n C` is stable under small `κ`-filtered colimits in `C`, and `(truncatedObjects n C).ι` is
  `κ`-continuous.

### Part II: Corrected Clauses (2)–(5) (arbitrary universes with `L ⊣ ι`, and unconditional)
- `IsKappaAccessibleQuasicategory.isSmallKappaContinuous_truncationLeftAdjoint` and
  `IsKappaAccessibleQuasicategory.isSmallKappaContinuous_truncationEndofunctor`: **Clause (2)** —
  the truncation reflector `L : C ⟶ τ≤n C` and endofunctor `L ≫ ι : C ⟶ C` are `κ`-continuous.
- `IsKappaAccessibleQuasicategory.preserves_isKappaCompactObject_truncationLeftAdjoint`:
  **Corrected Clause (3)** — `L : C ⟶ τ≤n C` carries `κ`-compact objects of `C` to `κ`-compact
  objects of `τ≤n C`.
- `IsKappaCompactlyGeneratedQuasicategory.isKappaCompactlyGeneratedQuasicategory_truncatedObjects_of_leftAdjoint`
  and `IsKappaCompactlyGeneratedQuasicategory.isKappaCompactlyGeneratedQuasicategory_truncatedObjects`:
  **Clause (4)** — `τ≤n C` is `κ`-compactly generated.
- `IsKappaAccessibleQuasicategory.isKappaCompactObject_truncatedObjects_iff_exists_retract`:
  **Corrected Clause (5)** — `d ∈ τ≤n C` is `κ`-compact in `τ≤n C` iff there exists a `κ`-compact
  object `c ∈ C` such that `d` is a retract of `L(c)` in `h(τ≤n C)`.
- `IsKappaCompactlyGeneratedQuasicategory.exists_truncation_corrected_5_5_7_4`: **Unconditional
  combined theorem** for every `κ`-compactly generated `C : SSet.{max (u + 1) w}` and `n ≥ -2`,
  discharging the existence of `L ⊣ ι` via HTT Proposition 5.5.6.18
  (`TruncationReflection.exists_accessibleTruncationReflection`).

### Part III: Ordinary-category refutation witnesses for printed Clauses (5) and (3) (`Erratum3300`)
- `Erratum3300.clause5_exists_omegaCompact_retract_iff` and
  `Erratum3300.clause5_atomY_not_retract_of_support_omegaCompact`: Yonoha's exact finite-support
  criterion and `@ochachacha`'s `{Y}` atom obstruction for printed Clause (5).
- `Erratum3300.clause3_compact_closedSupport_iff`,
  `Erratum3300.clause3_preservesFilteredColimits_fixedPointProbe`, and
  `Erratum3300.clause3_not_omegaCompact_support_fixedPointProbe`: Yonoha's closed-support
  compactness characterization and `@ochachacha`'s `ω`-compact fixed-point probe whose support
  reflection `{Y}` is not `ω`-compact, refuting printed Clause (3).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Part I: Compact-object truncation detection and Clause (1) -/

section Clause1

private theorem isHomotopyTruncated_rightMappingSpace_op_iff_local
    {C : SSet.{v}} [C.Quasicategory] (x y : C _⦋0⦌) (k : ℤ) :
    IsHomotopyTruncated k
        (rightMappingSpace (C := C.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) ↔
      IsHomotopyTruncated k (rightMappingSpace x y) := by
  have : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  have : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let e1 := rightMappingSpaceIso (X := C.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
  let e2 := leftMappingSpaceOpIso x y
  have h1 := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso e1.hom) k
  have h2 := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso e2.hom) k
  obtain ⟨f, hf⟩ := exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace x y
  exact h1.trans (h2.symm.trans ((isHomotopyTruncated_op_iff k).trans
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hf k).symm))

private theorem isHomotopyTruncated_rightMappingSpace_iff_of_iso_left_local
    {C : SSet.{v}} [C.Quasicategory] {x₁ x₂ : C _⦋0⦌}
    (α : SSet.HomotopyCategory.mk x₁ ≅ SSet.HomotopyCategory.mk x₂) (y : C _⦋0⦌) (k : ℤ) :
    IsHomotopyTruncated k (rightMappingSpace x₁ y) ↔
      IsHomotopyTruncated k (rightMappingSpace x₂ y) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨(e : C.Edge x₁ x₂), he⟩ := exists_edge_of_homotopyCategory_hom α.hom
  have heIso : IsIso (SSet.HomotopyCategory.homMk e) := he.symm ▸ (inferInstance : IsIso α.hom)
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 heIso
  have hOpComp₁ : Edge.CompStruct (opEdge inv.inv) (opEdge e)
      (Edge.id (SSet.opObjEquiv.symm x₁)) := by
    simpa only [opEdge_id] using opTriangle inv.homInvId
  have hOpComp₂ : Edge.CompStruct (opEdge e) (opEdge inv.inv)
      (Edge.id (SSet.opObjEquiv.symm x₂)) := by
    simpa only [opEdge_id] using opTriangle inv.invHomId
  let αop : SSet.HomotopyCategory.mk (X := C.op) (SSet.opObjEquiv.symm x₂) ≅
      SSet.HomotopyCategory.mk (X := C.op) (SSet.opObjEquiv.symm x₁) :=
    { hom := SSet.HomotopyCategory.homMk (opEdge e)
      inv := SSet.HomotopyCategory.homMk (opEdge inv.inv)
      hom_inv_id := (SSet.HomotopyCategory.homMk_comp_homMk hOpComp₂).trans
        (SSet.HomotopyCategory.homMk_id _)
      inv_hom_id := (SSet.HomotopyCategory.homMk_comp_homMk hOpComp₁).trans
        (SSet.HomotopyCategory.homMk_id _) }
  rw [← isHomotopyTruncated_rightMappingSpace_op_iff_local x₁ y k,
    ← isHomotopyTruncated_rightMappingSpace_op_iff_local x₂ y k]
  let q := simplicialUndercategoryProjection
    (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{v}) ⟶ C.op)
  have hq : IsLeftFibration q := isLeftFibration_simplicialUndercategoryProjection _
  let T := leftFibrationTransport q hq
  let eKan := T.mapIso αop
  obtain ⟨f, hf⟩ := Quot.exists_rep eKan.hom
  have hfIso : IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf f) := by
    have heq : LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf f = eKan.hom := hf
    rw [heq]; infer_instance
  have hInv : HasSimplicialHomotopyInverse f :=
    (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      f).1 hfIso
  have hfib (z : C.op _⦋0⦌) :
      IsHomotopyTruncated k (rightMappingSpace (C := C.op) (SSet.opObjEquiv.symm y) z) ↔
        IsHomotopyTruncated k ((T.obj (.mk z)).obj) := by
    have : (rightMappingSpace (C := C.op) (SSet.opObjEquiv.symm y) z).KanComplex :=
      rightMappingSpace_kanComplex _ _
    have : (leftMappingSpace (X := C.op) (SSet.opObjEquiv.symm y) z).KanComplex :=
      leftMappingSpace_kanComplex _ _
    have heq : SSet.yonedaEquiv.symm z = (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C.op) := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    have hL : IsHomotopyTruncated k (leftMappingSpace (X := C.op) (SSet.opObjEquiv.symm y) z) ↔
        IsHomotopyTruncated k (simplicialUndercategoryFiber
          (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{v}) ⟶ C.op) (SSet.const z)) :=
      (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso
          (simplicialUndercategoryFiberIsoShared
            (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{v}) ⟶ C.op)
            (SSet.const z)).hom) k).symm
    obtain ⟨g, hg⟩ := exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace
      (C := C.op) (SSet.opObjEquiv.symm y) z
    have hR := isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hg k
    let eIso : pullback q (SSet.const z) ≅ pullback q (SSet.yonedaEquiv.symm z) :=
      eqToIso (congrArg (fun a : (Δ[0] : SSet.{v}) ⟶ C.op ↦ pullback q a) heq.symm)
    exact hR.trans (hL.trans
      (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso eIso.hom) k))
  rw [hfib, hfib]
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hInv k).symm

set_option backward.isDefEq.respectTransparency false in
private theorem yonedaEquiv_inl_oppositeCoconeDiagram {K C : SSet.{v}}
    (c : simplicialRightCone K ⟶ C) :
    SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{v}) K.op ≫ oppositeCoconeDiagram c) =
      SSet.opObjEquiv.symm (colimitConeApex c) := by
  let e := LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌
  have hinl :
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v}) K.op ≫ e.inv =
        (stdSimplex.opIso.{v} ⦋0⦌).inv ≫
          opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0]) := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.assoc]
    have h : opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0]) ≫ e.hom =
        (stdSimplex.opIso.{v} ⦋0⦌).hom ≫
          LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v}) K.op :=
      LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_free K ⦋0⦌
    rw [h, Iso.inv_hom_id_assoc]
  change SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v}) K.op ≫
      e.inv ≫ opFunctor.map c) = _
  rw [← Category.assoc, hinl, Category.assoc, ← opFunctor.map_comp]
  change SSet.yonedaEquiv ((stdSimplex.opIso.{v} ⦋0⦌).inv ≫
      opFunctor.map (simplicialRightConePoint.app K ≫ c)) = _
  have hconst : simplicialRightConePoint.app K ≫ c = SSet.const (colimitConeApex c) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  rw [hconst, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc, SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency false in
/-- Truncation of mapping spaces into a fixed target `y` is stable under colimits in the first
variable: if `c : K▹ ⟶ C` is a colimit diagram and `Hom^R_C(c(k), y)` is `k`-truncated for every
vertex `k ∈ K`, then `Hom^R_C(colimitConeApex c, y)` is `k`-truncated. -/
theorem IsColimitDiagram.isHomotopyTruncated_rightMappingSpace {K C : SSet.{v}} [C.Quasicategory]
    {k : ℤ} {y : C _⦋0⦌} {c : simplicialRightCone K ⟶ C} (hc : IsColimitDiagram c)
    (hp : ∀ x : K _⦋0⦌, IsHomotopyTruncated k
      (rightMappingSpace ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) x) y)) :
    IsHomotopyTruncated k (rightMappingSpace (colimitConeApex c) y) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hLim : IsLimitDiagram (oppositeCoconeDiagram c) :=
    (isColimitDiagram_iff_isLimitDiagram_opposite c).1 hc
  have hBase : ∀ v : K.op _⦋0⦌, IsHomotopyTruncated k
      (rightMappingSpace (C := C.op) (SSet.opObjEquiv.symm y)
        ((simplicialJoinInr Δ[0] K.op ≫ oppositeCoconeDiagram c).app (op ⦋0⦌) v)) := by
    intro v
    have hRestr : simplicialJoinInr Δ[0] K.op ≫ oppositeCoconeDiagram c =
        opFunctor.map (simplicialJoinInl K Δ[0] ≫ c) := oppositeCoconeDiagram_restrict c
    rw [hRestr]
    have hv : (opFunctor.map (simplicialJoinInl K Δ[0] ≫ c)).app (op ⦋0⦌) v =
        SSet.opObjEquiv.symm ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌)
          (SSet.opObjEquiv v)) := rfl
    rw [hv]
    exact (isHomotopyTruncated_rightMappingSpace_op_iff_local _ y k).2 (hp (SSet.opObjEquiv v))
  have hOp := hLim.isHomotopyTruncated_rightMappingSpace hBase
  rw [yonedaEquiv_inl_oppositeCoconeDiagram] at hOp
  exact (isHomotopyTruncated_rightMappingSpace_op_iff_local (colimitConeApex c) y k).1 hOp

/-- **Compact-object truncation detector (proof of HTT Corollary 5.5.7.4).** In a `κ`-accessible
∞-category `C`, an object `c` is `n`-truncated if and only if `Hom^R_C(d, c)` is `n`-truncated for
every `κ`-compact object `d` of `C`. -/
theorem IsKappaAccessibleQuasicategory.isTruncatedObject_iff_forall_isKappaCompactObject
    {C : SSet.{v}} {κ : Cardinal.{w}} (hC : IsKappaAccessibleQuasicategory.{v, w, u} C κ)
    {n : ℤ} (c : C _⦋0⦌) :
    IsTruncatedObject n c ↔
      ∀ d : C _⦋0⦌, IsKappaCompactObject.{v, w, u} κ d →
        IsHomotopyTruncated n (rightMappingSpace d c) := by
  have : C.Quasicategory := hC.1.quasicategory
  refine ⟨fun hc d _ ↦ hc d, fun h x ↦ ?_⟩
  obtain ⟨-, B, _, _, f, -, hComp, hGen⟩ := hC
  obtain ⟨K, _, _, d, q, hqBase, hqCol, ⟨eApex⟩⟩ := hGen x
  have hqApex : IsHomotopyTruncated n (rightMappingSpace (colimitConeApex q) c) :=
    hqCol.isHomotopyTruncated_rightMappingSpace fun k ↦ by
      rw [hqBase]
      exact h (f.app (op ⦋0⦌) (d.app (op ⦋0⦌) k)) (hComp (d.app (op ⦋0⦌) k))
  exact (isHomotopyTruncated_rightMappingSpace_iff_of_iso_left_local eApex c n).1 hqApex

private theorem printedCovariantYonedaRestriction_vertex_local {C : SSet.{v}} (x y : C _⦋0⦌) :
    (printedCovariantYonedaRestriction x).app (op ⦋0⦌) (ULift.up y) =
      (printedYonedaEmbedding C.op ≫ evalAtVertex (printedYonedaEvaluationVertex
        (SSet.opObjEquiv.symm y : C.op _⦋0⦌)) spaces.{v}).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm x)) := by
  rw [comp_evalAtVertex]
  unfold printedYonedaEmbedding
  rw [uncurry_curry]
  unfold printedCovariantYonedaRestriction
  let U := SSet.uliftFunctor.{v + 1, v}
  let t : (U.obj C.op.op) _⦋0⦌ := printedYonedaEvaluationVertex (SSet.opObjEquiv.symm y : C.op _⦋0⦌)
  let v₀ : (U.obj C.op) _⦋0⦌ := ULift.up (SSet.opObjEquiv.symm x)
  let w₀ : (U.obj C.op.op ⊗ U.obj C.op) _⦋0⦌ :=
    ((SSet.const (X := U.obj C.op) t).app (op ⦋0⦌) v₀, v₀)
  refine congrArg ((printedYonedaMap C.op).app (op ⦋0⦌)) (ULift.ext (Prod.ext ?_ ?_))
  · have h : ((Functor.LaxMonoidal.μ U C.op.op C.op).app (op ⦋0⦌) w₀).down.1 =
          ((SSet.const (X := U.obj C.op) t).app (op ⦋0⦌) v₀).down := by
      have h' := ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_fst U C.op.op C.op) (op ⦋0⦌)) w₀
      exact congrArg ULift.down h'
    have hconst : (SSet.const (X := U.obj C.op) t).app (op ⦋0⦌) v₀ = t := by
      change (U.obj C.op.op).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t = t
      rw [SimplexCategory.const_eq_id, op_id, (U.obj C.op.op).map_id_apply]
    rw [hconst] at h
    exact h.symm
  · have h : ((Functor.LaxMonoidal.μ U C.op.op C.op).app (op ⦋0⦌) w₀).down.2 = v₀.down := by
      have h' := ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_snd U C.op.op C.op) (op ⦋0⦌)) w₀
      exact congrArg ULift.down h'
    refine Eq.trans ?_ h.symm
    change C.op.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
    rw [SimplexCategory.const_eq_id, op_id, C.op.map_id_apply]

private theorem isTruncatedObject_printedCovariantYonedaRestriction_iff
    {C : SSet.{v}} [C.Quasicategory] (d y : C _⦋0⦌) (n : ℤ) :
    IsTruncatedObject n ((printedCovariantYonedaRestriction d).app (op ⦋0⦌) (ULift.up y)) ↔
      IsHomotopyTruncated n (rightMappingSpace d y) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  rw [← isHomotopyTruncated_rightMappingSpace_op_iff_local d y n,
    printedCovariantYonedaRestriction_vertex_local]
  let K := spaces.vertexEquiv ((printedYonedaEmbedding C.op ≫ evalAtVertex
    (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm y : C.op _⦋0⦌)) spaces.{v}).app (op ⦋0⦌)
      (ULift.up (SSet.opObjEquiv.symm d)))
  have hKeq : (printedYonedaEmbedding C.op ≫ evalAtVertex
      (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm y : C.op _⦋0⦌)) spaces.{v}).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm d)) = spaces.ofKan K :=
    (spaces.ofKan_vertexEquiv _).symm
  rw [hKeq]
  have : K.obj.KanComplex := K.property
  rw [isTruncatedObject_spaces_iff n K.obj]
  obtain ⟨e⟩ := kanIso_rightMappingSpace_printedYonedaEvaluation (X := C.op)
    (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm d)
  obtain ⟨g, hg⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory e.hom
  have hWeak : simplicialGeometricWeakEquivalences g :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).2 (by
      rw [hg]; infer_instance)
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence hWeak n).symm

set_option backward.isDefEq.respectTransparency false in
private theorem compactTestCone_base_vertex {K C : SSet.{v}} (d : C _⦋0⦌)
    (c : simplicialRightCone K ⟶ C) (k : ((SSet.uliftFunctor.{v + 1, v}).obj K) _⦋0⦌) :
    (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{v + 1, v}).obj K) ≫
        compactTestCone d c).app (op ⦋0⦌) k =
      (printedCovariantYonedaRestriction d).app (op ⦋0⦌)
        (ULift.up ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k.down)) := by
  have hInl :
      LeanFormalizations.Quasicategories.simplicialJoinInl
          ((SSet.uliftFunctor.{v + 1, v}).obj K) (Δ[0] : SSet.{v + 1}) ≫
          (uliftJoinStdIso.{v, v + 1} K ⦋0⦌).inv =
        (SSet.uliftFunctor.{v + 1, v}).map
          (LeanFormalizations.Quasicategories.simplicialJoinInl K (Δ[0] : SSet.{v})) := by
    apply (cancel_mono (uliftJoinStdIso.{v, v + 1} K ⦋0⦌).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change LeanFormalizations.Quasicategories.simplicialJoinInl _ _ =
      (SSet.uliftFunctor.{v + 1, v}).map
        (LeanFormalizations.Quasicategories.simplicialJoinInl K Δ[0]) ≫
        (uliftJoinIso.{v, v + 1} K Δ[0]).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 _ ×ₘ (uliftStdIso.{v, v + 1} ⦋0⦌).hom)
    rw [← Category.assoc, uliftJoinIso_inl.{v, v + 1} K Δ[0]]
    exact ((LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
      (𝟙 ((SSet.uliftFunctor.{v + 1, v}).obj K)) (uliftStdIso.{v, v + 1} ⦋0⦌).hom).trans
      (Category.id_comp _)).symm
  let c' : LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{v}) ⟶ C := c
  have hComp :
      LeanFormalizations.Quasicategories.simplicialJoinInl
          ((SSet.uliftFunctor.{v + 1, v}).obj K) (Δ[0] : SSet.{v + 1}) ≫
        (uliftJoinStdIso.{v, v + 1} K ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map c' ≫ printedCovariantYonedaRestriction d =
      (SSet.uliftFunctor.{v + 1, v}).map
          (LeanFormalizations.Quasicategories.simplicialJoinInl K (Δ[0] : SSet.{v}) ≫ c') ≫
        printedCovariantYonedaRestriction d := by
    rw [← Category.assoc, hInl, ← Category.assoc, ← Functor.map_comp]
  exact congrArg (fun φ : (SSet.uliftFunctor.{v + 1, v}).obj K ⟶ spaces.{v} ↦
    φ.app (op ⦋0⦌) k) hComp

set_option backward.isDefEq.respectTransparency false in
private theorem compactTestCone_apex_vertex {K C : SSet.{v}} (d : C _⦋0⦌)
    (c : simplicialRightCone K ⟶ C) :
    colimitConeApex (compactTestCone d c) =
      (printedCovariantYonedaRestriction d).app (op ⦋0⦌) (ULift.up (colimitConeApex c)) := by
  have hInr :
      LeanFormalizations.Quasicategories.simplicialJoinInr
          ((SSet.uliftFunctor.{v + 1, v}).obj K) (Δ[0] : SSet.{v + 1}) ≫
          (uliftJoinStdIso.{v, v + 1} K ⦋0⦌).inv =
        (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫
          (SSet.uliftFunctor.{v + 1, v}).map
            (LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{v})) := by
    apply (cancel_mono (uliftJoinStdIso.{v, v + 1} K ⦋0⦌).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ =
      (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫
      ((SSet.uliftFunctor.{v + 1, v}).map
        (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0]) ≫
        (uliftJoinIso.{v, v + 1} K Δ[0]).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 _ ×ₘ (uliftStdIso.{v, v + 1} ⦋0⦌).hom))
    rw [← Category.assoc ((SSet.uliftFunctor.{v + 1, v}).map _),
      uliftJoinIso_inr.{v, v + 1} K Δ[0],
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let c' : LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{v}) ⟶ C := c
  change SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInr
      ((SSet.uliftFunctor.{v + 1, v}).obj K) (Δ[0] : SSet.{v + 1}) ≫
      (uliftJoinStdIso.{v, v + 1} K ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{v + 1, v}).map c' ≫ printedCovariantYonedaRestriction d) = _
  rw [← Category.assoc, hInr, Category.assoc,
    ← Category.assoc ((SSet.uliftFunctor.{v + 1, v}).map _), ← Functor.map_comp]
  have hconst : LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{v}) ≫ c' =
      SSet.const (colimitConeApex c) := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
  rw [hconst]
  have h1 : (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{v + 1, v}).map (SSet.const (colimitConeApex c) : (Δ[0] : SSet.{v}) ⟶ C) =
      SSet.const (ULift.up (colimitConeApex c)) := by
    apply SSet.yonedaEquiv.injective; rfl
  rw [← Category.assoc, h1, SSet.const_comp, SSet.yonedaEquiv_const]

/-- **HTT Corollary 5.5.7.4 (1) (cone apex).** In a `κ`-accessible ∞-category `C`, the apex of any
`u`-small `κ`-filtered colimit cone of `n`-truncated objects is `n`-truncated. -/
theorem IsKappaAccessibleQuasicategory.isTruncatedObject_colimitConeApex_of_isKappaFiltered
    {C : SSet.{v}} {κ : Cardinal.{w}} (hC : IsKappaAccessibleQuasicategory.{v, w, u} C κ)
    {n : ℤ} {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    {c : simplicialRightCone K ⟶ C} (hc : IsColimitDiagram c)
    (hBase : ∀ k : K _⦋0⦌,
      IsTruncatedObject n ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) :
    IsTruncatedObject n (colimitConeApex c) := by
  have : C.Quasicategory := hC.1.quasicategory
  rw [hC.isTruncatedObject_iff_forall_isKappaCompactObject]
  intro d hd
  rw [← isTruncatedObject_printedCovariantYonedaRestriction_iff d (colimitConeApex c) n,
    ← compactTestCone_apex_vertex d c]
  have hFiltLift : IsFiltered ((SSet.uliftFunctor.{v + 1, v}).obj K) :=
    ((isKappaFiltered_iff_shared _ κ).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K κ).2
        ((isKappaFiltered_iff_shared K κ).1 hK))).isFiltered
  have : FunctorToTypes.Small.{v} ((SSet.uliftFunctor.{v + 1, v}).obj K) :=
    fun _ ↦ small_of_injective ULift.down_injective
  let L := FunctorFilteredColimits.spacesLeftExactColimit
    ((SSet.uliftFunctor.{v + 1, v}).obj K) hFiltLift
  exact L.isTruncatedObject_colimitConeApex admitsFiniteColimits_op_spaces (hd.2 hK c hc) fun k ↦ by
    rw [compactTestCone_base_vertex d c k, isTruncatedObject_printedCovariantYonedaRestriction_iff]
    exact hBase k.down d

/-- **HTT Corollary 5.5.7.4 (1) (existence of small `κ`-filtered colimits in `τ≤n C`).** -/
theorem IsKappaAccessibleQuasicategory.hasSmallKappaFilteredColimits_truncatedObjects
    {C : SSet.{v}} {κ : Cardinal.{w}} (hC : IsKappaAccessibleQuasicategory.{v, w, u} C κ)
    (n : ℤ) :
    HasSmallKappaFilteredColimits.{v, w, u} (truncatedObjects n C : SSet.{v}) κ where
  quasicategory :=
    let : C.Quasicategory := hC.1.quasicategory
    fullSubcategory_quasicategory _
  isRegular := hC.1.isRegular
  exists_colimit {K} _ hK p := by
    have : C.Quasicategory := hC.1.quasicategory
    obtain ⟨c, hcBase, hcCol⟩ := hC.1.exists_colimit hK (p ≫ (truncatedObjects n C).ι)
    have hBase : ∀ k : K _⦋0⦌,
        IsTruncatedObject n ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) := by
      intro k
      rw [hcBase]
      exact (mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) k).property
    have hApex : IsTruncatedObject n (colimitConeApex c) :=
      hC.isTruncatedObject_colimitConeApex_of_isKappaFiltered hK hcCol hBase
    have hRange : Subcomplex.range c ≤ truncatedObjects n C := by
      refine simplicialJoin_range_le_fullSubcategory (truncatedObjectProperty n C) c ?_ ?_
      · apply range_le_fullSubcategory_of_vertices
        exact hBase
      · apply range_le_fullSubcategory_of_vertices
        intro v
        have hv : v = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
          apply stdSimplex.obj₀Equiv.injective
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        subst hv
        exact hApex
    let c' : simplicialRightCone K ⟶ (truncatedObjects n C : SSet.{v}) :=
      Subcomplex.lift c hRange
    have hc'ι : c' ≫ (truncatedObjects n C).ι = c := Subcomplex.lift_ι c hRange
    refine ⟨c', ?_, isColimitDiagram_of_fullSubcategory _ c' (hc'ι.symm ▸ hcCol)⟩
    apply (cancel_mono (truncatedObjects n C).ι).1
    rw [Category.assoc, hc'ι, hcBase]

/-- **HTT Corollary 5.5.7.4 (1) (`κ`-continuity of `τ≤n C ↪ C`).** In a `κ`-accessible
∞-category `C`, the full subcategory `τ≤n C` is stable under `u`-small `κ`-filtered colimits: its
inclusion `(truncatedObjects n C).ι` is `κ`-continuous. -/
theorem IsKappaAccessibleQuasicategory.isSmallKappaContinuous_truncatedObjects_ι
    {C : SSet.{v}} {κ : Cardinal.{w}} (hC : IsKappaAccessibleQuasicategory.{v, w, u} C κ)
    (n : ℤ) :
    IsSmallKappaContinuous.{v, w, u} (truncatedObjects n C).ι κ where
  domain := hC.hasSmallKappaFilteredColimits_truncatedObjects n
  codomain := hC.1.quasicategory
  preserves_colimit {K} _ hK q hq := by
    have : C.Quasicategory := hC.1.quasicategory
    have : (truncatedObjects n C : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
    let p := simplicialRightConeDiagram.app K ≫ q
    obtain ⟨c, hcBase, hcCol⟩ := hC.1.exists_colimit hK (p ≫ (truncatedObjects n C).ι)
    have hBase : ∀ k : K _⦋0⦌,
        IsTruncatedObject n ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) := by
      intro k
      rw [hcBase]
      exact (mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) k).property
    have hApex : IsTruncatedObject n (colimitConeApex c) :=
      hC.isTruncatedObject_colimitConeApex_of_isKappaFiltered hK hcCol hBase
    have hRange : Subcomplex.range c ≤ truncatedObjects n C := by
      refine simplicialJoin_range_le_fullSubcategory (truncatedObjectProperty n C) c ?_ ?_
      · apply range_le_fullSubcategory_of_vertices; exact hBase
      · apply range_le_fullSubcategory_of_vertices
        intro v
        have hv : v = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
          apply stdSimplex.obj₀Equiv.injective
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        subst hv; exact hApex
    let r : simplicialRightCone K ⟶ (truncatedObjects n C : SSet.{v}) :=
      Subcomplex.lift c hRange
    have hrι : r ≫ (truncatedObjects n C).ι = c := Subcomplex.lift_ι c hRange
    have hrBase : simplicialRightConeDiagram.app K ≫ q =
        simplicialRightConeDiagram.app K ≫ r := by
      apply (cancel_mono (truncatedObjects n C).ι).1
      rw [Category.assoc, Category.assoc, hrι, hcBase]
      exact Category.assoc (simplicialRightConeDiagram.app K) q (truncatedObjects n C).ι
    exact isColimitDiagram_comp_of_base_eq (truncatedObjects n C).ι hrBase hq
      (isColimitDiagram_of_fullSubcategory _ r (hrι.symm ▸ hcCol)) (hrι.symm ▸ hcCol)

end Clause1

/-! ### Part II: Corrected Clauses (2)–(5) of HTT Corollary 5.5.7.4 -/

section Clauses2To5

/-- **HTT Corollary 5.5.7.4 (2) (reflector form).** Any left adjoint `L : C ⟶ τ≤n C` to the
inclusion of `n`-truncated objects of a `κ`-accessible ∞-category is `κ`-continuous. -/
theorem IsKappaAccessibleQuasicategory.isSmallKappaContinuous_truncationLeftAdjoint
    {C : SSet.{v}} {κ : Cardinal.{w}} (hC : IsKappaAccessibleQuasicategory.{v, w, u} C κ)
    {n : ℤ} {L : C ⟶ (truncatedObjects n C : SSet.{v})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects n C).ι) :
    IsSmallKappaContinuous.{v, w, u} L κ where
  domain := hC.1
  codomain :=
    let : C.Quasicategory := hC.1.quasicategory
    fullSubcategory_quasicategory _
  preserves_colimit _ c hc := hL.isColimitDiagram_comp c hc

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Corollary 5.5.7.4 (2) (endofunctor form).** The truncation endofunctor
`τ≤n = L ≫ ι : C ⟶ C` of a `κ`-accessible ∞-category is `κ`-continuous. -/
theorem IsKappaAccessibleQuasicategory.isSmallKappaContinuous_truncationEndofunctor
    {C : SSet.{v}} {κ : Cardinal.{w}} (hC : IsKappaAccessibleQuasicategory.{v, w, u} C κ)
    {n : ℤ} {L : C ⟶ (truncatedObjects n C : SSet.{v})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects n C).ι) :
    IsSmallKappaContinuous.{v, w, u} (L ≫ (truncatedObjects n C).ι) κ where
  domain := hC.1
  codomain := hC.1.quasicategory
  preserves_colimit hK c hc := by
    rw [← Category.assoc]
    exact (hC.isSmallKappaContinuous_truncatedObjects_ι n).preserves_colimit hK (c ≫ L)
      (hL.isColimitDiagram_comp c hc)

/-- **Corrected HTT Corollary 5.5.7.4 (3) (Hub #3300).** For a `κ`-accessible ∞-category `C` with
truncation left adjoint `L : C ⟶ τ≤n C`, `L` carries `κ`-compact objects of `C` to `κ`-compact
objects of `τ≤n C`. -/
theorem IsKappaAccessibleQuasicategory.preserves_isKappaCompactObject_truncationLeftAdjoint
    {C : SSet.{v}} {κ : Cardinal.{w}} (hC : IsKappaAccessibleQuasicategory.{v, w, u} C κ)
    {n : ℤ} {L : C ⟶ (truncatedObjects n C : SSet.{v})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects n C).ι) :
    ∀ x : C _⦋0⦌, IsKappaCompactObject.{v, w, u} κ x →
      IsKappaCompactObject.{v, w, u} κ (L.app (op ⦋0⦌) x) :=
  hL.preserves_isKappaCompactObject_of_isSmallKappaContinuous
    (hC.isSmallKappaContinuous_truncatedObjects_ι n)

/-- **HTT Corollary 5.5.7.4 (4) (arbitrary ambient universe, given a truncation left adjoint).**
If `C : SSet.{v}` is `κ`-compactly generated and `τ≤n C ↪ C` admits a left adjoint `L`, then
`τ≤n C` is `κ`-compactly generated. -/
theorem IsKappaCompactlyGeneratedQuasicategory.isKappaCompactlyGeneratedQuasicategory_truncatedObjects_of_leftAdjoint
    {C : SSet.{v}} {κ : Cardinal.{u}}
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, v} C κ)
    {n : ℤ} {L : C ⟶ (truncatedObjects n C : SSet.{v})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects n C).ι) :
    IsKappaCompactlyGeneratedQuasicategory.{u, v} (truncatedObjects n C : SSet.{v}) κ := by
  have : C.Quasicategory := hC.2.1.quasicategory
  have : (truncatedObjects n C : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  have hιFF : SimplicialMap.IsFullyFaithful (truncatedObjects n C).ι :=
    isFullyFaithful_fullSubcategory_ι _
  have hCont : IsKappaContinuousOfSize.{u, v} (L ≫ (truncatedObjects n C).ι) κ := by
    have h := hC.2.isSmallKappaContinuous_truncationEndofunctor hL
    exact ⟨h.domain.quasicategory, h.codomain, h.domain.isRegular,
      fun hK d ↦ h.domain.exists_colimit hK d, fun hK c hc ↦ h.preserves_colimit hK c hc⟩
  have hAcc : IsKappaAccessibleQuasicategory.{v, u, u} (truncatedObjects n C : SSet.{v}) κ :=
    hL.isKappaAccessibleQuasicategory hιFF hC.1.1.1 hC.1.2 hC.2 hCont
  have hPres : IsPresentableQuasicategory.{u, v} (truncatedObjects n C : SSet.{v}) :=
    ⟨⟨hC.1.1.1.of_isFullyFaithful hιFF, κ, hAcc⟩, hL.admitsSmallColimits hιFF hC.1.2⟩
  exact ⟨hPres, hAcc⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Corrected HTT Corollary 5.5.7.4 (5) (Hub #3300).** Let `C` be a `κ`-accessible ∞-category
with truncation left adjoint `L : C ⟶ τ≤n C`. An object `d ∈ τ≤n C` is `κ`-compact in `τ≤n C` if
and only if there exists a `κ`-compact object `c ∈ C` such that `d` is a retract of `L(c)` in
the homotopy category `h(τ≤n C)`. -/
theorem IsKappaAccessibleQuasicategory.isKappaCompactObject_truncatedObjects_iff_exists_retract
    {C : SSet.{v}} {κ : Cardinal.{w}} (hC : IsKappaAccessibleQuasicategory.{v, w, u} C κ)
    {n : ℤ} {L : C ⟶ (truncatedObjects n C : SSet.{v})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects n C).ι)
    (d : (truncatedObjects n C : SSet.{v}) _⦋0⦌) :
    IsKappaCompactObject.{v, w, u} κ d ↔
      ∃ c : C _⦋0⦌, IsKappaCompactObject.{v, w, u} κ c ∧
        Nonempty (Retract (SSet.HomotopyCategory.mk d)
          (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) c))) := by
  have : C.Quasicategory := hC.1.quasicategory
  let D := (truncatedObjects n C : SSet.{v})
  have : D.Quasicategory := fullSubcategory_quasicategory _
  constructor
  · intro hd
    obtain ⟨-, B, _, _, f, -, hComp, hGen⟩ := hC
    obtain ⟨K, hKSmall, hK, p, c, hcBase, hcCol, ⟨eApex⟩⟩ := hGen d.val
    have : FunctorToTypes.Small.{u} K := hKSmall
    have hιFF : SimplicialMap.IsFullyFaithful (truncatedObjects n C).ι :=
      isFullyFaithful_fullSubcategory_ι _
    obtain ⟨eCounit⟩ := (hL.areHomotopic_counit hιFF).nonempty_iso_app d
    let cL : simplicialRightCone K ⟶ D := c ≫ L
    have hcLCol : IsColimitDiagram cL := hL.isColimitDiagram_comp c hcCol
    let y : D _⦋0⦌ := colimitConeApex cL
    have hy : simplicialRightConePoint.app K ≫ cL = SSet.const y := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
    have hLApex : y = L.app (op ⦋0⦌) (colimitConeApex c) := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c ≫ L) = _
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    let α : SSet.HomotopyCategory.mk d ≅ SSet.HomotopyCategory.mk y :=
      eCounit.symm ≪≫ ((SSet.mapHomotopyCategory L).mapIso eApex).symm ≪≫
        eqToIso (congrArg SSet.HomotopyCategory.mk hLApex.symm)
    obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom α.hom
    obtain ⟨k, T, hT₀, hT₁⟩ := hd.exists_triangle_along_filteredConeLeg hK cL hcLCol hy g
    obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, hTri, hs⟩ :=
      Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv T)
    have hLeg0 : (stdSimplex.δ (0 : Fin 3) ≫ T).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        L.app (op ⦋0⦌) (f.app (op ⦋0⦌) (p.app (op ⦋0⦌) k)) := by
      rw [hT₀]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl _ _ := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 0 0]
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
        congr 1; ext i; fin_cases i; rfl
      have h2 : ((simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k) ≫
            cL).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
            simplicialRightConeFunctor.map (SSet.const k) ≫ cL) := by
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
      rw [h2, ← Category.assoc, ← Category.assoc, h1]
      have hNat :
          LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫
              simplicialRightConeFunctor.map (SSet.const k) =
            SSet.const k ≫ simplicialRightConeDiagram.app K :=
        LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (SSet.const k) (𝟙 Δ[0])
      change SSet.yonedaEquiv
        ((LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫
          simplicialRightConeFunctor.map (SSet.const k)) ≫ cL) = _
      rw [hNat]
      change SSet.yonedaEquiv ((SSet.const k ≫ simplicialRightConeDiagram.app K) ≫ c ≫ L) = _
      rw [Category.assoc, ← Category.assoc (simplicialRightConeDiagram.app K), hcBase,
        ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    have hx₀ : x₀ = d := by
      have h := congrArg (D.δ 1) ((hTri.d₁.symm.trans (congrArg (D.δ 1) hs)).trans
        ((stdSimplex.yonedaEquiv_δ_comp T 1).symm.trans (congrArg SSet.yonedaEquiv hT₁)))
      rw [Equiv.apply_symm_apply] at h
      exact e₀₂.src_eq.symm.trans (h.trans g.src_eq)
    have hx₂ : x₂ = y := by
      have h := congrArg (D.δ 0) ((hTri.d₁.symm.trans (congrArg (D.δ 1) hs)).trans
        ((stdSimplex.yonedaEquiv_δ_comp T 1).symm.trans (congrArg SSet.yonedaEquiv hT₁)))
      rw [Equiv.apply_symm_apply] at h
      exact e₀₂.tgt_eq.symm.trans (h.trans g.tgt_eq)
    have hx₁ : x₁ = L.app (op ⦋0⦌) (f.app (op ⦋0⦌) (p.app (op ⦋0⦌) k)) := by
      have h := congrArg (D.δ 1) ((hTri.d₀.symm.trans (congrArg (D.δ 0) hs)).trans
        (stdSimplex.yonedaEquiv_δ_comp T 0).symm)
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const] at h
      exact e₁₂.src_eq.symm.trans (h.trans hLeg0)
    subst hx₀ hx₂ hx₁
    have he₀₂ : e₀₂ = g := Edge.ext <|
      (hTri.d₁.symm.trans (congrArg (D.δ 1) hs)).trans <|
      (stdSimplex.yonedaEquiv_δ_comp T 1).symm.trans <|
      (congrArg SSet.yonedaEquiv hT₁).trans (Equiv.apply_symm_apply _ _)
    subst he₀₂
    have hCompTri : SSet.HomotopyCategory.homMk e₀₁ ≫ SSet.HomotopyCategory.homMk e₁₂ = α.hom :=
      (SSet.HomotopyCategory.homMk_comp_homMk hTri).trans hg
    refine ⟨f.app (op ⦋0⦌) (p.app (op ⦋0⦌) k), hComp (p.app (op ⦋0⦌) k),
      ⟨⟨SSet.HomotopyCategory.homMk e₀₁,
        SSet.HomotopyCategory.homMk e₁₂ ≫ α.inv, by
          rw [← Category.assoc, hCompTri, α.hom_inv_id]⟩⟩⟩
  · rintro ⟨c, hc, ⟨hRet⟩⟩
    exact (hC.preserves_isKappaCompactObject_truncationLeftAdjoint hL c hc).of_retract hRet

/-- **HTT Corollary 5.5.7.4 (4) (unconditional).** For every `κ`-compactly generated ∞-category
`C : SSet.{max (u + 1) w}` and every `n ≥ -2`, the full subcategory `τ≤n C` is `κ`-compactly
generated. -/
theorem IsKappaCompactlyGeneratedQuasicategory.isKappaCompactlyGeneratedQuasicategory_truncatedObjects
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{u}}
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, max (u + 1) w} C κ)
    {n : ℤ} (hn : -2 ≤ n) :
    IsKappaCompactlyGeneratedQuasicategory.{u, max (u + 1) w}
      (truncatedObjects n C : SSet.{max (u + 1) w}) κ := by
  obtain ⟨-, L, hL, -⟩ := TruncationReflection.exists_accessibleTruncationReflection hn
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).1 hC.1)
  exact hC.isKappaCompactlyGeneratedQuasicategory_truncatedObjects_of_leftAdjoint hL

/-- **Corrected HTT Corollary 5.5.7.4 (unconditional, all five clauses).** Let
`C : SSet.{max (u + 1) w}` be a `κ`-compactly generated ∞-category and `n ≥ -2`. Then there exists
a truncation left adjoint `L : C ⟶ τ≤n C` to `(truncatedObjects n C).ι` satisfying all five
clauses of HTT Corollary 5.5.7.4 (with `κ`-compact in clauses (3) and (5) per Hub `#3300`):
1. `τ≤n C` is stable under `u`-small `κ`-filtered colimits in `C`
   (`IsSmallKappaContinuous (truncatedObjects n C).ι κ`).
2. `L ≫ ι : C ⟶ C` (and `L : C ⟶ τ≤n C`) is `κ`-continuous.
3. `L` carries `κ`-compact objects of `C` to `κ`-compact objects of `τ≤n C`.
4. `τ≤n C` is `κ`-compactly generated.
5. An object `d ∈ τ≤n C` is `κ`-compact in `τ≤n C` iff `d` is a retract in `h(τ≤n C)` of `L(c)`
   for some `κ`-compact object `c ∈ C`. -/
theorem IsKappaCompactlyGeneratedQuasicategory.exists_truncation_corrected_5_5_7_4
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{u}}
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, max (u + 1) w} C κ)
    {n : ℤ} (hn : -2 ≤ n) :
    ∃ (L : C ⟶ (truncatedObjects n C : SSet.{max (u + 1) w})),
      IsQuasicategoryLeftAdjoint L (truncatedObjects n C).ι ∧
      IsSmallKappaContinuous.{max (u + 1) w, u, u} (truncatedObjects n C).ι κ ∧
      IsSmallKappaContinuous.{max (u + 1) w, u, u} (L ≫ (truncatedObjects n C).ι) κ ∧
      (∀ x : C _⦋0⦌, IsKappaCompactObject.{max (u + 1) w, u, u} κ x →
        IsKappaCompactObject.{max (u + 1) w, u, u} κ (L.app (op ⦋0⦌) x)) ∧
      IsKappaCompactlyGeneratedQuasicategory.{u, max (u + 1) w}
        (truncatedObjects n C : SSet.{max (u + 1) w}) κ ∧
      (∀ d : (truncatedObjects n C : SSet.{max (u + 1) w}) _⦋0⦌,
        IsKappaCompactObject.{max (u + 1) w, u, u} κ d ↔
          ∃ c : C _⦋0⦌, IsKappaCompactObject.{max (u + 1) w, u, u} κ c ∧
            Nonempty (Retract (SSet.HomotopyCategory.mk d)
              (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) c)))) := by
  obtain ⟨-, L, hL, -⟩ := TruncationReflection.exists_accessibleTruncationReflection hn
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).1 hC.1)
  exact ⟨L, hL,
    hC.2.isSmallKappaContinuous_truncatedObjects_ι n,
    hC.2.isSmallKappaContinuous_truncationEndofunctor hL,
    hC.2.preserves_isKappaCompactObject_truncationLeftAdjoint hL,
    hC.isKappaCompactlyGeneratedQuasicategory_truncatedObjects_of_leftAdjoint hL,
    hC.2.isKappaCompactObject_truncatedObjects_iff_exists_retract hL⟩

end Clauses2To5

/-! ### Part III: Hub #3300 refutation witnesses for printed Clauses (5) and (3) -/

namespace Erratum3300

open scoped Classical

/-! #### Printed Clause (5) obstruction (`@ochachacha` #3300; `@Yonoha` #3300#issuecomment-7940611811) -/

/-- Algebras in the infinitary algebraic theory of `@ochachacha` (Hub `#3300`) refuting the printed
`ω`-compactness retract criterion in HTT Corollary 5.5.7.4(5) at `κ = ℵ₁, n = -1`:
sorts `X₀, X₁, …, Y` with a single operation `m : Y × (∏ₙ Xₙ) → Y` and no equations. -/
structure Clause5Alg where
  /-- The countably many `X`-sorts. -/
  X : ℕ → Type
  /-- The `Y`-sort. -/
  Y : Type
  /-- The infinitary operation `m : Y × (∏ₙ Xₙ) → Y`. -/
  m : Y → ((n : ℕ) → X n) → Y

/-- Morphisms of `Clause5Alg` preserve all sorts and the infinitary operation `m`. -/
@[ext]
structure Clause5Hom (A B : Clause5Alg) where
  /-- Component on each `X`-sort. -/
  mapX : (n : ℕ) → A.X n → B.X n
  /-- Component on the `Y`-sort. -/
  mapY : A.Y → B.Y
  /-- Compatibility with the infinitary operation `m`. -/
  map_m : ∀ (y : A.Y) (t : (n : ℕ) → A.X n),
    mapY (A.m y t) = B.m (mapY y) (fun n ↦ mapX n (t n))

instance : Category Clause5Alg where
  Hom := Clause5Hom
  id A := ⟨fun _ ↦ id, id, fun _ _ ↦ rfl⟩
  comp f g :=
    ⟨fun n x ↦ g.mapX n (f.mapX n x), fun y ↦ g.mapY (f.mapY y), fun y t ↦ by
      rw [f.map_m, g.map_m]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Extensionality for morphisms in `Clause5Alg`. -/
@[ext]
theorem Clause5Alg.hom_ext {A B : Clause5Alg} {f g : A ⟶ B}
    (hX : ∀ n x, f.mapX n x = g.mapX n x) (hY : ∀ y, f.mapY y = g.mapY y) : f = g :=
  Clause5Hom.ext (funext fun n ↦ funext (hX n)) (funext hY)

/-- The support of a `Clause5Alg` as a subset of `Option ℕ` (`some n` for `Xₙ`, `none` for `Y`). -/
@[expose]
def clause5Support (A : Clause5Alg) : Set (Option ℕ) :=
  {s | Option.elim s (Nonempty A.Y) (fun n ↦ Nonempty (A.X n))}

/-- The subterminal `Clause5Alg` with support `S : Set (Option ℕ)`. -/
@[expose]
def clause5Thin (S : Set (Option ℕ)) : Clause5Alg where
  X n := PLift (some n ∈ S)
  Y := PLift (none ∈ S)
  m y _ := y

/-- The support reflector `τ≤-1` on `Clause5Alg`, replacing each nonempty carrier by a singleton
and keeping empty carriers empty. -/
@[expose]
def clause5SupportReflector (A : Clause5Alg) : Clause5Alg :=
  clause5Thin (clause5Support A)

/-- The canonical unit morphism `A ⟶ clause5SupportReflector A`. -/
@[expose]
def clause5SupportUnit (A : Clause5Alg) : A ⟶ clause5SupportReflector A where
  mapX _ x := ⟨⟨x⟩⟩
  mapY y := ⟨⟨y⟩⟩
  map_m _ _ := rfl

/-- A `Clause5Alg` is subterminal (at most one morphism from every algebra) iff every carrier is a
`Subsingleton`. -/
theorem clause5_subterminal_iff (B : Clause5Alg) :
    (∀ A : Clause5Alg, Subsingleton (A ⟶ B)) ↔
      (∀ n, Subsingleton (B.X n)) ∧ Subsingleton B.Y := by
  constructor
  · intro h
    refine ⟨fun n ↦ ⟨fun x₁ x₂ ↦ ?_⟩, ⟨fun y₁ y₂ ↦ ?_⟩⟩
    · let A : Clause5Alg := ⟨fun k ↦ PLift (k = n), PEmpty, fun y _ ↦ y⟩
      let f₁ : A ⟶ B := ⟨fun _ hkn ↦ hkn.down ▸ x₁, PEmpty.elim, fun y _ ↦ y.elim⟩
      let f₂ : A ⟶ B := ⟨fun _ hkn ↦ hkn.down ▸ x₂, PEmpty.elim, fun y _ ↦ y.elim⟩
      exact congrArg (fun φ : A ⟶ B ↦ φ.mapX n ⟨rfl⟩) ((h A).elim f₁ f₂)
    · let A : Clause5Alg := ⟨fun _ ↦ PEmpty, PUnit, fun _ _ ↦ PUnit.unit⟩
      let f₁ : A ⟶ B := ⟨fun _ x ↦ x.elim, fun _ ↦ y₁, fun _ t ↦ (t 0).elim⟩
      let f₂ : A ⟶ B := ⟨fun _ x ↦ x.elim, fun _ ↦ y₂, fun _ t ↦ (t 0).elim⟩
      exact congrArg (fun φ : A ⟶ B ↦ φ.mapY PUnit.unit) ((h A).elim f₁ f₂)
  · rintro ⟨hX, hY⟩ A
    exact ⟨fun _ _ ↦ Clause5Alg.hom_ext (fun n _ ↦ (hX n).elim _ _) (fun _ ↦ hY.elim _ _)⟩

/-- Morphisms into `clause5Thin S` exist iff the source support is contained in `S`. -/
theorem clause5_hom_to_thin_iff (A : Clause5Alg) (S : Set (Option ℕ)) :
    Nonempty (A ⟶ clause5Thin S) ↔ clause5Support A ⊆ S := by
  constructor
  · rintro ⟨f⟩ s hs
    cases s with
    | none => obtain ⟨y⟩ := hs; exact (f.mapY y).down
    | some n => obtain ⟨x⟩ := hs; exact (f.mapX n x).down
  · intro h
    exact ⟨⟨fun n x ↦ ⟨h (show some n ∈ clause5Support A from ⟨x⟩)⟩,
      fun y ↦ ⟨h (show none ∈ clause5Support A from ⟨y⟩)⟩, fun _ _ ↦ rfl⟩⟩

/-- Support equality characterizes retracts between `clause5Thin` algebras. -/
theorem clause5_retract_thin_iff {S T : Set (Option ℕ)} :
    Nonempty (Retract (clause5Thin S) (clause5Thin T)) ↔ S = T := by
  constructor
  · rintro ⟨r⟩
    have hST : clause5Support (clause5Thin S) ⊆ T :=
      (clause5_hom_to_thin_iff _ _).1 ⟨r.i⟩
    have hTS : clause5Support (clause5Thin T) ⊆ S :=
      (clause5_hom_to_thin_iff _ _).1 ⟨r.r⟩
    ext s
    cases s with
    | none => exact ⟨fun hs ↦ hST ⟨⟨hs⟩⟩, fun ht ↦ hTS ⟨⟨ht⟩⟩⟩
    | some n => exact ⟨fun hs ↦ hST ⟨⟨hs⟩⟩, fun ht ↦ hTS ⟨⟨ht⟩⟩⟩
  · rintro rfl
    exact ⟨Retract.refl _⟩

/-- The filtered `Finset ℕ` diagram `S ↦ B_S` of `@ochachacha` (`#3300`): `Y` is a singleton and
`Xₙ` is a singleton iff `n ∈ S`. -/
@[expose]
def clause5Stage (S : Finset ℕ) : Clause5Alg :=
  clause5Thin ({none} ∪ {s | ∃ n ∈ S, s = some n})

/-- The filtered functor `Finset ℕ ⥤ Clause5Alg` sending `S ↦ clause5Stage S`. -/
@[expose]
def clause5FilteredDiagram : Finset ℕ ⥤ Clause5Alg where
  obj S := clause5Stage S
  map {S T} h :=
    { mapX := fun n x ↦ ⟨Or.inr (by
        rcases x.down with hno | ⟨m, hm, hmn⟩
        · exact absurd hno (by intro hEq; cases hEq)
        · injection hmn with hmn; subst hmn
          exact ⟨n, leOfHom h hm, rfl⟩)⟩
      mapY := fun _ ↦ ⟨Or.inl rfl⟩
      map_m := fun _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The colimit apex algebra `B` of `clause5FilteredDiagram`: `Xₙ = PUnit`, `Y = ℕ`, and `m k _ = k + 1`. -/
@[expose]
def clause5ColimitApex : Clause5Alg where
  X _ := PUnit
  Y := ℕ
  m k _ := k + 1

/-- The colimit cocone `clause5FilteredDiagram ⟶ clause5ColimitApex` sending every stage's `Y`
element to `0 : ℕ`. -/
@[expose]
def clause5ColimitCocone : Cocone clause5FilteredDiagram where
  pt := clause5ColimitApex
  ι :=
    { app := fun S ↦
        { mapX := fun _ _ ↦ PUnit.unit
          mapY := fun _ ↦ (0 : ℕ)
          map_m := fun _ t ↦ by
            exfalso
            have hall : ∀ n, n ∈ S := fun n ↦ by
              rcases (t n).down with hno | ⟨m, hm, hmn⟩
              · exact absurd hno (by intro hEq; cases hEq)
              · injection hmn with hmn; rwa [hmn]
            obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset S
            exact hN (hall N) }
      naturality := fun _ _ _ ↦ Clause5Alg.hom_ext (fun _ _ ↦ rfl) (fun _ ↦ rfl) }

/-- `clause5ColimitCocone` is an actual colimit cocone in `Clause5Alg`. -/
def isColimit_clause5ColimitCocone : IsColimit clause5ColimitCocone where
  desc s :=
    let xPt (n : ℕ) : s.pt.X n :=
      (s.ι.app {n}).mapX n ⟨Or.inr ⟨n, Finset.mem_singleton_self n, rfl⟩⟩
    let y₀ : s.pt.Y := (s.ι.app ∅).mapY ⟨Or.inl rfl⟩
    let yRec : ℕ → s.pt.Y := Nat.rec y₀ (fun _ ih ↦ s.pt.m ih xPt)
    { mapX := fun n _ ↦ xPt n
      mapY := yRec
      map_m := fun _ _ ↦ rfl }
  fac s S := by
    apply Clause5Alg.hom_ext
    · intro n x
      have hS : n ∈ S := by
        rcases x.down with hno | ⟨m, hm, hmn⟩
        · exact absurd hno (by intro hEq; cases hEq)
        · injection hmn with hmn; rwa [hmn]
      have hle : ({n} : Finset ℕ) ≤ S := Finset.singleton_subset_iff.2 hS
      have hw := congrArg (fun φ : clause5Stage {n} ⟶ s.pt ↦
        φ.mapX n ⟨Or.inr ⟨n, Finset.mem_singleton_self n, rfl⟩⟩) (s.w (homOfLE hle))
      exact hw.symm
    · intro y
      have hw := congrArg (fun φ : clause5Stage ∅ ⟶ s.pt ↦ φ.mapY ⟨Or.inl rfl⟩)
        (s.w (homOfLE (Finset.empty_subset S)))
      exact hw.symm
  uniq s m hm := by
    apply Clause5Alg.hom_ext
    · intro n x
      cases x
      exact congrArg (fun φ : clause5Stage {n} ⟶ s.pt ↦
        φ.mapX n ⟨Or.inr ⟨n, Finset.mem_singleton_self n, rfl⟩⟩) (hm {n})
    · intro k
      induction k with
      | zero =>
        exact congrArg (fun φ : clause5Stage ∅ ⟶ s.pt ↦ φ.mapY ⟨Or.inl rfl⟩) (hm ∅)
      | succ k ih =>
        have hstep := m.map_m k (fun _ ↦ PUnit.unit)
        change m.mapY (clause5ColimitCocone.pt.m k (fun _ ↦ PUnit.unit)) = s.pt.m _ _
        rw [hstep, ih]
        congr 1
        funext n
        exact congrArg (fun φ : clause5Stage {n} ⟶ s.pt ↦
          φ.mapX n ⟨Or.inr ⟨n, Finset.mem_singleton_self n, rfl⟩⟩) (hm {n})

/-- No `Clause5Alg` with nonempty `Y`-sort and missing at least one `X`-sort can have its
corepresented functor preserve `clause5ColimitCocone`: the constant-`1` morphism `A ⟶ B` factors
through no finite stage `B_S` (where every stage `Y`-map lands in `0`). -/
theorem clause5_not_preservesColimit_of_nonempty_Y_missing_X (A : Clause5Alg)
    (hY : Nonempty A.Y) (n₀ : ℕ) (hX : IsEmpty (A.X n₀)) :
    ¬ PreservesColimit clause5FilteredDiagram (coyoneda.obj (op A)) := by
  intro hPres
  have hCol : IsColimit ((coyoneda.obj (op A)).mapCocone clause5ColimitCocone) :=
    isColimitOfPreserves (coyoneda.obj (op A)) isColimit_clause5ColimitCocone
  let f : A ⟶ clause5ColimitApex :=
    { mapX := fun _ _ ↦ PUnit.unit
      mapY := fun _ ↦ (1 : ℕ)
      map_m := fun _ t ↦ (hX.false (t n₀)).elim }
  obtain ⟨S, g, hg⟩ := Types.jointly_surjective_of_isColimit hCol f
  obtain ⟨y⟩ := hY
  have h01 : (0 : ℕ) = 1 :=
    congrArg (fun φ : A ⟶ clause5ColimitApex ↦ φ.mapY y) hg
  exact Nat.zero_ne_one h01

/-- The finite-`X` generator algebra `G_S` with `Xₙ = PLift (n ∈ S)` and `Y = PEmpty`. -/
@[expose]
def clause5FiniteXGen (S : Finset ℕ) : Clause5Alg where
  X n := PLift (n ∈ S)
  Y := PEmpty
  m y _ := y

/-- `clause5FiniteXGen S` is ordinary `ω`-compact (`coyoneda.obj (op (clause5FiniteXGen S))`
preserves all small filtered colimits), because morphisms out of `G_S` are simply finite tuples of
elements in `Xₙ` for `n ∈ S` (`@Yonoha`, `#3300#issuecomment-7940611811`). -/
theorem clause5_preservesFilteredColimits_finiteXGen (S : Finset ℕ) :
    PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op (clause5FiniteXGen S))) where
  preserves_filtered_colimits J _ _ :=
    ⟨fun {F} ↦ ⟨fun {c} hc ↦ by
      -- Right adjoint `R n` to `evX n : Clause5Alg ⥤ Type`, showing `evX n` preserves colimits.
      let R (n : ℕ) : Type ⥤ Clause5Alg :=
        { obj := fun T ↦
            { X := fun k ↦ PLift (k = n) → T
              Y := PUnit
              m := fun _ _ ↦ PUnit.unit }
          map := fun φ ↦
            { mapX := fun _ f h ↦ φ (f h)
              mapY := id
              map_m := fun _ _ ↦ rfl }
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      let evX (n : ℕ) : Clause5Alg ⥤ Type :=
        { obj := fun A ↦ A.X n
          map := fun f ↦ TypeCat.ofHom (f.mapX n) }
      have hAdj (n : ℕ) : evX n ⊣ R n :=
        Adjunction.mkOfHomEquiv
          { homEquiv := fun A T ↦
              { toFun := fun φ ↦
                  { mapX := fun _ x h ↦ φ (h.down ▸ x)
                    mapY := fun _ ↦ PUnit.unit
                    map_m := fun _ _ ↦ rfl }
                invFun := fun f ↦ TypeCat.ofHom fun x ↦ f.mapX n x ⟨rfl⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun f ↦ Clause5Alg.hom_ext
                  (fun k x ↦ funext fun h ↦ by
                    cases h with | up h => subst h; rfl)
                  (fun _ ↦ rfl) }
            homEquiv_naturality_left_symm := fun _ _ ↦ rfl
            homEquiv_naturality_right := fun _ _ ↦ Clause5Alg.hom_ext
              (fun k x ↦ funext fun h ↦ by cases h with | up h => subst h; rfl)
              (fun _ ↦ rfl) }
      have hEvPres (n : ℕ) : PreservesColimitsOfShape J (evX n) :=
        (hAdj n).leftAdjoint_preservesColimits.preservesColimitsOfShape
      have hEvCol (n : ℕ) : IsColimit ((evX n).mapCocone c) :=
        isColimitOfPreserves (evX n) hc
      refine ⟨Types.FilteredColimit.isColimitOf' _ _ ?_ ?_⟩
      · intro f
        have hLift (n : S) : ∃ j : J, ∃ x : (F.obj j).X n.1,
            (c.ι.app j).mapX n.1 x = f.mapX n.1 ⟨n.2⟩ :=
          Types.jointly_surjective_of_isColimit (hEvCol n.1) (f.mapX n.1 ⟨n.2⟩)
        choose jOf xOf hxOf using hLift
        let O : Finset J := S.attach.image jOf
        obtain ⟨jMax, hjMax, -⟩ := CategoryTheory.IsFiltered.sup_exists O ∅
        let g : clause5FiniteXGen S ⟶ F.obj jMax :=
          { mapX := fun n x ↦
              (F.map (hjMax (Finset.mem_image.2 ⟨⟨n, x.down⟩, Finset.mem_attach _ _, rfl⟩))).mapX n
                (xOf ⟨n, x.down⟩)
            mapY := PEmpty.elim
            map_m := fun y _ ↦ y.elim }
        refine ⟨jMax, g, Clause5Alg.hom_ext (fun n x ↦ ?_) (fun y ↦ y.elim)⟩
        cases x with | up hx =>
        have hmem : jOf ⟨n, hx⟩ ∈ O :=
          Finset.mem_image.2 ⟨⟨n, hx⟩, Finset.mem_attach _ _, rfl⟩
        have hw := congrArg (fun φ : F.obj (jOf ⟨n, hx⟩) ⟶ c.pt ↦
          φ.mapX n (xOf ⟨n, hx⟩)) (c.w (hjMax hmem))
        change f.mapX n ⟨hx⟩ = (g ≫ c.ι.app jMax).mapX n ⟨hx⟩
        exact (hw.trans (hxOf ⟨n, hx⟩)).symm
      · intro j f₁ f₂ hEq
        have hEqCoord (n : S) : ∃ (k : J) (u : j ⟶ k),
            (F.map u).mapX n.1 (f₁.mapX n.1 ⟨n.2⟩) = (F.map u).mapX n.1 (f₂.mapX n.1 ⟨n.2⟩) :=
          (Types.FilteredColimit.isColimit_eq_iff' (hEvCol n.1)
            (f₁.mapX n.1 ⟨n.2⟩) (f₂.mapX n.1 ⟨n.2⟩)).1
            (congrArg (fun φ : clause5FiniteXGen S ⟶ c.pt ↦ φ.mapX n.1 ⟨n.2⟩) hEq)
        choose kOf uOf huOf using hEqCoord
        have hObjs : ∀ (A : Finset S), ∃ (k : J) (u : j ⟶ k),
            ∀ n ∈ A, (F.map u).mapX n.1 (f₁.mapX n.1 ⟨n.2⟩) =
              (F.map u).mapX n.1 (f₂.mapX n.1 ⟨n.2⟩) := by
          intro A
          induction A using Finset.induction_on with
          | empty => exact ⟨j, 𝟙 j, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
          | insert a B _ ih =>
            obtain ⟨kB, uB, huB⟩ := ih
            let k₀ := CategoryTheory.IsFiltered.max kB (kOf a)
            let v₁ : kB ⟶ k₀ := CategoryTheory.IsFiltered.leftToMax kB (kOf a)
            let v₂ : kOf a ⟶ k₀ := CategoryTheory.IsFiltered.rightToMax kB (kOf a)
            let k' := CategoryTheory.IsFiltered.coeq (uB ≫ v₁) (uOf a ≫ v₂)
            let w : k₀ ⟶ k' := CategoryTheory.IsFiltered.coeqHom (uB ≫ v₁) (uOf a ≫ v₂)
            have hw : (uB ≫ v₁) ≫ w = (uOf a ≫ v₂) ≫ w :=
              CategoryTheory.IsFiltered.coeq_condition (uB ≫ v₁) (uOf a ≫ v₂)
            refine ⟨k', uB ≫ v₁ ≫ w, fun n hn ↦ ?_⟩
            rcases Finset.mem_insert.1 hn with rfl | hnB
            · rw [← Category.assoc, hw, Category.assoc, F.map_comp]
              exact congrArg (fun z ↦ (F.map (v₂ ≫ w)).mapX n.1 z) (huOf n)
            · rw [F.map_comp]
              exact congrArg (fun z ↦ (F.map (v₁ ≫ w)).mapX n.1 z) (huB n hnB)
        obtain ⟨k, u, hu⟩ := hObjs S.attach
        exact ⟨k, u, Clause5Alg.hom_ext
          (fun n x ↦ hu ⟨n, x.down⟩ (Finset.mem_attach _ _)) (fun y ↦ y.elim)⟩⟩⟩

/-- The finite-support subterminal algebra `D_(S, y)` of `@Yonoha` (`#3300#issuecomment-7940611811`). -/
@[expose]
def clause5FiniteThin (S : Finset ℕ) (y : Bool) : Clause5Alg :=
  clause5Thin ({s | Option.elim s (y = true) (fun n ↦ n ∈ S)})

/-- **Stronger Clause (5) obstruction (`@Yonoha`, `#3300#issuecomment-7940611811`).** For every
finite `S : Finset ℕ` and `y : Bool`, the subterminal algebra `D_(S, y)` is a retract of
`clause5SupportReflector A` for some ordinary `ω`-compact `A : Clause5Alg` if and only if
`y = false`. -/
theorem clause5_exists_omegaCompact_retract_iff (S : Finset ℕ) (y : Bool) :
    (∃ A : Clause5Alg, PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op A)) ∧
      Nonempty (Retract (clause5FiniteThin S y) (clause5SupportReflector A))) ↔ y = false := by
  constructor
  · rintro ⟨A, hA, hRet⟩
    have hSupp : ({s | Option.elim s (y = true) (fun n ↦ n ∈ S)} : Set (Option ℕ)) =
        clause5Support A :=
      clause5_retract_thin_iff.1 hRet
    cases hy : y with
    | false => rfl
    | true =>
      exfalso
      have hYA : Nonempty A.Y := by
        have hmem : (none : Option ℕ) ∈ clause5Support A := hSupp ▸ hy
        exact hmem
      obtain ⟨n₀, hn₀⟩ := Infinite.exists_notMem_finset S
      have hXn₀ : IsEmpty (A.X n₀) := by
        refine ⟨fun x ↦ hn₀ ?_⟩
        have hmem : (some n₀ : Option ℕ) ∈
            ({s | Option.elim s (y = true) (fun n ↦ n ∈ S)} : Set (Option ℕ)) :=
          hSupp.symm ▸ (show some n₀ ∈ clause5Support A from ⟨x⟩)
        exact hmem
      have hPres : PreservesColimit clause5FilteredDiagram (coyoneda.obj (op A)) :=
        inferInstance
      exact clause5_not_preservesColimit_of_nonempty_Y_missing_X A hYA n₀ hXn₀ hPres
  · rintro rfl
    refine ⟨clause5FiniteXGen S, clause5_preservesFilteredColimits_finiteXGen S, ?_⟩
    unfold clause5FiniteThin clause5SupportReflector
    rw [clause5_retract_thin_iff]
    ext s
    cases s with
    | none =>
      simp only [Set.mem_ofPred_eq, Option.elim_none, Bool.false_eq_true, clause5Support, false_iff]
      rintro ⟨y⟩; exact y.elim
    | some n =>
      simp only [Set.mem_ofPred_eq, Option.elim_some, clause5Support, clause5FiniteXGen]
      exact ⟨fun h ↦ ⟨⟨h⟩⟩, fun ⟨⟨h⟩⟩ ↦ h⟩

/-- **Printed Clause (5) refutation (`@ochachacha` `#3300`).** The atom `D = {Y}` (i.e. `S = ∅,
y = true`) is not a retract of `clause5SupportReflector A` for any ordinary `ω`-compact
`A : Clause5Alg`, even though `{none}` is compact in the Boolean lattice `Set (Option ℕ)`. -/
theorem clause5_atomY_not_retract_of_support_omegaCompact :
    ¬ ∃ A : Clause5Alg, PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op A)) ∧
      Nonempty (Retract (clause5FiniteThin ∅ true) (clause5SupportReflector A)) := by
  rw [clause5_exists_omegaCompact_retract_iff]
  decide

/-! #### Printed Clause (3) obstruction (`@ochachacha` #3300; `@Yonoha` #3300#issuecomment-7943207481) -/

/-- Algebras in the second infinitary algebraic theory of `@ochachacha` (Hub `#3300`) refuting
the printed `ω`-compactness preservation claim in HTT Corollary 5.5.7.4(3) at `κ = ℵ₁, n = -1`:
sorts `X₀, X₁, …, Y`, an involution `s : Y → Y`, and a constant operation `mark : (∏ₙ Xₙ) → Y`. -/
structure Clause3Alg where
  /-- The countably many `X`-sorts. -/
  X : ℕ → Type
  /-- The `Y`-sort. -/
  Y : Type
  /-- Involution on `Y`. -/
  s : Y → Y
  /-- Involution law `s (s y) = y`. -/
  s_invol : ∀ y, s (s y) = y
  /-- Marked element of `Y` whenever all `Xₙ` are nonempty. -/
  mark : ((n : ℕ) → X n) → Y
  /-- Independence of `mark` from the input tuple. -/
  mark_const : ∀ t₁ t₂, mark t₁ = mark t₂

/-- Morphisms of `Clause3Alg` preserve all sorts, the involution `s`, and `mark`. -/
@[ext]
structure Clause3Hom (A B : Clause3Alg) where
  /-- Component on each `X`-sort. -/
  mapX : (n : ℕ) → A.X n → B.X n
  /-- Component on the `Y`-sort. -/
  mapY : A.Y → B.Y
  /-- Equivariance with respect to the involution `s`. -/
  map_s : ∀ y, mapY (A.s y) = B.s (mapY y)
  /-- Compatibility with `mark`. -/
  map_mark : ∀ t, mapY (A.mark t) = B.mark (fun n ↦ mapX n (t n))

instance : Category Clause3Alg where
  Hom := Clause3Hom
  id A := ⟨fun _ ↦ id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  comp f g :=
    ⟨fun n x ↦ g.mapX n (f.mapX n x), fun y ↦ g.mapY (f.mapY y),
      fun y ↦ by rw [f.map_s, g.map_s], fun t ↦ by rw [f.map_mark, g.map_mark]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Extensionality for morphisms in `Clause3Alg`. -/
@[ext]
theorem Clause3Alg.hom_ext {A B : Clause3Alg} {f g : A ⟶ B}
    (hX : ∀ n x, f.mapX n x = g.mapX n x) (hY : ∀ y, f.mapY y = g.mapY y) : f = g :=
  Clause3Hom.ext (funext fun n ↦ funext (hX n)) (funext hY)

/-- The closure operator on `Set (Option ℕ)` enforcing the rule of `Clause3Alg` subterminal
supports (`@Yonoha`, `#3300#issuecomment-7943207481`): containing all `some n` forces `none`. -/
@[expose]
def clause3Closure : ClosureOperator (Set (Option ℕ)) :=
  ClosureOperator.mk'
    (fun S ↦ if ∀ n : ℕ, some n ∈ S then insert none S else S)
    (fun S T hST ↦ by
      dsimp only
      split_ifs with hS hT hT
      · exact Set.insert_subset_insert hST
      · exfalso; exact hT fun n ↦ hST (hS n)
      · exact hST.trans (Set.subset_insert _ _)
      · exact hST)
    (fun S ↦ by
      split_ifs
      · exact Set.subset_insert _ _
      · exact le_rfl)
    (fun S ↦ by
      by_cases hS : ∀ n : ℕ, some n ∈ S
      · have hS' : ∀ n : ℕ, some n ∈ insert none S := fun n ↦ Set.mem_insert_of_mem none (hS n)
        simp [hS, hS']
      · simp [hS])

@[simp]
theorem clause3Closure_apply (S : Set (Option ℕ)) :
    clause3Closure S = if ∀ n : ℕ, some n ∈ S then insert none S else S := rfl

/-- Closed supports of `Clause3Alg` subterminal algebras (`clause3Closure.Closeds`). -/
abbrev Clause3ClosedSupport := clause3Closure.Closeds

instance : CompleteLattice Clause3ClosedSupport :=
  clause3Closure.gi.liftCompleteLattice

/-- The subterminal `Clause3Alg` associated to a closed support `S`. -/
@[expose]
def clause3Thin (S : Clause3ClosedSupport) : Clause3Alg where
  X n := PLift (some n ∈ (S : Set (Option ℕ)))
  Y := PLift (none ∈ (S : Set (Option ℕ)))
  s y := y
  s_invol _ := rfl
  mark t := ⟨by
    have hcl : clause3Closure (S : Set (Option ℕ)) = S := S.2.closure_eq
    have hmem : none ∈ clause3Closure (S : Set (Option ℕ)) := by
      rw [clause3Closure_apply, ite_eq_left fun n ↦ (t n).down]
      exact Set.mem_insert _ _
    rwa [hcl] at hmem⟩
  mark_const _ _ := rfl

/-- The support of a `Clause3Alg` as a closed support in `Clause3ClosedSupport`. -/
@[expose]
def clause3Support (A : Clause3Alg) : Clause3ClosedSupport :=
  ⟨{s | Option.elim s (Nonempty A.Y) (fun n ↦ Nonempty (A.X n))}, by
    apply ClosureOperator.isClosed_iff_closure_le.2
    rw [clause3Closure_apply]
    split_ifs with hAll
    · refine Set.insert_subset ?_ le_rfl
      exact ⟨A.mark fun n ↦ (hAll n).some⟩
    · exact le_rfl⟩

/-- Morphisms `A ⟶ clause3Thin S` exist iff `clause3Support A ≤ S` (`@Yonoha`,
`#3300#issuecomment-7943207481`). -/
theorem clause3_hom_to_thin_iff (A : Clause3Alg) (S : Clause3ClosedSupport) :
    Nonempty (A ⟶ clause3Thin S) ↔ clause3Support A ≤ S := by
  constructor
  · rintro ⟨f⟩ s hs
    cases s with
    | none => obtain ⟨y⟩ := hs; exact (f.mapY y).down
    | some n => obtain ⟨x⟩ := hs; exact (f.mapX n x).down
  · intro h
    exact ⟨⟨fun n x ↦ ⟨h (show some n ∈ (clause3Support A : Set (Option ℕ)) from ⟨x⟩)⟩,
      fun y ↦ ⟨h (show none ∈ (clause3Support A : Set (Option ℕ)) from ⟨y⟩)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- The fixed-point singleton probe `A` of `@ochachacha` (`#3300`): all `Xₙ` empty, `Y = PUnit`,
`s = id`. -/
@[expose]
def clause3FixedPointProbe : Clause3Alg where
  X _ := PEmpty
  Y := PUnit
  s := id
  s_invol _ := rfl
  mark t := (t 0).elim
  mark_const t := (t 0).elim

/-- Morphisms out of `clause3FixedPointProbe` into `B` correspond bijectively to fixed points of
`B.s` (`@Yonoha`, `#3300#issuecomment-7943207481`). -/
@[expose]
def clause3FixedPointProbeHomEquiv (B : Clause3Alg) :
    (clause3FixedPointProbe ⟶ B) ≃ {y : B.Y // B.s y = y} where
  toFun f := ⟨f.mapY PUnit.unit, (f.map_s PUnit.unit).symm⟩
  invFun y :=
    { mapX := fun _ x ↦ x.elim
      mapY := fun _ ↦ y.1
      map_s := fun _ ↦ y.2.symm
      map_mark := fun t ↦ (t 0).elim }
  left_inv _ := Clause3Alg.hom_ext (fun _ x ↦ x.elim) (fun y ↦ by cases y; rfl)
  right_inv _ := Subtype.ext rfl

/-- The support of `clause3FixedPointProbe` is the closed `{Y}`-only atom `{none}`. -/
@[expose]
def clause3AtomY : Clause3ClosedSupport :=
  clause3Support clause3FixedPointProbe

/-- Membership in `clause3AtomY` is equality with `none`. -/
@[simp]
theorem mem_clause3AtomY_iff (s : Option ℕ) : s ∈ (clause3AtomY : Set (Option ℕ)) ↔ s = none := by
  cases s with
  | none =>
    exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨PUnit.unit⟩⟩
  | some n =>
    exact ⟨fun ⟨x⟩ ↦ x.elim, fun h ↦ absurd h (by intro hEq; cases hEq)⟩

/-- The filtered `Finset ℕ`-diagram of no-`Y` finite closed supports (`@Yonoha`,
`#3300#issuecomment-7943207481`). -/
@[expose]
def clause3FiniteNoYSupport (F : Finset ℕ) : Clause3ClosedSupport :=
  ⟨{s | ∃ n ∈ F, s = some n}, by
    apply ClosureOperator.isClosed_iff_closure_le.2
    rw [clause3Closure_apply]
    split_ifs with hall
    · exfalso
      obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset F
      obtain ⟨m, hm, hmn⟩ := hall N
      injection hmn with hmn; exact hN (hmn ▸ hm)
    · exact le_rfl⟩

/-- The supremum in `Clause3ClosedSupport` of `clause3FiniteNoYSupport` over all `F : Finset ℕ` is
`⊤` (containing `none`). -/
theorem iSup_clause3FiniteNoYSupport_eq_top :
    (⨆ F : Finset ℕ, clause3FiniteNoYSupport F) = ⊤ := by
  apply top_unique
  intro s _
  have hle (F : Finset ℕ) : clause3FiniteNoYSupport F ≤ ⨆ G : Finset ℕ, clause3FiniteNoYSupport G :=
    le_iSup _ F
  have hall : ∀ n : ℕ, some n ∈ ((⨆ G : Finset ℕ, clause3FiniteNoYSupport G : Clause3ClosedSupport) :
      Set (Option ℕ)) := fun n ↦
    hle {n} ⟨n, Finset.mem_singleton_self n, rfl⟩
  cases s with
  | some n => exact hall n
  | none =>
    have hcl := (⨆ G : Finset ℕ, clause3FiniteNoYSupport G : Clause3ClosedSupport).2.closure_eq
    have hmem : none ∈ clause3Closure
        ((⨆ G : Finset ℕ, clause3FiniteNoYSupport G : Clause3ClosedSupport) : Set (Option ℕ)) := by
      rw [clause3Closure_apply, ite_eq_left hall]
      exact Set.mem_insert _ _
    rwa [hcl] at hmem

/-- **Exact compact-support characterization (`@Yonoha`, `#3300#issuecomment-7943207481`).**
In `Clause3ClosedSupport`, a closed support `S` is lattice-compact (every directed `iSup` above `S`
has a stage above `S`) if and only if `none ∉ S` and `{n | some n ∈ S}` is finite. -/
theorem clause3_compact_closedSupport_iff (S : Clause3ClosedSupport) :
    (∀ {ι : Type} [Nonempty ι] (D : ι → Clause3ClosedSupport),
      Directed (· ≤ ·) D → S ≤ ⨆ i, D i → ∃ i, S ≤ D i) ↔
      none ∉ (S : Set (Option ℕ)) ∧ ({n | some n ∈ (S : Set (Option ℕ))} : Set ℕ).Finite := by
  constructor
  · intro hComp
    have hNoY : none ∉ (S : Set (Option ℕ)) := by
      intro hnone
      have hTop : S ≤ ⨆ F : Finset ℕ, clause3FiniteNoYSupport F := by
        rw [iSup_clause3FiniteNoYSupport_eq_top]; exact le_top
      have hDir : Directed (· ≤ ·) clause3FiniteNoYSupport := fun F G ↦
        ⟨F ∪ G, fun _ ⟨n, hn, h⟩ ↦ ⟨n, Finset.mem_union_left G hn, h⟩,
          fun _ ⟨n, hn, h⟩ ↦ ⟨n, Finset.mem_union_right F hn, h⟩⟩
      obtain ⟨F, hSF⟩ := hComp clause3FiniteNoYSupport hDir hTop
      obtain ⟨_, _, hno⟩ := hSF hnone
      exact absurd hno (by intro hEq; cases hEq)
    refine ⟨hNoY, ?_⟩
    let A : Set ℕ := {n | some n ∈ (S : Set (Option ℕ))}
    let idx := {F : Finset ℕ // (F : Set ℕ) ⊆ A}
    have : Nonempty idx := ⟨⟨∅, by simp⟩⟩
    let D : idx → Clause3ClosedSupport := fun F ↦ clause3FiniteNoYSupport F.1
    have hDir : Directed (· ≤ ·) D := fun F G ↦
      ⟨⟨F.1 ∪ G.1, by
        intro n hn
        rcases Finset.mem_union.1 hn with h | h
        · exact F.2 h
        · exact G.2 h⟩,
        fun _ ⟨n, hn, h⟩ ↦ ⟨n, Finset.mem_union_left G.1 hn, h⟩,
        fun _ ⟨n, hn, h⟩ ↦ ⟨n, Finset.mem_union_right F.1 hn, h⟩⟩
    have hLeSup : S ≤ ⨆ F : idx, D F := by
      intro s hs
      cases s with
      | none => exact (hNoY hs).elim
      | some n =>
        have hF : (({n} : Finset ℕ) : Set ℕ) ⊆ A := by
          intro m hm
          rw [Finset.coe_singleton, Set.mem_singleton_iff] at hm
          subst hm; exact hs
        exact (le_iSup D ⟨{n}, hF⟩) ⟨n, Finset.mem_singleton_self n, rfl⟩
    obtain ⟨F, hSF⟩ := hComp D hDir hLeSup
    refine F.1.finite_toSet.subset fun n hn ↦ ?_
    obtain ⟨m, hm, hmn⟩ := hSF hn
    injection hmn with hmn; rwa [hmn]
  · rintro ⟨hNoY, hFin⟩ ι _ D hDir hSup
    have hMemSup (n : ℕ) (hn : some n ∈ ((⨆ i, D i : Clause3ClosedSupport) : Set (Option ℕ))) :
        ∃ i, some n ∈ (D i : Set (Option ℕ)) := by
      let U : Set (Option ℕ) := ⋃ i, (D i : Set (Option ℕ))
      let Uc : Clause3ClosedSupport := ⟨clause3Closure U, clause3Closure.isClosed_closure U⟩
      have hLe : ⨆ i, D i ≤ Uc := iSup_le fun i ↦
        (Set.subset_iUnion (fun j ↦ (D j : Set (Option ℕ))) i).trans (clause3Closure.le_closure U)
      have hInUc : some n ∈ (Uc : Set (Option ℕ)) := hLe hn
      change some n ∈ clause3Closure U at hInUc
      rw [clause3Closure_apply] at hInUc
      split_ifs at hInUc with hAll
      · rcases Set.mem_insert_iff.1 hInUc with hno | hU
        · exact absurd hno (by intro hEq; cases hEq)
        · exact Set.mem_iUnion.1 hU
      · exact Set.mem_iUnion.1 hInUc
    let F : Finset ℕ := hFin.toFinset
    have hStage : ∀ (G : Finset ℕ), (∀ n ∈ G, some n ∈ (S : Set (Option ℕ))) →
        ∃ i, ∀ n ∈ G, some n ∈ (D i : Set (Option ℕ)) := by
      intro G hG
      induction G using Finset.induction_on with
      | empty => exact ⟨Classical.arbitrary ι, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      | insert a B _ ih =>
        obtain ⟨iB, hiB⟩ := ih fun n hn ↦ hG n (Finset.mem_insert_of_mem hn)
        obtain ⟨ia, hia⟩ := hMemSup a (hSup (hG a (Finset.mem_insert_self a B)))
        obtain ⟨i, h1, h2⟩ := hDir iB ia
        refine ⟨i, fun n hn ↦ ?_⟩
        rcases Finset.mem_insert.1 hn with rfl | hnB
        · exact h2 hia
        · exact h1 (hiB n hnB)
    obtain ⟨i, hi⟩ := hStage F fun n hn ↦ (Set.Finite.mem_toFinset hFin).1 hn
    refine ⟨i, fun s hs ↦ ?_⟩
    cases s with
    | none => exact (hNoY hs).elim
    | some n => exact hi n ((Set.Finite.mem_toFinset hFin).2 hs)

/-- **Printed Clause (3) refutation (truncated side, `@ochachacha` `#3300` & `@Yonoha`
`#3300#issuecomment-7943207481`).** The support `clause3AtomY = clause3Support clause3FixedPointProbe`
is NOT compact in `Clause3ClosedSupport`, failing on the filtered `Finset ℕ`-diagram
`clause3FiniteNoYSupport`. -/
theorem clause3_not_omegaCompact_support_fixedPointProbe :
    ¬ (∀ {ι : Type} [Nonempty ι] (D : ι → Clause3ClosedSupport),
      Directed (· ≤ ·) D → clause3AtomY ≤ ⨆ i, D i → ∃ i, clause3AtomY ≤ D i) := by
  rw [clause3_compact_closedSupport_iff]
  rintro ⟨hNoY, -⟩
  exact hNoY ((mem_clause3AtomY_iff none).2 rfl)

/-- **Printed Clause (3) refutation (ambient side, `@ochachacha` `#3300`).**
`clause3FixedPointProbe` IS ordinary `ω`-compact in `Clause3Alg`
(`coyoneda.obj (op clause3FixedPointProbe)` preserves all small filtered colimits), because the
explicit filtered colimit in `Clause3Alg` adjoins at most one free 2-element involution orbit
(which has no fixed points), so fixed points of `Y` commute with filtered colimits. -/
theorem clause3_preservesFilteredColimits_fixedPointProbe :
    PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op clause3FixedPointProbe)) where
  preserves_filtered_colimits J _ _ :=
    ⟨fun {F} ↦ ⟨fun {c} hc ↦ by
      let FX (n : ℕ) : J ⥤ Type :=
        { obj := fun j ↦ (F.obj j).X n
          map := fun u ↦ TypeCat.ofHom ((F.map u).mapX n) }
      let FY : J ⥤ Type :=
        { obj := fun j ↦ (F.obj j).Y
          map := fun u ↦ TypeCat.ofHom (F.map u).mapY }
      let Xcol (n : ℕ) := (Types.colimitCocone (FX n)).pt
      let Xι (n : ℕ) (j : J) : (F.obj j).X n → Xcol n :=
        (Types.colimitCocone (FX n)).ι.app j
      let Ycol := (Types.colimitCocone FY).pt
      let Yι (j : J) : (F.obj j).Y → Ycol :=
        (Types.colimitCocone FY).ι.app j
      let sYcol : Ycol → Ycol :=
        (Types.colimitCoconeIsColimit FY).desc
          { pt := Ycol
            ι :=
              { app := fun j ↦ TypeCat.ofHom fun y ↦ Yι j ((F.obj j).s y)
                naturality := fun j k u ↦ by
                  ext y
                  change Yι k ((F.obj k).s ((F.map u).mapY y)) = Yι j ((F.obj j).s y)
                  rw [← (F.map u).map_s y]
                  exact ConcreteCategory.congr_hom ((Types.colimitCocone FY).w u) ((F.obj j).s y) } }
      have hsYcol_app (j : J) (y : (F.obj j).Y) : sYcol (Yι j y) = Yι j ((F.obj j).s y) :=
        ConcreteCategory.congr_hom ((Types.colimitCoconeIsColimit FY).fac _ j) y
      have hsYcol_invol (z : Ycol) : sYcol (sYcol z) = z := by
        obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit
          (Types.colimitCoconeIsColimit FY) z
        rw [hsYcol_app, hsYcol_app, (F.obj j).s_invol]
      let HasStageAllX : Prop := ∃ j : J, ∀ n : ℕ, Nonempty ((F.obj j).X n)
      let AllColX : Prop := ∀ n : ℕ, Nonempty (Xcol n)
      let NeedFreeOrbit : Prop := ¬ HasStageAllX ∧ AllColX
      let Ypt : Type := Sum Ycol (PLift NeedFreeOrbit × Bool)
      let sPt : Ypt → Ypt := fun z ↦ match z with
        | Sum.inl y => Sum.inl (sYcol y)
        | Sum.inr ⟨h, b⟩ => Sum.inr ⟨h, !b⟩
      have hsPt_invol (z : Ypt) : sPt (sPt z) = z := by
        rcases z with y | ⟨h, b⟩
        · exact congrArg Sum.inl (hsYcol_invol y)
        · simp [sPt]
      have hStageMarkEq : ∀ (j₁ j₂ : J) (t₁ : (n : ℕ) → (F.obj j₁).X n)
          (t₂ : (n : ℕ) → (F.obj j₂).X n),
          Yι j₁ ((F.obj j₁).mark t₁) = Yι j₂ ((F.obj j₂).mark t₂) := by
        intro j₁ j₂ t₁ t₂
        let k := CategoryTheory.IsFiltered.max j₁ j₂
        let u₁ : j₁ ⟶ k := CategoryTheory.IsFiltered.leftToMax j₁ j₂
        let u₂ : j₂ ⟶ k := CategoryTheory.IsFiltered.rightToMax j₁ j₂
        have h1 : Yι j₁ ((F.obj j₁).mark t₁) = Yι k ((F.map u₁).mapY ((F.obj j₁).mark t₁)) :=
          (ConcreteCategory.congr_hom ((Types.colimitCocone FY).w u₁) ((F.obj j₁).mark t₁)).symm
        have h2 : Yι j₂ ((F.obj j₂).mark t₂) = Yι k ((F.map u₂).mapY ((F.obj j₂).mark t₂)) :=
          (ConcreteCategory.congr_hom ((Types.colimitCocone FY).w u₂) ((F.obj j₂).mark t₂)).symm
        rw [h1, h2, (F.map u₁).map_mark, (F.map u₂).map_mark, (F.obj k).mark_const]
      let markPt (t : (n : ℕ) → Xcol n) : Ypt :=
        if h : HasStageAllX then
          Sum.inl (Yι h.choose ((F.obj h.choose).mark fun n ↦ (h.choose_spec n).some))
        else
          Sum.inr ⟨⟨⟨h, fun n ↦ ⟨t n⟩⟩⟩, false⟩
      have hmarkPt_const (t₁ t₂ : (n : ℕ) → Xcol n) : markPt t₁ = markPt t₂ := by
        by_cases h : HasStageAllX <;> simp [markPt, h]
      let colAlg : Clause3Alg :=
        { X := Xcol, Y := Ypt, s := sPt, s_invol := hsPt_invol,
          mark := markPt, mark_const := hmarkPt_const }
      let c₀ : Cocone F :=
        { pt := colAlg
          ι :=
            { app := fun j ↦
                { mapX := fun n ↦ Xι n j
                  mapY := fun y ↦ Sum.inl (Yι j y)
                  map_s := fun y ↦ congrArg Sum.inl (hsYcol_app j y).symm
                  map_mark := fun t ↦ by
                    have hHas : HasStageAllX := ⟨j, fun n ↦ ⟨t n⟩⟩
                    change Sum.inl (Yι j ((F.obj j).mark t)) = markPt (fun n ↦ Xι n j (t n))
                    dsimp only [markPt]
                    rw [dite_eq_left hHas]
                    exact congrArg Sum.inl (hStageMarkEq j hHas.choose t _) }
              naturality := fun j k u ↦ Clause3Alg.hom_ext
                (fun n x ↦ ConcreteCategory.congr_hom ((Types.colimitCocone (FX n)).w u) x)
                (fun y ↦ congrArg Sum.inl
                  (ConcreteCategory.congr_hom ((Types.colimitCocone FY).w u) y)) } }
      let descX (s : Cocone F) (n : ℕ) : Xcol n → s.pt.X n :=
        (Types.colimitCoconeIsColimit (FX n)).desc
          { pt := s.pt.X n
            ι :=
              { app := fun j ↦ TypeCat.ofHom ((s.ι.app j).mapX n)
                naturality := fun j k u ↦ by
                  ext x
                  exact congrArg (fun φ : F.obj j ⟶ s.pt ↦ φ.mapX n x) (s.w u) } }
      let descY (s : Cocone F) : Ycol → s.pt.Y :=
        (Types.colimitCoconeIsColimit FY).desc
          { pt := s.pt.Y
            ι :=
              { app := fun j ↦ TypeCat.ofHom (s.ι.app j).mapY
                naturality := fun j k u ↦ by
                  ext y
                  exact congrArg (fun φ : F.obj j ⟶ s.pt ↦ φ.mapY y) (s.w u) } }
      have hdescX_app (s : Cocone F) (n : ℕ) (j : J) (x : (F.obj j).X n) :
          descX s n (Xι n j x) = (s.ι.app j).mapX n x :=
        ConcreteCategory.congr_hom ((Types.colimitCoconeIsColimit (FX n)).fac _ j) x
      have hdescY_app (s : Cocone F) (j : J) (y : (F.obj j).Y) :
          descY s (Yι j y) = (s.ι.app j).mapY y :=
        ConcreteCategory.congr_hom ((Types.colimitCoconeIsColimit FY).fac _ j) y
      let descMapY (s : Cocone F) : Ypt → s.pt.Y := fun z ↦ match z with
        | Sum.inl y => descY s y
        | Sum.inr p =>
          if p.2 then s.pt.s (s.pt.mark fun n ↦ descX s n (p.1.down.2 n).some)
          else s.pt.mark fun n ↦ descX s n (p.1.down.2 n).some
      let descHom (s : Cocone F) : colAlg ⟶ s.pt :=
        { mapX := descX s
          mapY := descMapY s
          map_s := fun z ↦ by
            rcases z with y | ⟨h, b⟩
            · obtain ⟨j, y₀, rfl⟩ := Types.jointly_surjective_of_isColimit
                (Types.colimitCoconeIsColimit FY) y
              change descY s (sYcol (Yι j y₀)) = s.pt.s (descY s (Yι j y₀))
              rw [hsYcol_app, hdescY_app, hdescY_app, (s.ι.app j).map_s]
              rfl
            · cases b with
              | false => rfl
              | true => exact (s.pt.s_invol _).symm
          map_mark := fun t ↦ by
            change descMapY s (markPt t) = s.pt.mark fun n ↦ descX s n (t n)
            dsimp only [markPt]
            split_ifs with hHas
            · change descY s (Yι hHas.choose _) = _
              rw [hdescY_app, (s.ι.app hHas.choose).map_mark]
              exact s.pt.mark_const _ _
            · exact s.pt.mark_const _ _ }
      have hc₀ : IsColimit c₀ :=
        { desc := descHom
          fac := fun s j ↦ Clause3Alg.hom_ext
            (fun n x ↦ hdescX_app s n j x)
            (fun y ↦ hdescY_app s j y)
          uniq := fun s m hm ↦ Clause3Alg.hom_ext
            (fun n z ↦ by
              obtain ⟨j, x, rfl⟩ := Types.jointly_surjective_of_isColimit
                (Types.colimitCoconeIsColimit (FX n)) z
              exact (congrArg (fun φ : F.obj j ⟶ s.pt ↦ φ.mapX n x) (hm j)).trans
                (hdescX_app s n j x).symm)
            (fun z ↦ by
              rcases z with y | ⟨h, b⟩
              · obtain ⟨j, y₀, rfl⟩ := Types.jointly_surjective_of_isColimit
                  (Types.colimitCoconeIsColimit FY) y
                exact (congrArg (fun φ : F.obj j ⟶ s.pt ↦ φ.mapY y₀) (hm j)).trans
                  (hdescY_app s j y₀).symm
              · let t : (n : ℕ) → Xcol n := fun n ↦ (h.down.2 n).some
                have hmark : colAlg.mark t = Sum.inr ⟨h, false⟩ := by
                  dsimp only [colAlg, markPt]
                  rw [dite_eq_right h.down.1]
                cases b with
                | false =>
                  exact (congrArg m.mapY hmark.symm).trans
                    ((m.map_mark t).trans (s.pt.mark_const _ _))
                | true =>
                  have hsmark : colAlg.s (colAlg.mark t) = Sum.inr ⟨h, true⟩ := by
                    rw [hmark]; rfl
                  exact (congrArg m.mapY hsmark.symm).trans
                    ((m.map_s (colAlg.mark t)).trans
                      (congrArg s.pt.s ((m.map_mark t).trans (s.pt.mark_const _ _)))) ) }
      have hc₀Fix : IsColimit ((coyoneda.obj (op clause3FixedPointProbe)).mapCocone c₀) := by
        refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
        · intro f
          have hFix : sPt (f.mapY PUnit.unit) = f.mapY PUnit.unit := (f.map_s PUnit.unit).symm
          rcases hf : f.mapY PUnit.unit with y | ⟨h, b⟩
          · obtain ⟨j, y₀, rfl⟩ := Types.jointly_surjective_of_isColimit
              (Types.colimitCoconeIsColimit FY) y
            rw [hf] at hFix
            have hsEq : Yι j ((F.obj j).s y₀) = Yι j y₀ := by
              have h1 := Sum.inl.inj hFix
              rwa [hsYcol_app] at h1
            obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff'
              (Types.colimitCoconeIsColimit FY) ((F.obj j).s y₀) y₀).1 hsEq
            have hFixK : (F.obj k).s ((F.map u).mapY y₀) = (F.map u).mapY y₀ := by
              have h1 : (F.map u).mapY ((F.obj j).s y₀) = (F.map u).mapY y₀ := hu
              rwa [(F.map u).map_s] at h1
            let g : clause3FixedPointProbe ⟶ F.obj k :=
              (clause3FixedPointProbeHomEquiv (F.obj k)).symm ⟨(F.map u).mapY y₀, hFixK⟩
            refine ⟨k, g, Clause3Alg.hom_ext (fun _ x ↦ x.elim) (fun x ↦ ?_)⟩
            cases x
            change f.mapY PUnit.unit = Sum.inl (Yι k ((F.map u).mapY y₀))
            rw [hf]
            exact (congrArg Sum.inl (ConcreteCategory.congr_hom ((Types.colimitCocone FY).w u) y₀)).symm
          · exfalso
            rw [hf] at hFix
            have hb : (!b) = b := congrArg Prod.snd (Sum.inr.inj hFix)
            cases b <;> simp at hb
        · intro j f₁ f₂ hEq
          have hYeq : Yι j (f₁.mapY PUnit.unit) = Yι j (f₂.mapY PUnit.unit) :=
            Sum.inl.inj (congrArg (fun φ : clause3FixedPointProbe ⟶ colAlg ↦ φ.mapY PUnit.unit) hEq)
          obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff'
            (Types.colimitCoconeIsColimit FY) (f₁.mapY PUnit.unit) (f₂.mapY PUnit.unit)).1 hYeq
          refine ⟨k, u, Clause3Alg.hom_ext (fun _ x ↦ x.elim) (fun x ↦ ?_)⟩
          cases x
          exact hu
      let eMapCoc : (coyoneda.obj (op clause3FixedPointProbe)).mapCocone c₀ ≅
          (coyoneda.obj (op clause3FixedPointProbe)).mapCocone c :=
        Cocone.ext ((coyoneda.obj (op clause3FixedPointProbe)).mapIso
          (hc₀.coconePointUniqueUpToIso hc)) fun j ↦ by
            ext φ
            change φ ≫ c₀.ι.app j ≫ (hc₀.coconePointUniqueUpToIso hc).hom = φ ≫ c.ι.app j
            rw [hc₀.comp_coconePointUniqueUpToIso_hom hc j]
      exact ⟨hc₀Fix.ofIsoColimit eMapCoc⟩⟩⟩

end Erratum3300

end

end HigherToposTheory
