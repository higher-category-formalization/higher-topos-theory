module

public import HigherToposTheory.Chapter5.AccessibleSubcategoryIntersections
public import HigherToposTheory.Chapter5.LiteralAccessibleProducts
public import HigherToposTheory.Chapter6.LiteralAccessibility

import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.SmallSubcomplexIndex
import HigherToposTheory.Chapter5.AccessibleCompactRanks
import HigherToposTheory.Chapter5.AccessibleCoproducts
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter5.CompactGeneratorFilteredSlices
import HigherToposTheory.Chapter5.CompactGeneratorSlices
import HigherToposTheory.Chapter5.CompactSmallColimits
import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.WellOrderedDiagrams
import HigherToposTheory.Chapter6.AccessibleInvertedObjects
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.CompactSubobjectStability.SubobjectBoundedness
import HigherToposTheory.Chapter6.OvercategoryAccessibility
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import HigherToposTheory.Chapter7.ColouredWellOrder
import all HigherToposTheory.Chapter5.AccessibleFunctorQuasicategories
import all HigherToposTheory.Chapter5.ContinuousFunctorLimits
import all LeanFormalizations.Quasicategories.PosetNerveSubsets
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.Order.Prod.Lex.Basic

/-!
# Intersections of accessible subcategories (HTT Proposition 5.4.7.10)

This module proves [HTT Proposition 5.4.7.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470)
(April 9, 2017, printed p. 452) **unconditionally** for replete (equivalence-stable) accessible
subcategories of an accessible ∞-category `C : SSet.{u + 1}`:

> Let `C` be an accessible ∞-category and `{D_a ⊆ C}_{a ∈ A}` a `u`-small family of accessible
> subcategories of `C`, each closed under equivalence in `C`. Then `⋂_a D_a` is an accessible
> subcategory of `C`.

## Source erratum (Hub #3700)

The printed statement of HTT Proposition 5.4.7.10 omits the hypothesis that each accessible
subcategory `D_a ⊆ C` is **stable under equivalence (replete)** in `C`. In HTT §1.2.11,
subcategories are not required to be replete, and HTT states stability under equivalence
explicitly where needed (e.g. printed p. 483). Without repleteness, the printed statement fails:
take `C = N(Set)` and let `D₁`, `D₂` omit two complementary nonempty classes of sets of
cardinality `ℵ₁`; both inclusions are categorical equivalences (hence accessible subcategories),
but `D₁ ∩ D₂` omits all sets of cardinality `ℵ₁` and is not closed under `κ`-filtered colimits
in `C` for any regular cardinal `κ`. Every main theorem here therefore carries the explicit
repleteness hypothesis `[∀ a, (P a).IsClosedUnderIsomorphisms]`.

## Proof strategy

Rather than reducing to Joyal homotopy pullbacks (HTT Proposition 5.4.6.6), we prove
Proposition 5.4.7.10 directly by transfinite interleaving:

1. Raise the accessibility and continuity ranks of `C` and all `D_a` to a common regular cardinal
   `κ` with `#A < κ`, then choose a regular cardinal `τ ≫ κ` (`τ = succ (2 ^ μ)`) so that every
   `κ`-compact generator of every `D_a` is `τ`-compact in `C`, and `C` and all `D_a` are
   `τ`-accessible (HTT Proposition 5.4.2.9).
2. Fix `x ∈ ⋂_a D_a` and let `Y_C = (C^τ)_{/x}` and `Y_All = (D ∩ C^τ)_{/x}` be the canonical
   compact-generator slices. By HTT Lemma 5.4.2.8 (`exists_subdiagram_decomposition`) and
   compactness of objects in `Y_C` (`exists_triangle_along_filteredConeLeg`), every object of `Y_C`
   admits an arrow in `Y_C` to an object lying in `D_a`, for each `a ∈ A`.
3. For any `τ`-small diagram `p : L ⟶ Y_C`, construct a `κ`-filtered well-ordered diagram
   `G : nerve J ⟶ (Y_C)_{p/}` indexed by an `A`-coloured well-ordered set `J` of size `κ < τ`
   (`exists_nerve_hom_of_forall_exists_extension`) whose `j`-th vertex lies in `D_{col j}`.
   Its colimit in `C` is `τ`-compact (as a `τ`-small colimit of `τ`-compact objects) and lies in
   every `D_a` (since each colour `{j | col j = a}` is cofinal and `κ`-filtered, and `D_a` is
   replete and closed under `κ`-filtered colimits in `C`). Lifting the cone to `Y_C` and along
   `(Y_C)_{p/} ⟶ Y_C` produces a cone on `p` with apex in `Y_All`.
4. This immediately shows that `Y_All` is `τ`-filtered and `Y_All ↪ Y_C` is cofinal, so `x` is the
   colimit of the essentially small `τ`-filtered diagram `Y_All → C` of `τ`-compact objects in `D`.
   `isKappaAccessibleQuasicategory_fullSubcategory_of_filteredColimits` then yields accessibility
   of `⋂_a D_a` and `τ`-continuity of its inclusion.

## Main declarations

* `isAccessibleFullSubcategory_iInter`, `isAccessibleFullSubcategory_iInter_of_small`:
  unconditional HTT Proposition 5.4.7.10 in the compact-generation vocabulary
  (`IsAccessibleQuasicategory`, `IsAccessibleFullSubcategory`).
* `isIndAccessibleSubcategory_iInter`, `isIndAccessibleSubcategory_iInter_of_small`:
  unconditional HTT Proposition 5.4.7.10 under the literal `Ind_κ` definitions of HTT Definitions
  5.4.2.1, 5.4.2.5, and 5.4.7.8 (`IsIndAccessible`, `IsIndAccessibleSubcategory`).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.FunctorAccessibility
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

namespace AccessibleIntersections

/-! ### Section 1: `A`-coloured well-ordered sets -/

/-- For any regular cardinal `κ`, regular `τ` with `κ < τ`, and nonempty `u`-small colour type `A`
with `HasCardinalLT A κ`, there is a well-ordered set `J : Type (u + 1)` with `Small.{u} J`,
`HasCardinalLT J τ`, `IsKappaFiltered (nerve J) κ`, and a colouring `col : J → A` such that each
colour `{j | col j = a}` is cofinal in `J` and has `κ`-filtered nerve. -/
private theorem exists_colouredWellOrder_of_small {κ τ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hκτ : κ < τ) {A : Type u} [Nonempty A] (hA : HasCardinalLT A κ) :
    ∃ (J : Type (u + 1)) (_ : LinearOrder J) (_ : WellFoundedLT J) (_ : OrderBot J)
      (_ : Small.{u} J) (_ : HasCardinalLT J τ) (_ : IsKappaFiltered (nerve J) κ) (col : J → A),
      ∀ a : A,
        IsCofinal (nerveSubsetInclusion ({j | col j = a} : Set J)) ∧
          IsKappaFiltered (nerve ({j | col j = a} : Set J)) κ := by
  classical
  have : Fact κ.IsRegular := ⟨hκ⟩
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  have : Nonempty κ.ord.ToType := by
    rw [Ordinal.nonempty_toType_iff]
    exact fun h ↦ hκ.ne_zero (Cardinal.ord_eq_zero.1 h)
  let : LinearOrder A := linearOrderOfSTO WellOrderingRel
  have : WellFoundedLT A := (WellOrderingRel.isWellOrder (α := A)).wf
  let I := ULift.{u + 1} κ.ord.ToType
  let A' := ULift.{u + 1} A
  let J := I ×ₗ A'
  have : WellFoundedLT J := inferInstance
  have : Nonempty J := inferInstance
  let : OrderBot J := WellFoundedLT.toOrderBot J
  let col : J → A := fun j ↦ (ofLex j).2.down
  have key (a : A) (S : Set J) (hS : HasCardinalLT S κ) :
      ∃ j : J, col j = a ∧ ∀ i ∈ S, i ≤ j := by
    let f : S → κ.ord.ToType := fun i ↦ (ofLex i.1).1.down
    obtain ⟨α, hα⟩ : ∃ α, ∀ i, f i ≤ α :=
      ⟨IsCardinalFiltered.max f hS, fun i ↦ leOfHom (IsCardinalFiltered.toMax f hS i)⟩
    obtain ⟨α', hα'⟩ := exists_gt α
    refine ⟨toLex (ULift.up α', ULift.up a), rfl, fun i hi ↦ ?_⟩
    exact (Prod.Lex.lt_iff.2 (.inl ((hα ⟨i, hi⟩).trans_lt hα'))).le
  have hJfilt : IsKappaFiltered (nerve J) κ := by
    refine (isKappaFiltered_nerve_iff hκ).2 fun S hS ↦ ?_
    obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨j, -, hj⟩ := key a₀ S hS
    exact ⟨j, hj⟩
  have hJequiv : J ≃ κ.ord.ToType × A :=
    { toFun j := ((ofLex j).1.down, (ofLex j).2.down)
      invFun p := toLex (ULift.up p.1, ULift.up p.2)
      left_inv j := by rfl
      right_inv p := by rfl }
  have hSmallJ : Small.{u} J := small_of_injective hJequiv.injective
  have hJlt : HasCardinalLT J τ := by
    rw [hasCardinalLT_iff_of_equiv hJequiv τ, hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_prod,
      Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_toType, Cardinal.card_ord]
    have hA_le : Cardinal.mk A ≤ κ :=
      ((hasCardinalLT_iff_cardinal_mk_lt A κ).1 hA).le
    calc
      κ * Cardinal.mk A ≤ κ * κ := mul_le_mul_right hA_le κ
      _ = κ := Cardinal.mul_eq_self hκ.aleph0_le
      _ < τ := hκτ
  exact ⟨J, inferInstance, inferInstance, inferInstance, hSmallJ, hJlt, hJfilt, col, fun a ↦
    isCofinal_and_isKappaFiltered_of_forall_exists _ hκ (key a)⟩

/-! ### Section 2: Compact presentations and colour steps in `C^τ_{/x}` -/

/-- The `τ`-compact vertices of `C : SSet.{u + 1}` (tested on `u`-small shapes). -/
private abbrev smallCompactProp (C : SSet.{u + 1}) (τ : Cardinal.{u}) :
    ObjectProperty C.HomotopyCategory :=
  fun x ↦ IsKappaCompactObject.{u + 1, u, u} τ (HomotopyCategory.objEquiv x)

private theorem areHomotopic_const_of_iso {X : SSet.{u + 1}} [X.Quasicategory] {x y : X _⦋0⦌}
    (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    AreHomotopic (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) (SSet.const y) := by
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have h := (areHomotopic_const_of_isIso f
    (show IsIso (HomotopyCategory.homMk f) from hf ▸ Iso.isIso_hom i)).comp_left
      (stdSimplex.δ (0 : Fin 2))
  rwa [SSet.comp_const, stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq,
    SSet.yonedaEquiv_symm_zero] at h

private theorem point_comp_eq_const {J X : SSet.{u + 1}} (c : simplicialRightCone J ⟶ X) :
    simplicialRightConePoint.app J ≫ c =
      SSet.const (c.app (op ⦋0⦌) (simplicialRightConeVertex J)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rfl

private instance mono_simplicialRightConePoint (J : SSet.{u + 1}) :
    Mono (simplicialRightConePoint.app J) :=
  ⟨fun g h _ ↦ stdSimplex.isTerminalObj₀.hom_ext g h⟩

private theorem small_nerve_of_small (A : Type (u + 1)) [PartialOrder A] [Small.{u} A] :
    FunctorToTypes.Small.{u} (nerve A) := fun d ↦
  small_of_injective (f := fun (x : (nerve A).obj d) i ↦ x.obj i)
    fun a b h ↦ ComposableArrows.ext (congrFun h) (by subsingleton)

/-- If `D = fullSubcategory C P` is `κ`-accessible with generators whose images in `C` are
`τ`-compact, `D ↪ C` is `κ`-continuous, `P` is replete, and `HasSharpCardinalBound κ τ`, then
every vertex `x ∈ D` is strictly the apex of a small `τ`-filtered colimit cone in `C` whose base
vertices all lie in `D` and are `τ`-compact in `C`. -/
private theorem exists_compactPresentation_in_subcategory
    {C : SSet.{u + 1}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    (hCτ : HasSmallKappaFilteredColimits.{u + 1, u, u} C τ)
    (hτ : τ.IsRegular) (hκτ : HasSharpCardinalBound κ τ)
    {P : ObjectProperty C.HomotopyCategory} [P.IsClosedUnderIsomorphisms]
    {B : SSet.{u + 1}} [B.Quasicategory] [FunctorToTypes.Small.{u} B]
    (hDcol : HasSmallKappaFilteredColimits.{u + 1, u, u} (fullSubcategory C P : SSet.{u + 1}) κ)
    (hι : IsSmallKappaContinuous.{u + 1, u, u} (fullSubcategory C P).ι κ)
    (f : B ⟶ (fullSubcategory C P : SSet.{u + 1}))
    (hCompB : ∀ b : B _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (f.app (op ⦋0⦌) b))
    (hGenB : ∀ x : (fullSubcategory C P : SSet.{u + 1}) _⦋0⦌,
      ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K) (_ : IsKappaFiltered K κ)
        (d : K ⟶ B) (c : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{u + 1})),
        simplicialRightConeDiagram.app K ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
        Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
          HomotopyCategory.mk x))
    (hCompBC : ∀ b : B _⦋0⦌,
      IsKappaCompactObject.{u + 1, u, u} τ (((f ≫ (fullSubcategory C P).ι).app (op ⦋0⦌)) b))
    {x : C _⦋0⦌} (hx : P (HomotopyCategory.mk x)) :
    ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J) (_ : IsKappaFiltered J τ)
      (c : simplicialRightCone J ⟶ C),
      IsColimitDiagram c ∧
      simplicialRightConePoint.app J ≫ c = SSet.const x ∧
      ∀ j : J _⦋0⦌,
        P (HomotopyCategory.mk ((simplicialRightConeDiagram.app J ≫ c).app (op ⦋0⦌) j)) ∧
        IsKappaCompactObject.{u + 1, u, u} τ
          ((simplicialRightConeDiagram.app J ≫ c).app (op ⦋0⦌) j) := by
  let : Fact τ.IsRegular := ⟨hτ⟩
  let D := (fullSubcategory C P : SSet.{u + 1})
  let : D.Quasicategory := fullSubcategory_quasicategory P
  let xD : D _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero P x).2 hx⟩
  obtain ⟨I, hPI, hIfilt, cD, hcDcol, ⟨eD⟩, hStage⟩ :=
    exists_subdiagram_decomposition hDcol hτ hκτ f hCompB hGenB xD
  let : PartialOrder I := hPI
  let J : SSet.{u + 1} := nerve (ULift.{u + 1} I)
  have hSmallJ : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective (f := fun (s : J.obj d) i ↦ (s.obj i).down)
      fun a b h ↦ ComposableArrows.ext (fun i ↦ ULift.down_injective (congrFun h i))
        (by subsingleton)
  have hιτ : IsSmallKappaContinuous.{u + 1, u, u} (fullSubcategory C P).ι τ :=
    hι.of_le_anyShape hτ hκτ.le
  let c₀ : simplicialRightCone J ⟶ C := cD ≫ (fullSubcategory C P).ι
  have hc₀col : IsColimitDiagram c₀ := hιτ.preserves_colimit hIfilt cD hcDcol
  have hStageProp (j : J _⦋0⦌) :
      P (HomotopyCategory.mk ((simplicialRightConeDiagram.app J ≫ c₀).app (op ⦋0⦌) j)) ∧
      IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialRightConeDiagram.app J ≫ c₀).app (op ⦋0⦌) j) := by
    have hP_j : P (HomotopyCategory.mk ((simplicialRightConeDiagram.app J ≫ c₀).app (op ⦋0⦌) j)) := by
      have hval := ((simplicialRightConeDiagram.app J ≫ cD).app (op ⦋0⦌) j).property
      exact (mem_fullSubcategory_obj_zero P _).1 hval
    refine ⟨hP_j, ?_⟩
    let i : I := (nerveEquiv j).down
    have hj : nerveEquiv.symm (ULift.up i) = j := Equiv.symm_apply_apply nerveEquiv j
    obtain ⟨Q, hPQ, hQcard, hQfilt, dQ, cQ, hcQbase, hcQcol, hcQapex, -⟩ := hStage i
    let : PartialOrder Q := hPQ
    have hSmallQ : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} Q)) := fun d ↦
      small_of_injective (f := fun (s : (nerve (ULift.{u + 1} Q)).obj d) r ↦ (s.obj r).down)
        fun a b h ↦ ComposableArrows.ext (fun r ↦ ULift.down_injective (congrFun h r))
          (by subsingleton)
    have hQlt : HasCardinalLT (nerve (ULift.{u + 1} Q)).N τ :=
      hasCardinalLT_nerve_of_partialOrder hτ.aleph0_le
        (hQcard.of_injective ULift.down ULift.down_injective)
    have hcQ_C : IsColimitDiagram (cQ ≫ (fullSubcategory C P).ι) :=
      hι.preserves_colimit hQfilt cQ hcQcol
    have hCompApex : IsKappaCompactObject.{u + 1, u, u} τ
        (SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ (cQ ≫ (fullSubcategory C P).ι))) := by
      refine IsColimitDiagram.isKappaCompactObject_of_vertexwise hCτ hQlt hcQ_C fun q ↦ ?_
      have hbase : simplicialRightConeDiagram.app _ ≫ (cQ ≫ (fullSubcategory C P).ι) =
          dQ ≫ (f ≫ (fullSubcategory C P).ι) := by
        rw [← Category.assoc, hcQbase, Category.assoc]
      rw [hbase]
      exact hCompBC (dQ.app (op ⦋0⦌) q)
    have hApexEq : SSet.yonedaEquiv
        (simplicialRightConePoint.app _ ≫ (cQ ≫ (fullSubcategory C P).ι)) =
        (simplicialRightConeDiagram.app J ≫ c₀).app (op ⦋0⦌) j := by
      have h1 : SSet.yonedaEquiv
          (simplicialRightConePoint.app _ ≫ (cQ ≫ (fullSubcategory C P).ι)) =
          (fullSubcategory C P).ι.app (op ⦋0⦌) (colimitConeApex cQ) := by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        rfl
      rw [h1, hcQapex, hj]
      rfl
    exact hApexEq ▸ hCompApex
  have heC : HomotopyCategory.mk (c₀.app (op ⦋0⦌) (simplicialRightConeVertex J)) ≅
      HomotopyCategory.mk x := by
    have h1 : c₀.app (op ⦋0⦌) (simplicialRightConeVertex J) =
        (fullSubcategory C P).ι.app (op ⦋0⦌) (colimitConeApex cD) := by
      change (fullSubcategory C P).ι.app (op ⦋0⦌) (cD.app (op ⦋0⦌) (simplicialRightConeVertex J)) = _
      congr 1
    have h2 : (mapHomotopyCategory (fullSubcategory C P).ι).obj (HomotopyCategory.mk xD) =
        HomotopyCategory.mk x := rfl
    exact eqToIso (congrArg HomotopyCategory.mk h1) ≪≫
      (mapHomotopyCategory (fullSubcategory C P).ι).mapIso eD ≪≫ eqToIso h2
  have hHom : AreHomotopic (simplicialRightConePoint.app J ≫ c₀) (SSet.const x) := by
    rw [point_comp_eq_const]
    exact areHomotopic_const_of_iso heC
  obtain ⟨c', hc'x, hc₀c'⟩ :=
    exists_homotopic_extension_of_base (simplicialRightConePoint.app J) c₀ hHom
  refine ⟨J, hSmallJ, hIfilt, c', (isColimitDiagram_iff_of_areHomotopic hc₀c').1 hc₀col, hc'x,
    fun j ↦ ?_⟩
  have hbase' : AreHomotopic (simplicialRightConeDiagram.app J ≫ c₀)
      (simplicialRightConeDiagram.app J ≫ c') :=
    hc₀c'.comp_left (simplicialRightConeDiagram.app J)
  obtain ⟨ej⟩ := hbase'.nonempty_vertex_iso j
  exact ⟨P.prop_of_iso ej (hStageProp j).1, (hStageProp j).2.of_iso ej⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every vertex `y` of the canonical compact-generator slice `Y_C = (C^τ)_{/x}` admits an edge
`e : Δ[1] ⟶ Y_C` starting at `y` whose target projects into `D = fullSubcategory C P`, whenever
`x` has a `τ`-filtered presentation by objects of `D ∩ C^τ`. -/
private theorem exists_edge_in_compactSlice_to_subcategory
    {C : SSet.{u + 1}} [C.Quasicategory] {τ : Cardinal.{u}}
    {P : ObjectProperty C.HomotopyCategory}
    {x : C _⦋0⦌}
    {J : SSet.{u + 1}} [FunctorToTypes.Small.{u} J] (hJ : IsKappaFiltered J τ)
    (c : simplicialRightCone J ⟶ C) (hc : IsColimitDiagram c)
    (hcx : simplicialRightConePoint.app J ≫ c = SSet.const x)
    (hcBase : ∀ j : J _⦋0⦌,
      P (HomotopyCategory.mk ((simplicialRightConeDiagram.app J ≫ c).app (op ⦋0⦌) j)) ∧
      IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialRightConeDiagram.app J ≫ c).app (op ⦋0⦌) j))
    (y : (joinComma (fullSubcategory C (smallCompactProp C τ)).ι (SSet.const x)) _⦋0⦌) :
    ∃ e : (Δ[1] : SSet.{u + 1}) ⟶
        joinComma (fullSubcategory C (smallCompactProp C τ)).ι (SSet.const x),
      stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const y ∧
      P (HomotopyCategory.mk
        (SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 2) ≫ e) ≫
          pullback.fst _ _ ≫ simplicialOvercategoryProjection (SSet.const x)))) := by
  let Q := smallCompactProp C τ
  let Y := joinComma (fullSubcategory C Q).ι (SSet.const x)
  let π₁ : Y ⟶ simplicialOvercategory (SSet.const x) := pullback.fst _ _
  let π₂ : Y ⟶ (fullSubcategory C Q : SSet.{u + 1}) := pullback.snd _ _
  let yOver : (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const x) := SSet.const y ≫ π₁
  let yJoin : simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ C :=
    (simplicialOvercategoryHomEquiv (SSet.const x) Δ[0] yOver).val
  have hyJoin_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ yJoin = SSet.const x :=
    (simplicialOvercategoryHomEquiv (SSet.const x) Δ[0] yOver).property
  have hyJoin_inl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ yJoin =
      yOver ≫ simplicialOvercategoryProjection (SSet.const x) :=
    (simplicialOvercategoryProjection_homEquiv (SSet.const x) yOver).symm
  let w : C _⦋0⦌ := (π₂.app (op ⦋0⦌) y).val
  have hwComp : IsKappaCompactObject.{u + 1, u, u} τ w :=
    (mem_fullSubcategory_obj_zero Q w).1 (π₂.app (op ⦋0⦌) y).property
  have hwEq : yOver ≫ simplicialOvercategoryProjection (SSet.const x) = SSet.const w := by
    dsimp only [yOver, π₁]
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.const_comp]
    rfl
  let gMap : (Δ[1] : SSet.{u + 1}) ⟶ C := (simplicialJoinStdIso 0 0).inv ≫ yJoin
  have hδ₁00 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 0 0]
    change stdSimplex.map _ = stdSimplex.map _
    congr 1; ext i; fin_cases i; rfl
  have hδ₀00 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr 0 0]
    change stdSimplex.map _ = stdSimplex.map _
    congr 1; ext i; fin_cases i; rfl
  let g : C.Edge w x := Edge.mk (SSet.yonedaEquiv gMap)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ₁00, hyJoin_inl, hwEq,
        SSet.yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ₀00, hyJoin_inr,
        SSet.yonedaEquiv_const])
  obtain ⟨k, T, hT₀, hT₁⟩ := hwComp.exists_triangle_along_filteredConeLeg hJ c hc hcx g
  let Φ : simplicialJoin (Δ[1] : SSet.{u + 1}) Δ[0] ⟶ C := (simplicialJoinStdIso 1 0).hom ≫ T
  have hΦ_inr : simplicialJoinInr (Δ[1] : SSet.{u + 1}) Δ[0] ≫ Φ = SSet.const x := by
    dsimp only [Φ]
    have h : simplicialJoinInr (Δ[1] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 1 0).hom =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      rw [simplicialJoinStdIso_inr 1 0]
      change stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← stdSimplex.map_comp]
      congr 1; ext i; fin_cases i; rfl
    rw [← Category.assoc, h, Category.assoc, hT₀, ← Category.assoc, hδ₀00]
    have hpt : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫
        simplicialRightConeFunctor.map (SSet.const k) = simplicialRightConePoint.app J :=
      (simplicialRightConePoint.naturality (SSet.const k)).symm.trans (Category.id_comp _)
    rw [← Category.assoc, hpt, hcx]
  let eOver : (Δ[1] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const x) :=
    (simplicialOvercategoryHomEquiv (SSet.const x) Δ[1]).symm ⟨Φ, hΦ_inr⟩
  have hδ₁_eOver : stdSimplex.δ (1 : Fin 2) ≫ eOver = yOver := by
    apply (simplicialOvercategoryHomEquiv (SSet.const x) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    change simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      (simplicialJoinStdIso 1 0).hom ≫ T = yJoin
    have hmap : simplicialJoinBifunctor.map
          (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (simplicialJoinStdIso 1 0).hom =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
      have hnat := simplicialJoinStdIso_naturality.{u + 1} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
      have hid : stdSimplex.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 1}) := stdSimplex.map_id ⦋0⦌
      rw [hid] at hnat
      refine hnat.trans ?_
      congr 1
      change stdSimplex.map _ = stdSimplex.map _
      congr 1; ext i; fin_cases i <;> rfl
    rw [← Category.assoc, hmap, Category.assoc, hT₁]
    change (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv gMap) = yJoin
    rw [Equiv.symm_apply_apply]
    exact Iso.hom_inv_id_assoc (simplicialJoinStdIso 0 0) yJoin
  have hproj_eOver : eOver ≫ simplicialOvercategoryProjection (SSet.const x) =
      stdSimplex.δ (2 : Fin 3) ≫ T := by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    dsimp only [Φ]
    rw [← Category.assoc, simplicialJoinStdIso_inl 1 0]
    congr 1
    change stdSimplex.map _ = stdSimplex.map _
    congr 1; ext i; fin_cases i <;> rfl
  have hδ₀_proj : stdSimplex.δ (0 : Fin 2) ≫ eOver ≫ simplicialOvercategoryProjection (SSet.const x) =
      SSet.const ((simplicialRightConeDiagram.app J ≫ c).app (op ⦋0⦌) k) := by
    rw [hproj_eOver, ← Category.assoc]
    have hδ : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
      CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _)
    rw [hδ, Category.assoc, hT₀, ← Category.assoc, hδ₁00]
    have hbase : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫
        simplicialRightConeFunctor.map (SSet.const k) =
        SSet.const k ≫ simplicialRightConeDiagram.app J :=
      (simplicialRightConeDiagram.naturality (SSet.const k)).symm
    rw [← Category.assoc, hbase, Category.assoc, SSet.const_comp]
    rfl
  have hδ₁_proj : stdSimplex.δ (1 : Fin 2) ≫ eOver ≫ simplicialOvercategoryProjection (SSet.const x) =
      SSet.const w := by
    rw [← Category.assoc, hδ₁_eOver, hwEq]
  have hRange : Subcomplex.range (eOver ≫ simplicialOvercategoryProjection (SSet.const x)) ≤
      fullSubcategory C Q := by
    apply range_le_fullSubcategory_of_vertices Q
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · have h0 : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
          stdSimplex.δ (1 : Fin 2) := stdSimplex.δ_one_eq_const.symm
      have heq := congrArg SSet.yonedaEquiv hδ₁_proj
      rw [← h0, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at heq
      exact (congrArg (IsKappaCompactObject.{u + 1, u, u} τ) heq).mpr hwComp
    · have h1 : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
          stdSimplex.δ (0 : Fin 2) := stdSimplex.δ_zero_eq_const.symm
      have heq := congrArg SSet.yonedaEquiv hδ₀_proj
      rw [← h1, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at heq
      exact (congrArg (IsKappaCompactObject.{u + 1, u, u} τ) heq).mpr (hcBase k).2
  let e : (Δ[1] : SSet.{u + 1}) ⟶ Y :=
    pullback.lift eOver (Subcomplex.lift _ hRange) (Subcomplex.lift_ι _ _).symm
  refine ⟨e, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      exact hδ₁_eOver
    · apply (cancel_mono (fullSubcategory C Q).ι).1
      rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Subcomplex.lift_ι,
        ← Category.assoc, hδ₁_eOver]
      dsimp only [yOver, π₁]
      rw [Category.assoc, pullback.condition, Category.assoc]
  · rw [Category.assoc, pullback.lift_fst_assoc, hδ₀_proj, SSet.yonedaEquiv_const]
    exact (hcBase k).1

/-! ### Section 3: Transfinite cone extension and cofinality of `(D ∩ C^τ)_{/x}` -/

/-- Lifting an edge along a left fibration from a prescribed starting vertex. -/
private theorem exists_edge_lift_of_isLeftFibration {E B : SSet.{u + 1}}
    {p : E ⟶ B} (hp : IsLeftFibration p) (u : E _⦋0⦌) (e : (Δ[1] : SSet.{u + 1}) ⟶ B)
    (he : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const u ≫ p) :
    ∃ d : (Δ[1] : SSet.{u + 1}) ⟶ E,
      stdSimplex.δ (1 : Fin 2) ≫ d = SSet.const u ∧ d ≫ p = e := by
  have hδ₁ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
    change stdSimplex.map _ = stdSimplex.map _
    congr 1; ext i; fin_cases i; rfl
  have hLA : leftAnodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :=
    hδ₁ ▸ Chapter5.ArrowLimits.leftAnodyneExtensions_firstVertex 1
  have := hLA _ ((isLeftFibration_iff_leftFibrations p).1 hp)
  have sq : CommSq (SSet.const u) (stdSimplex.δ (1 : Fin 2)) p e := ⟨he.symm⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

set_option backward.isDefEq.respectTransparency false in
/-- Given a `τ`-small diagram `p : L ⟶ Y_C = (C^τ)_{/x}`, transfinite interleaving along an
`A`-coloured well-ordered set extends `p` to a right cone `L^▷ ⟶ Y_C` whose cone point lies in
`⋂_a D_a`. -/
private theorem exists_cone_into_intersectionSlice
    {C : SSet.{u + 1}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hCκ : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    {A : Type u} [Nonempty A] (hA : HasCardinalLT A κ)
    (P : A → ObjectProperty C.HomotopyCategory) [∀ a, (P a).IsClosedUnderIsomorphisms]
    (hPcol : ∀ a, ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c →
        (∀ k : K _⦋0⦌, P a (HomotopyCategory.mk
          ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) →
        P a (HomotopyCategory.mk (colimitConeApex c)))
    {x : C _⦋0⦌}
    (hYfilt : IsKappaFiltered
      (joinComma (fullSubcategory C (smallCompactProp C τ)).ι (SSet.const x)) τ)
    (hStep : ∀ a : A, ∀ y : (joinComma (fullSubcategory C (smallCompactProp C τ)).ι
        (SSet.const x)) _⦋0⦌,
      ∃ e : (Δ[1] : SSet.{u + 1}) ⟶
          joinComma (fullSubcategory C (smallCompactProp C τ)).ι (SSet.const x),
        stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const y ∧
        P a (HomotopyCategory.mk
          (SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 2) ≫ e) ≫
            pullback.fst _ _ ≫ simplicialOvercategoryProjection (SSet.const x)))))
    {L : SSet.{u + 1}} (hL : HasCardinalLT L.N τ)
    (p : L ⟶ joinComma (fullSubcategory C (smallCompactProp C τ)).ι (SSet.const x)) :
    ∃ q : simplicialRightCone L ⟶
        joinComma (fullSubcategory C (smallCompactProp C τ)).ι (SSet.const x),
      simplicialRightConeDiagram.app L ≫ q = p ∧
      ∀ a : A, P a (HomotopyCategory.mk
        (SSet.yonedaEquiv (simplicialRightConePoint.app L ≫ q ≫
          pullback.fst _ _ ≫ simplicialOvercategoryProjection (SSet.const x)))) := by
  let Q := smallCompactProp C τ
  let Y := joinComma (fullSubcategory C Q).ι (SSet.const x)
  let projC : Y ⟶ C := pullback.fst _ _ ≫ simplicialOvercategoryProjection (SSet.const x)
  have hYq : Y.Quasicategory := hYfilt.1
  let E := simplicialUndercategory p
  let πp : E ⟶ Y := simplicialUndercategoryProjection p
  have hEfilt : IsKappaFiltered E τ := hYfilt.simplicialUndercategory hL p
  have hEq : E.Quasicategory := hEfilt.1
  have hπp : IsLeftFibration πp := isLeftFibration_simplicialUndercategoryProjection p
  obtain ⟨J, hLin, hWF, hBot, hSmallJ, hJlt, hJfilt, col, hCol⟩ :=
    exists_colouredWellOrder_of_small hκ hκτ hA
  let : LinearOrder J := hLin
  let : WellFoundedLT J := hWF
  let : OrderBot J := hBot
  let : Small.{u} J := hSmallJ
  let R (j : J) (D : nerve (Set.Iic j) ⟶ E) : Prop :=
    P (col j) (HomotopyCategory.mk
      (SSet.yonedaEquiv (nerveLEVertex (⊤ : Set.Iic j) ≫ D ≫ πp ≫ projC)))
  obtain ⟨G, hG⟩ := exists_nerve_hom_of_forall_exists_extension (J := J) (E := E) R fun j D _ ↦ by
    have hIio_lt : HasCardinalLT (Set.Iio j) τ :=
      hJlt.of_injective (Subtype.val : Set.Iio j → J) Subtype.val_injective
    have hN_lt : HasCardinalLT (nerve (Set.Iio j)).N τ :=
      hasCardinalLT_nerve_of_partialOrder hτ.aleph0_le hIio_lt
    obtain ⟨cE, hcE⟩ := hEfilt.2.2 hN_lt D
    let r : Set.Iic j →o WithTop (Set.Iio j) :=
      ⟨fun i ↦ if h : i.val < j then ((⟨i.val, h⟩ : Set.Iio j) : WithTop (Set.Iio j)) else ⊤, by
        intro a b hab
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact WithTop.coe_le_coe.2 hab
        · exact le_top
        · exact (h₁ (lt_of_le_of_lt hab h₂)).elim
        · exact le_rfl⟩
    let D₁ : nerve (Set.Iic j) ⟶ E :=
      nerveMap r.monotone.functor ≫ (nerveWithTopIso (Set.Iio j)).inv ≫ cE
    have hD₁ : nerveSubsetMap Set.Iio_subset_Iic_self ≫ D₁ = D := by
      dsimp only [D₁]
      have h1 : nerveSubsetMap Set.Iio_subset_Iic_self ≫ nerveMap r.monotone.functor =
          nerveMap (withTopCoe (Set.Iio j)).monotone.functor :=
        nerve_hom_ext_of_vertices fun v ↦ dite_eq_left_of_eq_true (eq_true (v.obj 0).property)
      rw [← Category.assoc, h1, ← inl_nerveWithTopIso (Set.Iio j), Category.assoc,
        Iso.hom_inv_id_assoc, hcE]
    let u₀ : E _⦋0⦌ := SSet.yonedaEquiv (nerveLEVertex (⊤ : Set.Iic j) ≫ D₁)
    have hu₀ : nerveLEVertex (⊤ : Set.Iic j) ≫ D₁ = SSet.const u₀ := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    let y₀ : Y _⦋0⦌ := πp.app (op ⦋0⦌) u₀
    obtain ⟨eY, heY₁, heY₀⟩ := hStep (col j) y₀
    have heY₁' : stdSimplex.δ (1 : Fin 2) ≫ eY = SSet.const u₀ ≫ πp := by
      rw [heY₁, SSet.const_comp]
    obtain ⟨dE, hdE₁, hdEπ⟩ := exists_edge_lift_of_isLeftFibration hπp u₀ eY heY₁'
    obtain ⟨D₂, hD₂below, hD₂top, -⟩ :=
      exists_nerve_hom_comp_edge D₁ dE (hdE₁.trans hu₀.symm)
    refine ⟨D₂, ?_, ?_⟩
    · let m : Set.Iio j →o CofinalLinearOrderGluing.belowTop (Set.Iic j) :=
        ⟨fun i ↦ ⟨⟨i.val, i.property.le⟩, fun h ↦ i.property.ne (congrArg Subtype.val h)⟩,
          fun _ _ h ↦ h⟩
      have hm : nerveSubsetMap Set.Iio_subset_Iic_self =
          nerveMap m.monotone.functor ≫
            nerveSubsetInclusion (CofinalLinearOrderGluing.belowTop (Set.Iic j)) :=
        nerve_hom_ext_of_vertices fun _ ↦ rfl
      rw [hm, Category.assoc, hD₂below, ← Category.assoc, ← hm, hD₁]
    · change P (col j) (HomotopyCategory.mk
        (SSet.yonedaEquiv (nerveLEVertex (⊤ : Set.Iic j) ≫ D₂ ≫ πp ≫ projC)))
      rw [← Category.assoc, ← Category.assoc, hD₂top, Category.assoc, Category.assoc,
        reassoc_of% hdEπ]
      exact heY₀
  have hSmallNJ : FunctorToTypes.Small.{u} (nerve J) := small_nerve_of_small J
  obtain ⟨cC, hcCbase, hcCcol⟩ := hCκ.exists_colimit hJfilt (G ≫ πp ≫ projC)
  have hCτ : HasSmallKappaFilteredColimits.{u + 1, u, u} C τ := hCκ.of_le hτ hκτ.le
  have hWcomp : IsKappaCompactObject.{u + 1, u, u} τ (colimitConeApex cC) := by
    have hNJ_lt : HasCardinalLT (nerve J).N τ :=
      hasCardinalLT_nerve_of_partialOrder hτ.aleph0_le hJlt
    refine IsColimitDiagram.isKappaCompactObject_of_vertexwise hCτ hNJ_lt hcCcol fun j ↦ ?_
    rw [hcCbase]
    change IsKappaCompactObject.{u + 1, u, u} τ
      ((G ≫ πp ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const x))
        (fullSubcategory C Q).ι ≫ simplicialOvercategoryProjection (SSet.const x)).app (op ⦋0⦌) j)
    have h1 : ((G ≫ πp ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const x))
          (fullSubcategory C Q).ι ≫ simplicialOvercategoryProjection (SSet.const x)).app
          (op ⦋0⦌) j) =
        ((G ≫ πp ≫ pullback.snd (simplicialOvercategoryProjection (SSet.const x))
          (fullSubcategory C Q).ι ≫ (fullSubcategory C Q).ι).app (op ⦋0⦌) j) := by
      have hEq : G ≫ πp ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const x))
            (fullSubcategory C Q).ι ≫ simplicialOvercategoryProjection (SSet.const x) =
          G ≫ πp ≫ pullback.snd (simplicialOvercategoryProjection (SSet.const x))
            (fullSubcategory C Q).ι ≫ (fullSubcategory C Q).ι := by
        rw [pullback.condition]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hEq (op ⦋0⦌)) j
    rw [h1]
    exact (mem_fullSubcategory_obj_zero Q _).1
      ((G ≫ πp ≫ pullback.snd (simplicialOvercategoryProjection (SSet.const x))
        (fullSubcategory C Q).ι).app (op ⦋0⦌) j).property
  have hWmem (a : A) : P a (HomotopyCategory.mk (colimitConeApex cC)) := by
    let Ta : Set J := {j | col j = a}
    obtain ⟨hTa_cof, hTa_filt⟩ := hCol a
    have hSmallTa : Small.{u} Ta := small_of_injective Subtype.val_injective
    have hSmallNTa : FunctorToTypes.Small.{u} (nerve Ta) := small_nerve_of_small Ta
    let ca : simplicialRightCone (nerve Ta) ⟶ C :=
      simplicialRightConeFunctor.map (nerveSubsetInclusion Ta) ≫ cC
    have hca_col : IsColimitDiagram ca := (hTa_cof.isColimitDiagram_reindex_iff cC).2 hcCcol
    have hca_apex : colimitConeApex ca = colimitConeApex cC := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app (nerve Ta) ≫
        simplicialRightConeFunctor.map (nerveSubsetInclusion Ta) ≫ cC) =
        SSet.yonedaEquiv (simplicialRightConePoint.app (nerve J) ≫ cC)
      have hpt : simplicialRightConePoint.app (nerve Ta) ≫
          simplicialRightConeFunctor.map (nerveSubsetInclusion Ta) =
          simplicialRightConePoint.app (nerve J) :=
        (simplicialRightConePoint.naturality (nerveSubsetInclusion Ta)).symm.trans
          (Category.id_comp _)
      rw [← Category.assoc, hpt]
    rw [← hca_apex]
    refine hPcol a hTa_filt ca hca_col fun k ↦ ?_
    let j : Ta := nerveEquiv k
    have hjk : SSet.const k = nerveLEVertex j := by
      rw [nerveLEVertex_eq_const]
      exact congrArg SSet.const (Equiv.symm_apply_apply nerveEquiv k).symm
    have hbase : simplicialRightConeDiagram.app (nerve Ta) ≫ ca =
        nerveSubsetInclusion Ta ≫ G ≫ πp ≫ projC := by
      dsimp only [ca]
      have hnat : simplicialRightConeDiagram.app (nerve Ta) ≫
          simplicialRightConeFunctor.map (nerveSubsetInclusion Ta) =
          nerveSubsetInclusion Ta ≫ simplicialRightConeDiagram.app (nerve J) :=
        (simplicialRightConeDiagram.naturality (nerveSubsetInclusion Ta)).symm
      rw [← Category.assoc, hnat, Category.assoc, hcCbase]
    have hv : (simplicialRightConeDiagram.app (nerve Ta) ≫ ca).app (op ⦋0⦌) k =
        SSet.yonedaEquiv (nerveLEVertex (⊤ : Set.Iic j.val) ≫
          (nerveSubsetInclusion (Set.Iic j.val) ≫ G) ≫ πp ≫ projC) := by
      have h1 : (simplicialRightConeDiagram.app (nerve Ta) ≫ ca).app (op ⦋0⦌) k =
          SSet.yonedaEquiv (SSet.const k ≫ simplicialRightConeDiagram.app (nerve Ta) ≫ ca) := by
        rw [SSet.const_comp, SSet.yonedaEquiv_const]
        rfl
      have h2 : nerveLEVertex j ≫ nerveSubsetInclusion Ta =
          nerveLEVertex (⊤ : Set.Iic j.val) ≫ nerveSubsetInclusion (Set.Iic j.val) :=
        nerve_hom_ext_of_vertices fun _ ↦ rfl
      rw [h1, hbase, hjk]
      exact congrArg SSet.yonedaEquiv (by simp only [← Category.assoc, h2])
    rw [hv]
    have hj_col : col j.val = a := j.property
    rw [← hj_col]
    exact hG j.val
  obtain ⟨b, hb_base, hb_proj, -⟩ :=
    exists_joinCommaColimit_over Q (SSet.const x) (G ≫ πp) cC
      (hcCbase.trans (Category.assoc _ _ _).symm) hcCcol (by
        have he : cC.app (op ⦋0⦌) (simplicialRightConeVertex (nerve J)) = colimitConeApex cC :=
          (SSet.yonedaEquiv_comp (simplicialRightConePoint.app (nerve J)) cC).symm
        change IsKappaCompactObject.{u + 1, u, u} τ _
        rw [he]
        exact hWcomp)
  let j₀ : (nerve J) _⦋0⦌ := ComposableArrows.mk₀ (⊥ : J)
  let u₀ : E _⦋0⦌ := G.app (op ⦋0⦌) j₀
  let leg₀ : (Δ[1] : SSet.{u + 1}) ⟶ Y :=
    (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const j₀) ≫ b
  have hδ₁00 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 0 0]
    change stdSimplex.map _ = stdSimplex.map _
    congr 1; ext i; fin_cases i; rfl
  have hδ₀00 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr 0 0]
    change stdSimplex.map _ = stdSimplex.map _
    congr 1; ext i; fin_cases i; rfl
  have hleg₀_src : stdSimplex.δ (1 : Fin 2) ≫ leg₀ = SSet.const u₀ ≫ πp := by
    dsimp only [leg₀]
    have hnat : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫
        simplicialRightConeFunctor.map (SSet.const j₀) =
        SSet.const j₀ ≫ simplicialRightConeDiagram.app (nerve J) :=
      (simplicialRightConeDiagram.naturality (SSet.const j₀)).symm
    rw [← Category.assoc, hδ₁00, ← Category.assoc, hnat, Category.assoc, hb_base,
      ← Category.assoc, SSet.const_comp]
  obtain ⟨dE, -, hdEπ⟩ := exists_edge_lift_of_isLeftFibration hπp u₀ leg₀ hleg₀_src
  let vEnd : (Δ[0] : SSet.{u + 1}) ⟶ E := stdSimplex.δ (0 : Fin 2) ≫ dE
  let q : simplicialRightCone L ⟶ Y := (simplicialUndercategoryHomEquiv p Δ[0] vEnd).val
  have hq_base : simplicialRightConeDiagram.app L ≫ q = p :=
    (simplicialUndercategoryHomEquiv p Δ[0] vEnd).property
  have hq_pt : simplicialRightConePoint.app L ≫ q = vEnd ≫ πp :=
    (simplicialUndercategoryProjection_homEquiv p vEnd).symm
  refine ⟨q, hq_base, fun a ↦ ?_⟩
  have hpt_eq : simplicialRightConePoint.app L ≫ q ≫ projC =
      simplicialRightConePoint.app (nerve J) ≫ cC := by
    rw [← Category.assoc, hq_pt]
    dsimp only [vEnd]
    rw [Category.assoc, Category.assoc, reassoc_of% hdEπ]
    dsimp only [leg₀, projC]
    have hpt : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫
        simplicialRightConeFunctor.map (SSet.const j₀) =
        simplicialRightConePoint.app (nerve J) :=
      (simplicialRightConePoint.naturality (SSet.const j₀)).symm.trans (Category.id_comp _)
    have hstep : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
        simplicialRightConeFunctor.map (SSet.const j₀) ≫ b =
        simplicialRightConePoint.app (nerve J) ≫ b := by
      rw [← Category.assoc, hδ₀00, ← Category.assoc, hpt]
    calc
      (stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
          simplicialRightConeFunctor.map (SSet.const j₀) ≫ b) ≫
          pullback.fst (simplicialOvercategoryProjection (SSet.const x))
            (fullSubcategory C Q).ι ≫ simplicialOvercategoryProjection (SSet.const x)
        = (simplicialRightConePoint.app (nerve J) ≫ b) ≫
            pullback.fst (simplicialOvercategoryProjection (SSet.const x))
              (fullSubcategory C Q).ι ≫ simplicialOvercategoryProjection (SSet.const x) :=
          congrArg (· ≫ _) hstep
      _ = simplicialRightConePoint.app (nerve J) ≫ cC := by
          rw [Category.assoc, hb_proj]
  rw [hpt_eq]
  exact hWmem a

/-- The inclusion of the intersection compact slice `Y_All = (D ∩ C^τ)_{/x}` into `Y_C = (C^τ)_{/x}`. -/
private def intersectionSliceInclusion {C : SSet.{u + 1}} (τ : Cardinal.{u})
    (PAll : ObjectProperty C.HomotopyCategory) (x : C _⦋0⦌) :
    joinComma (fullSubcategory C (fun y ↦ PAll y ∧ smallCompactProp C τ y)).ι (SSet.const x) ⟶
      joinComma (fullSubcategory C (smallCompactProp C τ)).ι (SSet.const x) :=
  have hle : fullSubcategory C (fun y ↦ PAll y ∧ smallCompactProp C τ y) ≤
      fullSubcategory C (smallCompactProp C τ) := fun _ _ hx v ↦ (hx v).2
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Subcomplex.homOfLE hle) (by
    rw [Category.assoc, Subcomplex.homOfLE_ι]
    exact pullback.condition)

private theorem intersectionSliceInclusion_fst {C : SSet.{u + 1}} (τ : Cardinal.{u})
    (PAll : ObjectProperty C.HomotopyCategory) (x : C _⦋0⦌) :
    intersectionSliceInclusion τ PAll x ≫
      pullback.fst (simplicialOvercategoryProjection (SSet.const x))
        (fullSubcategory C (smallCompactProp C τ)).ι =
      pullback.fst (simplicialOvercategoryProjection (SSet.const x))
        (fullSubcategory C (fun y ↦ PAll y ∧ smallCompactProp C τ y)).ι :=
  pullback.lift_fst _ _ _

/-- `joinCommaCone` on `Y_All` is the reindexing of `joinCommaCone` on `Y_C` along
`intersectionSliceInclusion`. -/
private theorem intersectionSliceInclusion_cone {C : SSet.{u + 1}} (τ : Cardinal.{u})
    (PAll : ObjectProperty C.HomotopyCategory) (x : C _⦋0⦌) :
    simplicialRightConeFunctor.map (intersectionSliceInclusion τ PAll x) ≫
      joinCommaCone (fullSubcategory C (smallCompactProp C τ)).ι (SSet.const x) =
      joinCommaCone (fullSubcategory C (fun y ↦ PAll y ∧ smallCompactProp C τ y)).ι (SSet.const x) := by
  change simplicialJoinBifunctor.map (intersectionSliceInclusion τ PAll x ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
    (simplicialOvercategoryHomEquiv (SSet.const x) _ (pullback.fst _ _)).val = _
  rw [← simplicialOvercategoryHomEquiv_naturality, intersectionSliceInclusion_fst]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- From the cone-extension property into `Y_All`, it follows immediately that `Y_All` is
`τ`-filtered and `Y_All ↪ Y_C` is cofinal. -/
private theorem isKappaFiltered_and_isCofinal_intersectionSlice
    {C : SSet.{u + 1}} [C.Quasicategory] {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (PAll : ObjectProperty C.HomotopyCategory) (x : C _⦋0⦌)
    (hYfilt : IsKappaFiltered
      (joinComma (fullSubcategory C (smallCompactProp C τ)).ι (SSet.const x)) τ)
    (hExt : ∀ {L : SSet.{u + 1}}, HasCardinalLT L.N τ →
      ∀ p : L ⟶ joinComma (fullSubcategory C (smallCompactProp C τ)).ι (SSet.const x),
        ∃ q : simplicialRightCone L ⟶
            joinComma (fullSubcategory C (smallCompactProp C τ)).ι (SSet.const x),
          simplicialRightConeDiagram.app L ≫ q = p ∧
          PAll (HomotopyCategory.mk
            (SSet.yonedaEquiv (simplicialRightConePoint.app L ≫ q ≫
              pullback.fst _ _ ≫ simplicialOvercategoryProjection (SSet.const x))))) :
    IsKappaFiltered
      (joinComma (fullSubcategory C (fun y ↦ PAll y ∧ smallCompactProp C τ y)).ι (SSet.const x)) τ ∧
    IsCofinal (intersectionSliceInclusion τ PAll x) := by
  let Q := smallCompactProp C τ
  let QAll : ObjectProperty C.HomotopyCategory := fun y ↦ PAll y ∧ Q y
  let Y := joinComma (fullSubcategory C Q).ι (SSet.const x)
  let YAll := joinComma (fullSubcategory C QAll).ι (SSet.const x)
  let j : YAll ⟶ Y := intersectionSliceInclusion τ PAll x
  have hjfst : j ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const x))
      (fullSubcategory C Q).ι =
      pullback.fst (simplicialOvercategoryProjection (SSet.const x))
        (fullSubcategory C QAll).ι := intersectionSliceInclusion_fst τ PAll x
  have hYq : Y.Quasicategory := hYfilt.1
  have hYAllq : YAll.Quasicategory :=
    (quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (quasicategoryIsofibrations_of_isRightFibration
        (isRightFibration_simplicialOvercategoryProjection (SSet.const x)))).1
  have hliftCone {M : SSet.{u + 1}} (f : simplicialRightCone M ⟶ Y)
      (hBase : ∀ m : M _⦋0⦌, PAll (HomotopyCategory.mk
        (((simplicialRightConeDiagram.app M ≫ f) ≫ pullback.fst _ _ ≫
          simplicialOvercategoryProjection (SSet.const x)).app (op ⦋0⦌) m)))
      (hPt : PAll (HomotopyCategory.mk
        (SSet.yonedaEquiv (simplicialRightConePoint.app M ≫ f ≫
          pullback.fst _ _ ≫ simplicialOvercategoryProjection (SSet.const x))))) :
      ∃ f' : simplicialRightCone M ⟶ YAll, f' ≫ j = f := by
    let g : simplicialRightCone M ⟶ C :=
      f ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection (SSet.const x)
    have hRangeQ : Subcomplex.range g ≤ fullSubcategory C Q := by
      have hcond : g = (f ≫ pullback.snd _ _) ≫ (fullSubcategory C Q).ι := by
        dsimp only [g]
        rw [pullback.condition, Category.assoc]
      rw [hcond]
      exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
    have hRangeP : Subcomplex.range g ≤ fullSubcategory C PAll := by
      apply simplicialJoin_range_le_fullSubcategory PAll g
      · apply range_le_fullSubcategory_of_vertices PAll
        intro m
        exact hBase m
      · apply range_le_fullSubcategory_of_vertices PAll
        intro z
        have hz : z = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) :=
          stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
        have heq : (simplicialRightConePoint.app M ≫ g).app (op ⦋0⦌) z =
            SSet.yonedaEquiv (simplicialRightConePoint.app M ≫ g) := by
          rw [hz]
          exact (SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u + 1}))
            (simplicialRightConePoint.app M ≫ g)).symm.trans
              (congrArg SSet.yonedaEquiv (Category.id_comp _))
        exact (congrArg (fun v ↦ PAll (HomotopyCategory.mk v)) heq).mpr hPt
    have hRange : Subcomplex.range g ≤ fullSubcategory C QAll := by
      intro d s hs
      rw [mem_fullSubcategory_obj]
      intro v
      exact ⟨(mem_fullSubcategory_obj _ _).1 (hRangeP d hs) v,
        (mem_fullSubcategory_obj _ _).1 (hRangeQ d hs) v⟩
    let f' : simplicialRightCone M ⟶ YAll :=
      pullback.lift (f ≫ pullback.fst _ _) (Subcomplex.lift g hRange) (Subcomplex.lift_ι g hRange).symm
    refine ⟨f', ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, hjfst, pullback.lift_fst]
    · apply (cancel_mono (fullSubcategory C Q).ι).1
      dsimp only [j, intersectionSliceInclusion, f']
      rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Category.assoc,
        Subcomplex.homOfLE_ι, pullback.lift_snd_assoc, Subcomplex.lift_ι]
      dsimp only [g]
      rw [pullback.condition, Category.assoc]
  have hMonoJ : Mono j := by
    constructor
    intro Z a b hab
    apply pullback.hom_ext
    · have h1 := congrArg (· ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const x))
        (fullSubcategory C Q).ι) hab
      simpa only [Category.assoc, hjfst] using h1
    · apply (cancel_mono (fullSubcategory C QAll).ι).1
      have h1 : a ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const x))
            (fullSubcategory C QAll).ι =
          b ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const x))
            (fullSubcategory C QAll).ι := by
        have h := congrArg (· ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const x))
          (fullSubcategory C Q).ι) hab
        simpa only [Category.assoc, hjfst] using h
      calc
        (a ≫ pullback.snd _ _) ≫ (fullSubcategory C QAll).ι
          = a ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection (SSet.const x) := by
            rw [Category.assoc, ← pullback.condition]
        _ = (a ≫ pullback.fst _ _) ≫ simplicialOvercategoryProjection (SSet.const x) := by
            rw [Category.assoc]
        _ = (b ≫ pullback.fst _ _) ≫ simplicialOvercategoryProjection (SSet.const x) :=
            congrArg (· ≫ _) h1
        _ = (b ≫ pullback.snd _ _) ≫ (fullSubcategory C QAll).ι := by
            rw [Category.assoc, pullback.condition, ← Category.assoc]
  have hYAllfilt : IsKappaFiltered YAll τ := by
    refine ⟨hYAllq, hτ, fun {L} hL p ↦ ?_⟩
    obtain ⟨q, hqbase, hqpt⟩ := hExt hL (p ≫ j)
    have hqBaseP (l : L _⦋0⦌) : PAll (HomotopyCategory.mk
        (((simplicialRightConeDiagram.app L ≫ q) ≫ pullback.fst _ _ ≫
          simplicialOvercategoryProjection (SSet.const x)).app (op ⦋0⦌) l)) := by
      have h1 : (simplicialRightConeDiagram.app L ≫ q) ≫ pullback.fst _ _ ≫
          simplicialOvercategoryProjection (SSet.const x) =
          p ≫ pullback.snd _ _ ≫ (fullSubcategory C QAll).ι := by
        rw [hqbase, Category.assoc, reassoc_of% hjfst, pullback.condition]
      rw [h1]
      exact ((mem_fullSubcategory_obj_zero QAll _).1
        ((p ≫ pullback.snd _ _).app (op ⦋0⦌) l).property).1
    obtain ⟨q', hq'j⟩ := hliftCone q hqBaseP hqpt
    refine ⟨q', ?_⟩
    apply (cancel_mono j).1
    rw [Category.assoc, hq'j, hqbase]
  have hjCof : IsCofinal j := by
    refine (isCofinal_iff_isWeaklyContractible_pullback j).2 fun y ↦ ?_
    let r := simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)
    let U := pullback j r
    have hr : IsLeftFibration r := isLeftFibration_simplicialUndercategoryProjection _
    have hUq : U.Quasicategory := by
      have hr' : leftFibrations (pullback.fst j r) :=
        leftFibrations.of_isPullback (IsPullback.of_hasPullback j r).flip
          ((isLeftFibration_iff_leftFibrations r).1 hr)
      let : InnerFibration (pullback.fst j r) :=
        (innerFibration_iff _).2 (leftFibrations_le_innerFibrations _ hr')
      exact quasicategory_of_innerFibration (pullback.fst j r)
    have hUfilt : IsKappaFiltered U τ := by
      refine ⟨hUq, hτ, fun {L} hL f ↦ ?_⟩
      let p : simplicialJoin (Δ[0] : SSet.{u + 1}) L ⟶ Y :=
        (simplicialUndercategoryHomEquiv (SSet.const y) L (f ≫ pullback.snd j r)).val
      have hp_inl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) L ≫ p = SSet.const y :=
        (simplicialUndercategoryHomEquiv (SSet.const y) L (f ≫ pullback.snd j r)).property
      have hΔL : HasCardinalLT (simplicialJoin (Δ[0] : SSet.{u + 1}) L).N τ :=
        IsKappaSmall.join hτ.aleph0_le (hasCardinalLT_of_finite _ τ hτ.aleph0_le) hL
      obtain ⟨q, hqbase, hqpt⟩ := hExt hΔL p
      let qAssoc : simplicialJoin (Δ[0] : SSet.{u + 1}) (simplicialRightCone L) ⟶ Y :=
        (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) L Δ[0]).inv ≫ q
      have hqAssoc_inl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (simplicialRightCone L) ≫ qAssoc =
          SSet.const y := by
        dsimp only [qAssoc]
        have h1 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (simplicialRightCone L) ≫
            (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) L Δ[0]).inv =
            simplicialJoinInl (Δ[0] : SSet.{u + 1}) L ≫
              simplicialRightConeDiagram.app (simplicialJoin (Δ[0] : SSet.{u + 1}) L) := by
          rw [Iso.comp_inv_eq]
          have h2 := LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator
            (Δ[0] : SSet.{u + 1}) L Δ[0]
          have h3 : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) L ≫
              LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
                (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ LeanFormalizations.Quasicategories.simplicialJoinInl L Δ[0]) =
              LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1})
                (LeanFormalizations.Quasicategories.simplicialJoin L Δ[0]) := by
            rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
          exact h3.symm.trans (congrArg (LeanFormalizations.Quasicategories.simplicialJoinInl
            (Δ[0] : SSet.{u + 1}) L ≫ ·) h2.symm)
        rw [← Category.assoc, h1, Category.assoc, hqbase, hp_inl]
      let cUnd : simplicialRightCone L ⟶ simplicialUndercategory (SSet.const y) :=
        (simplicialUndercategoryHomEquiv (SSet.const y) (simplicialRightCone L)).symm
          ⟨qAssoc, hqAssoc_inl⟩
      have hcUnd_base : simplicialRightConeDiagram.app L ≫ cUnd = f ≫ pullback.snd j r := by
        apply (simplicialUndercategoryHomEquiv (SSet.const y) L).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
        dsimp only [qAssoc, p]
        have h1 : simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ simplicialRightConeDiagram.app L) ≫
            (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) L Δ[0]).inv =
            simplicialRightConeDiagram.app (simplicialJoin (Δ[0] : SSet.{u + 1}) L) := by
          rw [Iso.comp_inv_eq]
          exact (LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator
            (Δ[0] : SSet.{u + 1}) L Δ[0]).symm
        rw [← Category.assoc, h1, hqbase]
      have hcUnd_proj : cUnd ≫ r =
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) (simplicialRightCone L) ≫ qAssoc :=
        simplicialUndercategoryProjection_homEquiv (SSet.const y) cUnd |>.trans
          (congrArg (simplicialJoinInr _ _ ≫ ·) (congrArg Subtype.val (Equiv.apply_symm_apply _ _)))
      have hcUnd_BaseP (l : L _⦋0⦌) : PAll (HomotopyCategory.mk
          (((simplicialRightConeDiagram.app L ≫ (cUnd ≫ r)) ≫ pullback.fst _ _ ≫
            simplicialOvercategoryProjection (SSet.const x)).app (op ⦋0⦌) l)) := by
        have h1 : (simplicialRightConeDiagram.app L ≫ (cUnd ≫ r)) ≫ pullback.fst _ _ ≫
            simplicialOvercategoryProjection (SSet.const x) =
            f ≫ pullback.fst j r ≫ pullback.snd _ _ ≫ (fullSubcategory C QAll).ι := by
          have hStep1 : simplicialRightConeDiagram.app L ≫ cUnd ≫ r = f ≫ pullback.fst j r ≫ j := by
            rw [← Category.assoc, hcUnd_base, Category.assoc, ← pullback.condition]
          calc
            (simplicialRightConeDiagram.app L ≫ cUnd ≫ r) ≫
                pullback.fst (simplicialOvercategoryProjection (SSet.const x))
                  (fullSubcategory C Q).ι ≫ simplicialOvercategoryProjection (SSet.const x)
              = (f ≫ pullback.fst j r ≫ j) ≫
                  pullback.fst (simplicialOvercategoryProjection (SSet.const x))
                    (fullSubcategory C Q).ι ≫ simplicialOvercategoryProjection (SSet.const x) :=
                congrArg (· ≫ _) hStep1
            _ = f ≫ pullback.fst j r ≫ (j ≫
                  pullback.fst (simplicialOvercategoryProjection (SSet.const x))
                    (fullSubcategory C Q).ι) ≫ simplicialOvercategoryProjection (SSet.const x) := by
                simp only [Category.assoc]
            _ = f ≫ pullback.fst j r ≫ pullback.snd _ _ ≫ (fullSubcategory C QAll).ι := by
                rw [hjfst, pullback.condition]
        rw [h1]
        exact ((mem_fullSubcategory_obj_zero QAll _).1
          ((f ≫ pullback.fst j r ≫ pullback.snd _ _).app (op ⦋0⦌) l).property).1
      have hcUnd_PtP : PAll (HomotopyCategory.mk
          (SSet.yonedaEquiv (simplicialRightConePoint.app L ≫ (cUnd ≫ r) ≫
            pullback.fst _ _ ≫ simplicialOvercategoryProjection (SSet.const x)))) := by
        have h1 : simplicialRightConePoint.app L ≫ (cUnd ≫ r) =
            simplicialRightConePoint.app (simplicialJoin (Δ[0] : SSet.{u + 1}) L) ≫ q := by
          rw [hcUnd_proj]
          dsimp only [qAssoc]
          have h2 : simplicialJoinInr L Δ[0] ≫
              simplicialJoinInr (Δ[0] : SSet.{u + 1}) (simplicialRightCone L) ≫
              (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) L Δ[0]).inv =
              simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) L) Δ[0] := by
            rw [← Category.assoc, Iso.comp_inv_eq]
            have h3 := LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator
              (Δ[0] : SSet.{u + 1}) L Δ[0]
            have h4 : LeanFormalizations.Quasicategories.simplicialJoinInr L Δ[0] ≫
                LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
                  (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) L ×ₘ 𝟙 Δ[0]) =
                LeanFormalizations.Quasicategories.simplicialJoinInr
                  (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u + 1}) L) Δ[0] := by
              rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
            calc
              LeanFormalizations.Quasicategories.simplicialJoinInr L Δ[0] ≫
                  LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1})
                    (LeanFormalizations.Quasicategories.simplicialJoin L Δ[0])
                = LeanFormalizations.Quasicategories.simplicialJoinInr L Δ[0] ≫
                    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
                      (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) L ×ₘ 𝟙 Δ[0]) ≫
                    (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) L Δ[0]).hom :=
                  congrArg (LeanFormalizations.Quasicategories.simplicialJoinInr L Δ[0] ≫ ·) h3.symm
              _ = LeanFormalizations.Quasicategories.simplicialJoinInr
                    (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u + 1}) L) Δ[0] ≫
                    (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) L Δ[0]).hom := by
                  rw [← Category.assoc, h4]
          rw [← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ q) h2
        rw [← Category.assoc, h1, Category.assoc]
        exact hqpt
      obtain ⟨cYAll, hcYAll⟩ := hliftCone (cUnd ≫ r) hcUnd_BaseP hcUnd_PtP
      let cU : simplicialRightCone L ⟶ U := pullback.lift cYAll cUnd hcYAll
      refine ⟨cU, ?_⟩
      apply pullback.hom_ext
      · apply (cancel_mono j).1
        rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, hcYAll,
          ← Category.assoc, hcUnd_base, Category.assoc, ← pullback.condition, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, hcUnd_base]
    exact hUfilt.isWeaklyContractible
  exact ⟨hYAllfilt, hjCof⟩

/-- The intersection compact slice `Y_All = (D ∩ C^τ)_{/x}` is essentially `u`-small. -/
private theorem isEssentiallySmallQuasicategory_intersectionSlice
    {C : SSet.{u + 1}} [C.Quasicategory] {τ : Cardinal.{u}}
    (hLoc : IsLocallySmallQuasicategory.{u, u + 1} C)
    (hCτ : IsKappaAccessibleQuasicategory.{u + 1, u, u} C τ)
    (PAll : ObjectProperty C.HomotopyCategory) (x : C _⦋0⦌) :
    IsEssentiallySmallQuasicategory.{u}
      (joinComma (fullSubcategory C (fun y ↦ PAll y ∧ smallCompactProp C τ y)).ι (SSet.const x)) := by
  let QAll : ObjectProperty C.HomotopyCategory := fun y ↦ PAll y ∧ smallCompactProp C τ y
  let pt : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const x
  let : (simplicialOvercategory pt).Quasicategory :=
    quasicategory_simplicialOvercategory pt
  have hSmallPt : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun d ↦ by
    have : Finite ((Δ[0] : SSet.{u + 1}).obj d) :=
      Finite.of_injective _ stdSimplex.objEquiv.injective
    infer_instance
  have hOverAcc : IsAccessibleQuasicategory.{u, u + 1} (simplicialOvercategory pt) :=
    IsAccessibleQuasicategory.simplicialOvercategory ⟨hLoc, τ, hCτ⟩ pt
  have hOverCompEss : IsEssentiallySmallQuasicategory.{u}
      (kappaCompactObjects.{u + 1, u, u} (simplicialOvercategory pt) τ).toSSet :=
    hOverAcc.isEssentiallySmallQuasicategory_kappaCompactObjects τ
  have hLe : sliceSourceProperty QAll pt ≤
      (fun y ↦ IsKappaCompactObject.{u + 1, u, u} τ (HomotopyCategory.objEquiv y)) := by
    intro y hy
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    exact isKappaCompactObject_simplicialOvercategory hCτ.1 pt y hy.2
  have hSubEss : IsEssentiallySmallQuasicategory.{u}
      (fullSubcategory (simplicialOvercategory pt) (sliceSourceProperty QAll pt)).toSSet :=
    hOverCompEss.fullSubcategory_mono hLe
  obtain ⟨B, hBs, hBq, e, he⟩ := hSubEss
  exact ⟨B, hBs, hBq, e ≫ (joinCommaIsoFullSlice QAll pt).inv,
    categoricalEquivalences.comp_mem _ _ he (categoricalEquivalences.of_isIso _)⟩

/-! ### Section 4: Unconditional HTT Proposition 5.4.7.10 -/

/-- A replete accessible full subcategory `D_a ⊆ C` whose inclusion is `κ`-continuous is closed
under small `κ`-filtered colimits in `C`. -/
private theorem isClosedUnderSmallKappaFilteredColimits_of_isSmallKappaContinuous
    {C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{u}}
    {P : ObjectProperty C.HomotopyCategory} [P.IsClosedUnderIsomorphisms]
    (hι : IsSmallKappaContinuous.{u + 1, u, u} (fullSubcategory C P).ι κ)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c)
    (hBase : ∀ k : K _⦋0⦌,
      P (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) :
    P (HomotopyCategory.mk (colimitConeApex c)) := by
  let dD : K ⟶ (fullSubcategory C P : SSet.{u + 1}) :=
    Subcomplex.lift (simplicialRightConeDiagram.app K ≫ c)
      (range_le_fullSubcategory_of_vertices P _ hBase)
  have hdD : dD ≫ (fullSubcategory C P).ι = simplicialRightConeDiagram.app K ≫ c :=
    Subcomplex.lift_ι _ _
  obtain ⟨cD, hcDbase, hcDcol⟩ := hι.domain.exists_colimit hK dD
  have hcD_C : IsColimitDiagram (cD ≫ (fullSubcategory C P).ι) :=
    hι.preserves_colimit hK cD hcDcol
  have hSameBase : simplicialRightConeDiagram.app K ≫ (cD ≫ (fullSubcategory C P).ι) =
      simplicialRightConeDiagram.app K ≫ c := by
    rw [← Category.assoc, hcDbase, hdD]
  obtain ⟨e⟩ := nonempty_iso_colimitConeApex hcD_C hc hSameBase
  have hMemD : P (HomotopyCategory.mk (colimitConeApex (cD ≫ (fullSubcategory C P).ι))) := by
    have h1 : colimitConeApex (cD ≫ (fullSubcategory C P).ι) =
        ((fullSubcategory C P).ι.app (op ⦋0⦌)) (colimitConeApex cD) := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ cD ≫ (fullSubcategory C P).ι) = _
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    rw [h1]
    exact (mem_fullSubcategory_obj_zero P _).1 (colimitConeApex cD).property
  exact P.prop_of_iso e hMemD

end AccessibleIntersections

open AccessibleIntersections

set_option maxHeartbeats 800000 in
/-- **HTT Proposition 5.4.7.10** (unconditional, compact-generation form, with the Hub `#3700`
stability-under-equivalence correction).

Let `C : SSet.{u + 1}` be an accessible ∞-category (`IsAccessibleQuasicategory`) and let
`{D_a ⊆ C}_{a ∈ A}` be a `u`-small family of accessible full subcategories of `C`, each closed
under equivalence in `C`. Then the intersection `⋂_a D_a` is an accessible full subcategory of
`C`. -/
theorem isAccessibleFullSubcategory_iInter
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsAccessibleQuasicategory.{u, u + 1} C)
    {A : Type u} (P : A → ObjectProperty C.HomotopyCategory)
    [∀ a, (P a).IsClosedUnderIsomorphisms]
    (hP : ∀ a, IsAccessibleFullSubcategory.{u, u + 1} C (P a)) :
    IsAccessibleFullSubcategory.{u, u + 1} C (fun x ↦ ∀ a, P a x) := by
  let PAll : ObjectProperty C.HomotopyCategory := fun x ↦ ∀ a, P a x
  have : PAll.IsClosedUnderIsomorphisms :=
    ⟨fun e hx a ↦ (P a).prop_of_iso e (hx a)⟩
  by_cases hA_ne : Nonempty A
  swap
  · have hTop : PAll = ⊤ := by
      ext x
      exact ⟨fun _ ↦ trivial, fun _ a ↦ (hA_ne ⟨a⟩).elim⟩
    have hEq : IsAccessibleFullSubcategory.{u, u + 1} C PAll ↔
        IsAccessibleFullSubcategory.{u, u + 1} C ⊤ := by rw [hTop]
    rw [hEq]
    exact isIndAccessibleSubcategory_iff_isAccessibleFullSubcategory.1
      (IsIndAccessibleSubcategory.top (isIndAccessible_iff.2 hC))
  have hLoc : IsLocallySmallQuasicategory.{u, u + 1} C := hC.1
  obtain ⟨κC, hCκ₀⟩ := hC.2
  choose κD hDκ₀ using fun a ↦ (hP a).1.2
  choose κF hF₀ using fun a ↦ (hP a).2
  let μ₀ : Cardinal.{u} :=
    max Cardinal.aleph0 (max (Cardinal.mk A) (max κC (max (⨆ a, κD a) (⨆ a, κF a))))
  have hμ₀_inf : Cardinal.aleph0 ≤ μ₀ := le_max_left _ _
  let κ : Cardinal.{u} := Order.succ (2 ^ μ₀)
  have hκ : κ.IsRegular := Cardinal.isRegular_succ (hμ₀_inf.trans (Cardinal.cantor μ₀).le)
  have hA_lt : HasCardinalLT A κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt
      ((Cardinal.cantor μ₀).trans (Order.lt_succ _))
  have hκC_le : κC ≤ μ₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCκ : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ :=
    hCκ₀.of_hasSharpCardinalBound hκ (hasSharpCardinalBound_succ_two_pow hκC_le hμ₀_inf)
  have hDκ (a : A) : IsKappaAccessibleQuasicategory.{u + 1, u, u}
      (fullSubcategory C (P a) : SSet.{u + 1}) κ := by
    have hle : κD a ≤ μ₀ :=
      (le_ciSup Cardinal.bddAbove_of_small a).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))
    exact (hDκ₀ a).of_hasSharpCardinalBound hκ (hasSharpCardinalBound_succ_two_pow hle hμ₀_inf)
  have hικ (a : A) : IsSmallKappaContinuous.{u + 1, u, u} (fullSubcategory C (P a)).ι κ := by
    have hle : κF a ≤ κ :=
      ((le_ciSup Cardinal.bddAbove_of_small a).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))).trans
        ((Cardinal.cantor μ₀).le.trans (Order.le_succ _))
    exact (hF₀ a).of_le_anyShape hκ hle
  choose hDcol B hBq hBs f _ hCompB hGenB using hDκ
  let : ∀ a, (B a).Quasicategory := hBq
  let : ∀ a, FunctorToTypes.Small.{u} (B a) := hBs
  have hSmallSig : Small.{u} (Σ a : A, (B a) _⦋0⦌) := by
    have : ∀ a, Small.{u} ((B a) _⦋0⦌) := fun a ↦ hBs a (op ⦋0⦌)
    infer_instance
  obtain ⟨μ₁, hκμ₁, hμ₁_reg, hCompGen⟩ :=
    exists_forall_isKappaCompactObject_of_small hCκ
      (fun p : Σ a : A, (B a) _⦋0⦌ ↦ ((f p.1 ≫ (fullSubcategory C (P p.1)).ι).app (op ⦋0⦌)) p.2)
  let τ : Cardinal.{u} := Order.succ (2 ^ μ₁)
  have hτ : τ.IsRegular := Cardinal.isRegular_succ (hμ₁_reg.aleph0_le.trans (Cardinal.cantor μ₁).le)
  have hμ₁τ : μ₁ ≤ τ := (Cardinal.cantor μ₁).le.trans (Order.le_succ _)
  have hκτ : κ < τ := hκμ₁.trans_lt ((Cardinal.cantor μ₁).trans (Order.lt_succ _))
  have hSharp : HasSharpCardinalBound κ τ :=
    hasSharpCardinalBound_succ_two_pow hκμ₁ hμ₁_reg.aleph0_le
  have hCτ : IsKappaAccessibleQuasicategory.{u + 1, u, u} C τ :=
    hCκ.of_hasSharpCardinalBound hτ hSharp
  have hPcol (a : A) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
      (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c)
      (hBase : ∀ k : K _⦋0⦌,
        P a (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) :
      P a (HomotopyCategory.mk (colimitConeApex c)) :=
    isClosedUnderSmallKappaFilteredColimits_of_isSmallKappaContinuous (hικ a) hK c hc hBase
  have hPAllcol {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K τ)
      (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c)
      (hBase : ∀ k : K _⦋0⦌,
        PAll (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) :
      PAll (HomotopyCategory.mk (colimitConeApex c)) := fun a ↦
    hPcol a (hK.of_le hκ hκτ.le) c hc (fun k ↦ hBase k a)
  let QAll : ObjectProperty C.HomotopyCategory := fun y ↦ PAll y ∧ smallCompactProp C τ y
  have hQAllEss : IsEssentiallySmallQuasicategory.{u} (fullSubcategory C QAll).toSSet :=
    (hC.isEssentiallySmallQuasicategory_kappaCompactObjects τ).fullSubcategory_mono
      (fun _ hy ↦ hy.2)
  obtain ⟨B₀, hB₀s, hB₀q, e₀, he₀⟩ := hQAllEss
  let : B₀.Quasicategory := hB₀q
  let : FunctorToTypes.Small.{u} B₀ := hB₀s
  let : (fullSubcategory C QAll).toSSet.Quasicategory := fullSubcategory_quasicategory QAll
  let S : Set (C _⦋0⦌) :=
    Set.range (fun b : B₀ _⦋0⦌ ↦ ((e₀ ≫ (fullSubcategory C QAll).ι).app (op ⦋0⦌)) b)
  have hSmallS : Small.{u} S := by
    have : Small.{u} (B₀ _⦋0⦌) := hB₀s (op ⦋0⦌)
    exact small_range _
  have hSprop (s : C _⦋0⦌) (hs : s ∈ S) :
      IsKappaCompactObject.{u + 1, u, u} τ s ∧ PAll (HomotopyCategory.mk s) := by
    rcases hs with ⟨b, rfl⟩
    have hmem := (mem_fullSubcategory_obj_zero QAll _).1 (e₀.app (op ⦋0⦌) b).property
    exact ⟨hmem.2, hmem.1⟩
  have hSrep (z : C _⦋0⦌) (hz : QAll (HomotopyCategory.mk z)) :
      ∃ s ∈ S, Nonempty (HomotopyCategory.mk s ≅ HomotopyCategory.mk z) := by
    have hEss := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse e₀).1 he₀).1
    let z' : (fullSubcategory C QAll).toSSet _⦋0⦌ := ⟨z, (mem_fullSubcategory_obj_zero QAll z).2 hz⟩
    obtain ⟨b₀, ⟨i⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk z')
    obtain ⟨b, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective b₀
    refine ⟨((e₀ ≫ (fullSubcategory C QAll).ι).app (op ⦋0⦌)) b, ⟨b, rfl⟩,
      ⟨(mapHomotopyCategory (fullSubcategory C QAll).ι).mapIso i⟩⟩
  obtain ⟨hDAllAcc, hDAllCont⟩ :=
    isKappaAccessibleQuasicategory_fullSubcategory_of_filteredColimits
      (hC := hCτ.1) (hloc := hLoc) (P := PAll) (hP := hPAllcol) (S := S) (hS := hSprop) fun x hx ↦ by
    obtain ⟨JC, hJCs, dC, cC, hJCfilt, hcCcol, hcCbase, hcCx⟩ :=
      exists_compactPresentation hCτ x
    obtain ⟨hYfilt, -, hYcone⟩ :=
      filteredCanonicalSlice_of_smallCompactPresentation (smallCompactProp C τ) (SSet.const x)
        dC cC hcCbase hcCx hCτ.1 hJCfilt hcCcol fun z ↦ by
          have hz := (mem_fullSubcategory_obj_zero (smallCompactProp C τ) _).1
            (SSet.yonedaEquiv z).property
          have heq : SSet.yonedaEquiv (z ≫ (fullSubcategory C (smallCompactProp C τ)).ι) =
              (SSet.yonedaEquiv z).val := by
            rw [SSet.yonedaEquiv_comp]; rfl
          rw [heq]; exact hz
    have hStep (a : A) :
        ∀ y : (joinComma (fullSubcategory C (smallCompactProp C τ)).ι (SSet.const x)) _⦋0⦌,
          ∃ e : (Δ[1] : SSet.{u + 1}) ⟶
              joinComma (fullSubcategory C (smallCompactProp C τ)).ι (SSet.const x),
            stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const y ∧
            P a (HomotopyCategory.mk
              (SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 2) ≫ e) ≫
                pullback.fst _ _ ≫ simplicialOvercategoryProjection (SSet.const x)))) := by
      obtain ⟨Ja, hJas, hJafilt, ca, hca_col, hcax, hcaBase⟩ :=
        exists_compactPresentation_in_subcategory hCτ.1 hτ hSharp (hDcol a) (hικ a) (f a)
          (hCompB a) (hGenB a) (fun b ↦ (hCompGen ⟨a, b⟩).of_le hτ hμ₁τ) (hx a)
      exact fun y ↦ exists_edge_in_compactSlice_to_subcategory hJafilt ca hca_col hcax hcaBase y
    obtain ⟨hYAllfilt, hjCof⟩ :=
      isKappaFiltered_and_isCofinal_intersectionSlice hτ PAll x hYfilt
        (fun hL p ↦ exists_cone_into_intersectionSlice hκ hτ hκτ hCκ.1 hA_lt P hPcol hYfilt
          hStep hL p)
    have hYAllcone : IsColimitDiagram
        (joinCommaCone (fullSubcategory C QAll).ι (SSet.const x)) := by
      rw [← intersectionSliceInclusion_cone τ PAll x]
      exact (hjCof.isColimitDiagram_reindex_iff _).2 hYcone
    obtain ⟨K, hKs, hKq, eK, heK⟩ :=
      isEssentiallySmallQuasicategory_intersectionSlice hLoc hCτ PAll x
    let : K.Quasicategory := hKq
    let : FunctorToTypes.Small.{u} K := hKs
    let : (joinComma (fullSubcategory C QAll).ι (SSet.const x)).Quasicategory := hYAllfilt.1
    have hKfilt : IsKappaFiltered K τ :=
      (isKappaFiltered_iff_of_categoricalEquivalence heK).2 hYAllfilt
    have heKcof : IsCofinal eK :=
      isCofinal_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences eK heK)
    let cK : simplicialRightCone K ⟶ C :=
      simplicialRightConeFunctor.map eK ≫
        joinCommaCone (fullSubcategory C QAll).ι (SSet.const x)
    have hcK_col : IsColimitDiagram cK := (heKcof.isColimitDiagram_reindex_iff _).2 hYAllcone
    have hcK_apex : colimitConeApex cK = x := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫
        simplicialRightConeFunctor.map eK ≫
          joinCommaCone (fullSubcategory C QAll).ι (SSet.const x)) = x
      have hpt : simplicialRightConePoint.app K ≫ simplicialRightConeFunctor.map eK =
          simplicialRightConePoint.app
            (joinComma (fullSubcategory C QAll).ι (SSet.const x)) := by
        rw [← simplicialRightConePoint.naturality eK]
        exact Category.id_comp _
      rw [← Category.assoc, hpt]
      change SSet.yonedaEquiv (simplicialJoinInr (joinComma (fullSubcategory C QAll).ι (SSet.const x))
        Δ[0] ≫ joinCommaCone (fullSubcategory C QAll).ι (SSet.const x)) = x
      rw [joinCommaCone_tip, SSet.yonedaEquiv_const]
    refine ⟨K, hKs, hKfilt, cK, hcK_col, fun k ↦ ?_,
      ⟨eqToIso (congrArg HomotopyCategory.mk hcK_apex)⟩⟩
    have hBaseEq : simplicialRightConeDiagram.app K ≫ cK =
        (eK ≫ pullback.snd _ _) ≫ (fullSubcategory C QAll).ι := by
      dsimp only [cK]
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eK, Functor.id_map,
        Category.assoc, joinCommaCone_base, Category.assoc]
    have hkQ : QAll (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ cK).app (op ⦋0⦌) k)) := by
      rw [hBaseEq]
      exact (mem_fullSubcategory_obj_zero QAll _).1 ((eK ≫ pullback.snd _ _).app (op ⦋0⦌) k).property
    exact hSrep _ hkQ
  let : (fullSubcategory C PAll : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory PAll
  exact ⟨⟨IsLocallySmallQuasicategory.of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι PAll) hLoc,
    τ, hDAllAcc⟩, τ, hDAllCont⟩

/-- **HTT Proposition 5.4.7.10** (unconditional, compact-generation form, `Small.{u}` index). -/
theorem isAccessibleFullSubcategory_iInter_of_small
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsAccessibleQuasicategory.{u, u + 1} C)
    {I : Type (u + 1)} [Small.{u} I] (P : I → ObjectProperty C.HomotopyCategory)
    [∀ i, (P i).IsClosedUnderIsomorphisms]
    (hP : ∀ i, IsAccessibleFullSubcategory.{u, u + 1} C (P i)) :
    IsAccessibleFullSubcategory.{u, u + 1} C (fun x ↦ ∀ i, P i x) := by
  have hEq : (fun x ↦ ∀ i : I, P i x) =
      (fun x ↦ ∀ a : Shrink.{u} I, P ((equivShrink.{u} I).symm a) x) := by
    ext x
    exact ⟨fun h a ↦ h _, fun h i ↦ by
      simpa only [Equiv.symm_apply_apply] using h (equivShrink.{u} I i)⟩
  rw [hEq]
  exact isAccessibleFullSubcategory_iInter hC (fun a ↦ P ((equivShrink.{u} I).symm a))
    fun a ↦ hP _

/-- **HTT Proposition 5.4.7.10** (unconditional, literal `Ind_κ` accessibility form, with the
Hub `#3700` stability-under-equivalence correction).

Let `C : SSet.{u + 1}` be an accessible ∞-category (`IsIndAccessible`, HTT Definition 5.4.2.1)
and let `{D_a ⊆ C}_{a ∈ A}` be a `u`-small family of accessible subcategories of `C`
(`IsIndAccessibleSubcategory`, HTT Definition 5.4.7.8), each closed under equivalence in `C`.
Then `⋂_a D_a` is an accessible subcategory of `C`. -/
theorem isIndAccessibleSubcategory_iInter
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsIndAccessible.{u} C)
    {A : Type u} (P : A → ObjectProperty C.HomotopyCategory)
    [∀ a, (P a).IsClosedUnderIsomorphisms]
    (hP : ∀ a, IsIndAccessibleSubcategory.{u} C (P a)) :
    IsIndAccessibleSubcategory.{u} C (fun x ↦ ∀ a, P a x) :=
  isIndAccessibleSubcategory_iff_isAccessibleFullSubcategory.2
    (isAccessibleFullSubcategory_iInter (isIndAccessible_iff.1 hC) P
      fun a ↦ isIndAccessibleSubcategory_iff_isAccessibleFullSubcategory.1 (hP a))

/-- **HTT Proposition 5.4.7.10** (unconditional, literal `Ind_κ` accessibility form, `Small.{u}`
index, with the Hub `#3700` stability-under-equivalence correction). -/
theorem isIndAccessibleSubcategory_iInter_of_small
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsIndAccessible.{u} C)
    {I : Type (u + 1)} [Small.{u} I] (P : I → ObjectProperty C.HomotopyCategory)
    [∀ i, (P i).IsClosedUnderIsomorphisms]
    (hP : ∀ i, IsIndAccessibleSubcategory.{u} C (P i)) :
    IsIndAccessibleSubcategory.{u} C (fun x ↦ ∀ i, P i x) :=
  isIndAccessibleSubcategory_iff_isAccessibleFullSubcategory.2
    (isAccessibleFullSubcategory_iInter_of_small (isIndAccessible_iff.1 hC) P
      fun i ↦ isIndAccessibleSubcategory_iff_isAccessibleFullSubcategory.1 (hP i))

end

end HigherToposTheory
