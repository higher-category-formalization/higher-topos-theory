/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

The proofs that the vertex inclusions `{1} ⊆ Δ¹` and `{0} ⊆ Δ¹` are a left and a right fibration
follow the private `terminalVertexInclusion` and the `example` after it in
`LeanFormalizations/Quasicategories/LeftRightFibrations.lean` in lean-formalizations at revision
add9228c0df77a23adcc9653d123929c556bdde1. See LICENSES/lean-formalizations-Apache-2.0.txt.
The rest of this module is not adapted from that file.
-/
module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
public import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import all HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.OrdinaryAnodyneProducts
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# The classes of fibrations of simplicial sets

[HTT Remark 2.0.0.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=72)
(April 2017, printed p. 54) arranges the fibration classes of the book in a diagram of
implications. A trivial Kan fibration is a Kan fibration; a Kan fibration is both a left and a
right fibration; a left (right) fibration is a coCartesian (Cartesian) fibration; both of these are
categorical fibrations; and a categorical fibration is an inner fibration. None of the eight
arrows can be reversed.

The classes are the Book's predicates: `trivialKanFibrations` (Example 2.0.0.2), the Quillen
`Fibration` (Example 2.0.0.1), `IsLeftFibration` and `IsRightFibration` (Definition 2.0.0.3),
`IsCocartesianFibration` and `IsCartesianFibration` (Definition 2.4.2.1),
`SimplicialMap.IsCategoricalFibration` (§2.2.5) and `InnerFibration` (Definition 2.0.0.3).
The arrows from (co)Cartesian fibrations to categorical fibrations hold over an arbitrary base by
Proposition 3.3.1.7 (`IsCartesianFibration.categoricalFibrations_of_arbitrary_base`).

For the converses we use five small maps:
* the empty simplicial set `∂Δ⁰ ⊆ Δ⁰` is a Kan fibration with no section;
* `{1} ⊆ Δ¹` is a left fibration but not a Cartesian fibration, and `{0} ⊆ Δ¹` is the dual;
* `Δ¹ ⟶ Δ⁰` is a Cartesian and a coCartesian fibration, but the edge `0 ⟶ 1` is not invertible;
* the source point of the nerve of the walking isomorphism is an inner fibration but not a
  categorical fibration (Remark 2.2.5.5).
The vertex inclusions of `Δ¹` also separate categorical fibrations from Cartesian and from
coCartesian fibrations. The arguments for `Δ¹ ⟶ Δ⁰` and for the missing edge lifts follow the
Book witnesses in `Examples/CartesianFibrations.lean` and `Examples/SmoothMaps.lean`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

variable {X S : SSet.{u}} {p : X ⟶ S}

/-! ### The implications -/

/-- A Kan fibration is a left fibration. -/
theorem isLeftFibration_of_fibration (hp : Fibration p) : IsLeftFibration p :=
  ((fibration_iff_isLeftFibration_and_isRightFibration p).1 hp).1

/-- A Kan fibration is a right fibration. -/
theorem isRightFibration_of_fibration (hp : Fibration p) : IsRightFibration p :=
  ((fibration_iff_isLeftFibration_and_isRightFibration p).1 hp).2

/-- A right fibration is a Cartesian fibration (HTT Proposition 2.4.2.4). -/
theorem IsRightFibration.isCartesianFibration (hp : IsRightFibration p) :
    IsCartesianFibration p :=
  ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hp).1

/-- A left fibration is a coCartesian fibration, by the dual of HTT Proposition 2.4.2.4. -/
theorem IsLeftFibration.isCocartesianFibration (hp : IsLeftFibration p) :
    IsCocartesianFibration p :=
  IsRightFibration.isCartesianFibration ((isLeftFibration_iff_op_isRightFibration p).1 hp)

/-- The dual of HTT Proposition 3.3.1.7: a coCartesian fibration is a categorical fibration over
its original simplicial base. -/
theorem IsCocartesianFibration.categoricalFibrations_of_arbitrary_base
    (hp : IsCocartesianFibration p) : SSet.categoricalFibrations p :=
  (categoricalFibrations_op_iff p).1
    (IsCartesianFibration.categoricalFibrations_of_arbitrary_base hp)

/-- A map in the shared class of categorical fibrations passes the Book categorical-fibration
test, whose equivalences are those of HTT Definition 1.1.5.14. -/
private theorem isCategoricalFibration_of_categoricalFibrations (hp : categoricalFibrations p) :
    SimplicialMap.IsCategoricalFibration p :=
  fun i _ hi ↦ hp i ⟨monomorphisms.infer_property i, hi.categoricalEquivalences⟩

/-- A Cartesian fibration passes the Book categorical-fibration test (HTT Proposition 3.3.1.7). -/
theorem IsCartesianFibration.isCategoricalFibration (hp : IsCartesianFibration p) :
    SimplicialMap.IsCategoricalFibration p :=
  isCategoricalFibration_of_categoricalFibrations hp.categoricalFibrations_of_arbitrary_base

/-- A coCartesian fibration passes the Book categorical-fibration test (the dual of HTT
Proposition 3.3.1.7). -/
theorem IsCocartesianFibration.isCategoricalFibration (hp : IsCocartesianFibration p) :
    SimplicialMap.IsCategoricalFibration p :=
  isCategoricalFibration_of_categoricalFibrations hp.categoricalFibrations_of_arbitrary_base

/-- **HTT Remark 2.0.0.5, the implications.** For a map `p` of simplicial sets in one universe:
a trivial Kan fibration is a Kan fibration; a Kan fibration is a left and a right fibration; a
left fibration is a coCartesian fibration and a right fibration is a Cartesian fibration; both
are categorical fibrations; and a categorical fibration is an inner fibration. -/
theorem fibrationClasses_implications (p : X ⟶ S) :
    (trivialKanFibrations p → Fibration p) ∧
      (Fibration p → IsLeftFibration p) ∧ (Fibration p → IsRightFibration p) ∧
      (IsLeftFibration p → IsCocartesianFibration p) ∧
      (IsRightFibration p → IsCartesianFibration p) ∧
      (IsCocartesianFibration p → SimplicialMap.IsCategoricalFibration p) ∧
      (IsCartesianFibration p → SimplicialMap.IsCategoricalFibration p) ∧
      (SimplicialMap.IsCategoricalFibration p → InnerFibration p) :=
  ⟨fibration_of_trivialKanFibrations, isLeftFibration_of_fibration,
    isRightFibration_of_fibration, IsLeftFibration.isCocartesianFibration,
    IsRightFibration.isCartesianFibration, IsCocartesianFibration.isCategoricalFibration,
    IsCartesianFibration.isCategoricalFibration,
    SimplicialMap.IsCategoricalFibration.innerFibration⟩

/-! ### The empty simplicial set over the point -/

private theorem boundary_zero_obj_elim {n : SimplexCategoryᵒᵖ}
    (x : (∂Δ[0] : SSet.{u}).obj n) : False := by
  obtain ⟨y, hy⟩ := x
  rw [boundary_zero] at hy
  exact hy

/-- No horn maps to the empty simplicial set, so its inclusion in `Δ⁰` is a Kan fibration. -/
private theorem fibration_boundary_zero_ι : Fibration (boundary.{u} 0).ι := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  obtain ⟨j, hj⟩ := exists_ne k
  exact ⟨fun {f _} _ ↦ (boundary_zero_obj_elim (f.app _ (horn.face k j hj))).elim⟩

/-- The empty simplicial set has no vertex, so its inclusion in `Δ⁰` has no section. -/
private theorem not_trivialKanFibrations_boundary_zero_ι :
    ¬ trivialKanFibrations (boundary.{u} 0).ι := by
  intro h
  let : HasLiftingProperty (boundary.{u} 0).ι (boundary.{u} 0).ι :=
    (trivialKanFibrations_iff _).1 h 0
  let sq : CommSq (𝟙 _) (boundary.{u} 0).ι (boundary.{u} 0).ι (𝟙 _) := ⟨by simp⟩
  exact boundary_zero_obj_elim (sq.lift.app _ (stdSimplex.obj₀Equiv.symm 0))

/-! ### The vertex inclusions of `Δ¹` -/

private theorem vertexInclusion_zero_ne_one :
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≠ stdSimplex.δ 1 := by
  intro h
  have h' := congrArg (fun g ↦ (yonedaEquiv g : (Δ[1] : SSet.{u}) _⦋0⦌) 0) h
  simp at h'
  revert h'
  decide

/-- The identity of `Δ¹` does not factor through a vertex. -/
private theorem not_factor_through_vertex {e : (Δ[1] : SSet.{u}) ⟶ Δ[0]} (i : Fin 2)
    (he : e ≫ stdSimplex.δ i = 𝟙 _) : False := by
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ e ≫ stdSimplex.δ i = stdSimplex.δ 0 := by
    rw [he, Category.comp_id]
  have h₁ : stdSimplex.δ (1 : Fin 2) ≫ e ≫ stdSimplex.δ i = stdSimplex.δ 1 := by
    rw [he, Category.comp_id]
  have t : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ e :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc, t, Category.assoc, h₁] at h₀
  exact vertexInclusion_zero_ne_one.{u} h₀.symm

/-- A simplex of `Δ¹` whose initial vertex is `1` is constant at `1`. -/
private theorem eq_comp_δ_zero_of_initial {m : ℕ} (g : Δ[m] ⟶ (Δ[1] : SSet.{u}))
    (h : yonedaEquiv g 0 = 1) : g = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0 := by
  rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  change yonedaEquiv g j = 1
  have h₁ : yonedaEquiv g 0 ≤ yonedaEquiv g j := stdSimplex.monotone_apply _ (Fin.zero_le j)
  rw [h] at h₁
  exact le_antisymm (Fin.le_last _) h₁

/-- A simplex of `Δ¹` whose final vertex is `0` is constant at `0`. -/
private theorem eq_comp_δ_one_of_final {m : ℕ} (g : Δ[m] ⟶ (Δ[1] : SSet.{u}))
    (h : yonedaEquiv g (Fin.last m) = 0) :
    g = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 1 := by
  rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  change yonedaEquiv g j = 0
  have h₁ : yonedaEquiv g j ≤ yonedaEquiv g (Fin.last m) :=
    stdSimplex.monotone_apply _ (Fin.le_last j)
  rw [h] at h₁
  exact le_antisymm h₁ (Fin.zero_le _)

/-- The value of a map out of `Δ[m]` at the vertex `k`. -/
private theorem yonedaEquiv_apply_vertex {m : ℕ} (g : Δ[m] ⟶ (Δ[1] : SSet.{u})) (k : Fin (m + 1)) :
    (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k)) 0 = yonedaEquiv g k := by
  have hv := SSet.yonedaEquiv_symm_app_objEquiv_symm (yonedaEquiv g)
    (SimplexCategory.const ⦋0⦌ ⦋m⦌ k)
  rw [Equiv.symm_apply_apply] at hv
  exact congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) hv

/-- A horn square for the vertex `δ i` of `Δ¹` has a lift as soon as the bottom map is constant
at that vertex. -/
private theorem hasLift_of_eq_const {n : ℕ} {k : Fin (n + 2)} (i : Fin 2)
    {f : (Λ[n + 1, k] : SSet.{u}) ⟶ Δ[0]} {g : Δ[n + 1] ⟶ Δ[1]}
    (sq : CommSq f (horn (n + 1) k).ι (stdSimplex.δ i) g)
    (hg : g = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ i) : sq.HasLift :=
  CommSq.HasLift.mk' ⟨stdSimplex.isTerminalObj₀.from _,
    stdSimplex.isTerminalObj₀.hom_ext _ _, hg.symm⟩

/-- The inclusion `{1} ⊆ Δ¹` is a left fibration: every left horn contains the initial vertex,
which forces the bottom simplex to be constant at `1`. -/
private theorem isLeftFibration_stdSimplex_δ_zero :
    IsLeftFibration (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  intro n i hi
  refine ⟨fun {f g} sq ↦ hasLift_of_eq_const 0 sq (eq_comp_δ_zero_of_initial g ?_)⟩
  let v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 0, by
      apply (mem_horn_iff_notMem_range _ i).2
      refine ⟨Fin.last (n + 1), hi.ne', ?_⟩
      rintro ⟨a, ha⟩
      have h := congrArg Fin.val ha
      change (0 : ℕ) = n + 1 at h
      omega⟩
  rw [← yonedaEquiv_apply_vertex]
  have w := sq.w
  rw [stdSimplex.δ_zero_eq_const, SSet.comp_const] at w
  have hv := ConcreteCategory.congr_hom (congr_app w (op ⦋0⦌)) v
  exact (congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) hv).symm

/-- The inclusion `{0} ⊆ Δ¹` is a right fibration: every right horn contains the final vertex,
which forces the bottom simplex to be constant at `0`. -/
private theorem isRightFibration_stdSimplex_δ_one :
    IsRightFibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  intro n i hi
  refine ⟨fun {f g} sq ↦ hasLift_of_eq_const 1 sq (eq_comp_δ_one_of_final g ?_)⟩
  let v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
      apply (mem_horn_iff_notMem_range _ i).2
      refine ⟨0, hi.ne, ?_⟩
      rintro ⟨a, ha⟩
      have h := congrArg Fin.val ha
      change n + 1 = 0 at h
      omega⟩
  rw [← yonedaEquiv_apply_vertex]
  have w := sq.w
  rw [stdSimplex.δ_one_eq_const, SSet.comp_const] at w
  have hv := ConcreteCategory.congr_hom (congr_app w (op ⦋0⦌)) v
  exact (congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) hv).symm

/-- The inclusion `{1} ⊆ Δ¹` is not a Cartesian fibration: the edge `0 ⟶ 1` has no lift ending at
the point. -/
private theorem not_isCartesianFibration_stdSimplex_δ_zero :
    ¬ IsCartesianFibration (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rintro ⟨-, h⟩
  obtain ⟨e, -, he, -⟩ := h (𝟙 _) (𝟙 _) (by simp)
  exact not_factor_through_vertex 0 he

/-- The inclusion `{0} ⊆ Δ¹` is not a coCartesian fibration: the edge `0 ⟶ 1` has no lift
starting at the point. -/
private theorem not_isCocartesianFibration_stdSimplex_δ_one :
    ¬ IsCocartesianFibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [isCocartesianFibration_iff_exists_isCocartesianEdge]
  rintro ⟨-, h⟩
  obtain ⟨e, -, he, -⟩ := h (𝟙 _) (𝟙 _) (by simp)
  exact not_factor_through_vertex 1 he

/-! ### The standard edge over the point -/

private abbrev edgeToPoint : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

private theorem innerFibration_edgeToPoint : InnerFibration edgeToPoint.{u} :=
  (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance

/-- Over the point, the degenerate edges are Cartesian lifts of the unique edge of the base. -/
private theorem isCartesianFibration_edgeToPoint : IsCartesianFibration edgeToPoint.{u} := by
  let := innerFibration_edgeToPoint.{u}
  refine ⟨inferInstance, fun f y _ ↦ ⟨SSet.const (yonedaEquiv y), ?_,
    stdSimplex.isTerminalObj₀.hom_ext _ _, isPCartesianEdge_const edgeToPoint _⟩⟩
  rw [SSet.comp_const, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- The map `Δ¹ ⟶ Δ⁰` is a coCartesian fibration: its opposite is a Cartesian fibration, by the
isomorphisms `Δ¹ᵒᵖ ≅ Δ¹` and `Δ⁰ᵒᵖ ≅ Δ⁰`. -/
private theorem isCocartesianFibration_edgeToPoint : IsCocartesianFibration edgeToPoint.{u} := by
  let e₁ := SSet.stdSimplex.opIso.{u} ⦋1⦌
  let e₀ := SSet.stdSimplex.opIso.{u} ⦋0⦌
  have hsq : IsPullback e₁.hom (SSet.opFunctor.map edgeToPoint.{u}) edgeToPoint.{u} e₀.hom :=
    IsPullback.of_horiz_isIso ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact isCartesianFibration_of_isPullback hsq isCartesianFibration_edgeToPoint

/-- The edge `0 ⟶ 1` of `Δ¹` is not invertible in the homotopy category, so it is not Cartesian
over the point (HTT Remark 2.4.1.4) and `Δ¹ ⟶ Δ⁰` is not a right fibration
(HTT Proposition 2.4.2.4). -/
private theorem not_isRightFibration_edgeToPoint : ¬ IsRightFibration edgeToPoint.{u} := by
  intro h
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 h).2
    (𝟙 (Δ[1] : SSet.{u}))
  let f := Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have hf : yonedaEquiv.symm f.edge = 𝟙 (Δ[1] : SSet.{u}) := Equiv.symm_apply_apply _ _
  rw [← hf, isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀] at hCart
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 hCart
  have hs : I.inv.edge 0 = 1 :=
    (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) I.inv.src_eq).trans rfl
  have ht : I.inv.edge 1 = 0 :=
    (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) I.inv.tgt_eq).trans rfl
  have le : I.inv.edge 0 ≤ I.inv.edge 1 :=
    stdSimplex.monotone_apply I.inv.edge (by decide : (0 : Fin 2) ≤ 1)
  rw [hs, ht] at le
  exact absurd le (by decide)

/-- A left fibration over the Kan complex `Δ⁰` is a Kan fibration (HTT Lemma 2.1.3.3), hence a
right fibration. So `Δ¹ ⟶ Δ⁰` is not a left fibration. -/
private theorem not_isLeftFibration_edgeToPoint : ¬ IsLeftFibration edgeToPoint.{u} := by
  intro h
  let : KanComplex (Δ[0] : SSet.{u}) := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  exact not_isRightFibration_edgeToPoint
    (isRightFibration_of_fibration (fibration_of_isLeftFibration_of_kanComplex _ h))

/-! ### None of the implications is reversible -/

/-- **HTT Remark 2.0.0.5, non-reversibility.** None of the eight implications of
`fibrationClasses_implications` can be reversed:
* the inclusion of the empty simplicial set `∂Δ⁰ ⊆ Δ⁰` is a Kan fibration but not a trivial
  Kan fibration;
* `{1} ⊆ Δ¹` (`stdSimplex.δ 0`) is a left fibration but not a Kan fibration, and
  `{0} ⊆ Δ¹` (`stdSimplex.δ 1`) is a right fibration but not a Kan fibration;
* `Δ¹ ⟶ Δ⁰` is a coCartesian fibration but not a left fibration, and a Cartesian fibration but
  not a right fibration;
* `{0} ⊆ Δ¹` is a categorical fibration but not a coCartesian fibration, and `{1} ⊆ Δ¹` is a
  categorical fibration but not a Cartesian fibration;
* the inclusion of the source point in the nerve of the walking isomorphism is an inner
  fibration but not a categorical fibration. -/
theorem fibrationClasses_converses_fail :
    (Fibration (boundary.{u} 0).ι ∧ ¬ trivialKanFibrations (boundary.{u} 0).ι) ∧
      (IsLeftFibration (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ∧
        ¬ Fibration (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ∧
      (IsRightFibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ∧
        ¬ Fibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ∧
      (IsCocartesianFibration (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ∧
        ¬ IsLeftFibration (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) ∧
      (IsCartesianFibration (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ∧
        ¬ IsRightFibration (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) ∧
      (SimplicialMap.IsCategoricalFibration
          (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ∧
        ¬ IsCocartesianFibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ∧
      (SimplicialMap.IsCategoricalFibration
          (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ∧
        ¬ IsCartesianFibration (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ∧
      (InnerFibration coherentIso.sourceInclusion.{u} ∧
        ¬ SimplicialMap.IsCategoricalFibration coherentIso.sourceInclusion.{u}) :=
  ⟨⟨fibration_boundary_zero_ι, not_trivialKanFibrations_boundary_zero_ι⟩,
    ⟨isLeftFibration_stdSimplex_δ_zero, fun h ↦ not_isCartesianFibration_stdSimplex_δ_zero
      (isRightFibration_of_fibration h).isCartesianFibration⟩,
    ⟨isRightFibration_stdSimplex_δ_one, fun h ↦ not_isCocartesianFibration_stdSimplex_δ_one
      (isLeftFibration_of_fibration h).isCocartesianFibration⟩,
    ⟨isCocartesianFibration_edgeToPoint, not_isLeftFibration_edgeToPoint⟩,
    ⟨isCartesianFibration_edgeToPoint, not_isRightFibration_edgeToPoint⟩,
    ⟨isRightFibration_stdSimplex_δ_one.isCartesianFibration.isCategoricalFibration,
      not_isCocartesianFibration_stdSimplex_δ_one⟩,
    ⟨isLeftFibration_stdSimplex_δ_zero.isCocartesianFibration.isCategoricalFibration,
      not_isCartesianFibration_stdSimplex_δ_zero⟩,
    ⟨SimplicialMap.innerFibration_coherentIso_sourceInclusion,
      SimplicialMap.not_isCategoricalFibration_coherentIso_sourceInclusion⟩⟩

end HigherToposTheory
