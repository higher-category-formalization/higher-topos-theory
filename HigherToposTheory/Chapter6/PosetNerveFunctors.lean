module

public import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter6.ZeroTopoiLocales

import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter6.AdjunctionCounits
import LeanFormalizations.Quasicategories.DiscreteDiagrams
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# Functors between nerves of partially ordered sets

Let `A` and `B` be partially ordered sets. A map `φ : N(A) ⟶ N(B)` is the nerve of a monotone map
`posetNerveOrderHom φ : A →o B`. We translate the following ∞-categorical notions, which are used
in [HTT Remark 6.4.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=672).

- `nonempty_edge_functorSimplicialSet_nerve_iff`: there is an edge `φ ⟶ ψ` of `Fun(N(A), N(B))` iff
  `φ ≤ ψ` pointwise.
- `isQuasicategoryLeftAdjoint_nerve_iff`: `φ` is left adjoint to `ψ` iff the monotone maps form a
  Galois connection.
- `isLeftExact_nerve_iff_isGLB`: if `A` has finite meets, then `φ` is left exact iff the monotone
  map preserves finite meets.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {A B : Type u}

section Monotone

variable [PartialOrder A] [PartialOrder B]

/-- The monotone map underlying a map of nerves of partially ordered sets. -/
@[expose] def posetNerveOrderHom (φ : nerve A ⟶ nerve B) : A →o B where
  toFun a := posetNerveEval φ (nerveEquiv.symm a)
  monotone' a b h := leOfHom (nerve.homEquiv
    (((nerve.homEquiv (x := nerveEquiv.symm a) (y := nerveEquiv.symm b)).symm (homOfLE h)).map φ))

theorem posetNerveOrderHom_nerveEquiv (φ : nerve A ⟶ nerve B) (x : (nerve A) _⦋0⦌) :
    posetNerveOrderHom φ (nerveEquiv x) = posetNerveEval φ x :=
  congrArg (posetNerveEval φ) (nerveEquiv.symm_apply_apply x)

theorem posetNerveOrderHom_nerveMap (f : A →o B) :
    posetNerveOrderHom (nerveMap f.monotone.functor) = f :=
  OrderHom.ext _ _ (funext fun _ ↦ rfl)

theorem nerveMap_posetNerveOrderHom (φ : nerve A ⟶ nerve B) :
    nerveMap (posetNerveOrderHom φ).monotone.functor = φ :=
  nerve_poset_hom_ext fun x ↦ nerveEquiv.injective (posetNerveOrderHom_nerveEquiv φ x)

/-- **Natural transformations between functors of partially ordered sets.** There is an edge
`φ ⟶ ψ` of `Fun(N(A), N(B))` iff `φ ≤ ψ` pointwise. -/
theorem nonempty_edge_functorSimplicialSet_nerve_iff (φ ψ : nerve A ⟶ nerve B) :
    Nonempty (Edge ((functorSimplicialSetVertexEquiv _ _).symm φ)
      ((functorSimplicialSetVertexEquiv _ _).symm ψ)) ↔
      posetNerveOrderHom φ ≤ posetNerveOrderHom ψ := by
  refine (functorSimplicialSetEdgeEquiv φ ψ).nonempty_congr.trans ⟨fun ⟨H⟩ a ↦ ?_, fun h ↦ ?_⟩
  · exact leOfHom (nerve.homEquiv (SliceClassification.homEdge H (nerveEquiv.symm a)))
  · rw [← nerveMap_posetNerveOrderHom φ, ← nerveMap_posetNerveOrderHom ψ]
    exact ⟨nerveNatTransHomotopy
      { app := fun a ↦ homOfLE (h a)
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩

/-- Morphisms of the homotopy category of `N(A)` are the relations `x ≤ y`. -/
theorem nonempty_hom_homotopyCategory_nerve_iff {x y : (nerve A) _⦋0⦌} :
    Nonempty (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) ↔ nerveEquiv x ≤ nerveEquiv y := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
    exact leOfHom (nerve.homEquiv e)
  · exact fun h ↦ ⟨HomotopyCategory.homMk (nerve.homEquiv.symm (homOfLE h))⟩

/-- **Adjunctions between nerves of partially ordered sets are Galois connections.** -/
theorem isQuasicategoryLeftAdjoint_nerve_iff (φ : nerve A ⟶ nerve B) (ψ : nerve B ⟶ nerve A) :
    IsQuasicategoryLeftAdjoint φ ψ ↔
      GaloisConnection (posetNerveOrderHom φ) (posetNerveOrderHom ψ) := by
  constructor
  · intro h a b
    obtain ⟨adj⟩ := h.nonempty_adjunction
    have := (adj.homEquiv (HomotopyCategory.mk (nerveEquiv.symm a))
      (HomotopyCategory.mk (nerveEquiv.symm b))).nonempty_congr
    exact nonempty_hom_homotopyCategory_nerve_iff.symm.trans
      (this.trans nonempty_hom_homotopyCategory_nerve_iff)
  · intro h
    have := isQuasicategoryLeftAdjoint_nerveMap h.adjunction
    rwa [nerveMap_posetNerveOrderHom, nerveMap_posetNerveOrderHom] at this

/-- Let `e : X ⟶ N(A)` be an equivalence of ∞-categories. Every functor `h : X ⟶ N(B)` is monotone
for the order of `A`. -/
theorem posetNerveEval_le_of_categoricalEquivalences {X : SSet.{u}} [X.Quasicategory]
    {e : X ⟶ nerve A} (he : categoricalEquivalences e) (h : X ⟶ nerve B) {x y : X _⦋0⦌}
    (hxy : posetNerveEval e x ≤ posetNerveEval e y) :
    posetNerveEval h x ≤ posetNerveEval h y := by
  obtain ⟨ff⟩ := ((SimplicialMap.isGeometricEquivalence_iff e).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)).1.ordinary
  obtain ⟨f⟩ := nonempty_hom_homotopyCategory_nerve_iff.2 hxy
  exact nonempty_hom_homotopyCategory_nerve_iff.1
    ⟨(mapHomotopyCategory h).map (ff.preimage (X := HomotopyCategory.mk x)
      (Y := HomotopyCategory.mk y) f)⟩

end Monotone

section LeftExact

variable [SemilatticeInf A] [OrderTop A] [PartialOrder B]

omit [OrderTop A] in
/-- A cone on `p : K ⟶ N(A)` with apex a given lower bound. -/
private theorem exists_leftCone {K : SSet.{u}} (p : K ⟶ nerve A) (a : A)
    (h : ∀ k, a ≤ posetNerveEval p k) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ nerve A,
      simplicialJoinInr Δ[0] K ≫ q = p ∧ leftConeApex q = a := by
  let pt : (Δ[0] : SSet.{u}) ⟶ nerve A := SSet.const (nerveEquiv.symm a)
  let q := (nervePosetJoinHomEquiv Δ[0] K A).symm ⟨(pt, p), fun _ k ↦ h k⟩
  refine ⟨q, nervePosetJoinHomEquiv_symm_inr _, ?_⟩
  change posetNerveEval (simplicialJoinInl Δ[0] K ≫ q) (stdSimplex.obj₀Equiv.symm 0) = a
  rw [nervePosetJoinHomEquiv_symm_inl]
  rfl

private theorem exists_isGLB_of_finite {s : Set A} (hs : s.Finite) : ∃ a, IsGLB s a := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  exact ⟨t.inf id, Finset.isGLB_inf_id⟩

private theorem admitsFiniteColimits_op_nerve : AdmitsFiniteColimits (nerve A).op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨a, ha⟩ := exists_isGLB_of_finite (Set.finite_range (posetNerveEval p))
  obtain ⟨q, hq, hqa⟩ := exists_leftCone p a fun k ↦ ha.1 ⟨k, rfl⟩
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact (isLimitDiagram_nerve_iff q).2 (by rw [hq, hqa]; exact ha)

/-- **Left exact maps of nerves of partially ordered sets.** If `A` has finite meets, then
`φ : N(A) ⟶ N(B)` is left exact iff the underlying monotone map preserves finite meets. -/
theorem isLeftExact_nerve_iff_isGLB (φ : nerve A ⟶ nerve B) :
    IsLeftExact φ ↔ ∀ (s : Set A) (a : A), s.Finite → IsGLB s a →
      IsGLB (posetNerveOrderHom φ '' s) (posetNerveOrderHom φ a) := by
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams admitsFiniteColimits_op_nerve]
  have key (K : SSet.{u}) (q : simplicialJoin Δ[0] K ⟶ nerve A) :
      Set.range (posetNerveEval (simplicialJoinInr Δ[0] K ≫ q ≫ φ)) = posetNerveOrderHom φ ''
        Set.range (posetNerveEval (simplicialJoinInr Δ[0] K ≫ q)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun k ↦ (posetNerveOrderHom_nerveEquiv φ _).symm)
  have key' (K : SSet.{u}) (q : simplicialJoin Δ[0] K ⟶ nerve A) :
      leftConeApex (q ≫ φ) = posetNerveOrderHom φ (leftConeApex q) :=
    (posetNerveOrderHom_nerveEquiv φ _).symm
  constructor
  · intro h s a hs ha
    let K : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj s
    have : Finite s := hs
    let : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1
      ((LeanFormalizations.Quasicategories.isKappaSmall_const_iff _ Cardinal.aleph0.{u}).2
        ((hasCardinalLT_aleph0_iff _).2 inferInstance))
    let p := (nervePosetHomEquiv K A).symm ⟨fun x : s ↦ x.val, fun _ ↦ le_rfl⟩
    have hp : posetNerveEval p = fun x : s ↦ x.val :=
      congrArg Subtype.val ((nervePosetHomEquiv K A).apply_symm_apply _)
    obtain ⟨q, hq, hqa⟩ := exists_leftCone p a fun k ↦ by rw [hp]; exact ha.1 k.property
    have hr : Set.range (posetNerveEval (simplicialJoinInr Δ[0] K ≫ q)) = s := by
      rw [hq, hp]; exact Subtype.range_val
    have := (isLimitDiagram_nerve_iff _).1 (h K q ((isLimitDiagram_nerve_iff q).2
      (by rw [hr, hqa]; exact ha)))
    rwa [key, key', hr, hqa] at this
  · intro h K _ q hq
    rw [isLimitDiagram_nerve_iff, key, key']
    exact h _ _ (Set.finite_range _) ((isLimitDiagram_nerve_iff q).1 hq)

end LeftExact

end

end HigherToposTheory
