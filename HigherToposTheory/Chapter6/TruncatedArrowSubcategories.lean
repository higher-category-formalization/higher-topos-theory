module

public import HigherToposTheory.Chapter2.FiberFinalSubcomplex
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.PullbackStableArrowClasses

import HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.PullbackStableArrowClasses

/-!
# Subcategories of truncated arrows

[HTT Notation 6.4.4.2 and Example 6.4.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=668),
April 9, 2017, printed p. 650.

For `0 ≤ n ≤ ∞`, `truncatedArrows X n` is the class of `(n - 2)`-truncated arrows of an
∞-category `X`; for `n = ∞` it contains every arrow. The class is stable under pullback
(HTT Remark 5.5.6.12), so Notation 6.1.3.4 gives the full subcategory `O^n_X` of the arrow
∞-category `O_X = Fun(Δ¹, X)` spanned by these arrows, and its subcategory `O^(n)_X` with the
same objects whose edges are pullback squares.

For `n = 0` the arrows are the equivalences. These are exactly the vertices of `O_X` that are
final in the strict fiber of target evaluation `p : O_X ⟶ X` over their target. Since `p` is a
coCartesian fibration, the dual of HTT Proposition 2.4.4.9 shows that `p` restricted to `O^0_X`
is a trivial Kan fibration.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Notation 6.4.4.2 -/

/-- The arrows of `X` that are `(n - 2)`-truncated morphisms, for `0 ≤ n ≤ ∞`. For `n = ∞`
there is no condition, so the class contains every arrow. -/
def truncatedArrows (X : SSet.{u}) [X.Quasicategory] (n : ℕ∞) : Set ((Δ[1] : SSet.{u}) ⟶ X) :=
  { f | ∀ m : ℕ, (m : ℕ∞) = n →
    IsTruncatedMorphism ((m : ℤ) - 2) (Edge.mk' (SSet.yonedaEquiv f)) }

/-- For finite `n`, the class consists of the `(n - 2)`-truncated arrows. -/
theorem mem_truncatedArrows_coe {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    f ∈ truncatedArrows X n ↔ IsTruncatedMorphism ((n : ℤ) - 2) (Edge.mk' (SSet.yonedaEquiv f)) :=
  ⟨fun h ↦ h n rfl, fun h m hm ↦ by rwa [ENat.natCast_inj.1 hm]⟩

/-- For a numeral `n ≥ 2`, the class consists of the `(n - 2)`-truncated arrows. -/
@[simp]
theorem mem_truncatedArrows_ofNat {X : SSet.{u}} [X.Quasicategory] (n : ℕ) [n.AtLeastTwo]
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    f ∈ truncatedArrows X ofNat(n) ↔
      IsTruncatedMorphism ((ofNat(n) : ℤ) - 2) (Edge.mk' (SSet.yonedaEquiv f)) := by
  simpa only [Nat.cast_ofNat] using mem_truncatedArrows_coe (X := X) ofNat(n) f

/-- For `n = ∞` the class contains every arrow. -/
@[simp]
theorem truncatedArrows_top (X : SSet.{u}) [X.Quasicategory] : truncatedArrows X ⊤ = Set.univ :=
  Set.eq_univ_of_forall fun _ m hm ↦ absurd hm (ENat.natCast_ne_top m)

/-- For `n = 0` the class consists of the equivalences (HTT Example 5.5.6.13). -/
theorem mem_truncatedArrows_zero_iff {X : SSet.{u}} [X.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    f ∈ truncatedArrows X 0 ↔
      IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f))) := by
  rw [← isTruncatedMorphism_neg_two_iff_isIso,
    show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from Nat.cast_zero.symm, mem_truncatedArrows_coe]
  norm_num

/-- For `n = 1` the class consists of the monomorphisms. -/
theorem mem_truncatedArrows_one_iff {X : SSet.{u}} [X.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    f ∈ truncatedArrows X 1 ↔ IsMonomorphism (Edge.mk' (SSet.yonedaEquiv f)) := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from Nat.cast_one.symm, mem_truncatedArrows_coe,
    IsMonomorphism]
  norm_num

/-- The classes grow with `n`. -/
theorem truncatedArrows_mono (X : SSet.{u}) [X.Quasicategory] {n n' : ℕ∞} (h : n ≤ n') :
    truncatedArrows X n ⊆ truncatedArrows X n' := by
  intro f hf m hm
  subst hm
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top m) h)
  exact (hf k rfl).mono (by have := ENat.natCast_le_natCast.1 h; omega)

/-- Truncatedness of an edge depends only on its underlying `1`-simplex. -/
private theorem isTruncatedMorphism_congr_edge {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {a b a' b' : C _⦋0⦌} (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge) :
    IsTruncatedMorphism k e ↔ IsTruncatedMorphism k e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans (h ▸ e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans (h ▸ e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  rfl

/-- The arrow of a vertex of `O_X` lies in the class exactly when its edge is truncated. -/
theorem arrowVertexEquiv_mem_truncatedArrows_iff {X : SSet.{u}} [X.Quasicategory] (n : ℕ∞)
    (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    arrowVertexEquiv X v ∈ truncatedArrows X n ↔
      ∀ m : ℕ, (m : ℕ∞) = n → IsTruncatedMorphism ((m : ℤ) - 2) (arrowVertexEdge v) :=
  forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    isTruncatedMorphism_congr_edge _ _ (arrowVertexEdge_edge_eq v).symm

private theorem yonedaEquiv_δ_comp_eq_app {Y : SSet.{u}} (F : (Δ[1] : SSet.{u}) ⟶ Y)
    (i : Fin 2) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ F) =
      F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.rev i)) := by
  rw [SSet.yonedaEquiv_comp]
  congr 1
  apply stdSimplex.obj₀Equiv.injective
  fin_cases i <;> rfl

/-- **HTT Remark 5.5.6.12**, as needed for HTT Notation 6.4.4.2. For every `0 ≤ n ≤ ∞`, the
`(n - 2)`-truncated arrows are stable under pullback. -/
theorem isPullbackStableArrowClass_truncatedArrows (X : SSet.{u}) [X.Quasicategory] (n : ℕ∞) :
    IsPullbackStableArrowClass (truncatedArrows X n) := by
  intro F hF h₀
  have h := (arrowVertexEquiv_mem_truncatedArrows_iff n _).1 h₀
  rw [yonedaEquiv_δ_comp_eq_app] at h
  rw [arrowVertexEquiv_mem_truncatedArrows_iff, yonedaEquiv_δ_comp_eq_app]
  exact fun m hm ↦ IsLimitDiagram.isTruncatedMorphism_of_pullback hF (h m hm)

/-- **HTT Notation 6.4.4.2.** `O^n_X`, the full subcategory of the arrow ∞-category
`O_X = Fun(Δ¹, X)` spanned by the `(n - 2)`-truncated arrows, for `0 ≤ n ≤ ∞`. -/
abbrev truncatedArrowFullSubcategory (X : SSet.{u}) [X.Quasicategory] (n : ℕ∞) :
    ((ihom (Δ[1] : SSet.{u})).obj X).Subcomplex :=
  arrowClassFullSubcategory (truncatedArrows X n)

/-- **HTT Notation 6.4.4.2.** `O^(n)_X`, the subcategory of `O^n_X` with the same objects whose
edges are Cartesian for target evaluation. When `X` has pullbacks these are exactly the Cartesian
transformations, the edges that are pullback squares in `X`
(`mem_truncatedArrowPullbackSubcategory_iff`, which takes the pullback hypothesis `hX`). -/
abbrev truncatedArrowPullbackSubcategory (X : SSet.{u}) [X.Quasicategory] (n : ℕ∞) :
    (truncatedArrowFullSubcategory X n : SSet.{u}).Subcomplex :=
  arrowClassPullbackSubcategory (truncatedArrows X n)

/-- The objects of `O^n_X` are the `(n - 2)`-truncated arrows. -/
theorem mem_truncatedArrowFullSubcategory_zero {X : SSet.{u}} [X.Quasicategory] (n : ℕ∞)
    (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    v ∈ (truncatedArrowFullSubcategory X n).obj (op ⦋0⦌) ↔
      ∀ m : ℕ, (m : ℕ∞) = n → IsTruncatedMorphism ((m : ℤ) - 2) (arrowVertexEdge v) :=
  (mem_fullSubcategory_obj_zero _ v).trans (arrowVertexEquiv_mem_truncatedArrows_iff n v)

/-- For finite `n`, the objects of `O^n_X` are the `(n - 2)`-truncated arrows. -/
theorem mem_truncatedArrowFullSubcategory_coe_zero {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    v ∈ (truncatedArrowFullSubcategory X n).obj (op ⦋0⦌) ↔
      IsTruncatedMorphism ((n : ℤ) - 2) (arrowVertexEdge v) :=
  (mem_truncatedArrowFullSubcategory_zero n v).trans
    ⟨fun h ↦ h n rfl, fun h m hm ↦ by rwa [ENat.natCast_inj.1 hm]⟩

/-- `O^∞_X` is all of `O_X`. -/
@[simp]
theorem truncatedArrowFullSubcategory_top (X : SSet.{u}) [X.Quasicategory] :
    truncatedArrowFullSubcategory X ⊤ = ⊤ := by
  ext d s
  simp only [arrowClassFullSubcategory, truncatedArrows_top, Set.mem_univ, Subfunctor.top_obj,
    iff_true]
  intro _
  trivial

/-- `O^(n)_X` has the same objects as `O^n_X`: degenerate edges are pullback squares. -/
theorem mem_truncatedArrowPullbackSubcategory_zero {X : SSet.{u}} [X.Quasicategory] (n : ℕ∞)
    (v : (truncatedArrowFullSubcategory X n : SSet.{u}) _⦋0⦌) :
    v ∈ (truncatedArrowPullbackSubcategory X n).obj (op ⦋0⦌) := by
  have := arrowClassTarget_innerFibration (truncatedArrows X n)
  intro a
  rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  exact isPCartesianEdge_const _ _

/-- **HTT Notation 6.4.4.2.** When `X` has pullbacks, a simplex of `O^n_X` lies in `O^(n)_X`
exactly when each of its edges is a pullback square in `X`. -/
theorem mem_truncatedArrowPullbackSubcategory_iff {X : SSet.{u}} [X.Quasicategory] (n : ℕ∞)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    {k : ℕ} (s : (truncatedArrowFullSubcategory X n : SSet.{u}) _⦋k⦌) :
    s ∈ (truncatedArrowPullbackSubcategory X n).obj (op ⦋k⦌) ↔
      ∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[k],
        IsLimitDiagram (arrowCoherentSquare
          (a ≫ SSet.yonedaEquiv.symm s ≫ (truncatedArrowFullSubcategory X n).ι)) :=
  mem_arrowClassPullbackSubcategory_iff (isPullbackStableArrowClass_truncatedArrows X n) hX s

/-- When `X` has pullbacks, target evaluation `O^n_X ⟶ X` is a Cartesian fibration. -/
theorem isCartesianFibration_truncatedArrowTarget {X : SSet.{u}} [X.Quasicategory] (n : ℕ∞)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c) :
    IsCartesianFibration (arrowClassTarget (truncatedArrows X n)) :=
  isCartesianFibration_arrowClassTarget (isPullbackStableArrowClass_truncatedArrows X n) hX

/-- When `X` has pullbacks, target evaluation `O^(n)_X ⟶ X` is a right fibration. -/
theorem isRightFibration_truncatedArrowPullbackTarget {X : SSet.{u}} [X.Quasicategory]
    (n : ℕ∞) (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c) :
    IsRightFibration (arrowClassPullbackTarget (truncatedArrows X n)) :=
  isRightFibration_arrowClassPullbackTarget (isPullbackStableArrowClass_truncatedArrows X n) hX

/-! ### Example 6.4.4.3 -/

/-- The strict fibers of target evaluation on `O_X` are quasicategories. -/
private theorem quasicategory_arrowTargetFiber {X : SSet.{u}} [X.Quasicategory] (d : X _⦋0⦌) :
    (pullback (arrowEndpoint X 1) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory := by
  have := arrowTarget_innerFibration (X := X)
  exact SSet.quasicategory_of_innerFibration
    (pullback.snd (arrowEndpoint X 1) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ X))

/-- **HTT Example 6.4.4.3.** A vertex of `O_X` lies in `O^0_X` exactly when it is final in the
strict fiber of target evaluation `p : O_X ⟶ X` over its target. -/
theorem mem_truncatedArrowFullSubcategory_zero_iff_isFiberFinal {X : SSet.{u}} [X.Quasicategory]
    (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    v ∈ (truncatedArrowFullSubcategory X 0).obj (op ⦋0⦌) ↔ IsFiberFinal (arrowEndpoint X 1) v := by
  have := quasicategory_arrowTargetFiber ((arrowEndpoint X 1).app (op ⦋0⦌) v)
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from Nat.cast_zero.symm,
    mem_truncatedArrowFullSubcategory_coe_zero, Nat.cast_zero, zero_sub,
    isTruncatedMorphism_arrowVertexEdge_iff, isTruncatedObject_neg_two_iff_isFinal]
  rfl

/-- **HTT Example 6.4.4.3.** `O^0_X` is the full subcategory of `O_X` spanned by the vertices
that are final in the strict fibers of target evaluation `O_X ⟶ X`. -/
theorem truncatedArrowFullSubcategory_zero_eq_fiberFinalSubcomplex (X : SSet.{u})
    [X.Quasicategory] :
    truncatedArrowFullSubcategory X 0 = fiberFinalSubcomplex (arrowEndpoint X 1) := by
  change fullSubcategory _ _ = fullSubcategory _ _
  congr 1
  ext x
  obtain ⟨v, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
  exact (mem_fullSubcategory_obj_zero _ v).symm.trans
    (mem_truncatedArrowFullSubcategory_zero_iff_isFiberFinal v)

/-- The constant arrow at a vertex is final in the strict fiber over that vertex. -/
private theorem exists_isHFinal_arrowTargetFiber {X : SSet.{u}} [X.Quasicategory] (d : X _⦋0⦌) :
    ∃ a : (pullback (arrowEndpoint X 1) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌,
      SimplicialMap.IsHFinal a := by
  have := quasicategory_arrowTargetFiber d
  let v := (arrowVertexEquiv X).symm (SSet.const d : (Δ[1] : SSet.{u}) ⟶ X)
  have hconst : SSet.yonedaEquiv (SSet.const d : (Δ[1] : SSet.{u}) ⟶ X) = X.σ 0 d := by
    rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
      SSet.yonedaEquiv_const]
  have hv : (arrowEndpoint X 1).app (op ⦋0⦌) v = d := by
    rw [← (arrowVertexEdge v).tgt_eq, arrowVertexEdge_edge_eq, Equiv.apply_symm_apply, hconst]
    exact (Edge.id d).tgt_eq
  have hmem : v ∈ (truncatedArrowFullSubcategory X 0).obj (op ⦋0⦌) := by
    rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from Nat.cast_zero.symm,
      mem_truncatedArrowFullSubcategory_coe_zero,
      isTruncatedMorphism_congr_edge _ (Edge.id d)
        (by rw [arrowVertexEdge_edge_eq, Equiv.apply_symm_apply, hconst, Edge.id_edge]),
      Nat.cast_zero, zero_sub, isTruncatedMorphism_neg_two_iff_isIso,
      SSet.HomotopyCategory.homMk_id]
    infer_instance
  refine ⟨strictFiberVertex (arrowEndpoint X 1) v hv, ?_⟩
  rw [SimplicialMap.isHFinal_iff_isFinal, ← isFiberFinal_iff _ hv]
  exact (mem_truncatedArrowFullSubcategory_zero_iff_isFiberFinal v).1 hmem

/-- **HTT Example 6.4.4.3.** Target evaluation restricted to `O^0_X` is a trivial Kan
fibration. -/
theorem trivialKanFibrations_truncatedArrowTarget_zero (X : SSet.{u}) [X.Quasicategory] :
    trivialKanFibrations (arrowClassTarget (truncatedArrows X 0)) := by
  have h := (isCocartesianFibration_arrowEndpoint_one X).trivialKanFibrations_fiberFinalProjection
    exists_isHFinal_arrowTargetFiber
  rw [fiberFinalProjection, ← truncatedArrowFullSubcategory_zero_eq_fiberFinalSubcomplex] at h
  exact h

end HigherToposTheory
