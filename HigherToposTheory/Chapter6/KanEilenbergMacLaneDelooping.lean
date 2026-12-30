module

public import HigherToposTheory.Chapter6.KanSuspensionDelooping
public import HigherToposTheory.Foundations.EilenbergMacLaneComparison
public import HigherToposTheory.Chapter4.StrictKanPullbacks
public import HigherToposTheory.Chapter7.SpacesPointClasses
public import HigherToposTheory.Chapter7.SpacesConnectivity

import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Delooping of `k`-connective `k`-truncated Kan complexes by Eilenberg–MacLane complexes

Let `F` be a Kan complex which is `k`-connective and `k`-truncated in `spaces`, `k = n + 2 ≥ 2`,
with a vertex `x₀`. Let `π` be the (abelian) homotopy group `π_k` of the Eilenberg subcomplex
`eilenbergSubcomplex k F x₀`. Then, in the ∞-category `spaces`:

* the strict fiber square of the coboundary `cochains π k ⟶ K(π, k + 1)` over its zero vertex
  is a pullback square (`isPullbackSquare_eilenbergMacLane`);
* its corner `K(π, k)` is equivalent to `F` (`nonempty_iso_cocycles_eilenbergSubcomplex`);
* the corners `cochains π k` and `Δ[0]` are final (`isFinal_cochains`, `isFinal_standardPoint`);
* the corner `K(π, k + 1)` is `(k + 1)`-truncated (`isTruncatedObject_cocycles`) and its map to
  `Δ[0]` is `k`-connective, in particular `2`-connective (`isNConnective_cocycles_toPoint`).

This is the delooping of `F` used in the proof of HTT Proposition 6.3.6.6 (Milestone 4a), for a
single Kan complex (the case of the ∞-topos of spaces). It replaces the suspension of `F` by the
simplicial Eilenberg–MacLane model of `HigherToposTheory.Foundations.SimplicialEilenbergMacLane`.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

open SimplicialEilenbergMacLane

noncomputable section

attribute [local instance] LeanFormalizations.Quasicategories.kanComplex_standardPoint

/-! ### Spaces-level properties of the Eilenberg–MacLane complexes -/

section Spaces

variable (A : Type u) [AddCommGroup A]

/-- A Kan complex all of whose spheres fill is final in `spaces`. -/
theorem isFinal_spaces_of_forall_boundary_extension (K : SSet.{u}) [K.KanComplex]
    (h : ∀ (N : ℕ) (a : (∂Δ[N] : SSet.{u}) ⟶ K), ∃ b : (Δ[N] : SSet.{u}) ⟶ K,
      (boundary N).ι ≫ b = a) :
    LeanFormalizations.Quasicategories.IsFinal spaces.{u} (spaces.ofKan (KanCat.of K)) := by
  rw [← isTruncatedObject_neg_two_iff_isFinal, isTruncatedObject_spaces_iff,
    isHomotopyTruncated_iff_exists_simplex_extension]
  exact fun m _ a ↦ h m a

/-- `cochains A m` is final in `spaces`. -/
theorem isFinal_cochains (m : ℕ) :
    LeanFormalizations.Quasicategories.IsFinal spaces.{u}
      (spaces.ofKan (KanCat.of (cochains A m))) :=
  isFinal_spaces_of_forall_boundary_extension _ fun _ a ↦ exists_extension a

/-- `Δ[0]` is final in `spaces`. -/
theorem isFinal_standardPoint :
    LeanFormalizations.Quasicategories.IsFinal spaces.{u}
      (spaces.ofKan (KanCat.of (Δ[0] : SSet.{u}))) :=
  isFinal_spaces_of_forall_boundary_extension _ fun _ _ ↦
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- `K(A, m)` is `m`-truncated in `spaces`. -/
theorem isTruncatedObject_cocycles (m : ℕ) :
    IsTruncatedObject (m : ℤ) (spaces.ofKan (KanCat.of (cocycles A m : SSet.{u}))) := by
  rw [isTruncatedObject_spaces_iff, isHomotopyTruncated_iff_exists_simplex_extension]
  exact fun N hN a ↦ exists_boundary_extension_cocycles (by omega) a

/-- The map `K(A, m) ⟶ Δ[0]` lifts against `∂Δ[j] ⟶ Δ[j]` for `j < m`. -/
theorem hasLiftingProperty_boundary_cocycles_toPoint {m j : ℕ} (hj : j < m) :
    HasLiftingProperty (boundary.{u} j).ι
      (stdSimplex.isTerminalObj₀.from (cocycles A m : SSet.{u})) := by
  refine ⟨fun {a b} sq ↦ ⟨⟨⟨SSet.const (zeroVertex A m), ?_,
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩⟩
  obtain _ | j := j
  · exact boundary.hom_ext₀
  · exact boundary.hom_ext fun i ↦ EilenbergMacLaneComparison.stdSimplex_hom_eq
      (subsingleton_cocycles_obj (by omega)) _ _

/-- The map `K(A, m) ⟶ Δ[0]` is `(m - 1)`-connective in `spaces`. -/
theorem isNConnective_cocycles_toPoint {m j : ℕ} (hj : j < m) :
    IsNConnective ((j : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdge (stdSimplex.isTerminalObj₀.from (cocycles A m : SSet.{u}))) := by
  rw [spacesEdge_eq_spacesEdgeOfHom]
  refine isNConnective_spacesEdgeOfHom_of_hasLiftingProperty _ _ fun k hk ↦ ?_
  have hk' : k ≤ j := by exact_mod_cast hk
  exact hasLiftingProperty_boundary_cocycles_toPoint A (by omega)

/-- **The path fibration of `K(A, m + 1)` is a pullback in `spaces`.** The strict fiber square
of the coboundary `cochains A m ⟶ K(A, m + 1)` over the zero vertex is a pullback square in the
∞-category of spaces; its corner is `K(A, m)`. -/
theorem isPullbackSquare_eilenbergMacLane (m : ℕ) :
    IsPullbackSquare (strictKanSquareNerve (cocycles A m).ι
      (stdSimplex.isTerminalObj₀.from _) (coboundaryToCocycles A m)
      (SSet.const (zeroVertex A (m + 1))) (isPullback_cocycles (A := A) m).w) :=
  isPullbackSquare_strictKanSquareNerve _ _ _ _ (isPullback_cocycles m)

end Spaces

/-! ### The Eilenberg subcomplex and the comparison with `K(π, k)` -/

section Comparison

variable {F : SSet.{u}} [F.KanComplex] (x₀ : F _⦋0⦌) (n : ℕ)

/-- Spheres of dimension `≥ k + 2` in the Eilenberg subcomplex of a `k`-truncated Kan complex
fill. -/
theorem exists_boundary_extension_eilenbergSubcomplex {k : ℕ}
    (hTrunc : IsHomotopyTruncated (k : ℤ) F) {N : ℕ} (hN : k + 2 ≤ N)
    (a : (∂Δ[N] : SSet.{u}) ⟶ (eilenbergSubcomplex k F x₀ : SSet.{u})) :
    ∃ b : (Δ[N] : SSet.{u}) ⟶ (eilenbergSubcomplex k F x₀ : SSet.{u}),
      (boundary N).ι ≫ b = a := by
  obtain ⟨b, hb⟩ := (isHomotopyTruncated_iff_exists_simplex_extension (k : ℤ)).1 hTrunc N
    (by omega) (a ≫ (eilenbergSubcomplex k F x₀).ι)
  have hmem : yonedaEquiv b ∈ (eilenbergSubcomplex k F x₀).obj (op ⦋N⦌) := by
    intro d hd α
    induction d using SimplexCategory.rec with | _ d => ?_
    have hα : stdSimplex.objEquiv.symm α ∈ (boundary.{u} N).obj (op ⦋d⦌) := by
      rw [boundary_obj_eq_univ d N (by simp at hd; omega)]; trivial
    have h₁ : F.map α.op (yonedaEquiv b) =
        ((boundary N).ι ≫ b).app _ ⟨stdSimplex.objEquiv.symm α, hα⟩ := by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      change _ = b.app _ (stdSimplex.objEquiv.symm α)
      conv_rhs => rw [← SSet.yonedaEquiv.symm_apply_apply b]
      rfl
    rw [h₁, hb, NatTrans.comp_app, ConcreteCategory.comp_apply]
    have h₂ := (a.app _ ⟨stdSimplex.objEquiv.symm α, hα⟩).2 ⦋d⦌ hd (𝟙 _)
    change (a.app _ ⟨stdSimplex.objEquiv.symm α, hα⟩).1 = _
    simpa only [op_id, F.map_id, ConcreteCategory.id_apply] using h₂
  refine ⟨yonedaEquiv.symm ⟨yonedaEquiv b, hmem⟩, ?_⟩
  rw [← cancel_mono (eilenbergSubcomplex k F x₀).ι, Category.assoc, ← hb]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- The abelian group `π_{n+2}` of the Eilenberg subcomplex, written additively. -/
abbrev eilenbergHomotopyGroup : Type u :=
  Additive (SimplicialHomotopyGroup (eilenbergSubcomplex (n + 2) F x₀ : SSet.{u}) (n + 2)
    (eilenbergBasepoint (n + 2) F x₀))

/-- The class map from the Eilenberg subcomplex to `K(π, n + 2)`. -/
abbrev eilenbergClassMap :
    (eilenbergSubcomplex (n + 2) F x₀ : SSet.{u}) ⟶
      (cocycles (eilenbergHomotopyGroup x₀ n) (n + 2) : SSet.{u}) :=
  EilenbergMacLaneComparison.classMap (eilenbergBasepoint (n + 2) F x₀)
    (fun _ hd ↦ subsingleton_eilenbergSubcomplex_obj (n + 2) F x₀ hd)

/-- For a `(n + 2)`-truncated `F`, the class map is a trivial Kan fibration. -/
theorem trivialKanFibrations_eilenbergClassMap (hTrunc : IsHomotopyTruncated ((n + 2 : ℕ) : ℤ) F) :
    trivialKanFibrations (eilenbergClassMap x₀ n) :=
  (trivialKanFibrations_iff _).2
    (EilenbergMacLaneComparison.hasLiftingProperty_boundary_classMap _
      fun _ hN a ↦ exists_boundary_extension_eilenbergSubcomplex x₀ hTrunc (by omega) a)

/-- **`K(π, k)` is equivalent to `F` in `spaces`** for a `k`-connective, `k`-truncated Kan
complex `F` (`k = n + 2`). -/
theorem nonempty_iso_cocycles_eilenbergSubcomplex
    (hConn : IsNConnective (((n + 2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdge (stdSimplex.isTerminalObj₀.from F)))
    (hTrunc : IsHomotopyTruncated ((n + 2 : ℕ) : ℤ) F) :
    Nonempty (HomotopyCategory.mk (spaces.ofKan
        (KanCat.of (cocycles (eilenbergHomotopyGroup x₀ n) (n + 2) : SSet.{u}))) ≅
      HomotopyCategory.mk (spaces.ofKan (KanCat.of F))) := by
  let E := KanCat.of (eilenbergSubcomplex (n + 2) F x₀ : SSet.{u})
  let Z := KanCat.of (cocycles (eilenbergHomotopyGroup x₀ n) (n + 2) : SSet.{u})
  let F' := KanCat.of F
  let p : E ⟶ Z := ObjectProperty.homMk (eilenbergClassMap x₀ n)
  let i : E ⟶ F' := ObjectProperty.homMk (eilenbergSubcomplex (n + 2) F x₀).ι
  have hp : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse p.hom :=
    LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (by rw [← trivialKanFibrations_eq_rlp_monomorphisms]
          exact trivialKanFibrations_eilenbergClassMap x₀ n hTrunc)
  have hi : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse i.hom :=
    hasSimplicialHomotopyInverse_eilenbergSubcomplex_ι (by omega) x₀
      fun _ hj ↦ hasLiftingProperty_boundary_of_isNConnective_spaces hConn hj
  have := isIso_homMk_spacesEdgeOfHom p hp
  have := isIso_homMk_spacesEdgeOfHom i hi
  exact ⟨(asIso (homMk (spacesEdgeOfHom p))).symm ≪≫ asIso (homMk (spacesEdgeOfHom i))⟩

include x₀ in
/-- **Milestone 4a: Kan delooping.** Let `F` be a Kan complex which is `k`-connective and
`k`-truncated in `spaces`, `k = n + 2 ≥ 2`. There is a pullback square in `spaces` whose
corner `(0, 0)` is equivalent to `F`, whose corners `(1, 0)` and `(0, 1)` are final, and whose
corner `(1, 1)` is a `(k + 1)`-truncated Kan complex `B` with `B ⟶ Δ[0]` `k`-connective (in
particular `2`-connective). Here `B = K(π, k + 1)` for `π = π_k(F)`. -/
theorem exists_isPullbackSquare_kanDelooping
    (hConn : IsNConnective (((n + 2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdge (stdSimplex.isTerminalObj₀.from F)))
    (hTrunc : IsHomotopyTruncated ((n + 2 : ℕ) : ℤ) F) :
    ∃ (B : SSet.{u}) (_ : B.KanComplex) (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}),
      IsPullbackSquare σ ∧
      Nonempty (HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareTensorVertex 0 0)) ≅
        HomotopyCategory.mk (spaces.ofKan (KanCat.of F))) ∧
      LeanFormalizations.Quasicategories.IsFinal spaces.{u}
        (σ.app (op ⦋0⦌) (squareTensorVertex 1 0)) ∧
      LeanFormalizations.Quasicategories.IsFinal spaces.{u}
        (σ.app (op ⦋0⦌) (squareTensorVertex 0 1)) ∧
      σ.app (op ⦋0⦌) (squareTensorVertex 1 1) = spaces.ofKan (KanCat.of B) ∧
      IsTruncatedObject ((n + 3 : ℕ) : ℤ) (spaces.ofKan (KanCat.of B)) ∧
      IsNConnective (((n + 2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
        (spacesEdge (stdSimplex.isTerminalObj₀.from B)) := by
  let π := eilenbergHomotopyGroup x₀ n
  refine ⟨(cocycles π (n + 3) : SSet.{u}), inferInstance, _,
    isPullbackSquare_eilenbergMacLane π (n + 2), ?_, ?_, ?_, ?_,
    isTruncatedObject_cocycles π (n + 3), isNConnective_cocycles_toPoint π (by omega)⟩
  · rw [strictKanSquareNerve_vertex₀₀]
    exact nonempty_iso_cocycles_eilenbergSubcomplex x₀ n hConn hTrunc
  · rw [strictKanSquareNerve_vertex₁₀]
    exact isFinal_cochains π (n + 2)
  · rw [strictKanSquareNerve_vertex₀₁]
    exact isFinal_standardPoint
  · rw [strictKanSquareNerve_vertex₁₁]

end Comparison

end

end HigherToposTheory
