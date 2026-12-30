module

public import HigherToposTheory.Chapter3.CartesianJoyalHomotopyPullbacks
public import HigherToposTheory.Chapter4.RelativeColimitEquivalence
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Two-vertex counterexample to the homotopy-Cartesian criterion in HTT Remark 4.3.1.2

[HTT Remark 4.3.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=279)
(April 9, 2017, printed p. 261) asserts without assuming that `D` is an ∞-category that a cone
`p : K ⋆ Δ⁰ ⟶ C` along an inner fibration `f : C ⟶ D` is an `f`-colimit diagram if and only if
the square of undercategories `C_{p/} ⟶ D_{f p/}`, `C_{p/} ⟶ C_{p₀/}`, `D_{f p/} ⟶ D_{f p₀/}`,
`C_{p₀/} ⟶ D_{f p₀/}` is homotopy Cartesian in the Joyal model structure.

This module formalizes the two-vertex counterexample reported in hub #3120 (tracked in #4690):
* `twoVertexComplex` is the 2-skeleton `(coherentIso.skeleton 3 : SSet)` of the walking coherent
  isomorphism `coherentIso = nerve WalkingIso`. It has exactly two vertices (`0, 1`), two opposite
  nondegenerate edges (`a : 0 ⟶ 1` and `b : 1 ⟶ 0`), two nondegenerate 2-simplices (the inverse
  triangles `(0, 1, 0)` and `(1, 0, 1)`), and no nondegenerate simplices of dimension `≥ 3`.
* `twoVertexPointMap : Δ[0] ⟶ twoVertexComplex` is the inclusion of vertex `0`, with empty base
  diagram `K = ⊥_ SSet` and cone `twoVertexEmptyCone : (⊥_ SSet) ⋆ Δ[0] ⟶ Δ[0]`.
* `innerFibration_twoVertexPointMap`: `twoVertexPointMap` is an inner fibration.
* `isIso_relativeComparison_twoVertex` and `isPRelativeColimitDiagram_twoVertex`: the relative
  undercategory comparison `φ : C_{p/} ⟶ C_{p₀/} ×_{D_{f p₀/}} D_{f p/}` is an isomorphism, hence
  a trivial Kan fibration, so the cone is a relative colimit diagram.
* `not_isJoyalHomotopyCartesian_twoVertex`: the square of undercategories fails the Book's
  fixed-base predicate `IsJoyalHomotopyCartesian` (used in `RelativeColimitEquivalence.lean`).
  Over the fixed base `D = twoVertexComplex`, every map `coherentIso ⟶ D` is constant on vertices
  (`coherentIso_map_twoVertexComplex_const`), so the paper argument of #3120 (lifting an
  equivalence `0 ≃ 1` along `p'`) does not run directly over `D`. Instead, the fixed-base
  refutation constructs the quasicategory `K(ℤ/2, 2)` of normalized `Bool`-valued 2-cocycles and
  shows that the indicator cocycle of `(1, 0, 1)` vanishes on `D_{0/}` while four 2-simplices
  produced by three inner-horn lifts of `p'` and contractibility of `pullback p' q'` sum to `true`
  modulo `2`, contradicting null-homotopy on `X'`.
* `not_isJoyalHomotopyCartesianOver_twoVertex`: the square also fails the arbitrary-base Joyal
  homotopy Cartesian predicate `IsJoyalHomotopyCartesianOver`
  (`HigherToposTheory.Chapter3.CartesianJoyalHomotopyPullbacks`), formalizing the #3120 paper
  route via `LiftsEquivalenceEdges` over the quasicategory base `Y'` and a 2-object
  split-idempotent test category.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private lemma yonedaEquiv_stdSimplex_map_comp {m n : ℕ} {X : SSet.{u}}
    (φ : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.map φ ≫ f) = X.map φ.op (SSet.yonedaEquiv f) := by
  have h := ConcreteCategory.congr_hom (f.naturality φ.op) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  have h1 : (stdSimplex.map φ).app (op ⦋m⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)) =
      (Δ[n] : SSet.{u}).map φ.op (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) := by
    apply stdSimplex.objEquiv.injective
    change 𝟙 ⦋m⦌ ≫ φ = φ ≫ 𝟙 ⦋n⦌
    simp
  change f.app (op ⦋m⦌) ((stdSimplex.map φ).app (op ⦋m⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))) =
    X.map φ.op (f.app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))
  rw [h1]
  exact h

private lemma yonedaEquiv_δ_comp {n : ℕ} {X : SSet.{u}}
    (r : Fin (n + 2)) (f : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.δ r ≫ f) = X.δ r (SSet.yonedaEquiv f) :=
  yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ r) f

private lemma xor_ten_pairs (x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 : Bool) :
    xor (xor (xor (xor (xor x01 x02) (xor x03 x04))
                  (xor (xor x01 x12) (xor x13 x14)))
             (xor (xor (xor x02 x12) (xor x23 x24))
                  (xor (xor x03 x13) (xor x23 x34))))
        (xor (xor x04 x14) (xor x24 x34)) = false := by
  have p1 : ∀ a b c : Bool, xor (xor a b) (xor a c) = xor b c := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  have p2 : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  rw [p2 (xor x01 x02) (xor x03 x04) (xor x01 x12) (xor x13 x14), p1 x01 x02 x12,
    p2 (xor x02 x12) (xor x23 x24) (xor x03 x13) (xor x23 x34), p1 x23 x24 x34,
    p2 x03 x04 x13 x14,
    p2 (xor x02 x12) (xor (xor x03 x13) (xor x04 x14)) (xor (xor x02 x12) (xor x03 x13))
      (xor x24 x34)]
  generalize xor x02 x12 = u
  generalize xor x03 x13 = v
  generalize xor x04 x14 = w
  generalize xor x24 x34 = z
  cases u <;> cases v <;> cases w <;> cases z <;> rfl

private lemma xor_prism {t01 t02 t11 t12 t21 t22 dA dB v : Bool}
    (h0 : xor (xor t01 t11) (xor dA v) = false)
    (h1 : xor (xor t02 dB) (xor dA t21) = false)
    (h2 : xor (xor false dB) (xor t12 t22) = false) :
    v = xor (xor (xor t01 t02) (xor t11 t12)) (xor t21 t22) := by
  have hdA : dA = xor (xor t01 t11) v := by
    cases t01 <;> cases t11 <;> cases dA <;> cases v <;> first | rfl | exact absurd h0 (by decide)
  have hdB : dB = xor t12 t22 := by
    cases dB <;> cases t12 <;> cases t22 <;> first | rfl | exact absurd h2 (by decide)
  subst hdA; subst hdB
  have rearrange : ∀ a b c d e f g : Bool,
      xor (xor b (xor d f)) (xor (xor (xor a c) g) e) =
        xor (xor (xor (xor a b) (xor c d)) (xor e f)) g := by
    intro a b c d e f g
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> rfl
  rw [rearrange] at h1
  generalize xor (xor (xor t01 t02) (xor t11 t12)) (xor t21 t22) = rhs at h1 ⊢
  cases v <;> cases rhs <;> first | rfl | exact absurd h1 (by decide)

/-! ### The two-vertex 2-skeletal complex `D = sk₂(coherentIso)` -/

/-- The two-vertex simplicial set `D = sk₂(coherentIso)` with vertices `0, 1`, two opposite
nondegenerate edges `0 ⟶ 1` and `1 ⟶ 0`, the two inverse triangles `(0, 1, 0)` and `(1, 0, 1)`,
and no higher nondegenerate simplices. -/
abbrev twoVertexComplex : SSet.{u} := (coherentIso.{u}.skeleton 3 : SSet.{u})

/-- Vertex `0` of `twoVertexComplex`. -/
def twoVertexZero : twoVertexComplex.{u} _⦋0⦌ :=
  ⟨coherentIso.x₀, coherentIso.mem_skeleton _ (by decide)⟩

/-- Vertex `1` of `twoVertexComplex`. -/
def twoVertexOne : twoVertexComplex.{u} _⦋0⦌ :=
  ⟨coherentIso.x₁, coherentIso.mem_skeleton _ (by decide)⟩

/-- The nondegenerate edge `a : 0 ⟶ 1` of `twoVertexComplex`. -/
def twoVertexEdge01 : twoVertexComplex.{u} _⦋1⦌ :=
  ⟨coherentIso.hom.edge, coherentIso.mem_skeleton _ (by decide)⟩

/-- The nondegenerate edge `b : 1 ⟶ 0` of `twoVertexComplex`. -/
def twoVertexEdge10 : twoVertexComplex.{u} _⦋1⦌ :=
  ⟨coherentIso.inv.edge, coherentIso.mem_skeleton _ (by decide)⟩

/-- The inverse triangle `(0, 1, 0)` witnessing `b ∘ a = id₀` in `twoVertexComplex`. -/
def twoVertexTri010 : twoVertexComplex.{u} _⦋2⦌ :=
  ⟨coherentIso.homInvId.simplex, coherentIso.mem_skeleton _ (by decide)⟩

/-- The inverse triangle `(1, 0, 1)` witnessing `a ∘ b = id₁` in `twoVertexComplex`. -/
def twoVertexTri101 : twoVertexComplex.{u} _⦋2⦌ :=
  ⟨coherentIso.invHomId.simplex, coherentIso.mem_skeleton _ (by decide)⟩

/-- Inclusion of vertex `0` into `twoVertexComplex`. -/
abbrev twoVertexPointMap : (Δ[0] : SSet.{u}) ⟶ twoVertexComplex.{u} :=
  SSet.const twoVertexZero.{u}

/-- The unique cone on the empty diagram in `Δ[0]`. -/
abbrev twoVertexEmptyCone : simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from _

private lemma walkingIso_zero_ne_one : (WalkingIso.zero.{u} : WalkingIso.{u}) ≠ WalkingIso.one := by
  intro h
  exact Bool.false_ne_true (congrArg WalkingIso.equivBool h)

private lemma coherentIso_ext {n : ℕ} {x y : coherentIso.{u} _⦋n⦌}
    (h : ∀ i : Fin (n + 1), x.obj i = y.obj i) : x = y :=
  ComposableArrows.ext (fun i ↦ h i) (fun _ _ ↦ Subsingleton.elim _ _)

private lemma twoVertexComplex_ext {n : ℕ} {x y : twoVertexComplex.{u} _⦋n⦌}
    (h : ∀ i : Fin (n + 1), x.1.obj i = y.1.obj i) : x = y :=
  Subtype.ext (coherentIso_ext h)

theorem twoVertexZero_ne_one : twoVertexZero.{u} ≠ twoVertexOne.{u} := by
  intro h
  exact walkingIso_zero_ne_one (congrArg (fun v : twoVertexComplex.{u} _⦋0⦌ ↦ v.1.obj 0) h)

theorem twoVertexComplex_eq_zero_or_one (v : twoVertexComplex.{u} _⦋0⦌) :
    v = twoVertexZero.{u} ∨ v = twoVertexOne.{u} := by
  cases h : WalkingIso.equivBool (v.1.obj 0) with
  | false =>
    left
    apply twoVertexComplex_ext
    intro i; fin_cases i
    exact WalkingIso.equivBool.injective h
  | true =>
    right
    apply twoVertexComplex_ext
    intro i; fin_cases i
    exact WalkingIso.equivBool.injective h

theorem twoVertexEdge01_d₁ : twoVertexComplex.{u}.δ (1 : Fin 2) twoVertexEdge01 = twoVertexZero :=
  twoVertexComplex_ext fun i ↦ by fin_cases i; rfl

theorem twoVertexEdge01_d₀ : twoVertexComplex.{u}.δ (0 : Fin 2) twoVertexEdge01 = twoVertexOne :=
  twoVertexComplex_ext fun i ↦ by fin_cases i; rfl

theorem twoVertexEdge10_d₁ : twoVertexComplex.{u}.δ (1 : Fin 2) twoVertexEdge10 = twoVertexOne :=
  twoVertexComplex_ext fun i ↦ by fin_cases i; rfl

theorem twoVertexEdge10_d₀ : twoVertexComplex.{u}.δ (0 : Fin 2) twoVertexEdge10 = twoVertexZero :=
  twoVertexComplex_ext fun i ↦ by fin_cases i; rfl

theorem twoVertexTri010_d₂ : twoVertexComplex.{u}.δ (2 : Fin 3) twoVertexTri010 = twoVertexEdge01 :=
  twoVertexComplex_ext fun i ↦ by fin_cases i <;> rfl

theorem twoVertexTri010_d₀ : twoVertexComplex.{u}.δ (0 : Fin 3) twoVertexTri010 = twoVertexEdge10 :=
  twoVertexComplex_ext fun i ↦ by fin_cases i <;> rfl

theorem twoVertexTri010_d₁ :
    twoVertexComplex.{u}.δ (1 : Fin 3) twoVertexTri010 =
      twoVertexComplex.{u}.σ (0 : Fin 1) twoVertexZero :=
  twoVertexComplex_ext fun i ↦ by fin_cases i <;> rfl

theorem twoVertexTri101_d₂ : twoVertexComplex.{u}.δ (2 : Fin 3) twoVertexTri101 = twoVertexEdge10 :=
  twoVertexComplex_ext fun i ↦ by fin_cases i <;> rfl

theorem twoVertexTri101_d₀ : twoVertexComplex.{u}.δ (0 : Fin 3) twoVertexTri101 = twoVertexEdge01 :=
  twoVertexComplex_ext fun i ↦ by fin_cases i <;> rfl

theorem twoVertexTri101_d₁ :
    twoVertexComplex.{u}.δ (1 : Fin 3) twoVertexTri101 =
      twoVertexComplex.{u}.σ (0 : Fin 1) twoVertexOne :=
  twoVertexComplex_ext fun i ↦ by fin_cases i <;> rfl

/-- `twoVertexComplex` has no nondegenerate simplices of dimension `≥ 3`. -/
theorem isEmpty_nonDegenerate_twoVertexComplex {n : ℕ} (hn : 3 ≤ n) :
    IsEmpty (twoVertexComplex.{u}.nonDegenerate n) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
  have hx' : x.1 ∈ coherentIso.{u}.nonDegenerate n := by
    rw [SSet.mem_nonDegenerate_iff_notMem_degenerate] at hx ⊢
    intro hdeg
    exact hx ((Subcomplex.mem_degenerate_iff _ _).2 hdeg)
  have hlt : n < 3 := (coherentIso.{u}.mem_skeleton_obj_iff_of_nonDegenerate ⟨x.1, hx'⟩ 3).1 x.2
  omega

/-- Every 3-simplex of `twoVertexComplex` is degenerate, hence has two equal adjacent vertices. -/
private lemma twoVertexComplex_three_exists_adj_eq (τ : twoVertexComplex.{u} _⦋3⦌) :
    τ.1.obj 0 = τ.1.obj 1 ∨ τ.1.obj 1 = τ.1.obj 2 ∨ τ.1.obj 2 = τ.1.obj 3 := by
  have hdeg : τ ∈ twoVertexComplex.{u}.degenerate 3 := by
    by_contra h
    exact (isEmpty_nonDegenerate_twoVertexComplex.{u} (le_refl 3)).false
      ⟨τ, (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).2 h⟩
  rw [SSet.mem_degenerate_iff] at hdeg
  obtain ⟨m, hm, f, -, y, hy⟩ := hdeg
  have hadj : f.toOrderHom 0 = f.toOrderHom 1 ∨ f.toOrderHom 1 = f.toOrderHom 2 ∨
      f.toOrderHom 2 = f.toOrderHom 3 := by
    by_contra h
    push Not at h
    rcases h with ⟨h01, h12, h23⟩
    have hlt01 : f.toOrderHom 0 < f.toOrderHom 1 :=
      lt_of_le_of_ne (f.toOrderHom.monotone (by decide)) h01
    have hlt12 : f.toOrderHom 1 < f.toOrderHom 2 :=
      lt_of_le_of_ne (f.toOrderHom.monotone (by decide)) h12
    have hlt23 : f.toOrderHom 2 < f.toOrderHom 3 :=
      lt_of_le_of_ne (f.toOrderHom.monotone (by decide)) h23
    have h3 : 3 ≤ (f.toOrderHom 3).val := by omega
    have hlt : (f.toOrderHom 3).val < m + 1 := (f.toOrderHom 3).isLt
    omega
  have hobj (i : Fin 4) : τ.1.obj i = y.1.obj (f.toOrderHom i) := by
    rw [← hy]; rfl
  rcases hadj with h | h | h
  · left; rw [hobj, hobj, h]
  · right; left; rw [hobj, hobj, h]
  · right; right; rw [hobj, hobj, h]

/-- The only nondegenerate 1-simplices of `twoVertexComplex` are `twoVertexEdge01` and
`twoVertexEdge10`. -/
theorem twoVertexComplex_nonDegenerate_one (e : twoVertexComplex.{u} _⦋1⦌) :
    e ∈ twoVertexComplex.{u}.nonDegenerate 1 ↔ e = twoVertexEdge01 ∨ e = twoVertexEdge10 := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.mem_degenerate_iff]
  constructor
  · intro h
    cases h0 : WalkingIso.equivBool (e.1.obj 0) <;> cases h1 : WalkingIso.equivBool (e.1.obj 1)
    · exfalso
      apply h
      refine ⟨0, by decide, SimplexCategory.σ (0 : Fin 1), inferInstance, twoVertexZero, ?_⟩
      apply twoVertexComplex_ext
      intro i; fin_cases i
      · exact (WalkingIso.equivBool.injective h0).symm
      · exact (WalkingIso.equivBool.injective h1).symm
    · left
      apply twoVertexComplex_ext
      intro i; fin_cases i
      · exact WalkingIso.equivBool.injective h0
      · exact WalkingIso.equivBool.injective h1
    · right
      apply twoVertexComplex_ext
      intro i; fin_cases i
      · exact WalkingIso.equivBool.injective h0
      · exact WalkingIso.equivBool.injective h1
    · exfalso
      apply h
      refine ⟨0, by decide, SimplexCategory.σ (0 : Fin 1), inferInstance, twoVertexOne, ?_⟩
      apply twoVertexComplex_ext
      intro i; fin_cases i
      · exact (WalkingIso.equivBool.injective h0).symm
      · exact (WalkingIso.equivBool.injective h1).symm
  · rintro (rfl | rfl) ⟨m, hm, f, -, y, hy⟩
    · have hm0 : m = 0 := by omega
      subst hm0
      have h01 : f.toOrderHom 0 = f.toOrderHom 1 := by
        apply Fin.ext
        have h0 := (f.toOrderHom 0).isLt
        have h1 := (f.toOrderHom 1).isLt
        change (f.toOrderHom 0).val < 1 at h0
        change (f.toOrderHom 1).val < 1 at h1
        omega
      have heq : twoVertexEdge01.{u}.1.obj 0 = twoVertexEdge01.{u}.1.obj 1 := by
        rw [← hy]; exact congrArg y.1.obj h01
      exact walkingIso_zero_ne_one heq
    · have hm0 : m = 0 := by omega
      subst hm0
      have h01 : f.toOrderHom 0 = f.toOrderHom 1 := by
        apply Fin.ext
        have h0 := (f.toOrderHom 0).isLt
        have h1 := (f.toOrderHom 1).isLt
        change (f.toOrderHom 0).val < 1 at h0
        change (f.toOrderHom 1).val < 1 at h1
        omega
      have heq : twoVertexEdge10.{u}.1.obj 0 = twoVertexEdge10.{u}.1.obj 1 := by
        rw [← hy]; exact congrArg y.1.obj h01
      exact walkingIso_zero_ne_one heq.symm

/-- The only nondegenerate 2-simplices of `twoVertexComplex` are `twoVertexTri010` and
`twoVertexTri101`. -/
theorem twoVertexComplex_nonDegenerate_two (t : twoVertexComplex.{u} _⦋2⦌) :
    t ∈ twoVertexComplex.{u}.nonDegenerate 2 ↔ t = twoVertexTri010 ∨ t = twoVertexTri101 := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.mem_degenerate_iff]
  constructor
  · intro h
    have hneq01 : t.1.obj 0 ≠ t.1.obj 1 := by
      intro heq
      apply h
      refine ⟨1, by decide, SimplexCategory.σ (0 : Fin 2), inferInstance,
        twoVertexComplex.{u}.δ (0 : Fin 3) t, ?_⟩
      apply twoVertexComplex_ext
      intro i; fin_cases i
      · exact heq.symm
      · rfl
      · rfl
    have hneq12 : t.1.obj 1 ≠ t.1.obj 2 := by
      intro heq
      apply h
      refine ⟨1, by decide, SimplexCategory.σ (1 : Fin 2), inferInstance,
        twoVertexComplex.{u}.δ (2 : Fin 3) t, ?_⟩
      apply twoVertexComplex_ext
      intro i; fin_cases i
      · rfl
      · rfl
      · exact heq
    cases h0 : WalkingIso.equivBool (t.1.obj 0) <;>
      cases h1 : WalkingIso.equivBool (t.1.obj 1) <;>
      cases h2 : WalkingIso.equivBool (t.1.obj 2)
    · exact absurd (WalkingIso.equivBool.injective (h0.trans h1.symm)) hneq01
    · exact absurd (WalkingIso.equivBool.injective (h0.trans h1.symm)) hneq01
    · left
      apply twoVertexComplex_ext
      intro i; fin_cases i
      · exact WalkingIso.equivBool.injective h0
      · exact WalkingIso.equivBool.injective h1
      · exact WalkingIso.equivBool.injective h2
    · exact absurd (WalkingIso.equivBool.injective (h1.trans h2.symm)) hneq12
    · exact absurd (WalkingIso.equivBool.injective (h1.trans h2.symm)) hneq12
    · right
      apply twoVertexComplex_ext
      intro i; fin_cases i
      · exact WalkingIso.equivBool.injective h0
      · exact WalkingIso.equivBool.injective h1
      · exact WalkingIso.equivBool.injective h2
    · exact absurd (WalkingIso.equivBool.injective (h0.trans h1.symm)) hneq01
    · exact absurd (WalkingIso.equivBool.injective (h0.trans h1.symm)) hneq01
  · have not_deg (t : twoVertexComplex.{u} _⦋2⦌) (h01 : t.1.obj 0 ≠ t.1.obj 1)
        (h12 : t.1.obj 1 ≠ t.1.obj 2) :
        ¬ ∃ m, ∃ (_ : m < 2), ∃ f : ⦋2⦌ ⟶ ⦋m⦌, ∃ (_ : Epi f),
          t ∈ Set.range (twoVertexComplex.{u}.map f.op) := by
      rintro ⟨m, hm, f, -, y, hy⟩
      have hadj : f.toOrderHom 0 = f.toOrderHom 1 ∨ f.toOrderHom 1 = f.toOrderHom 2 := by
        by_contra h
        push Not at h
        have hlt01 : f.toOrderHom 0 < f.toOrderHom 1 :=
          lt_of_le_of_ne (f.toOrderHom.monotone (by decide)) h.1
        have hlt12 : f.toOrderHom 1 < f.toOrderHom 2 :=
          lt_of_le_of_ne (f.toOrderHom.monotone (by decide)) h.2
        have h2 : 2 ≤ (f.toOrderHom 2).val := by omega
        have hlt : (f.toOrderHom 2).val < m + 1 := (f.toOrderHom 2).isLt
        omega
      rcases hadj with h | h
      · exact h01 (by rw [← hy]; exact congrArg y.1.obj h)
      · exact h12 (by rw [← hy]; exact congrArg y.1.obj h)
    rintro (rfl | rfl)
    · exact not_deg _ walkingIso_zero_ne_one walkingIso_zero_ne_one.symm
    · exact not_deg _ walkingIso_zero_ne_one.symm walkingIso_zero_ne_one

/-- Every morphism from `coherentIso` into `twoVertexComplex` sends both vertices to the same
vertex. In particular, the nondegenerate edges `0 ⟶ 1` and `1 ⟶ 0` of `twoVertexComplex` do not
extend to `coherentIso`, so the paper's `coherentIso`-lifting argument cannot apply over the
fixed base `twoVertexComplex`. -/
theorem coherentIso_map_twoVertexComplex_const (g : coherentIso.{u} ⟶ twoVertexComplex.{u}) :
    g.app (op ⦋0⦌) coherentIso.x₀ = g.app (op ⦋0⦌) coherentIso.x₁ := by
  by_contra hne
  let τ₀ : coherentIso.{u} _⦋3⦌ :=
    ComposableArrows.mk₃ WalkingIso.iso.hom WalkingIso.iso.inv WalkingIso.iso.hom
  let τ : twoVertexComplex.{u} _⦋3⦌ := g.app (op ⦋3⦌) τ₀
  have hv (i : Fin 4) : τ.1.obj i =
      (g.app (op ⦋0⦌) (coherentIso.{u}.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ i).op τ₀)).1.obj 0 := by
    have hnat := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋3⦌ i).op) τ₀
    exact (congrArg (fun v : twoVertexComplex.{u} _⦋0⦌ ↦ v.1.obj 0) hnat).symm
  have h0 : τ.1.obj 0 = (g.app (op ⦋0⦌) coherentIso.x₀).1.obj 0 := by
    rw [hv 0]
    exact congrArg (fun a ↦ (g.app (op ⦋0⦌) a).1.obj 0) (coherentIso_ext fun i ↦ by fin_cases i; rfl)
  have h1 : τ.1.obj 1 = (g.app (op ⦋0⦌) coherentIso.x₁).1.obj 0 := by
    rw [hv 1]
    exact congrArg (fun a ↦ (g.app (op ⦋0⦌) a).1.obj 0) (coherentIso_ext fun i ↦ by fin_cases i; rfl)
  have h2 : τ.1.obj 2 = (g.app (op ⦋0⦌) coherentIso.x₀).1.obj 0 := by
    rw [hv 2]
    exact congrArg (fun a ↦ (g.app (op ⦋0⦌) a).1.obj 0) (coherentIso_ext fun i ↦ by fin_cases i; rfl)
  have h3 : τ.1.obj 3 = (g.app (op ⦋0⦌) coherentIso.x₁).1.obj 0 := by
    rw [hv 3]
    exact congrArg (fun a ↦ (g.app (op ⦋0⦌) a).1.obj 0) (coherentIso_ext fun i ↦ by fin_cases i; rfl)
  have heq : (g.app (op ⦋0⦌) coherentIso.x₀).1.obj 0 = (g.app (op ⦋0⦌) coherentIso.x₁).1.obj 0 := by
    rcases twoVertexComplex_three_exists_adj_eq τ with h | h | h
    · rwa [h0, h1] at h
    · rw [h1, h2] at h; exact h.symm
    · rwa [h2, h3] at h
  exact hne (twoVertexComplex_ext fun i ↦ by fin_cases i; exact heq)

/-! ### Step 1: `twoVertexPointMap : Δ[0] ⟶ twoVertexComplex` is an inner fibration -/

/-- The inclusion of vertex `0` into `twoVertexComplex` is an inner fibration. Every inner horn
`Λ[n + 2, i]` contains all vertices of `Δ[n + 2]`, so a simplex of `twoVertexComplex ⊆ coherentIso`
that is constant at `0` on the horn has all vertices `0` and therefore factors through `Δ[0]`. -/
instance innerFibration_twoVertexPointMap : InnerFibration twoVertexPointMap.{u} := by
  refine ⟨fun A B m hm ↦ ?_⟩
  rcases hm with @⟨n, i, h0, hn⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  refine CommSq.HasLift.mk' ⟨stdSimplex.isTerminalObj₀.from _,
    stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
  apply SSet.yonedaEquiv.injective
  apply twoVertexComplex_ext
  intro k
  have hj : ∃ j : Fin (n + 3), j ≠ i ∧ j ≠ k := by
    by_cases hk : k = 0
    · refine ⟨Fin.last (n + 2), ne_of_gt hn, ?_⟩
      rw [hk]; exact Fin.ne_of_gt (by omega)
    · refine ⟨0, ne_of_lt h0, Ne.symm hk⟩
  obtain ⟨j, hji, hjk⟩ := hj
  let v : (Δ[0] : SSet.{u}) ⟶ (Λ[n + 2, i] : SSet.{u}) :=
    Subcomplex.lift (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k)) (by
      rintro d x ⟨y, rfl⟩
      rw [mem_horn_iff_notMem_range]
      refine ⟨j, hji, ?_⟩
      rintro ⟨t, ht⟩
      exact hjk ht.symm)
  have hv_comp : v ≫ (horn.{u} (n + 2) i).ι =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k) :=
    Subcomplex.lift_ι _ _
  have hsq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k) ≫ g =
      (v ≫ f) ≫ twoVertexPointMap := by
    rw [← hv_comp, Category.assoc, Category.assoc, sq.w]
  have hvf : v ≫ f = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hvf, Category.id_comp] at hsq
  have h1 := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ twoVertexComplex.{u} ↦
    (SSet.yonedaEquiv m).1.obj 0) hsq
  have hlhs : (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k) ≫ g)).1.obj 0 =
      (SSet.yonedaEquiv g).1.obj k := by
    rw [yonedaEquiv_stdSimplex_map_comp]; rfl
  have hrhs : (SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from Δ[n + 2] ≫ twoVertexPointMap)).1.obj k =
      (SSet.yonedaEquiv twoVertexPointMap.{u}).1.obj 0 := rfl
  rw [hrhs, ← hlhs, h1]

/-! ### Step 2: The relative undercategory comparison is an isomorphism (hence `f`-colimit) -/

/-- The relative undercategory comparison for the two-vertex example is an isomorphism. -/
theorem isIso_relativeComparison_twoVertex :
    IsIso (simplicialUndercategoryRelativeComparison
      (simplicialJoinInl (⊥_ SSet.{u}) (Δ[0] : SSet.{u}))
      twoVertexEmptyCone twoVertexPointMap.{u}) := by
  let K := (⊥_ SSet.{u})
  let L := simplicialJoin K (Δ[0] : SSet.{u})
  let k : K ⟶ L := simplicialJoinInl K (Δ[0] : SSet.{u})
  let p := twoVertexEmptyCone.{u}
  let f := twoVertexPointMap.{u}
  let φ := simplicialUndercategoryRelativeComparison k p f
  have hCp : IsTerminal (simplicialUndercategory p) := by
    refine IsTerminal.ofUniqueHom
      (fun T ↦ (simplicialUndercategoryHomEquiv p T).symm
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
      fun T z ↦ ?_
    apply (simplicialUndercategoryHomEquiv p T).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hCp0 : IsTerminal (simplicialUndercategory (k ≫ p)) := by
    refine IsTerminal.ofUniqueHom
      (fun T ↦ (simplicialUndercategoryHomEquiv (k ≫ p) T).symm
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
      fun T z ↦ ?_
    apply (simplicialUndercategoryHomEquiv (k ≫ p) T).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hPB : IsTerminal (relativeSimplicialUndercategory k p f) := by
    refine IsTerminal.ofUniqueHom
      (fun T ↦ hCp.from T ≫ φ) fun T z ↦ ?_
    apply pullback.hom_ext
    · exact hCp0.hom_ext _ _
    · have hcomp (w : T ⟶ relativeSimplicialUndercategory k p f) :
          w ≫ pullback.snd _ _ ≫ simplicialUndercategoryProjection (p ≫ f) =
            w ≫ pullback.fst _ _ ≫
              simplicialUndercategoryChange (r := k ≫ p ≫ f) (k ≫ p) (𝟙 K) f (by simp) ≫
              simplicialUndercategoryProjection (k ≫ p ≫ f) := by
        have h1 : simplicialUndercategoryChange (r := k ≫ p ≫ f) (p ≫ f) k
              (𝟙 twoVertexComplex.{u}) (by simp) ≫
              simplicialUndercategoryProjection (k ≫ p ≫ f) =
            simplicialUndercategoryProjection (p ≫ f) := by
          simpa only [Category.comp_id] using
            simplicialUndercategoryChange_projection (r := k ≫ p ≫ f) (p ≫ f) k
              (𝟙 twoVertexComplex.{u}) (by simp)
        rw [← h1]
        have hpb := pullback.condition
          (f := simplicialUndercategoryChange (r := k ≫ p ≫ f) (k ≫ p) (𝟙 K) f (by simp))
          (g := simplicialUndercategoryChange (r := k ≫ p ≫ f) (p ≫ f) k
            (𝟙 twoVertexComplex.{u}) (by simp))
        simp only [← Category.assoc]
        rw [Category.assoc (f := w), ← hpb]
        simp only [Category.assoc]
      have hproj : z ≫ pullback.snd _ _ ≫ simplicialUndercategoryProjection (p ≫ f) =
          (hCp.from T ≫ φ) ≫ pullback.snd _ _ ≫ simplicialUndercategoryProjection (p ≫ f) := by
        rw [hcomp z, hcomp (hCp.from T ≫ φ)]
        have hfst : z ≫ pullback.fst _ _ = (hCp.from T ≫ φ) ≫ pullback.fst _ _ :=
          hCp0.hom_ext _ _
        simp only [← Category.assoc, hfst]
      apply (simplicialUndercategoryHomEquiv (p ≫ f) T).injective
      apply Subtype.ext
      let g₁ := (simplicialUndercategoryHomEquiv (p ≫ f) T (z ≫ pullback.snd _ _)).val
      let g₂ := (simplicialUndercategoryHomEquiv (p ≫ f) T
        ((hCp.from T ≫ φ) ≫ pullback.snd _ _)).val
      have hL : simplicialJoinInl L T ≫ g₁ = simplicialJoinInl L T ≫ g₂ := by
        rw [(simplicialUndercategoryHomEquiv (p ≫ f) T _).property,
            (simplicialUndercategoryHomEquiv (p ≫ f) T _).property]
      have hR : simplicialJoinInr L T ≫ g₁ = simplicialJoinInr L T ≫ g₂ := by
        rw [← simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryProjection_homEquiv]
        simpa only [Category.assoc] using hproj
      change g₁ = g₂
      rw [← cancel_mono (coherentIso.{u}.skeleton 3).ι]
      apply (coherentIso.homEquivVertices _).injective
      funext v
      rcases simplicialJoin_vertex_mem_range L T v with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have hL' : simplicialJoinInl L T ≫ (g₁ ≫ (coherentIso.{u}.skeleton 3).ι) =
            simplicialJoinInl L T ≫ (g₂ ≫ (coherentIso.{u}.skeleton 3).ι) := by
          rw [← Category.assoc, hL, Category.assoc]
        exact congrFun (congrArg (coherentIso.homEquivVertices L) hL') a
      · have hR' : simplicialJoinInr L T ≫ (g₁ ≫ (coherentIso.{u}.skeleton 3).ι) =
            simplicialJoinInr L T ≫ (g₂ ≫ (coherentIso.{u}.skeleton 3).ι) := by
          rw [← Category.assoc, hR, Category.assoc]
        exact congrFun (congrArg (coherentIso.homEquivVertices T) hR') b
  exact isIso_of_isTerminal hCp hPB φ

/-- The empty-diagram cone at vertex `0` of `twoVertexComplex` is a relative colimit diagram. -/
theorem isPRelativeColimitDiagram_twoVertex :
    IsPRelativeColimitDiagram twoVertexPointMap.{u} twoVertexEmptyCone.{u} := by
  have := isIso_relativeComparison_twoVertex.{u}
  rw [isPRelativeColimitDiagram_iff_categoricalEquivalences]
  exact categoricalEquivalences.of_isIso _

/-! ### Step 3: Normalized `Bool`-valued 2-cocycles `K(ℤ/2, 2)` and fixed-base obstruction -/

/-- A normalized `ℤ/2`-valued 2-cocycle on `Δ[n]`. -/
private structure Normalized2Cocycle (n : ℕ) where
  val : (⦋2⦌ ⟶ ⦋n⦌) → Bool
  degen : ∀ g : ⦋2⦌ ⟶ ⦋n⦌,
    g.toOrderHom 0 = g.toOrderHom 1 ∨ g.toOrderHom 1 = g.toOrderHom 2 → val g = false
  cocycle : ∀ τ : ⦋3⦌ ⟶ ⦋n⦌,
    xor (xor (val (SimplexCategory.δ (0 : Fin 4) ≫ τ))
             (val (SimplexCategory.δ (1 : Fin 4) ≫ τ)))
        (xor (val (SimplexCategory.δ (2 : Fin 4) ≫ τ))
             (val (SimplexCategory.δ (3 : Fin 4) ≫ τ))) = false

private lemma Normalized2Cocycle.ext {n : ℕ} {x y : Normalized2Cocycle n}
    (h : ∀ g : ⦋2⦌ ⟶ ⦋n⦌, x.val g = y.val g) : x = y := by
  cases x; cases y; simp only [mk.injEq]; funext g; exact h g

private def Normalized2Cocycle.zero (n : ℕ) : Normalized2Cocycle n where
  val _ := false
  degen _ _ := rfl
  cocycle _ := rfl

private lemma xor_four_of_adj_eq {a b c d : Bool}
    (h : (a = b ∧ c = false ∧ d = false) ∨ (a = false ∧ b = c ∧ d = false) ∨
      (a = false ∧ b = false ∧ c = d)) :
    xor (xor a b) (xor c d) = false := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · cases a <;> decide
  · cases b <;> decide
  · cases c <;> decide

/-- The simplicial set `K(ℤ/2, 2)` of normalized `Bool`-valued 2-cocycles. -/
private def kz2 : SSet.{u} where
  obj n := ULift.{u} (Normalized2Cocycle n.unop.len)
  map φ := TypeCat.ofHom fun x ↦ ULift.up
    { val := fun g ↦ x.down.val (g ≫ φ.unop)
      degen := fun g hg ↦ x.down.degen (g ≫ φ.unop) (by
        rcases hg with h | h
        · left; exact congrArg φ.unop.toOrderHom h
        · right; exact congrArg φ.unop.toOrderHom h)
      cocycle := fun τ ↦ by
        simpa only [Category.assoc] using x.down.cocycle (τ ≫ φ.unop) }
  map_id _ := by
    ext x
    apply Normalized2Cocycle.ext
    intro g
    simp
  map_comp _ _ := by
    ext x
    apply Normalized2Cocycle.ext
    intro g
    simp

private def kz2Eval {n : ℕ} (x : kz2.{u} _⦋n⦌) (g : ⦋2⦌ ⟶ ⦋n⦌) : Bool :=
  (x : ULift.{u} (Normalized2Cocycle n)).down.val g

private lemma kz2_ext {n : ℕ} {x y : kz2.{u} _⦋n⦌}
    (h : ∀ g : ⦋2⦌ ⟶ ⦋n⦌, kz2Eval x g = kz2Eval y g) : x = y :=
  ULift.ext (Normalized2Cocycle.ext h)

private lemma kz2Eval_map {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (x : kz2.{u} _⦋n⦌) (g : ⦋2⦌ ⟶ ⦋m⦌) :
    kz2Eval (kz2.{u}.map φ.op x) g = kz2Eval x (g ≫ φ) := rfl

private lemma kz2Eval_degen {n : ℕ} (x : kz2.{u} _⦋n⦌) (g : ⦋2⦌ ⟶ ⦋n⦌)
    (hg : g.toOrderHom 0 = g.toOrderHom 1 ∨ g.toOrderHom 1 = g.toOrderHom 2) :
    kz2Eval x g = false :=
  (x : ULift.{u} (Normalized2Cocycle n)).down.degen g hg

private lemma kz2Eval_cocycle {n : ℕ} (x : kz2.{u} _⦋n⦌) (τ : ⦋3⦌ ⟶ ⦋n⦌) :
    xor (xor (kz2Eval x (SimplexCategory.δ (0 : Fin 4) ≫ τ))
             (kz2Eval x (SimplexCategory.δ (1 : Fin 4) ≫ τ)))
        (xor (kz2Eval x (SimplexCategory.δ (2 : Fin 4) ≫ τ))
             (kz2Eval x (SimplexCategory.δ (3 : Fin 4) ≫ τ))) = false :=
  (x : ULift.{u} (Normalized2Cocycle n)).down.cocycle τ

private def kz2Zero : kz2.{u} _⦋0⦌ := ULift.up (Normalized2Cocycle.zero 0)

private lemma kz2Eval_const_zero {n : ℕ} (g : ⦋2⦌ ⟶ ⦋n⦌) :
    kz2Eval (SSet.yonedaEquiv (SSet.const kz2Zero.{u} : (Δ[n] : SSet.{u}) ⟶ kz2.{u})) g = false :=
  rfl

private lemma exists_factor_δ {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b + 1⦌) (j : Fin (b + 2))
    (hj : ∀ t : Fin (a + 1), f.toOrderHom t ≠ j) :
    ∃ f' : ⦋a⦌ ⟶ ⦋b⦌, f' ≫ SimplexCategory.δ j = f := by
  let gFun (t : Fin (a + 1)) : Fin (b + 1) :=
    if h : (f.toOrderHom t).val < j.val then
      ⟨(f.toOrderHom t).val, by have := j.isLt; omega⟩
    else
      ⟨(f.toOrderHom t).val - 1, by
        have hne : (f.toOrderHom t).val ≠ j.val := fun heq ↦ hj t (Fin.ext heq)
        have hlt : (f.toOrderHom t).val < b + 2 := (f.toOrderHom t).isLt
        omega⟩
  refine ⟨SimplexCategory.Hom.mk ⟨gFun, ?_⟩, ?_⟩
  · intro x y hxy
    have hmono : (f.toOrderHom x).val ≤ (f.toOrderHom y).val := f.toOrderHom.monotone hxy
    have hnex : (f.toOrderHom x).val ≠ j.val := fun heq ↦ hj x (Fin.ext heq)
    have hney : (f.toOrderHom y).val ≠ j.val := fun heq ↦ hj y (Fin.ext heq)
    change (gFun x).val ≤ (gFun y).val
    dsimp only [gFun]
    split_ifs <;> dsimp only <;> omega
  · apply SimplexCategory.Hom.ext
    ext t
    change (j.succAbove (gFun t)).val = (f.toOrderHom t).val
    have hne : (f.toOrderHom t).val ≠ j.val := fun heq ↦ hj t (Fin.ext heq)
    dsimp only [gFun]
    split_ifs with hlt
    · rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · exact Fin.mk_lt_mk.2 hlt
    · rw [Fin.succAbove_of_le_castSucc]
      · simp only [Fin.val_succ]; omega
      · exact Fin.mk_le_mk.2 (by dsimp only; omega)

private lemma kz2_cocycle_delta4 (eval : (⦋2⦌ ⟶ ⦋4⦌) → Bool) (i : Fin 5)
    (h0 : 0 < i) (hn : i < Fin.last 4)
    (hface : ∀ (j : Fin 5), j ≠ i →
      xor (xor (eval (SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ j))
               (eval (SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.δ j)))
          (xor (eval (SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ j))
               (eval (SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ j))) = false) :
    xor (xor (eval (SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ i))
             (eval (SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.δ i)))
        (xor (eval (SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ i))
             (eval (SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ i))) = false := by
  let f01 := eval (SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (1 : Fin 5))
  let f02 := eval (SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (2 : Fin 5))
  let f03 := eval (SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (3 : Fin 5))
  let f04 := eval (SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5))
  let f12 := eval (SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.δ (2 : Fin 5))
  let f13 := eval (SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.δ (3 : Fin 5))
  let f14 := eval (SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5))
  let f23 := eval (SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ (3 : Fin 5))
  let f24 := eval (SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5))
  let f34 := eval (SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5))
  have eq01 : eval (SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5)) = f01 :=
    congrArg eval (SimplexCategory.δ_comp_δ (i := 0) (j := 0) (by decide)).symm
  have eq02 : eval (SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5)) = f02 :=
    congrArg eval (SimplexCategory.δ_comp_δ (i := 0) (j := 1) (by decide)).symm
  have eq03 : eval (SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5)) = f03 :=
    congrArg eval (SimplexCategory.δ_comp_δ (i := 0) (j := 2) (by decide)).symm
  have eq04 : eval (SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5)) = f04 :=
    congrArg eval (SimplexCategory.δ_comp_δ (i := 0) (j := 3) (by decide)).symm
  have eq12 : eval (SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.δ (1 : Fin 5)) = f12 :=
    congrArg eval (SimplexCategory.δ_comp_δ (i := 1) (j := 1) (by decide)).symm
  have eq13 : eval (SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ (1 : Fin 5)) = f13 :=
    congrArg eval (SimplexCategory.δ_comp_δ (i := 1) (j := 2) (by decide)).symm
  have eq14 : eval (SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (1 : Fin 5)) = f14 :=
    congrArg eval (SimplexCategory.δ_comp_δ (i := 1) (j := 3) (by decide)).symm
  have eq23 : eval (SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ (2 : Fin 5)) = f23 :=
    congrArg eval (SimplexCategory.δ_comp_δ (i := 2) (j := 2) (by decide)).symm
  have eq24 : eval (SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (2 : Fin 5)) = f24 :=
    congrArg eval (SimplexCategory.δ_comp_δ (i := 2) (j := 3) (by decide)).symm
  have eq34 : eval (SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (3 : Fin 5)) = f34 :=
    congrArg eval (SimplexCategory.δ_comp_δ (i := 3) (j := 3) (by decide)).symm
  fin_cases i
  · exact absurd h0 (by decide)
  · have s0 := hface 0 (by decide); rw [eq01, eq02, eq03, eq04] at s0
    have s2 := hface 2 (by decide); rw [eq23, eq24] at s2
    have s3 := hface 3 (by decide); rw [eq34] at s3
    have s4 := hface 4 (by decide)
    have htot := xor_ten_pairs f01 f02 f03 f04 f12 f13 f14 f23 f24 f34
    change xor (xor f01 (eval (SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.δ (1 : Fin 5))))
      (xor (eval (SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ (1 : Fin 5)))
           (eval (SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (1 : Fin 5)))) = false
    rw [eq12, eq13, eq14]
    rw [s0, s2, s3, s4] at htot
    simpa using htot
  · have s0 := hface 0 (by decide); rw [eq01, eq02, eq03, eq04] at s0
    have s1 := hface 1 (by decide); rw [eq12, eq13, eq14] at s1
    have s3 := hface 3 (by decide); rw [eq34] at s3
    have s4 := hface 4 (by decide)
    have htot := xor_ten_pairs f01 f02 f03 f04 f12 f13 f14 f23 f24 f34
    change xor (xor f02 f12)
      (xor (eval (SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ (2 : Fin 5)))
           (eval (SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (2 : Fin 5)))) = false
    rw [eq23, eq24]
    rw [s0, s1, s3, s4] at htot
    simpa using htot
  · have s0 := hface 0 (by decide); rw [eq01, eq02, eq03, eq04] at s0
    have s1 := hface 1 (by decide); rw [eq12, eq13, eq14] at s1
    have s2 := hface 2 (by decide); rw [eq23, eq24] at s2
    have s4 := hface 4 (by decide)
    have htot := xor_ten_pairs f01 f02 f03 f04 f12 f13 f14 f23 f24 f34
    change xor (xor f03 f13)
      (xor f23 (eval (SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (3 : Fin 5)))) = false
    rw [eq34]
    rw [s0, s1, s2, s4] at htot
    simpa using htot
  · exact absurd hn (by decide)

private lemma kz2_exists_factor_ge_four {m : ℕ} (i : Fin (m + 5)) (g : ⦋2⦌ ⟶ ⦋m + 4⦌) :
    ∃ (j : Fin (m + 5)) (_ : j ≠ i) (g' : ⦋2⦌ ⟶ ⦋m + 3⦌),
      g' ≫ SimplexCategory.δ j = g := by
  have hcard : ({i, g.toOrderHom 0, g.toOrderHom 1, g.toOrderHom 2} :
      Finset (Fin (m + 5))).card ≤ 4 := by
    have h1 := Finset.card_insert_le i {g.toOrderHom 0, g.toOrderHom 1, g.toOrderHom 2}
    have h2 := Finset.card_insert_le (g.toOrderHom 0) {g.toOrderHom 1, g.toOrderHom 2}
    have h3 := Finset.card_insert_le (g.toOrderHom 1) {g.toOrderHom 2}
    have h4 : ({g.toOrderHom 2} : Finset (Fin (m + 5))).card = 1 := Finset.card_singleton _
    omega
  have hlt : ({i, g.toOrderHom 0, g.toOrderHom 1, g.toOrderHom 2} :
      Finset (Fin (m + 5))).card < (Finset.univ : Finset (Fin (m + 5))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨hji, hj0, hj1, hj2⟩ := hj
  obtain ⟨g', hg'⟩ := exists_factor_δ g j (fun t ↦ by
    fin_cases t
    · exact Ne.symm hj0
    · exact Ne.symm hj1
    · exact Ne.symm hj2)
  exact ⟨j, hji, g', hg'⟩

private lemma kz2_cocycle_of_eq_zero {m : ℕ} (hm0 : m = 0)
    (eval : (⦋2⦌ ⟶ ⦋m + 4⦌) → Bool)
    (i : Fin (m + 5)) (h0 : 0 < i) (hn : i < Fin.last (m + 4))
    (hface : ∀ (j : Fin (m + 5)), j ≠ i →
      ∀ (τ' : ⦋3⦌ ⟶ ⦋m + 3⦌),
      xor (xor (eval (SimplexCategory.δ (0 : Fin 4) ≫ τ' ≫ SimplexCategory.δ j))
               (eval (SimplexCategory.δ (1 : Fin 4) ≫ τ' ≫ SimplexCategory.δ j)))
          (xor (eval (SimplexCategory.δ (2 : Fin 4) ≫ τ' ≫ SimplexCategory.δ j))
               (eval (SimplexCategory.δ (3 : Fin 4) ≫ τ' ≫ SimplexCategory.δ j))) = false)
    (τ : ⦋3⦌ ⟶ ⦋m + 4⦌)
    (hmiss : ∀ j : Fin (m + 5), j ≠ i → ∃ t : Fin 4, τ.toOrderHom t = j) :
    xor (xor (eval (SimplexCategory.δ (0 : Fin 4) ≫ τ))
             (eval (SimplexCategory.δ (1 : Fin 4) ≫ τ)))
        (xor (eval (SimplexCategory.δ (2 : Fin 4) ≫ τ))
             (eval (SimplexCategory.δ (3 : Fin 4) ≫ τ))) = false := by
  subst hm0
  have hsub : (Finset.univ.erase i : Finset (Fin 5)) ⊆
      Finset.image τ.toOrderHom Finset.univ := by
    intro j hj
    obtain ⟨t, ht⟩ := hmiss j (Finset.ne_of_mem_erase hj)
    exact Finset.mem_image.2 ⟨t, Finset.mem_univ t, ht⟩
  have hcard1 : (Finset.univ.erase i : Finset (Fin 5)).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hcard2 : (Finset.image τ.toOrderHom Finset.univ).card ≤ 4 := by
    calc (Finset.image τ.toOrderHom Finset.univ).card
        ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 4 := by simp
  have himg_eq : Finset.image τ.toOrderHom Finset.univ = Finset.univ.erase i :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hnoti : ∀ t : Fin 4, τ.toOrderHom t ≠ i := by
    intro t ht
    have hmem : i ∈ Finset.image τ.toOrderHom Finset.univ :=
      Finset.mem_image.2 ⟨t, Finset.mem_univ t, ht⟩
    rw [himg_eq] at hmem
    exact Finset.notMem_erase i Finset.univ hmem
  have hstrict : StrictMono τ.toOrderHom := by
    have hinj : Function.Injective τ.toOrderHom := by
      have hcard_eq : (Finset.image τ.toOrderHom Finset.univ).card =
          (Finset.univ : Finset (Fin 4)).card := by
        rw [himg_eq, hcard1]; rfl
      intro a b hab
      exact Finset.injOn_of_card_image_eq hcard_eq (Finset.mem_univ a) (Finset.mem_univ b) hab
    exact τ.toOrderHom.monotone.strictMono_of_injective hinj
  have hτ_eq : τ = SimplexCategory.δ i := by
    obtain ⟨τ', hτ'⟩ := exists_factor_δ τ i hnoti
    have hτ'_strict : StrictMono τ'.toOrderHom := by
      intro a b hab
      have hlt : (SimplexCategory.δ i).toOrderHom (τ'.toOrderHom a) <
          (SimplexCategory.δ i).toOrderHom (τ'.toOrderHom b) := by
        simpa [← hτ'] using hstrict hab
      exact (Fin.succAbove_lt_succAbove_iff).1 hlt
    have hτ'_id : τ' = 𝟙 ⦋3⦌ := by
      apply SimplexCategory.Hom.ext
      ext t
      have h01 : (τ'.toOrderHom 0).val < (τ'.toOrderHom 1).val := hτ'_strict (by decide)
      have h12 : (τ'.toOrderHom 1).val < (τ'.toOrderHom 2).val := hτ'_strict (by decide)
      have h23 : (τ'.toOrderHom 2).val < (τ'.toOrderHom 3).val := hτ'_strict (by decide)
      have h3lt : (τ'.toOrderHom 3).val < 4 := (τ'.toOrderHom 3).isLt
      fin_cases t
      · exact show (τ'.toOrderHom 0).val = 0 by omega
      · exact show (τ'.toOrderHom 1).val = 1 by omega
      · exact show (τ'.toOrderHom 2).val = 2 by omega
      · exact show (τ'.toOrderHom 3).val = 3 by omega
    rw [← hτ', hτ'_id, Category.id_comp]
  rw [hτ_eq]
  refine kz2_cocycle_delta4 eval i h0 hn fun j hj ↦ ?_
  simpa only [Category.id_comp] using hface j hj (𝟙 ⦋3⦌)

private lemma kz2GeFourCompat {m : ℕ} {i : Fin (m + 5)}
    (σ₀ : (Λ[m + 4, i] : SSet.{u}) ⟶ kz2.{u})
    {a : ℕ} {f : ⦋a⦌ ⟶ ⦋m + 4⦌}
    {j₁ j₂ : Fin (m + 5)} (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i)
    {f₁ f₂ : ⦋a⦌ ⟶ ⦋m + 3⦌}
    (hf₁ : f₁ ≫ SimplexCategory.δ j₁ = f) (hf₂ : f₂ ≫ SimplexCategory.δ j₂ = f) :
    kz2.{u}.map f₁.op (σ₀.app (op ⦋m + 3⦌) (horn.face i j₁ hj₁)) =
      kz2.{u}.map f₂.op (σ₀.app (op ⦋m + 3⦌) (horn.face i j₂ hj₂)) := by
  have hnat₁ := (ConcreteCategory.congr_hom (σ₀.naturality f₁.op) (horn.face i j₁ hj₁)).symm
  have hnat₂ := (ConcreteCategory.congr_hom (σ₀.naturality f₂.op) (horn.face i j₂ hj₂)).symm
  change kz2.{u}.map f₁.op (σ₀.app (op ⦋m + 3⦌) (horn.face i j₁ hj₁)) =
    σ₀.app (op ⦋a⦌) ((Λ[m + 4, i] : SSet.{u}).map f₁.op (horn.face i j₁ hj₁)) at hnat₁
  change kz2.{u}.map f₂.op (σ₀.app (op ⦋m + 3⦌) (horn.face i j₂ hj₂)) =
    σ₀.app (op ⦋a⦌) ((Λ[m + 4, i] : SSet.{u}).map f₂.op (horn.face i j₂ hj₂)) at hnat₂
  rw [hnat₁, hnat₂]
  congr 1
  apply Subtype.ext
  change stdSimplex.objEquiv.symm (f₁ ≫ SimplexCategory.δ j₁) =
    stdSimplex.objEquiv.symm (f₂ ≫ SimplexCategory.δ j₂)
  rw [hf₁, hf₂]

private noncomputable def kz2GeFourEval {m : ℕ} {i : Fin (m + 5)}
    (σ₀ : (Λ[m + 4, i] : SSet.{u}) ⟶ kz2.{u}) (g : ⦋2⦌ ⟶ ⦋m + 4⦌) : Bool :=
  let j := Classical.choose (kz2_exists_factor_ge_four i g)
  let hj := Classical.choose (Classical.choose_spec (kz2_exists_factor_ge_four i g))
  let g' := Classical.choose (Classical.choose_spec (Classical.choose_spec (kz2_exists_factor_ge_four i g)))
  kz2Eval (σ₀.app (op ⦋m + 3⦌) (horn.face i j hj)) g'

private lemma kz2GeFourEval_eq {m : ℕ} {i : Fin (m + 5)}
    (σ₀ : (Λ[m + 4, i] : SSet.{u}) ⟶ kz2.{u})
    {g : ⦋2⦌ ⟶ ⦋m + 4⦌} {j : Fin (m + 5)} (hj : j ≠ i)
    {g' : ⦋2⦌ ⟶ ⦋m + 3⦌} (hg' : g' ≫ SimplexCategory.δ j = g) :
    kz2GeFourEval σ₀ g = kz2Eval (σ₀.app (op ⦋m + 3⦌) (horn.face i j hj)) g' := by
  dsimp only [kz2GeFourEval]
  set j₀ := Classical.choose (kz2_exists_factor_ge_four i g)
  set hj₀ := Classical.choose (Classical.choose_spec (kz2_exists_factor_ge_four i g))
  set g₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec (kz2_exists_factor_ge_four i g)))
  have hg₀ : g₀ ≫ SimplexCategory.δ j₀ = g :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (kz2_exists_factor_ge_four i g)))
  have hc := kz2GeFourCompat σ₀ hj₀ hj hg₀ hg'
  have hc' := congrArg (fun x : kz2.{u} _⦋2⦌ ↦ kz2Eval x (𝟙 ⦋2⦌)) hc
  simpa only [kz2Eval_map, Category.id_comp] using hc'

private lemma kz2GeFourEval_degen {m : ℕ} {i : Fin (m + 5)}
    (σ₀ : (Λ[m + 4, i] : SSet.{u}) ⟶ kz2.{u}) (g : ⦋2⦌ ⟶ ⦋m + 4⦌)
    (hg : g.toOrderHom 0 = g.toOrderHom 1 ∨ g.toOrderHom 1 = g.toOrderHom 2) :
    kz2GeFourEval σ₀ g = false := by
  obtain ⟨j, hj, g', hg'⟩ := kz2_exists_factor_ge_four i g
  rw [kz2GeFourEval_eq σ₀ hj hg']
  apply kz2Eval_degen
  have hinj : Function.Injective (SimplexCategory.δ j).toOrderHom :=
    Fin.succAbove_right_injective
  rcases hg with h | h
  · left; exact hinj (by simpa [← hg'] using h)
  · right; exact hinj (by simpa [← hg'] using h)

private lemma kz2GeFourEval_cocycle_of_factor {m : ℕ} {i : Fin (m + 5)}
    (σ₀ : (Λ[m + 4, i] : SSet.{u}) ⟶ kz2.{u})
    {τ : ⦋3⦌ ⟶ ⦋m + 4⦌} {j : Fin (m + 5)} (hj : j ≠ i)
    {τ' : ⦋3⦌ ⟶ ⦋m + 3⦌} (hτ' : τ' ≫ SimplexCategory.δ j = τ) :
    xor (xor (kz2GeFourEval σ₀ (SimplexCategory.δ (0 : Fin 4) ≫ τ))
             (kz2GeFourEval σ₀ (SimplexCategory.δ (1 : Fin 4) ≫ τ)))
        (xor (kz2GeFourEval σ₀ (SimplexCategory.δ (2 : Fin 4) ≫ τ))
             (kz2GeFourEval σ₀ (SimplexCategory.δ (3 : Fin 4) ≫ τ))) = false := by
  rw [kz2GeFourEval_eq σ₀ hj (show (SimplexCategory.δ 0 ≫ τ') ≫ SimplexCategory.δ j = _ by
        rw [Category.assoc, hτ']),
      kz2GeFourEval_eq σ₀ hj (show (SimplexCategory.δ 1 ≫ τ') ≫ SimplexCategory.δ j = _ by
        rw [Category.assoc, hτ']),
      kz2GeFourEval_eq σ₀ hj (show (SimplexCategory.δ 2 ≫ τ') ≫ SimplexCategory.δ j = _ by
        rw [Category.assoc, hτ']),
      kz2GeFourEval_eq σ₀ hj (show (SimplexCategory.δ 3 ≫ τ') ≫ SimplexCategory.δ j = _ by
        rw [Category.assoc, hτ'])]
  exact kz2Eval_cocycle (σ₀.app (op ⦋m + 3⦌) (horn.face i j hj)) τ'

private lemma kz2GeFourEval_cocycle {m : ℕ} {i : Fin (m + 5)}
    (σ₀ : (Λ[m + 4, i] : SSet.{u}) ⟶ kz2.{u})
    (h0 : 0 < i) (hn : i < Fin.last (m + 4)) (τ : ⦋3⦌ ⟶ ⦋m + 4⦌) :
    xor (xor (kz2GeFourEval σ₀ (SimplexCategory.δ (0 : Fin 4) ≫ τ))
             (kz2GeFourEval σ₀ (SimplexCategory.δ (1 : Fin 4) ≫ τ)))
        (xor (kz2GeFourEval σ₀ (SimplexCategory.δ (2 : Fin 4) ≫ τ))
             (kz2GeFourEval σ₀ (SimplexCategory.δ (3 : Fin 4) ≫ τ))) = false := by
  by_cases hmiss : ∃ j : Fin (m + 5), j ≠ i ∧ ∀ t : Fin 4, τ.toOrderHom t ≠ j
  · obtain ⟨j, hj, hnot⟩ := hmiss
    obtain ⟨τ', hτ'⟩ := exists_factor_δ τ j hnot
    exact kz2GeFourEval_cocycle_of_factor σ₀ hj hτ'
  · push Not at hmiss
    have hsub : (Finset.univ.erase i : Finset (Fin (m + 5))) ⊆
        Finset.image τ.toOrderHom Finset.univ := by
      intro j hj
      obtain ⟨t, ht⟩ := hmiss j (Finset.ne_of_mem_erase hj)
      exact Finset.mem_image.2 ⟨t, Finset.mem_univ t, ht⟩
    have hcard1 : (Finset.univ.erase i : Finset (Fin (m + 5))).card = m + 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have hcard2 : (Finset.image τ.toOrderHom Finset.univ).card ≤ 4 := by
      calc (Finset.image τ.toOrderHom Finset.univ).card
          ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
        _ = 4 := by simp
    have hle := Finset.card_le_card hsub
    have hm0 : m = 0 := by omega
    exact kz2_cocycle_of_eq_zero hm0 (kz2GeFourEval σ₀) i h0 hn
      (fun j hj τ' ↦ kz2GeFourEval_cocycle_of_factor σ₀ hj rfl) τ hmiss

private lemma kz2_fill_ge_four {m : ℕ} {i : Fin (m + 5)}
    (σ₀ : (Λ[m + 4, i] : SSet.{u}) ⟶ kz2.{u})
    (h0 : 0 < i) (hn : i < Fin.last (m + 4)) :
    ∃ σ : kz2.{u} _⦋m + 4⦌, ∀ (j : Fin (m + 5)) (hj : j ≠ i),
      kz2.{u}.δ j σ = σ₀.app (op ⦋m + 3⦌) (horn.face i j hj) := by
  let σ : kz2.{u} _⦋m + 4⦌ := ULift.up ⟨kz2GeFourEval σ₀, kz2GeFourEval_degen σ₀,
    kz2GeFourEval_cocycle σ₀ h0 hn⟩
  refine ⟨σ, fun j hj ↦ ?_⟩
  apply kz2_ext
  intro g
  change kz2Eval (kz2.{u}.map (SimplexCategory.δ j).op σ) g = _
  rw [kz2Eval_map]
  exact kz2GeFourEval_eq σ₀ hj rfl

/-- `kz2` is a quasicategory: inner horns of dimension `≥ 2` admit normalized 2-cocycle fillers. -/
private instance quasicategory_kz2 : kz2.{u}.Quasicategory := by
  apply quasicategory_of_filler
  intro n i σ₀ h0 hn
  match n with
  | 0 =>
    refine ⟨(ULift.up (Normalized2Cocycle.zero 2) : kz2.{u} _⦋2⦌), fun j hj ↦ ?_⟩
    apply kz2_ext
    intro g
    have hdeg : g.toOrderHom 0 = g.toOrderHom 1 ∨ g.toOrderHom 1 = g.toOrderHom 2 := by
      have h01 : (g.toOrderHom 0).val ≤ (g.toOrderHom 1).val := g.toOrderHom.monotone (by decide)
      have h12 : (g.toOrderHom 1).val ≤ (g.toOrderHom 2).val := g.toOrderHom.monotone (by decide)
      have h2lt : (g.toOrderHom 2).val < 2 := (g.toOrderHom 2).isLt
      by_cases he : (g.toOrderHom 0).val = (g.toOrderHom 1).val
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (Fin.ext (by omega))
    exact (kz2Eval_degen (σ₀.app (op ⦋1⦌) (horn.face i j hj)) g hdeg).symm
  | 1 =>
    let faceVal (j : Fin 4) : Bool :=
      if hj : j ≠ i then
        kz2Eval (σ₀.app (op ⦋2⦌) (horn.face i j hj)) (𝟙 ⦋2⦌)
      else
        let a : Fin 4 := if i = 0 then 1 else 0
        let b : Fin 4 := if i ≤ 1 then 2 else 1
        let c : Fin 4 := if i ≤ 2 then 3 else 2
        have ha : a ≠ i := by fin_cases i <;> decide
        have hb : b ≠ i := by fin_cases i <;> decide
        have hc : c ≠ i := by fin_cases i <;> decide
        xor (xor (kz2Eval (σ₀.app (op ⦋2⦌) (horn.face i a ha)) (𝟙 ⦋2⦌))
                 (kz2Eval (σ₀.app (op ⦋2⦌) (horn.face i b hb)) (𝟙 ⦋2⦌)))
            (kz2Eval (σ₀.app (op ⦋2⦌) (horn.face i c hc)) (𝟙 ⦋2⦌))
    have hfaceSum : xor (xor (faceVal 0) (faceVal 1)) (xor (faceVal 2) (faceVal 3)) = false := by
      fin_cases i
      · exact absurd h0 (by decide)
      · dsimp [faceVal]
        cases kz2Eval (σ₀.app (op ⦋2⦌) (horn.face 1 0 (by decide))) (𝟙 ⦋2⦌) <;>
        cases kz2Eval (σ₀.app (op ⦋2⦌) (horn.face 1 2 (by decide))) (𝟙 ⦋2⦌) <;>
        cases kz2Eval (σ₀.app (op ⦋2⦌) (horn.face 1 3 (by decide))) (𝟙 ⦋2⦌) <;> decide
      · dsimp [faceVal]
        cases kz2Eval (σ₀.app (op ⦋2⦌) (horn.face 2 0 (by decide))) (𝟙 ⦋2⦌) <;>
        cases kz2Eval (σ₀.app (op ⦋2⦌) (horn.face 2 1 (by decide))) (𝟙 ⦋2⦌) <;>
        cases kz2Eval (σ₀.app (op ⦋2⦌) (horn.face 2 3 (by decide))) (𝟙 ⦋2⦌) <;> decide
      · exact absurd hn (by decide)
    let eval2 (g : ⦋2⦌ ⟶ ⦋3⦌) : Bool :=
      if g = SimplexCategory.δ (0 : Fin 4) then faceVal 0
      else if g = SimplexCategory.δ (1 : Fin 4) then faceVal 1
      else if g = SimplexCategory.δ (2 : Fin 4) then faceVal 2
      else if g = SimplexCategory.δ (3 : Fin 4) then faceVal 3
      else false
    have hδ_ne {a b : Fin 4} (hab : a ≠ b) : SimplexCategory.δ a ≠ SimplexCategory.δ b := by
      intro h
      have h' : ∀ t : Fin 3, a.succAbove t = b.succAbove t := fun t ↦
        congrArg (fun m : ⦋2⦌ ⟶ ⦋3⦌ ↦ m.toOrderHom t) h
      fin_cases a <;> fin_cases b
      all_goals try exact hab rfl
      all_goals first
        | exact absurd (h' 0) (by decide)
        | exact absurd (h' 1) (by decide)
        | exact absurd (h' 2) (by decide)
    have heval_δ (j : Fin 4) : eval2 (SimplexCategory.δ j) = faceVal j := by
      fin_cases j
      · simp [eval2]
      · simp [eval2, hδ_ne (show (1 : Fin 4) ≠ 0 by decide)]
      · simp [eval2, hδ_ne (show (2 : Fin 4) ≠ 0 by decide),
              hδ_ne (show (2 : Fin 4) ≠ 1 by decide)]
      · simp [eval2, hδ_ne (show (3 : Fin 4) ≠ 0 by decide),
              hδ_ne (show (3 : Fin 4) ≠ 1 by decide),
              hδ_ne (show (3 : Fin 4) ≠ 2 by decide)]
    have heval_degen (g : ⦋2⦌ ⟶ ⦋3⦌)
        (hg : g.toOrderHom 0 = g.toOrderHom 1 ∨ g.toOrderHom 1 = g.toOrderHom 2) :
        eval2 g = false := by
      have hne (j : Fin 4) : g ≠ SimplexCategory.δ j := by
        intro h; subst h
        fin_cases j <;> rcases hg with h | h <;> exact absurd h (by decide)
      simp [eval2, hne 0, hne 1, hne 2, hne 3]
    have hcocycle (τ : ⦋3⦌ ⟶ ⦋3⦌) :
        xor (xor (eval2 (SimplexCategory.δ (0 : Fin 4) ≫ τ))
                 (eval2 (SimplexCategory.δ (1 : Fin 4) ≫ τ)))
            (xor (eval2 (SimplexCategory.δ (2 : Fin 4) ≫ τ))
                 (eval2 (SimplexCategory.δ (3 : Fin 4) ≫ τ))) = false := by
      by_cases hid : τ = 𝟙 ⦋3⦌
      · subst hid
        simp only [Category.comp_id, heval_δ]
        exact hfaceSum
      · have hadj : τ.toOrderHom 0 = τ.toOrderHom 1 ∨ τ.toOrderHom 1 = τ.toOrderHom 2 ∨
            τ.toOrderHom 2 = τ.toOrderHom 3 := by
          by_contra h
          push Not at h
          have h01 : (τ.toOrderHom 0).val < (τ.toOrderHom 1).val :=
            lt_of_le_of_ne (τ.toOrderHom.monotone (by decide)) (Fin.val_ne_of_ne h.1)
          have h12 : (τ.toOrderHom 1).val < (τ.toOrderHom 2).val :=
            lt_of_le_of_ne (τ.toOrderHom.monotone (by decide)) (Fin.val_ne_of_ne h.2.1)
          have h23 : (τ.toOrderHom 2).val < (τ.toOrderHom 3).val :=
            lt_of_le_of_ne (τ.toOrderHom.monotone (by decide)) (Fin.val_ne_of_ne h.2.2)
          have h3lt : (τ.toOrderHom 3).val < 4 := (τ.toOrderHom 3).isLt
          apply hid
          apply SimplexCategory.Hom.ext
          ext t
          fin_cases t
          · exact show (τ.toOrderHom 0).val = 0 by omega
          · exact show (τ.toOrderHom 1).val = 1 by omega
          · exact show (τ.toOrderHom 2).val = 2 by omega
          · exact show (τ.toOrderHom 3).val = 3 by omega
        apply xor_four_of_adj_eq
        rcases hadj with h | h | h
        · left
          refine ⟨congrArg eval2 (by
              apply SimplexCategory.Hom.ext; ext t; fin_cases t
              · exact congrArg Fin.val h.symm
              · rfl
              · rfl),
            heval_degen _ (Or.inl h),
            heval_degen _ (Or.inl h)⟩
        · right; left
          refine ⟨heval_degen _ (Or.inl h),
            congrArg eval2 (by
              apply SimplexCategory.Hom.ext; ext t; fin_cases t
              · rfl
              · exact congrArg Fin.val h.symm
              · rfl),
            heval_degen _ (Or.inr h)⟩
        · right; right
          refine ⟨heval_degen _ (Or.inr h),
            heval_degen _ (Or.inr h),
            congrArg eval2 (by
              apply SimplexCategory.Hom.ext; ext t; fin_cases t
              · rfl
              · rfl
              · exact congrArg Fin.val h.symm)⟩
    refine ⟨(ULift.up ⟨eval2, heval_degen, hcocycle⟩ : kz2.{u} _⦋3⦌), fun j hj ↦ ?_⟩
    apply kz2_ext
    intro g
    change eval2 (g ≫ SimplexCategory.δ j) = kz2Eval (σ₀.app (op ⦋2⦌) (horn.face i j hj)) g
    by_cases hg : g = 𝟙 ⦋2⦌
    · subst hg
      rw [Category.id_comp, heval_δ]
      simp [faceVal, hj]
    · have hdeg : g.toOrderHom 0 = g.toOrderHom 1 ∨ g.toOrderHom 1 = g.toOrderHom 2 := by
        by_contra h
        push Not at h
        have h01 : (g.toOrderHom 0).val < (g.toOrderHom 1).val :=
          lt_of_le_of_ne (g.toOrderHom.monotone (by decide)) (Fin.val_ne_of_ne h.1)
        have h12 : (g.toOrderHom 1).val < (g.toOrderHom 2).val :=
          lt_of_le_of_ne (g.toOrderHom.monotone (by decide)) (Fin.val_ne_of_ne h.2)
        have h2lt : (g.toOrderHom 2).val < 3 := (g.toOrderHom 2).isLt
        apply hg
        apply SimplexCategory.Hom.ext
        ext t
        fin_cases t
        · exact show (g.toOrderHom 0).val = 0 by omega
        · exact show (g.toOrderHom 1).val = 1 by omega
        · exact show (g.toOrderHom 2).val = 2 by omega
      rw [kz2Eval_degen _ g hdeg]
      apply heval_degen
      rcases hdeg with h | h
      · left; exact congrArg (SimplexCategory.δ j).toOrderHom h
      · right; exact congrArg (SimplexCategory.δ j).toOrderHom h
  | m + 2 => exact kz2_fill_ge_four σ₀ h0 hn

/-- The indicator 2-cocycle on `twoVertexComplex` that sends `twoVertexTri101` to `true` and
every other 2-simplex (including `twoVertexTri010` and all degenerate 2-simplices) to `false`. -/
private def indicator101 (t : twoVertexComplex.{u} _⦋2⦌) : Bool :=
  (WalkingIso.equivBool (t.1.obj 0)) &&
    !(WalkingIso.equivBool (t.1.obj 1)) &&
    (WalkingIso.equivBool (t.1.obj 2))

private lemma indicator101_tri101 : indicator101 twoVertexTri101.{u} = true := rfl
private lemma indicator101_tri010 : indicator101 twoVertexTri010.{u} = false := rfl

private lemma indicator101_of_obj0_zero {t : twoVertexComplex.{u} _⦋2⦌}
    (h : t.1.obj 0 = WalkingIso.zero) : indicator101 t = false := by
  simp [indicator101, h, WalkingIso.equivBool, WalkingIso.zero]

private lemma indicator101_of_adj_eq {t : twoVertexComplex.{u} _⦋2⦌}
    (h : t.1.obj 0 = t.1.obj 1 ∨ t.1.obj 1 = t.1.obj 2) : indicator101 t = false := by
  rcases h with h | h <;> simp [indicator101, h]

/-- The simplicial map `Φ : twoVertexComplex ⟶ kz2` classifying the indicator 2-cocycle of
`twoVertexTri101`. -/
private def twoVertexCocycleMap : twoVertexComplex.{u} ⟶ kz2.{u} where
  app n := TypeCat.ofHom fun x ↦ ULift.up
    { val := fun g ↦ indicator101 (twoVertexComplex.{u}.map g.op x)
      degen := fun g hg ↦ indicator101_of_adj_eq (by
        rcases hg with h | h
        · left; exact congrArg x.1.obj h
        · right; exact congrArg x.1.obj h)
      cocycle := fun τ ↦ by
        let s : twoVertexComplex.{u} _⦋3⦌ := twoVertexComplex.{u}.map τ.op x
        have hface (k : Fin 4) :
            twoVertexComplex.{u}.map (SimplexCategory.δ k ≫ τ).op x =
              twoVertexComplex.{u}.δ k s := rfl
        rw [hface 0, hface 1, hface 2, hface 3]
        apply xor_four_of_adj_eq
        rcases twoVertexComplex_three_exists_adj_eq s with h | h | h
        · left
          refine ⟨congrArg indicator101 (twoVertexComplex_ext fun r ↦ by
              fin_cases r
              · exact h.symm
              · rfl
              · rfl),
            indicator101_of_adj_eq (Or.inl h),
            indicator101_of_adj_eq (Or.inl h)⟩
        · right; left
          refine ⟨indicator101_of_adj_eq (Or.inl h),
            congrArg indicator101 (twoVertexComplex_ext fun r ↦ by
              fin_cases r
              · rfl
              · exact h.symm
              · rfl),
            indicator101_of_adj_eq (Or.inr h)⟩
        · right; right
          refine ⟨indicator101_of_adj_eq (Or.inr h),
            indicator101_of_adj_eq (Or.inr h),
            congrArg indicator101 (twoVertexComplex_ext fun r ↦ by
              fin_cases r
              · rfl
              · rfl
              · exact h.symm)⟩ }
  naturality _ _ φ := by
    ext x
    apply kz2_ext
    intro g
    change indicator101 (twoVertexComplex.{u}.map g.op (twoVertexComplex.{u}.map φ x)) =
      indicator101 (twoVertexComplex.{u}.map (g ≫ φ.unop).op x)
    exact congrArg indicator101
      (ConcreteCategory.congr_hom (twoVertexComplex.{u}.map_comp φ g.op) x).symm

/-- Prism coboundary identity: if `H : X ⊗ Δ[1] ⟶ kz2` is a homotopy from `F : X ⟶ kz2` to
`const kz2Zero`, then there exists a normalized 1-cochain `h : (Δ[1] ⟶ X) → Bool` vanishing on
degenerate edges such that every 2-simplex `σ : Δ[2] ⟶ X` satisfies
`F(σ) = h(d₀ σ) ⊕ h(d₁ σ) ⊕ h(d₂ σ)`. -/
private lemma exists_coboundary_of_homotopy_kz2 {X : SSet.{u}} {F : X ⟶ kz2.{u}}
    (H : X ⊗ (Δ[1] : SSet.{u}) ⟶ kz2.{u})
    (h0 : lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ H = F)
    (h1 : lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H =
      SSet.const kz2Zero.{u}) :
    ∃ h : ((Δ[1] : SSet.{u}) ⟶ X) → Bool,
      (∀ v : (Δ[0] : SSet.{u}) ⟶ X, h (stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ v) = false) ∧
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ X,
        kz2Eval (SSet.yonedaEquiv (σ ≫ F)) (𝟙 ⦋2⦌) =
          xor (xor (h (stdSimplex.δ (0 : Fin 3) ≫ σ))
                   (h (stdSimplex.δ (1 : Fin 3) ≫ σ)))
              (h (stdSimplex.δ (2 : Fin 3) ≫ σ)) := by
  let s0 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (0 : Fin 2)
  let s1 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (1 : Fin 2)
  let tri1 (e : (Δ[1] : SSet.{u}) ⟶ X) : Bool :=
    kz2Eval (SSet.yonedaEquiv (lift (stdSimplex.map s1 ≫ e) (stdSimplex.map s0) ≫ H)) (𝟙 ⦋2⦌)
  let tri2 (e : (Δ[1] : SSet.{u}) ⟶ X) : Bool :=
    kz2Eval (SSet.yonedaEquiv (lift (stdSimplex.map s0 ≫ e) (stdSimplex.map s1) ≫ H)) (𝟙 ⦋2⦌)
  refine ⟨fun e ↦ xor (tri1 e) (tri2 e), ?_, ?_⟩
  · intro v
    have htri1 : tri1 (stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ v) = false := by
      dsimp only [tri1]
      have hfac : lift (stdSimplex.map s1 ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ v)
          (stdSimplex.map s0) =
          stdSimplex.map s0 ≫ lift (stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ v) (𝟙 Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [CartesianMonoidalCategory.lift_fst, Category.assoc]
          rw [← Category.assoc (stdSimplex.map s1), ← Category.assoc (stdSimplex.map s0),
            ← Functor.map_comp, ← Functor.map_comp]
          congr 2
          apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide
        · simp
      rw [hfac, Category.assoc, yonedaEquiv_stdSimplex_map_comp, kz2Eval_map, Category.id_comp]
      exact kz2Eval_degen _ s0 (Or.inl rfl)
    have htri2 : tri2 (stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ v) = false := by
      dsimp only [tri2]
      have hfac : lift (stdSimplex.map s0 ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ v)
          (stdSimplex.map s1) =
          stdSimplex.map s1 ≫ lift (stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ v) (𝟙 Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [CartesianMonoidalCategory.lift_fst, Category.assoc]
          rw [← Category.assoc (stdSimplex.map s0), ← Category.assoc (stdSimplex.map s1),
            ← Functor.map_comp, ← Functor.map_comp]
          congr 2
          apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide
        · simp
      rw [hfac, Category.assoc, yonedaEquiv_stdSimplex_map_comp, kz2Eval_map, Category.id_comp]
      exact kz2Eval_degen _ s1 (Or.inr rfl)
    dsimp only
    rw [htri1, htri2]; rfl
  · intro σ
    let a0 : ⦋3⦌ ⟶ ⦋2⦌ := SimplexCategory.σ (2 : Fin 3)
    let a1 : ⦋3⦌ ⟶ ⦋2⦌ := SimplexCategory.σ (1 : Fin 3)
    let a2 : ⦋3⦌ ⟶ ⦋2⦌ := SimplexCategory.σ (0 : Fin 3)
    let b0 : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun t ↦ if t.val < 3 then 0 else 1, by
      intro x y hxy; fin_cases x <;> fin_cases y <;> first | decide | exact absurd hxy (by decide)⟩
    let b1 : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun t ↦ if t.val < 2 then 0 else 1, by
      intro x y hxy; fin_cases x <;> fin_cases y <;> first | decide | exact absurd hxy (by decide)⟩
    let b2 : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun t ↦ if t.val < 1 then 0 else 1, by
      intro x y hxy; fin_cases x <;> fin_cases y <;> first | decide | exact absurd hxy (by decide)⟩
    let T (a : ⦋3⦌ ⟶ ⦋2⦌) (b : ⦋3⦌ ⟶ ⦋1⦌) : kz2.{u} _⦋3⦌ :=
      SSet.yonedaEquiv (lift (stdSimplex.map a ≫ σ) (stdSimplex.map b) ≫ H)
    have hface_eq {a : ⦋3⦌ ⟶ ⦋2⦌} {b : ⦋3⦌ ⟶ ⦋1⦌} {k : Fin 4}
        {u : ⦋2⦌ ⟶ ⦋2⦌} {v : ⦋2⦌ ⟶ ⦋1⦌}
        (hu : SimplexCategory.δ k ≫ a = u) (hv : SimplexCategory.δ k ≫ b = v) :
        kz2Eval (T a b) (SimplexCategory.δ k) =
          kz2Eval (SSet.yonedaEquiv (lift (stdSimplex.map u ≫ σ) (stdSimplex.map v) ≫ H)) (𝟙 ⦋2⦌) := by
      rw [← Category.id_comp (SimplexCategory.δ k), ← kz2Eval_map, ← yonedaEquiv_stdSimplex_map_comp]
      congr 2
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [CartesianMonoidalCategory.lift_fst, Category.assoc]
        rw [← Category.assoc, ← Functor.map_comp, hu]
      · simp only [CartesianMonoidalCategory.lift_snd, Category.assoc]
        rw [← Functor.map_comp, hv]
    have hcoc0 := kz2Eval_cocycle (T a0 b0) (𝟙 ⦋3⦌)
    have hcoc1 := kz2Eval_cocycle (T a1 b1) (𝟙 ⦋3⦌)
    have hcoc2 := kz2Eval_cocycle (T a2 b2) (𝟙 ⦋3⦌)
    simp only [Category.comp_id] at hcoc0 hcoc1 hcoc2
    have hm {c : ⦋2⦌ ⟶ ⦋1⦌} {d : Fin 3} (e : ⦋2⦌ ⟶ ⦋2⦌) (he : c ≫ SimplexCategory.δ d = e) :
        stdSimplex.map e ≫ σ = stdSimplex.map c ≫ (stdSimplex.δ d ≫ σ) := by
      rw [← he, Functor.map_comp, Category.assoc]; rfl
    have f00 : kz2Eval (T a0 b0) (SimplexCategory.δ 0) = tri1 (stdSimplex.δ 0 ≫ σ) := by
      rw [hface_eq (u := s1 ≫ SimplexCategory.δ 0) (v := s0)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide),
        hm _ rfl]
    have f01 : kz2Eval (T a0 b0) (SimplexCategory.δ 1) = tri1 (stdSimplex.δ 1 ≫ σ) := by
      rw [hface_eq (u := s1 ≫ SimplexCategory.δ 1) (v := s0)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide),
        hm _ rfl]
    let diagA := kz2Eval (T a0 b0) (SimplexCategory.δ 2)
    have f03 : kz2Eval (T a0 b0) (SimplexCategory.δ 3) = kz2Eval (SSet.yonedaEquiv (σ ≫ F)) (𝟙 ⦋2⦌) := by
      rw [hface_eq (u := 𝟙 ⦋2⦌) (v := SimplexCategory.const ⦋2⦌ ⦋1⦌ 0)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide)]
      have hbot : lift (stdSimplex.map (𝟙 ⦋2⦌) ≫ σ)
          (stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋1⦌ 0)) =
          σ ≫ lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [CartesianMonoidalCategory.lift_snd, Category.assoc, SSet.comp_const]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; ext t; rfl
      rw [hbot, Category.assoc, h0]
    have f10 : kz2Eval (T a1 b1) (SimplexCategory.δ 0) = tri2 (stdSimplex.δ 0 ≫ σ) := by
      rw [hface_eq (u := s0 ≫ SimplexCategory.δ 0) (v := s1)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide),
        hm _ rfl]
    let diagB := kz2Eval (T a1 b1) (SimplexCategory.δ 1)
    have f12 : kz2Eval (T a1 b1) (SimplexCategory.δ 2) = diagA := by
      dsimp only [diagA]
      rw [hface_eq (u := SimplexCategory.δ 2 ≫ a0) (v := SimplexCategory.δ 2 ≫ b0)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide),
        ← hface_eq rfl rfl]
    have f13 : kz2Eval (T a1 b1) (SimplexCategory.δ 3) = tri1 (stdSimplex.δ 2 ≫ σ) := by
      rw [hface_eq (u := s1 ≫ SimplexCategory.δ 2) (v := s0)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide),
        hm _ rfl]
    have f20 : kz2Eval (T a2 b2) (SimplexCategory.δ 0) = false := by
      rw [hface_eq (u := 𝟙 ⦋2⦌) (v := SimplexCategory.const ⦋2⦌ ⦋1⦌ 1)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide)]
      have htop : lift (stdSimplex.map (𝟙 ⦋2⦌) ≫ σ)
          (stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋1⦌ 1)) =
          σ ≫ lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [CartesianMonoidalCategory.lift_snd, Category.assoc, SSet.comp_const]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; ext t; rfl
      rw [htop, Category.assoc, h1, SSet.comp_const]
      exact kz2Eval_const_zero _
    have f21 : kz2Eval (T a2 b2) (SimplexCategory.δ 1) = diagB := by
      dsimp only [diagB]
      rw [hface_eq (u := SimplexCategory.δ 1 ≫ a1) (v := SimplexCategory.δ 1 ≫ b1)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide),
        ← hface_eq rfl rfl]
    have f22 : kz2Eval (T a2 b2) (SimplexCategory.δ 2) = tri2 (stdSimplex.δ 1 ≫ σ) := by
      rw [hface_eq (u := s0 ≫ SimplexCategory.δ 1) (v := s1)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide),
        hm _ rfl]
    have f23 : kz2Eval (T a2 b2) (SimplexCategory.δ 3) = tri2 (stdSimplex.δ 2 ≫ σ) := by
      rw [hface_eq (u := s0 ≫ SimplexCategory.δ 2) (v := s1)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide)
        (by apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide),
        hm _ rfl]
    rw [f00, f01, f03] at hcoc0
    rw [f10, f12, f13] at hcoc1
    rw [f20, f21, f22, f23] at hcoc2
    change xor (xor (tri1 (stdSimplex.δ 0 ≫ σ)) (tri1 (stdSimplex.δ 1 ≫ σ)))
        (xor diagA (kz2Eval (SSet.yonedaEquiv (σ ≫ F)) (𝟙 ⦋2⦌))) = false at hcoc0
    change xor (xor (tri2 (stdSimplex.δ 0 ≫ σ)) diagB)
        (xor diagA (tri1 (stdSimplex.δ 2 ≫ σ))) = false at hcoc1
    change xor (xor false diagB)
        (xor (tri2 (stdSimplex.δ 1 ≫ σ)) (tri2 (stdSimplex.δ 2 ≫ σ))) = false at hcoc2
    exact xor_prism hcoc0 hcoc1 hcoc2

/-- Helper: lift an inner horn `Λ[2, 1]` given by two composable edges `e₀₁, e₁₂ : Δ[1] ⟶ X`
along an inner fibration `p : X ⟶ Y` over a 2-simplex `σ : Δ[2] ⟶ Y`. -/
private lemma exists_innerHorn21_lift {X Y : SSet.{u}} (p : X ⟶ Y) [InnerFibration p]
    (e₀₁ e₁₂ : (Δ[1] : SSet.{u}) ⟶ X) (σ : (Δ[2] : SSet.{u}) ⟶ Y)
    (hmatch : stdSimplex.δ (0 : Fin 2) ≫ e₀₁ = stdSimplex.δ (1 : Fin 2) ≫ e₁₂)
    (h₀₁ : e₀₁ ≫ p = stdSimplex.δ (2 : Fin 3) ≫ σ)
    (h₁₂ : e₁₂ ≫ p = stdSimplex.δ (0 : Fin 3) ≫ σ) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ (2 : Fin 3) ≫ τ = e₀₁ ∧
      stdSimplex.δ (0 : Fin 3) ≫ τ = e₁₂ ∧
      τ ≫ p = σ := by
  let hornMap : (Λ[2, 1] : SSet.{u}) ⟶ X := horn₂₁.isPushout.desc e₀₁ e₁₂ hmatch
  have hι₀₁ : horn₂₁.ι₀₁.{u} ≫ (horn.{u} 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
  have hι₁₂ : horn₂₁.ι₁₂.{u} ≫ (horn.{u} 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
  have hsq : hornMap ≫ p = (horn.{u} 2 1).ι ≫ σ := by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, horn₂₁.isPushout.inl_desc, h₀₁, ← Category.assoc, hι₀₁]
    · rw [← Category.assoc, horn₂₁.isPushout.inr_desc, h₁₂, ← Category.assoc, hι₁₂]
  let : HasLiftingProperty (horn.{u} 2 1).ι p :=
    (innerFibration_iff p).1 inferInstance _
      (SSet.horn_ι_mem_innerHornInclusions (by decide : (0 : Fin 3) < 1) (by decide))
  let sq : CommSq hornMap (horn.{u} 2 1).ι p σ := ⟨hsq⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← hι₀₁, Category.assoc, sq.fac_left]
    exact horn₂₁.isPushout.inl_desc _ _ _
  · rw [← hι₁₂, Category.assoc, sq.fac_left]
    exact horn₂₁.isPushout.inr_desc _ _ _

/-- Helper: given a loop `δ : Δ[1] ⟶ Q` at vertex `w : Δ[0] ⟶ Q` in a trivially fibrant simplicial
set `Q`, there is a 2-simplex `θ : Δ[2] ⟶ Q` with `d₀ θ = s₀ w`, `d₁ θ = δ`, `d₂ θ = s₀ w`. -/
private lemma exists_loop_filler_of_rlp_terminal {Q : SSet.{u}}
    (hQ : (monomorphisms SSet.{u}).rlp (terminal.from Q))
    (w : (Δ[0] : SSet.{u}) ⟶ Q) (δ : (Δ[1] : SSet.{u}) ⟶ Q)
    (hsrc : stdSimplex.δ (1 : Fin 2) ≫ δ = w)
    (htgt : stdSimplex.δ (0 : Fin 2) ≫ δ = w) :
    ∃ θ : (Δ[2] : SSet.{u}) ⟶ Q,
      stdSimplex.δ (0 : Fin 3) ≫ θ = stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ w ∧
      stdSimplex.δ (1 : Fin 3) ≫ θ = δ ∧
      stdSimplex.δ (2 : Fin 3) ≫ θ = stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ w := by
  let collapse02 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
    ⟨fun k ↦ if k.val < 2 then 0 else 1, by
      intro x y hxy; fin_cases x <;> fin_cases y <;> first | decide | exact absurd hxy (by decide)⟩
  let bMap : (∂Δ[2] : SSet.{u}) ⟶ Q :=
    { app := fun n ↦ TypeCat.ofHom fun s ↦
        if ∀ t : Fin (n.unop.len + 1), (stdSimplex.asOrderHom s.1) t ≠ 1 then
          Q.map ((stdSimplex.objEquiv s.1) ≫ collapse02).op (SSet.yonedaEquiv δ)
        else
          (SSet.const (SSet.yonedaEquiv w)).app n (stdSimplex.objEquiv.symm (𝟙 n.unop))
      naturality := fun m n φ ↦ by
        ext s
        have hconst_eq (g : n.unop ⟶ ⦋2⦌) (hc : (∀ t, g.toOrderHom t = 0) ∨ (∀ t, g.toOrderHom t = 2)) :
            Q.map (g ≫ collapse02).op (SSet.yonedaEquiv δ) =
              (SSet.const (SSet.yonedaEquiv w)).app n (stdSimplex.objEquiv.symm (𝟙 n.unop)) := by
          rcases hc with h0 | h2
          · have hfac : g ≫ collapse02 =
                SimplexCategory.const n.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
              apply SimplexCategory.Hom.ext; ext t
              change (if (g.toOrderHom t).val < 2 then 0 else 1 : Fin 2).val = 0
              rw [h0 t]; rfl
            rw [hfac, op_comp]
            have hc' := ConcreteCategory.congr_hom
              (Q.map_comp (SimplexCategory.δ (1 : Fin 2)).op (SimplexCategory.const n.unop ⦋0⦌ 0).op)
              (SSet.yonedaEquiv δ)
            change Q.map ((SimplexCategory.δ (1 : Fin 2)).op ≫ (SimplexCategory.const n.unop ⦋0⦌ 0).op)
              (SSet.yonedaEquiv δ) = _
            rw [hc']
            have h1 : Q.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv δ) =
                SSet.yonedaEquiv w := by
              rw [← yonedaEquiv_stdSimplex_map_comp]; exact congrArg SSet.yonedaEquiv hsrc
            change Q.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
              (Q.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv δ)) = _
            rw [h1]; rfl
          · have hfac : g ≫ collapse02 =
                SimplexCategory.const n.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
              apply SimplexCategory.Hom.ext; ext t
              change (if (g.toOrderHom t).val < 2 then 0 else 1 : Fin 2).val = 1
              rw [h2 t]; rfl
            rw [hfac, op_comp]
            have hc' := ConcreteCategory.congr_hom
              (Q.map_comp (SimplexCategory.δ (0 : Fin 2)).op (SimplexCategory.const n.unop ⦋0⦌ 0).op)
              (SSet.yonedaEquiv δ)
            change Q.map ((SimplexCategory.δ (0 : Fin 2)).op ≫ (SimplexCategory.const n.unop ⦋0⦌ 0).op)
              (SSet.yonedaEquiv δ) = _
            rw [hc']
            have h0' : Q.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv δ) =
                SSet.yonedaEquiv w := by
              rw [← yonedaEquiv_stdSimplex_map_comp]; exact congrArg SSet.yonedaEquiv htgt
            change Q.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
              (Q.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv δ)) = _
            rw [h0']; rfl
        change (if ∀ t, (stdSimplex.asOrderHom ((∂Δ[2] : SSet.{u}).map φ s).1) t ≠ 1 then
            Q.map ((stdSimplex.objEquiv ((∂Δ[2] : SSet.{u}).map φ s).1) ≫ collapse02).op
              (SSet.yonedaEquiv δ)
          else (SSet.const (SSet.yonedaEquiv w)).app n (stdSimplex.objEquiv.symm (𝟙 n.unop))) =
          Q.map φ (if ∀ t, (stdSimplex.asOrderHom s.1) t ≠ 1 then
            Q.map ((stdSimplex.objEquiv s.1) ≫ collapse02).op (SSet.yonedaEquiv δ)
          else (SSet.const (SSet.yonedaEquiv w)).app m (stdSimplex.objEquiv.symm (𝟙 m.unop)))
        split_ifs with h1 h2 h3
        · have hc' := ConcreteCategory.congr_hom
            (Q.map_comp ((stdSimplex.objEquiv s.1) ≫ collapse02).op φ) (SSet.yonedaEquiv δ)
          change _ = (Q.map ((stdSimplex.objEquiv s.1) ≫ collapse02).op ≫ Q.map φ) (SSet.yonedaEquiv δ)
          rw [← hc']
          congr 2
        · have hs := s.2
          rw [mem_boundary_iff_notMem_range] at hs
          obtain ⟨j, hj⟩ := hs
          have hφconst : (∀ t, (φ.unop ≫ stdSimplex.objEquiv s.1).toOrderHom t = 0) ∨
              (∀ t, (φ.unop ≫ stdSimplex.objEquiv s.1).toOrderHom t = 2) := by
            fin_cases j
            · right; intro t
              have hne0 : (stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t) ≠ 0 :=
                fun heq ↦ hj ⟨φ.unop.toOrderHom t, heq⟩
              have hne1 : (stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t) ≠ 1 := h1 t
              change (stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t) = 2
              have hlt : ((stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t)).val < 3 :=
                ((stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t)).isLt
              apply Fin.ext
              have h0' : ((stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t)).val ≠ 0 :=
                Fin.val_ne_of_ne hne0
              have h1' : ((stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t)).val ≠ 1 :=
                Fin.val_ne_of_ne hne1
              change ((stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t)).val = 2
              omega
            · exfalso; apply h2
              intro t heq; exact hj ⟨t, heq⟩
            · left; intro t
              have hne2 : (stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t) ≠ 2 :=
                fun heq ↦ hj ⟨φ.unop.toOrderHom t, heq⟩
              have hne1 : (stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t) ≠ 1 := h1 t
              change (stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t) = 0
              have hlt : ((stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t)).val < 3 :=
                ((stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t)).isLt
              apply Fin.ext
              have h2' : ((stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t)).val ≠ 2 :=
                Fin.val_ne_of_ne hne2
              have h1' : ((stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t)).val ≠ 1 :=
                Fin.val_ne_of_ne hne1
              change ((stdSimplex.asOrderHom s.1) (φ.unop.toOrderHom t)).val = 0
              omega
          have hgoal := hconst_eq (φ.unop ≫ stdSimplex.objEquiv s.1) hφconst
          have hgoal' : Q.map ((stdSimplex.objEquiv ((∂Δ[2] : SSet.{u}).map φ s).1) ≫ collapse02).op
              (SSet.yonedaEquiv δ) =
              (SSet.const (SSet.yonedaEquiv w)).app n (stdSimplex.objEquiv.symm (𝟙 n.unop)) := hgoal
          rw [hgoal']
          have hconst_nat := ConcreteCategory.congr_hom
            ((SSet.const (SSet.yonedaEquiv w)).naturality φ) (stdSimplex.objEquiv.symm (𝟙 m.unop))
          exact hconst_nat
        · exfalso; apply h1
          intro t; exact h3 (φ.unop.toOrderHom t)
        · have hconst_nat := ConcreteCategory.congr_hom
            ((SSet.const (SSet.yonedaEquiv w)).naturality φ) (stdSimplex.objEquiv.symm (𝟙 m.unop))
          exact hconst_nat }
  let : HasLiftingProperty (boundary.{u} 2).ι (terminal.from Q) := hQ _ inferInstance
  let sq : CommSq bMap (boundary.{u} 2).ι (terminal.from Q) (terminal.from Δ[2]) :=
    ⟨terminal.hom_ext _ _⟩
  refine ⟨sq.lift, ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    have hmem : stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3)) ∈
        (boundary.{u} 2).obj (op ⦋1⦌) := by
      rw [mem_boundary_iff_notMem_range]
      exact ⟨0, fun ⟨t, ht⟩ ↦ by fin_cases t <;> exact absurd ht (by decide)⟩
    have hfac := ConcreteCategory.congr_hom (congrArg (fun f ↦ f.app (op ⦋1⦌)) sq.fac_left)
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3)), hmem⟩
    have hlhs : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ sq.lift) =
        sq.lift.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3))) := by
      rw [yonedaEquiv_δ_comp]
      have hnat := ConcreteCategory.congr_hom (sq.lift.naturality (SimplexCategory.δ (0 : Fin 3)).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
      exact hnat.symm
    have hfac' : sq.lift.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3))) =
        bMap.app (op ⦋1⦌) ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3)), hmem⟩ := hfac
    rw [hlhs, hfac']
    have hhit : ¬ ∀ t : Fin 2,
        (stdSimplex.asOrderHom.{u} (stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ (0 : Fin 3)))) t ≠ 1 :=
      fun h ↦ h 0 rfl
    have hβ : bMap.app (op ⦋1⦌) ⟨stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ (0 : Fin 3)), hmem⟩ =
        if ∀ t : Fin 2,
            (stdSimplex.asOrderHom.{u} (stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ (0 : Fin 3)))) t ≠ 1 then
          Q.map ((stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ (0 : Fin 3)))) ≫ collapse02).op
            (SSet.yonedaEquiv δ)
        else (SSet.const (SSet.yonedaEquiv w)).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := rfl
    rw [hβ]
    have hw : stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ w =
        SSet.const (SSet.yonedaEquiv w) := by
      have hw0 : w = SSet.const (SSet.yonedaEquiv w) := by
        rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      calc stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ w
          = stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.const (SSet.yonedaEquiv w) :=
            congrArg (stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ ·) hw0
        _ = SSet.const (SSet.yonedaEquiv w) := SSet.comp_const _ _
    split_ifs
    rw [hw]; rfl
  · apply SSet.yonedaEquiv.injective
    have hmem : stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 3)) ∈
        (boundary.{u} 2).obj (op ⦋1⦌) := by
      rw [mem_boundary_iff_notMem_range]
      exact ⟨1, fun ⟨t, ht⟩ ↦ by fin_cases t <;> exact absurd ht (by decide)⟩
    have hfac := ConcreteCategory.congr_hom (congrArg (fun f ↦ f.app (op ⦋1⦌)) sq.fac_left)
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 3)), hmem⟩
    have hlhs : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ sq.lift) =
        sq.lift.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 3))) := by
      rw [yonedaEquiv_δ_comp]
      have hnat := ConcreteCategory.congr_hom (sq.lift.naturality (SimplexCategory.δ (1 : Fin 3)).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
      exact hnat.symm
    have hfac' : sq.lift.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 3))) =
        bMap.app (op ⦋1⦌) ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 3)), hmem⟩ := hfac
    rw [hlhs, hfac']
    have homit : ∀ t : Fin 2,
        (stdSimplex.asOrderHom
          (stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 3)) : (Δ[2] : SSet.{u}) _⦋1⦌)) t ≠ 1 := by
      intro t; fin_cases t <;> decide
    have hβ : bMap.app (op ⦋1⦌) ⟨stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ (1 : Fin 3)), hmem⟩ =
        if ∀ t : Fin 2,
            (stdSimplex.asOrderHom.{u} (stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ (1 : Fin 3)))) t ≠ 1 then
          Q.map ((stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ (1 : Fin 3)))) ≫ collapse02).op
            (SSet.yonedaEquiv δ)
        else (SSet.const (SSet.yonedaEquiv w)).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := rfl
    rw [hβ]
    split_ifs with hcond
    · rw [Equiv.apply_symm_apply]
      have hid : SimplexCategory.δ (1 : Fin 3) ≫ collapse02 = 𝟙 ⦋1⦌ := by
        apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> decide
      rw [hid, op_id]
      exact ConcreteCategory.congr_hom (Q.map_id (op ⦋1⦌)) (SSet.yonedaEquiv δ)
    · exact absurd homit hcond
  · apply SSet.yonedaEquiv.injective
    have hmem : stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3)) ∈
        (boundary.{u} 2).obj (op ⦋1⦌) := by
      rw [mem_boundary_iff_notMem_range]
      exact ⟨2, fun ⟨t, ht⟩ ↦ by fin_cases t <;> exact absurd ht (by decide)⟩
    have hfac := ConcreteCategory.congr_hom (congrArg (fun f ↦ f.app (op ⦋1⦌)) sq.fac_left)
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3)), hmem⟩
    have hlhs : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ sq.lift) =
        sq.lift.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3))) := by
      rw [yonedaEquiv_δ_comp]
      have hnat := ConcreteCategory.congr_hom (sq.lift.naturality (SimplexCategory.δ (2 : Fin 3)).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
      exact hnat.symm
    have hfac' : sq.lift.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3))) =
        bMap.app (op ⦋1⦌) ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3)), hmem⟩ := hfac
    rw [hlhs, hfac']
    have hhit : ¬ ∀ t : Fin 2,
        (stdSimplex.asOrderHom.{u} (stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ (2 : Fin 3)))) t ≠ 1 :=
      fun h ↦ h 1 rfl
    have hβ : bMap.app (op ⦋1⦌) ⟨stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ (2 : Fin 3)), hmem⟩ =
        if ∀ t : Fin 2,
            (stdSimplex.asOrderHom.{u} (stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ (2 : Fin 3)))) t ≠ 1 then
          Q.map ((stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ (2 : Fin 3)))) ≫ collapse02).op
            (SSet.yonedaEquiv δ)
        else (SSet.const (SSet.yonedaEquiv w)).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := rfl
    rw [hβ]
    have hw : stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ w =
        SSet.const (SSet.yonedaEquiv w) := by
      have hw0 : w = SSet.const (SSet.yonedaEquiv w) := by
        rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      calc stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ w
          = stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.const (SSet.yonedaEquiv w) :=
            congrArg (stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ ·) hw0
        _ = SSet.const (SSet.yonedaEquiv w) := SSet.comp_const _ _
    split_ifs
    rw [hw]; rfl

/-- The cocycle map `twoVertexCocycleMap` vanishes identically on `D_{p f /}` (the undercategory
of `twoVertexComplex` at the cone vertex `0`). -/
private lemma undercategory_proj_comp_cocycleMap_eq_const :
    simplicialUndercategoryProjection (twoVertexEmptyCone.{u} ≫ twoVertexPointMap.{u}) ≫
        twoVertexCocycleMap.{u} =
      SSet.const kz2Zero.{u} := by
  let K := (⊥_ SSet.{u})
  let L := simplicialJoin K (Δ[0] : SSet.{u})
  let pf : L ⟶ twoVertexComplex.{u} := twoVertexEmptyCone.{u} ≫ twoVertexPointMap.{u}
  let eL : (Δ[0] : SSet.{u}) ≅ L :=
    simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})
  ext ⟨⟨n⟩⟩ x
  apply kz2_ext
  intro g
  change indicator101 (twoVertexComplex.{u}.map g.op
    ((simplicialUndercategoryProjection pf).app (op ⦋n⦌) x)) = false
  let y : (Δ[2] : SSet.{u}) ⟶ simplicialUndercategory pf :=
    stdSimplex.map g ≫ SSet.yonedaEquiv.symm x
  let M : simplicialJoin L (Δ[2] : SSet.{u}) ⟶ twoVertexComplex.{u} :=
    (simplicialUndercategoryHomEquiv pf (Δ[2] : SSet.{u}) y).val
  have hML : simplicialJoinInl L (Δ[2] : SSet.{u}) ≫ M = pf :=
    (simplicialUndercategoryHomEquiv pf (Δ[2] : SSet.{u}) y).property
  have hMR : simplicialJoinInr L (Δ[2] : SSet.{u}) ≫ M = y ≫ simplicialUndercategoryProjection pf :=
    (simplicialUndercategoryProjection_homEquiv pf y).symm
  let τMap : (Δ[3] : SSet.{u}) ⟶ twoVertexComplex.{u} :=
    (simplicialJoinStdIso 0 2).inv ≫
      simplicialJoinBifunctor.map (eL.hom ×ₘ 𝟙 (Δ[2] : SSet.{u})) ≫ M
  let τ : twoVertexComplex.{u} _⦋3⦌ := SSet.yonedaEquiv τMap
  have hv0 : τ.1.obj 0 = WalkingIso.zero := by
    have hinl : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋2⦌) ≫ τMap =
        eL.hom ≫ pf := by
      dsimp only [τMap]
      have h1 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋2⦌) ≫
          (simplicialJoinStdIso.{u} 0 2).inv = simplicialJoinInl (Δ[0] : SSet.{u}) Δ[2] := by
        rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [reassoc_of% h1, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hML]
    have hv := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ twoVertexComplex.{u} ↦
      (SSet.yonedaEquiv m).1.obj 0) hinl
    have hlhs : (SSet.yonedaEquiv (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋2⦌) ≫ τMap)).1.obj 0 =
        τ.1.obj 0 := by
      rw [yonedaEquiv_stdSimplex_map_comp]; rfl
    have hrhs : (SSet.yonedaEquiv (eL.hom ≫ pf)).1.obj 0 = WalkingIso.zero := by
      dsimp only [pf]
      rw [← Category.assoc, SSet.comp_const, SSet.yonedaEquiv_const]; rfl
    rw [← hlhs, hv, hrhs]
  have hface0 : twoVertexComplex.{u}.δ (0 : Fin 4) τ =
      SSet.yonedaEquiv (y ≫ simplicialUndercategoryProjection pf) := by
    have hinr : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋2⦌) ≫ τMap =
        y ≫ simplicialUndercategoryProjection pf := by
      dsimp only [τMap]
      have h1 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋2⦌) ≫
          (simplicialJoinStdIso.{u} 0 2).inv = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[2] := by
        rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [reassoc_of% h1, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, hMR]
    have hδ0 : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋2⦌ = SimplexCategory.δ (0 : Fin 4) := by
      apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> rfl
    rw [← hinr, hδ0, yonedaEquiv_stdSimplex_map_comp]; rfl
  have htarget : twoVertexComplex.{u}.map g.op
      ((simplicialUndercategoryProjection pf).app (op ⦋n⦌) x) =
      twoVertexComplex.{u}.δ (0 : Fin 4) τ := by
    rw [hface0]
    dsimp only [y]
    rw [Category.assoc, yonedaEquiv_stdSimplex_map_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  rw [htarget]
  rcases twoVertexComplex_three_exists_adj_eq τ with h | h | h
  · apply indicator101_of_obj0_zero
    exact h.symm.trans hv0
  · exact indicator101_of_adj_eq (Or.inl h)
  · exact indicator101_of_adj_eq (Or.inr h)

/-- **Two-vertex counterexample to HTT Remark 4.3.1.2 (fixed-base Book predicate, hub #3120 / #4690).**
For `D = twoVertexComplex = sk₂(coherentIso)`, `C = Δ[0]`, `f : Δ[0] ⟶ D` the inclusion of vertex `0`,
and the empty diagram `K = ⊥_ SSet`, the cone `twoVertexEmptyCone` is an `f`-colimit diagram
(`isPRelativeColimitDiagram_twoVertex`), yet its square of undercategories fails the Book's
fixed-base Joyal homotopy-Cartesian predicate `IsJoyalHomotopyCartesian`. -/
theorem not_isJoyalHomotopyCartesian_twoVertex :
    ¬ IsJoyalHomotopyCartesian
      (simplicialUndercategoryChange
        (r := twoVertexEmptyCone.{u} ≫ twoVertexPointMap.{u})
        twoVertexEmptyCone (𝟙 _) twoVertexPointMap (by simp))
      (simplicialUndercategoryChange
        (r := simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone)
        twoVertexEmptyCone (simplicialJoinInl (⊥_ SSet.{u}) Δ[0]) (𝟙 _) (by simp))
      (simplicialUndercategoryChange
        (r := simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone ≫ twoVertexPointMap)
        (twoVertexEmptyCone ≫ twoVertexPointMap)
        (simplicialJoinInl (⊥_ SSet.{u}) Δ[0]) (𝟙 _) (by simp))
      (simplicialUndercategoryChange
        (r := simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone ≫ twoVertexPointMap)
        (simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone)
        (𝟙 _) twoVertexPointMap (by simp)) := by
  intro hCart
  let K := (⊥_ SSet.{u})
  let L := simplicialJoin K (Δ[0] : SSet.{u})
  let k : K ⟶ L := simplicialJoinInl K (Δ[0] : SSet.{u})
  let pCone := twoVertexEmptyCone.{u}
  let f := twoVertexPointMap.{u}
  let pf : L ⟶ twoVertexComplex.{u} := pCone ≫ f
  let aMap := simplicialUndercategoryChange (r := pCone ≫ f) pCone (𝟙 L) f (Category.id_comp _)
  obtain ⟨X', B', hB', p', q', i, j, hi, hj, hp'Fib, hiEq, hjEq, hgapEq⟩ :=
    hCart.exists_replacement
  let πY : simplicialUndercategory (k ≫ pCone ≫ f) ⟶ twoVertexComplex.{u} :=
    simplicialUndercategoryProjection (k ≫ pCone ≫ f)
  have : IsIso πY :=
    isIso_simplicialUndercategoryProjection_of_isInitial (initialIsInitial (C := SSet.{u})) _
  have : InnerFibration p' :=
    ((quasicategoryIsofibrations_iff p').1
      (categoricalFibrations_le_quasicategoryIsofibrations p' hp'Fib)).1
  let p'D : X' ⟶ twoVertexComplex.{u} := p' ≫ πY
  have : InnerFibration p'D :=
    (innerFibration_iff p'D).2 (innerFibrations.comp_mem p' πY
      ((innerFibration_iff p').1 inferInstance) (innerHornInclusions.rlp.of_isIso πY))
  have hiD : i ≫ p'D = simplicialUndercategoryProjection pf := by
    dsimp only [p'D, πY, pf]
    rw [reassoc_of% hi]
    simpa only [Category.comp_id] using
      simplicialUndercategoryChange_projection (r := k ≫ pCone ≫ f) (pCone ≫ f) k
        (𝟙 twoVertexComplex.{u}) (by simp)
  let eL : (Δ[0] : SSet.{u}) ≅ L :=
    simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})
  have hJoinMap {T : SSet.{u}} (g : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ twoVertexComplex.{u})
      (hg : simplicialJoinInl (Δ[0] : SSet.{u}) T ≫ g = twoVertexPointMap.{u}) :
      simplicialJoinInl L T ≫
        (simplicialJoinBifunctor.map (eL.inv ×ₘ 𝟙 T) ≫ g) = pf := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hg]
    dsimp only [pf, pCone, f, twoVertexEmptyCone, twoVertexPointMap]
    rw [SSet.comp_const, SSet.comp_const]
  let mkUnder0 (σ : twoVertexComplex.{u} _⦋1⦌) (h0 : σ.1.obj 0 = WalkingIso.zero) :
      (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory pf :=
    (simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u})).symm
      ⟨simplicialJoinBifunctor.map (eL.inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm σ,
        hJoinMap _ (by
          rw [← Category.assoc, simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective
          apply twoVertexComplex_ext
          intro t; fin_cases t
          rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
          exact h0)⟩
  let mkUnder1 (σ : twoVertexComplex.{u} _⦋2⦌) (h0 : σ.1.obj 0 = WalkingIso.zero) :
      (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory pf :=
    (simplicialUndercategoryHomEquiv pf (Δ[1] : SSet.{u})).symm
      ⟨simplicialJoinBifunctor.map (eL.inv ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          (simplicialJoinStdIso 0 1).hom ≫ SSet.yonedaEquiv.symm σ,
        hJoinMap _ (by
          rw [← Category.assoc, simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective
          apply twoVertexComplex_ext
          intro t; fin_cases t
          rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
          exact h0)⟩
  have hmkUnder0_proj (σ : twoVertexComplex.{u} _⦋1⦌) (h0 : σ.1.obj 0 = WalkingIso.zero) :
      mkUnder0 σ h0 ≫ simplicialUndercategoryProjection pf =
        SSet.yonedaEquiv.symm (twoVertexComplex.{u}.δ (0 : Fin 2) σ) := by
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [mkUnder0]
    rw [Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      ← Category.assoc, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply twoVertexComplex_ext
    intro t; fin_cases t; rfl
  have hmkUnder1_proj (σ : twoVertexComplex.{u} _⦋2⦌) (h0 : σ.1.obj 0 = WalkingIso.zero) :
      mkUnder1 σ h0 ≫ simplicialUndercategoryProjection pf =
        SSet.yonedaEquiv.symm (twoVertexComplex.{u}.δ (0 : Fin 3) σ) := by
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [mkUnder1]
    rw [Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      ← Category.assoc, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply twoVertexComplex_ext
    intro t; fin_cases t <;> rfl
  have hmkUnder1_face (σ : twoVertexComplex.{u} _⦋2⦌) (h0 : σ.1.obj 0 = WalkingIso.zero)
      (r : Fin 2) :
      stdSimplex.δ r ≫ mkUnder1 σ h0 =
        mkUnder0 (twoVertexComplex.{u}.δ r.succ σ) (by
          change σ.1.obj (r.succ.succAbove 0) = WalkingIso.zero
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos r)]
          exact h0) := by
    apply (simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u})).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    simp only [mkUnder1, mkUnder0, Equiv.apply_symm_apply]
    rw [← cancel_mono (coherentIso.{u}.skeleton 3).ι]
    apply (coherentIso.homEquivVertices _).injective
    funext v
    rcases simplicialJoin_vertex_mem_range L (Δ[0] : SSet.{u}) v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have hl1 : simplicialJoinInl L (Δ[0] : SSet.{u}) ≫
          simplicialJoinBifunctor.map (𝟙 L ×ₘ stdSimplex.δ r) ≫
          simplicialJoinBifunctor.map (eL.inv ×ₘ 𝟙 Δ[1]) ≫
          (simplicialJoinStdIso 0 1).hom ≫ SSet.yonedaEquiv.symm σ = pf := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
        exact hJoinMap _ (by
          rw [← Category.assoc, simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective
          apply twoVertexComplex_ext
          intro t; fin_cases t
          rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
          exact h0)
      have hl2 : simplicialJoinInl L (Δ[0] : SSet.{u}) ≫
          simplicialJoinBifunctor.map (eL.inv ×ₘ 𝟙 Δ[0]) ≫
          (simplicialJoinStdIso 0 0).hom ≫
          SSet.yonedaEquiv.symm (twoVertexComplex.{u}.δ r.succ σ) = pf :=
        hJoinMap _ (by
          rw [← Category.assoc, simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective
          apply twoVertexComplex_ext
          intro t; fin_cases t
          rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
          change σ.1.obj (r.succ.succAbove 0) = WalkingIso.zero
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos r)]
          exact h0)
      have heq : simplicialJoinInl L (Δ[0] : SSet.{u}) ≫
          ((simplicialJoinBifunctor.map (𝟙 L ×ₘ stdSimplex.δ r) ≫
            simplicialJoinBifunctor.map (eL.inv ×ₘ 𝟙 Δ[1]) ≫
            (simplicialJoinStdIso 0 1).hom ≫ SSet.yonedaEquiv.symm σ) ≫
            (coherentIso.{u}.skeleton 3).ι) =
          simplicialJoinInl L (Δ[0] : SSet.{u}) ≫
          ((simplicialJoinBifunctor.map (eL.inv ×ₘ 𝟙 Δ[0]) ≫
            (simplicialJoinStdIso 0 0).hom ≫
            SSet.yonedaEquiv.symm (twoVertexComplex.{u}.δ r.succ σ)) ≫
            (coherentIso.{u}.skeleton 3).ι) := by
        rw [← Category.assoc (simplicialJoinInl L _), hl1,
            ← Category.assoc (simplicialJoinInl L _), hl2]
      exact congrFun (congrArg (coherentIso.homEquivVertices L) heq) a
    · have hr1 : simplicialJoinInr L (Δ[0] : SSet.{u}) ≫
          simplicialJoinBifunctor.map (𝟙 L ×ₘ stdSimplex.δ r) ≫
          simplicialJoinBifunctor.map (eL.inv ×ₘ 𝟙 Δ[1]) ≫
          (simplicialJoinStdIso 0 1).hom ≫ SSet.yonedaEquiv.symm σ =
          stdSimplex.δ r ≫ SSet.yonedaEquiv.symm (twoVertexComplex.{u}.δ (0 : Fin 3) σ) := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
          ← Category.assoc (simplicialJoinInr L _), simplicialJoinInr_naturality,
          Category.id_comp, ← Category.assoc (simplicialJoinInr Δ[0] _), simplicialJoinStdIso_inr]
        congr 1
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        apply twoVertexComplex_ext; intro t; fin_cases t <;> rfl
      have hr2 : simplicialJoinInr L (Δ[0] : SSet.{u}) ≫
          simplicialJoinBifunctor.map (eL.inv ×ₘ 𝟙 Δ[0]) ≫
          (simplicialJoinStdIso 0 0).hom ≫
          SSet.yonedaEquiv.symm (twoVertexComplex.{u}.δ r.succ σ) =
          stdSimplex.δ r ≫ SSet.yonedaEquiv.symm (twoVertexComplex.{u}.δ (0 : Fin 3) σ) := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
          ← Category.assoc, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply,
          yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        apply twoVertexComplex_ext
        intro t; fin_cases t; fin_cases r <;> rfl
      have heq : simplicialJoinInr L (Δ[0] : SSet.{u}) ≫
          ((simplicialJoinBifunctor.map (𝟙 L ×ₘ stdSimplex.δ r) ≫
            simplicialJoinBifunctor.map (eL.inv ×ₘ 𝟙 Δ[1]) ≫
            (simplicialJoinStdIso 0 1).hom ≫ SSet.yonedaEquiv.symm σ) ≫
            (coherentIso.{u}.skeleton 3).ι) =
          simplicialJoinInr L (Δ[0] : SSet.{u}) ≫
          ((simplicialJoinBifunctor.map (eL.inv ×ₘ 𝟙 Δ[0]) ≫
            (simplicialJoinStdIso 0 0).hom ≫
            SSet.yonedaEquiv.symm (twoVertexComplex.{u}.δ r.succ σ)) ≫
            (coherentIso.{u}.skeleton 3).ι) := by
        rw [← Category.assoc (simplicialJoinInr L _), hr1,
            ← Category.assoc (simplicialJoinInr L _), hr2]
      exact congrFun (congrArg (coherentIso.homEquivVertices (Δ[0] : SSet.{u})) heq) b
  have hmkUnder0_congr {σ₁ σ₂ : twoVertexComplex.{u} _⦋1⦌}
      {h1 : σ₁.1.obj 0 = WalkingIso.zero} {h2 : σ₂.1.obj 0 = WalkingIso.zero} (heq : σ₁ = σ₂) :
      mkUnder0 σ₁ h1 = mkUnder0 σ₂ h2 := by
    subst heq; rfl
  let s00 : twoVertexComplex.{u} _⦋1⦌ := twoVertexComplex.{u}.σ (0 : Fin 1) twoVertexZero
  let s001 : twoVertexComplex.{u} _⦋2⦌ := twoVertexComplex.{u}.σ (0 : Fin 2) twoVertexEdge01
  let s011 : twoVertexComplex.{u} _⦋2⦌ := twoVertexComplex.{u}.σ (1 : Fin 2) twoVertexEdge01
  let v0' : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory pf := mkUnder0 s00 rfl
  let v1' : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory pf := mkUnder0 twoVertexEdge01 rfl
  let eA' : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory pf := mkUnder1 s001 rfl
  let eB' : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory pf := mkUnder1 twoVertexTri010 rfl
  have heA'_d₁ : stdSimplex.δ (1 : Fin 2) ≫ eA' = v0' := by
    rw [hmkUnder1_face s001 rfl]
    exact hmkUnder0_congr (h1 := rfl) (h2 := rfl) (twoVertexComplex_ext fun t ↦ by fin_cases t <;> rfl)
  have heA'_d₀ : stdSimplex.δ (0 : Fin 2) ≫ eA' = v1' := by
    rw [hmkUnder1_face s001 rfl]
    exact hmkUnder0_congr (h1 := rfl) (h2 := rfl) (twoVertexComplex_ext fun t ↦ by fin_cases t <;> rfl)
  have heB'_d₁ : stdSimplex.δ (1 : Fin 2) ≫ eB' = v1' := by
    rw [hmkUnder1_face twoVertexTri010 rfl]
    exact hmkUnder0_congr (h1 := rfl) (h2 := rfl) (twoVertexComplex_ext fun t ↦ by fin_cases t <;> rfl)
  have heB'_d₀ : stdSimplex.δ (0 : Fin 2) ≫ eB' = v0' := by
    rw [hmkUnder1_face twoVertexTri010 rfl]
    exact hmkUnder0_congr (h1 := rfl) (h2 := rfl) (twoVertexComplex_ext fun t ↦ by fin_cases t <;> rfl)
  have heA'_proj : eA' ≫ simplicialUndercategoryProjection pf =
      SSet.yonedaEquiv.symm twoVertexEdge01 := by
    rw [hmkUnder1_proj s001 rfl]
    exact congrArg SSet.yonedaEquiv.symm (twoVertexComplex_ext fun t ↦ by
      dsimp only [s001]; fin_cases t <;> rfl)
  have heB'_proj : eB' ≫ simplicialUndercategoryProjection pf =
      SSet.yonedaEquiv.symm twoVertexEdge10 := by
    rw [hmkUnder1_proj twoVertexTri010 rfl]
    exact congrArg SSet.yonedaEquiv.symm (twoVertexComplex_ext fun t ↦ by fin_cases t <;> rfl)
  obtain ⟨β, hβ₂, hβ₀, hβp⟩ := exists_innerHorn21_lift p'D (eB' ≫ i) (eA' ≫ i)
    (SSet.yonedaEquiv.symm twoVertexTri101)
    (by rw [reassoc_of% heB'_d₀, reassoc_of% heA'_d₁])
    (by rw [Category.assoc, hiD, heB'_proj]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact twoVertexTri101_d₂.symm)
    (by rw [Category.assoc, hiD, heA'_proj]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact twoVertexTri101_d₀.symm)
  let ε : (Δ[1] : SSet.{u}) ⟶ X' := stdSimplex.δ (1 : Fin 3) ≫ β
  have hδ11_eq_δ12 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact (SimplexCategory.δ_comp_δ (i := 1) (j := 1) (by decide)).symm
  have hδ01_eq_δ00 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg stdSimplex.map (SimplexCategory.δ_comp_δ (i := 0) (j := 0) (by decide))
  have hε_src : stdSimplex.δ (1 : Fin 2) ≫ ε = v1' ≫ i := by
    dsimp only [ε]
    rw [← Category.assoc, hδ11_eq_δ12, Category.assoc, hβ₂, reassoc_of% heB'_d₁]
  have hε_tgt : stdSimplex.δ (0 : Fin 2) ≫ ε = v1' ≫ i := by
    dsimp only [ε]
    rw [← Category.assoc, hδ01_eq_δ00, Category.assoc, hβ₀, reassoc_of% heA'_d₀]
  have hε_p : ε ≫ p'D = SSet.yonedaEquiv.symm (twoVertexComplex.{u}.σ (0 : Fin 1) twoVertexOne) := by
    dsimp only [ε]
    rw [Category.assoc, hβp]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact twoVertexTri101_d₁
  obtain ⟨γ₁, hγ₂, hγ₀, hγp⟩ := exists_innerHorn21_lift p'D (eA' ≫ i) ε
    (SSet.yonedaEquiv.symm s011)
    (by rw [reassoc_of% heA'_d₀, hε_src])
    (by rw [Category.assoc, hiD, heA'_proj]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        apply twoVertexComplex_ext; intro t; fin_cases t <;> rfl)
    (by rw [hε_p]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        apply twoVertexComplex_ext; intro t; fin_cases t <;> rfl)
  let a'₁ : (Δ[1] : SSet.{u}) ⟶ X' := stdSimplex.δ (1 : Fin 3) ≫ γ₁
  have ha'₁_src : stdSimplex.δ (1 : Fin 2) ≫ a'₁ = v0' ≫ i := by
    dsimp only [a'₁]
    rw [← Category.assoc, hδ11_eq_δ12, Category.assoc, hγ₂, reassoc_of% heA'_d₁]
  have ha'₁_tgt : stdSimplex.δ (0 : Fin 2) ≫ a'₁ = v1' ≫ i := by
    dsimp only [a'₁]
    rw [← Category.assoc, hδ01_eq_δ00, Category.assoc, hγ₀, hε_tgt]
  have ha'₁_p : a'₁ ≫ p'D = SSet.yonedaEquiv.symm twoVertexEdge01 := by
    dsimp only [a'₁]
    rw [Category.assoc, hγp]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply twoVertexComplex_ext; intro t; fin_cases t <;> rfl
  obtain ⟨α₁, hα₂, hα₀, hαp⟩ := exists_innerHorn21_lift p'D a'₁ (eB' ≫ i)
    (SSet.yonedaEquiv.symm twoVertexTri010)
    (by rw [ha'₁_tgt, reassoc_of% heB'_d₁])
    (by rw [ha'₁_p]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact twoVertexTri010_d₂.symm)
    (by rw [Category.assoc, hiD, heB'_proj]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact twoVertexTri010_d₀.symm)
  let δ : (Δ[1] : SSet.{u}) ⟶ X' := stdSimplex.δ (1 : Fin 3) ≫ α₁
  have hδ_src : stdSimplex.δ (1 : Fin 2) ≫ δ = v0' ≫ i := by
    dsimp only [δ]
    rw [← Category.assoc, hδ11_eq_δ12, Category.assoc, hα₂, ha'₁_src]
  have hδ_tgt : stdSimplex.δ (0 : Fin 2) ≫ δ = v0' ≫ i := by
    dsimp only [δ]
    rw [← Category.assoc, hδ01_eq_δ00, Category.assoc, hα₀, reassoc_of% heB'_d₀]
  have hδ_p : δ ≫ p'D = SSet.yonedaEquiv.symm s00 := by
    dsimp only [δ]
    rw [Category.assoc, hαp]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact twoVertexTri010_d₁
  let ptP : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory pCone :=
    (simplicialUndercategoryHomEquiv pCone (Δ[0] : SSet.{u})).symm
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hptP_a : ptP ≫ aMap = v0' := by
    apply (simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u})).injective
    apply Subtype.ext
    have h1 : (simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u}) (ptP ≫ aMap)).val =
        SSet.const twoVertexZero.{u} := by
      dsimp only [aMap]
      rw [simplicialUndercategoryHomEquiv_change]
      dsimp only [ptP]
      rw [Equiv.apply_symm_apply]
      dsimp only [f, twoVertexPointMap]
      exact SSet.comp_const _ _
    have h2 : (simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u}) v0').val =
        SSet.const twoVertexZero.{u} := by
      rw [← cancel_mono (coherentIso.{u}.skeleton 3).ι]
      apply (coherentIso.homEquivVertices _).injective
      funext w
      rcases simplicialJoin_vertex_mem_range L (Δ[0] : SSet.{u}) w with ⟨uL, rfl⟩ | ⟨uR, rfl⟩
      · have hL := (simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u}) v0').property
        have hL' : simplicialJoinInl L (Δ[0] : SSet.{u}) ≫
            ((simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u}) v0').val ≫
              (coherentIso.{u}.skeleton 3).ι) =
            simplicialJoinInl L (Δ[0] : SSet.{u}) ≫
              (SSet.const twoVertexZero.{u} ≫ (coherentIso.{u}.skeleton 3).ι) := by
          rw [← Category.assoc, hL, ← Category.assoc, SSet.comp_const]
          dsimp only [pf, f, twoVertexPointMap]; rw [SSet.comp_const]
        exact congrFun (congrArg (coherentIso.homEquivVertices L) hL') uL
      · have hR : simplicialJoinInr L (Δ[0] : SSet.{u}) ≫
            (simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u}) v0').val =
            SSet.const twoVertexZero.{u} := by
          rw [← simplicialUndercategoryProjection_homEquiv, hmkUnder0_proj s00 rfl]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
          exact twoVertexComplex_ext fun t ↦ by dsimp only [s00]; fin_cases t; rfl
        have hR' : simplicialJoinInr L (Δ[0] : SSet.{u}) ≫
            ((simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u}) v0').val ≫
              (coherentIso.{u}.skeleton 3).ι) =
            simplicialJoinInr L (Δ[0] : SSet.{u}) ≫
              (SSet.const twoVertexZero.{u} ≫ (coherentIso.{u}.skeleton 3).ι) := by
          rw [← Category.assoc, hR, ← Category.assoc, SSet.comp_const]
        exact congrFun (congrArg (coherentIso.homEquivVertices (Δ[0] : SSet.{u})) hR') uR
    rw [h1, h2]
  let wPB : (Δ[0] : SSet.{u}) ⟶ pullback p' q' := ptP ≫ joyalPullbackGap ⟨hCart.w⟩ i j hi hj
  have hwPB_fst : wPB ≫ pullback.fst p' q' = v0' ≫ i := by
    dsimp only [wPB]; rw [Category.assoc, joyalPullbackGap_fst, reassoc_of% hptP_a]
  let b0 : (Δ[0] : SSet.{u}) ⟶ B' := wPB ≫ pullback.snd p' q'
  have hδ_compat : δ ≫ p' = (stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ b0) ≫ q' := by
    rw [← cancel_mono πY]
    change δ ≫ p'D = _
    rw [hδ_p, Category.assoc, Category.assoc]
    have hb0_q : b0 ≫ q' ≫ πY = twoVertexPointMap.{u} := by
      dsimp only [b0]
      rw [← Category.assoc, Category.assoc wPB, ← pullback.condition,
        ← Category.assoc wPB (pullback.fst p' q') p', hwPB_fst, Category.assoc, Category.assoc]
      change v0' ≫ i ≫ p'D = _
      rw [hiD, hmkUnder0_proj s00 rfl]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact twoVertexComplex_ext fun t ↦ by dsimp only [s00]; fin_cases t; rfl
    rw [hb0_q]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact twoVertexComplex_ext fun t ↦ by dsimp only [s00]; fin_cases t <;> rfl
  let δPB : (Δ[1] : SSet.{u}) ⟶ pullback p' q' :=
    pullback.lift δ (stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ b0) hδ_compat
  have hδ1_σ0 : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) :
      (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hδ0_σ0 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) :
      (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hδPB_src : stdSimplex.δ (1 : Fin 2) ≫ δPB = wPB := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hδ_src, hwPB_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hδ1_σ0, Category.id_comp]
  have hδPB_tgt : stdSimplex.δ (0 : Fin 2) ≫ δPB = wPB := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hδ_tgt, hwPB_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hδ0_σ0, Category.id_comp]
  have : InnerFibration (pullback.snd p' q') :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (IsPullback.of_hasPullback p' q') ((innerFibration_iff p').1 inferInstance))
  have : (pullback p' q').Quasicategory := quasicategory_of_innerFibration (pullback.snd p' q')
  have hTermCatFib : categoricalFibrations (terminal.from (pullback p' q')) := by
    have : InnerFibration (𝟙 (⊤_ SSet.{u})) :=
      (innerFibration_iff _).2 (innerHornInclusions.rlp.of_isIso _)
    have : (⊤_ SSet.{u}).Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 (⊤_ SSet.{u})) terminalIsTerminal).2 inferInstance
    exact categoricalFibrations_of_quasicategoryIsofibrations
      (quasicategoryIsofibrations_terminal_from (pullback p' q'))
  have hTermCatEq : categoricalEquivalences (terminal.from (pullback p' q')) := by
    have : IsIso (terminal.from (simplicialUndercategory pCone)) := by
      have hCp : IsTerminal (simplicialUndercategory pCone) := by
        refine IsTerminal.ofUniqueHom
          (fun T ↦ (simplicialUndercategoryHomEquiv pCone T).symm
            ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
          fun T z ↦ ?_
        apply (simplicialUndercategoryHomEquiv pCone T).injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
      exact isIso_of_isTerminal hCp terminalIsTerminal _
    refine categoricalEquivalences.of_precomp (joyalPullbackGap ⟨hCart.w⟩ i j hi hj)
      (terminal.from (pullback p' q')) hgapEq ?_
    rw [terminal.comp_from]
    exact categoricalEquivalences.of_isIso _
  have hPB_rlp : (monomorphisms SSet.{u}).rlp (terminal.from (pullback p' q')) := by
    rw [← categoricalFibrations_inf_categoricalEquivalences]
    exact ⟨hTermCatFib, hTermCatEq⟩
  obtain ⟨θPB, hθPB₀, hθPB₁, hθPB₂⟩ := exists_loop_filler_of_rlp_terminal hPB_rlp wPB δPB
    hδPB_src hδPB_tgt
  let θ : (Δ[2] : SSet.{u}) ⟶ X' := θPB ≫ pullback.fst p' q'
  have hθ₀ : stdSimplex.δ (0 : Fin 3) ≫ θ =
      stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ (v0' ≫ i) := by
    dsimp only [θ]; rw [← Category.assoc, hθPB₀, Category.assoc, hwPB_fst]
  have hθ₁ : stdSimplex.δ (1 : Fin 3) ≫ θ = δ := by
    dsimp only [θ]; rw [← Category.assoc, hθPB₁, pullback.lift_fst]
  have hθ₂ : stdSimplex.δ (2 : Fin 3) ≫ θ =
      stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ (v0' ≫ i) := by
    dsimp only [θ]; rw [← Category.assoc, hθPB₂, Category.assoc, hwPB_fst]
  have hθ_obj0 : (SSet.yonedaEquiv (θ ≫ p'D)).1.obj 0 = WalkingIso.zero := by
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ θ ≫ p'D = twoVertexPointMap.{u} := by
      rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)), hθ₂, Category.assoc,
        ← Category.assoc (stdSimplex.δ (1 : Fin 2)), hδ1_σ0, Category.id_comp,
        Category.assoc, hiD, hmkUnder0_proj s00 rfl]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact twoVertexComplex_ext fun t ↦ by dsimp only [s00]; fin_cases t; rfl
    have h0' := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ twoVertexComplex.{u} ↦
      (SSet.yonedaEquiv m).1.obj 0) h0
    have hlhs : (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ θ ≫ p'D)).1.obj 0 =
        (SSet.yonedaEquiv (θ ≫ p'D)).1.obj 0 := by
      rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]; rfl
    rw [← hlhs, h0']; rfl
  have hpre_eq : i ≫ (p'D ≫ twoVertexCocycleMap.{u}) = i ≫ SSet.const kz2Zero.{u} := by
    rw [← Category.assoc, hiD, undercategory_proj_comp_cocycleMap_eq_const]
    exact (SSet.comp_const _ _).symm
  have hiso_eq : functionSpaceIsoClass (p'D ≫ twoVertexCocycleMap.{u}) =
      functionSpaceIsoClass (SSet.const kz2Zero.{u} : X' ⟶ kz2.{u}) := by
    apply (hiEq kz2.{u}).1
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, hpre_eq]
  obtain ⟨Hcoh, hHcoh₀, hHcoh₁⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq hiso_eq
  let fwd : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let H1 : X' ⊗ (Δ[1] : SSet.{u}) ⟶ kz2.{u} := (X' ◁ fwd) ≫ Hcoh
  have hH1₀ : lift (𝟙 X') (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ H1 =
      p'D ≫ twoVertexCocycleMap.{u} := by
    dsimp only [H1]
    rw [← Category.assoc]
    have hfac : lift (𝟙 X') (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ (X' ◁ fwd) =
        lift (𝟙 X') (SSet.const coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
          SSet.const_comp]
        congr 1
    rw [hfac, hHcoh₀]
  have hH1₁ : lift (𝟙 X') (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H1 =
      SSet.const kz2Zero.{u} := by
    dsimp only [H1]
    rw [← Category.assoc]
    have hfac : lift (𝟙 X') (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ (X' ◁ fwd) =
        lift (𝟙 X') (SSet.const coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
          SSet.const_comp]
        congr 1
    rw [hfac, hHcoh₁]
  obtain ⟨h, hdegen, hcob⟩ := exists_coboundary_of_homotopy_kz2 H1 hH1₀ hH1₁
  have heval_ind (σ : (Δ[2] : SSet.{u}) ⟶ X') :
      kz2Eval (SSet.yonedaEquiv (σ ≫ p'D ≫ twoVertexCocycleMap.{u})) (𝟙 ⦋2⦌) =
        indicator101 (SSet.yonedaEquiv (σ ≫ p'D)) := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    change indicator101 (twoVertexComplex.{u}.map (𝟙 ⦋2⦌).op (SSet.yonedaEquiv (σ ≫ p'D))) = _
    rw [op_id]
    exact congrArg indicator101
      (ConcreteCategory.congr_hom (twoVertexComplex.{u}.map_id (op ⦋2⦌)) _)
  have eqβ := hcob β; rw [heval_ind, hβp, Equiv.apply_symm_apply, indicator101_tri101, hβ₀, hβ₂] at eqβ
  have eqγ := hcob γ₁; rw [heval_ind, hγp, Equiv.apply_symm_apply,
    indicator101_of_adj_eq (Or.inr rfl), hγ₀, hγ₂] at eqγ
  have eqα := hcob α₁; rw [heval_ind, hαp, Equiv.apply_symm_apply, indicator101_tri010, hα₀, hα₂] at eqα
  have eqθ := hcob θ; rw [heval_ind, indicator101_of_obj0_zero hθ_obj0,
    hθ₀, hθ₁, hθ₂, hdegen] at eqθ
  change true = xor (xor (h (eA' ≫ i)) (h ε)) (h (eB' ≫ i)) at eqβ
  change false = xor (xor (h ε) (h a'₁)) (h (eA' ≫ i)) at eqγ
  change false = xor (xor (h (eB' ≫ i)) (h δ)) (h a'₁) at eqα
  change false = xor (xor false (h δ)) false at eqθ
  revert eqβ eqγ eqα eqθ
  generalize h (eA' ≫ i) = xA
  generalize h (eB' ≫ i) = xB
  generalize h ε = xE
  generalize h a'₁ = xA1
  generalize h δ = xD
  cases xA <;> cases xB <;> cases xE <;> cases xA1 <;> cases xD <;> decide

/-- `twoVertexComplex` is not a quasicategory. This follows immediately from
`isPRelativeColimitDiagram_twoVertex`, `not_isJoyalHomotopyCartesian_twoVertex`, and
`isPRelativeColimitDiagram_iff_isJoyalHomotopyCartesian`. -/
theorem not_quasicategory_twoVertexComplex : ¬ twoVertexComplex.{u}.Quasicategory := by
  intro hQ
  let : twoVertexComplex.{u}.Quasicategory := hQ
  exact not_isJoyalHomotopyCartesian_twoVertex.{u}
    ((isPRelativeColimitDiagram_iff_isJoyalHomotopyCartesian
      twoVertexPointMap.{u} twoVertexEmptyCone.{u}).1 isPRelativeColimitDiagram_twoVertex.{u})

/-! ### Arbitrary-base refutation via the #3120 equivalence-lifting argument -/

private abbrev TwoObjRetract : Type u := ULift.{u} Bool

private def twoObjRetractVal (b : Bool) : Type := if b then Bool else Unit

private instance : SmallCategory TwoObjRetract.{u} where
  Hom x y := ULift.{u} (twoObjRetractVal x.down → twoObjRetractVal y.down)
  id _ := ⟨id⟩
  comp f g := ⟨g.down ∘ f.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private lemma not_iso_twoObjRetract :
    ¬ Nonempty ((ULift.up false : TwoObjRetract.{u}) ≅ ULift.up true) := by
  rintro ⟨e⟩
  have h1 : e.hom.down (e.inv.down true) = true :=
    congrFun (congrArg ULift.down e.inv_hom_id) true
  have h2 : e.hom.down (e.inv.down false) = false :=
    congrFun (congrArg ULift.down e.inv_hom_id) false
  have hu : e.inv.down true = e.inv.down false := rfl
  rw [hu, h2] at h1
  exact Bool.false_ne_true h1

private def twoObjRetractHom (a b : Bool) :
    (ULift.up a : TwoObjRetract.{u}) ⟶ ULift.up b :=
  match a, b with
  | false, false => ⟨fun _ ↦ ()⟩
  | false, true  => ⟨fun _ ↦ true⟩
  | true,  false => ⟨fun _ ↦ ()⟩
  | true,  true  => ⟨id⟩

private lemma twoObjRetractHom_eq_of_eq {a1 b1 a2 b2 : Bool} (ha : a1 = a2) (hb : b1 = b2)
    (p1 : (ULift.up a1 : TwoObjRetract.{u}) = ULift.up a2)
    (p2 : (ULift.up b2 : TwoObjRetract.{u}) = ULift.up b1) :
    twoObjRetractHom a1 b1 = eqToHom p1 ≫ twoObjRetractHom a2 b2 ≫ eqToHom p2 := by
  subst ha; subst hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma undercategory_proj_no_101 {m : SimplexCategory}
    (x : (simplicialUndercategory (twoVertexEmptyCone.{u} ≫ twoVertexPointMap.{u})).obj (op m))
    {a b c : Fin (m.len + 1)} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : WalkingIso.equivBool
      (((simplicialUndercategoryProjection (twoVertexEmptyCone.{u} ≫ twoVertexPointMap.{u})).app
        (op m) x).1.obj a) = true)
    (hb : WalkingIso.equivBool
      (((simplicialUndercategoryProjection (twoVertexEmptyCone.{u} ≫ twoVertexPointMap.{u})).app
        (op m) x).1.obj b) = false)
    (hc : WalkingIso.equivBool
      (((simplicialUndercategoryProjection (twoVertexEmptyCone.{u} ≫ twoVertexPointMap.{u})).app
        (op m) x).1.obj c) = true) : False := by
  let pf := twoVertexEmptyCone.{u} ≫ twoVertexPointMap.{u}
  let y := (simplicialUndercategoryProjection pf).app (op m) x
  let φ : ⦋2⦌ ⟶ m := SimplexCategory.Hom.mk ⟨fun t ↦
    match t with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c, by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact hab
      · exact le_trans hab hbc
      · exact absurd hij (by decide)
      · exact le_rfl
      · exact hbc
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact le_rfl⟩
  have hzero := ConcreteCategory.congr_hom
    (congrArg (fun f : simplicialUndercategory pf ⟶ kz2.{u} ↦ f.app (op m))
      undercategory_proj_comp_cocycleMap_eq_const.{u}) x
  have hval := congrArg (fun z : kz2.{u}.obj (op m) ↦ kz2Eval z φ) hzero
  have hrhs : kz2Eval ((SSet.const kz2Zero.{u}).app (op m) x) φ = false := rfl
  have hlhs : kz2Eval (twoVertexCocycleMap.{u}.app (op m) y) φ =
      indicator101 (twoVertexComplex.{u}.map φ.op y) := rfl
  have heq101 : twoVertexComplex.{u}.map φ.op y = twoVertexTri101.{u} := by
    apply twoVertexComplex_ext
    intro t
    fin_cases t
    · exact WalkingIso.equivBool.injective ha
    · exact WalkingIso.equivBool.injective hb
    · exact WalkingIso.equivBool.injective hc
  change kz2Eval (twoVertexCocycleMap.{u}.app (op m) y) φ =
    kz2Eval ((SSet.const kz2Zero.{u}).app (op m) x) φ at hval
  rw [hlhs, heq101, indicator101_tri101, hrhs] at hval
  exact Bool.noConfusion hval

/-- Map from the undercategory `D_{0/}` to the nerve of the 2-object retract category
`TwoObjRetract`, sending vertex `0` to `false` and vertex `1` to `true`. Functoriality uses
`undercategory_proj_no_101` to exclude `(1, 0, 1)` triples in `D_{0/}`. -/
private def twoVertexUndercategoryToRetract :
    simplicialUndercategory (twoVertexEmptyCone.{u} ≫ twoVertexPointMap.{u}) ⟶
      nerve TwoObjRetract.{u} where
  app m := TypeCat.ofHom fun x ↦
    let y := (simplicialUndercategoryProjection
      (twoVertexEmptyCone.{u} ≫ twoVertexPointMap.{u})).app m x
    { obj := fun k ↦ ULift.up (WalkingIso.equivBool (y.1.obj k))
      map := fun {a b} _ ↦ twoObjRetractHom
        (WalkingIso.equivBool (y.1.obj a)) (WalkingIso.equivBool (y.1.obj b))
      map_id := fun a ↦ by
        cases WalkingIso.equivBool (y.1.obj a) <;> rfl
      map_comp := fun {a b c} hab hbc ↦ by
        have hab' : a ≤ b := leOfHom hab
        have hbc' : b ≤ c := leOfHom hbc
        cases ha : WalkingIso.equivBool (y.1.obj a) <;>
          cases hb : WalkingIso.equivBool (y.1.obj b) <;>
          cases hc : WalkingIso.equivBool (y.1.obj c)
        all_goals first | rfl |
          exact False.elim (undercategory_proj_no_101 x hab' hbc' ha hb hc) }
  naturality m n φ := by
    ext x
    have hnat := ConcreteCategory.congr_hom
      ((simplicialUndercategoryProjection
        (twoVertexEmptyCone.{u} ≫ twoVertexPointMap.{u})).naturality φ) x
    have hy : ((simplicialUndercategoryProjection
        (twoVertexEmptyCone.{u} ≫ twoVertexPointMap.{u})).app n
        ((simplicialUndercategory
          (twoVertexEmptyCone.{u} ≫ twoVertexPointMap.{u})).map φ x)) =
        twoVertexComplex.{u}.map φ
          ((simplicialUndercategoryProjection
            (twoVertexEmptyCone.{u} ≫ twoVertexPointMap.{u})).app m x) := hnat
    refine ComposableArrows.ext (fun k ↦ ?_) (fun i hi ↦ ?_)
    · change ULift.up (WalkingIso.equivBool
        (((simplicialUndercategoryProjection _).app n
          ((simplicialUndercategory _).map φ x)).1.obj k)) =
        ULift.up (WalkingIso.equivBool
          (((simplicialUndercategoryProjection _).app m x).1.obj (φ.unop.toOrderHom k)))
      rw [hy]; rfl
    · refine twoObjRetractHom_eq_of_eq ?_ ?_ _ _
      · change WalkingIso.equivBool (((simplicialUndercategoryProjection _).app n
            ((simplicialUndercategory _).map φ x)).1.obj ⟨i, _⟩) = _
        rw [hy]; rfl
      · change WalkingIso.equivBool (((simplicialUndercategoryProjection _).app n
            ((simplicialUndercategory _).map φ x)).1.obj ⟨i + 1, _⟩) = _
        rw [hy]; rfl

/-- **HTT Remark 4.3.1.2 (hub #3120), arbitrary-base counterexample.**
Even when the base `D_{∅/} ≅ twoVertexComplex` is allowed to be replaced by a quasicategory
`Y'` via a weak categorical equivalence `k : D_{∅/} ⟶ Y'` (`IsJoyalHomotopyCartesianOver`),
the square of undercategories for the two-vertex point inclusion `twoVertexPointMap` and empty
cone `twoVertexEmptyCone` is not Joyal homotopy Cartesian.

This formalizes the #3120 argument: `twoVertexEdge10` maps to an equivalence edge in `Y'`, so
the categorical fibration `p' : X' ⟶ Y'` lifts it from `i(v1')` to an equivalence edge
`i(v1') ≃ z` over `k(0)`; contractibility of `pullback p' q'` makes `i(v0') ≅ z ≅ i(v1')` in
`X'.HomotopyCategory`, contradicting `twoVertexUndercategoryToRetract` into `nerve TwoObjRetract`. -/
theorem not_isJoyalHomotopyCartesianOver_twoVertex :
    ¬ IsJoyalHomotopyCartesianOver
      (simplicialUndercategoryChange (r := twoVertexEmptyCone ≫ twoVertexPointMap)
        twoVertexEmptyCone (𝟙 _) twoVertexPointMap (by simp))
      (simplicialUndercategoryChange (r := simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone)
        twoVertexEmptyCone (simplicialJoinInl (⊥_ SSet.{u}) Δ[0]) (𝟙 _) (by simp))
      (simplicialUndercategoryChange
        (r := simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone ≫ twoVertexPointMap)
        (twoVertexEmptyCone ≫ twoVertexPointMap)
        (simplicialJoinInl (⊥_ SSet.{u}) Δ[0]) (𝟙 _) (by simp))
      (simplicialUndercategoryChange
        (r := simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone ≫ twoVertexPointMap)
        (simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone)
        (𝟙 _) twoVertexPointMap (by simp)) := by
  intro hCart
  let K := (⊥_ SSet.{u})
  let L := simplicialJoin K (Δ[0] : SSet.{u})
  let kL : K ⟶ L := simplicialJoinInl K (Δ[0] : SSet.{u})
  let pCone := twoVertexEmptyCone.{u}
  let f := twoVertexPointMap.{u}
  let pf : L ⟶ twoVertexComplex.{u} := pCone ≫ f
  let aMap := simplicialUndercategoryChange (r := pCone ≫ f) pCone (𝟙 L) f (Category.id_comp _)
  obtain ⟨X', B', Y', hY', p', q', k, i, j, hi, hj, hp'Fib, hq'Fib, hkEq, hiEq, hjEq, hgapEq⟩ :=
    hCart.exists_replacement
  let πY : simplicialUndercategory (kL ≫ pCone ≫ f) ⟶ twoVertexComplex.{u} :=
    simplicialUndercategoryProjection (kL ≫ pCone ≫ f)
  have : IsIso πY :=
    isIso_simplicialUndercategoryProjection_of_isInitial (initialIsInitial (C := SSet.{u})) _
  let kD : twoVertexComplex.{u} ⟶ Y' := inv πY ≫ k
  have hp'QFib : quasicategoryIsofibrations p' :=
    categoricalFibrations_le_quasicategoryIsofibrations p' hp'Fib
  have hq'QFib : quasicategoryIsofibrations q' :=
    categoricalFibrations_le_quasicategoryIsofibrations q' hq'Fib
  obtain ⟨hp'Inner, hp'Lift⟩ :=
    (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges
      p').1 hp'QFib
  let : InnerFibration p' := hp'Inner
  let : InnerFibration q' := ((quasicategoryIsofibrations_iff q').1 hq'QFib).1
  let : X'.Quasicategory := quasicategory_of_innerFibration p'
  let : B'.Quasicategory := quasicategory_of_innerFibration q'
  have : InnerFibration (pullback.snd p' q') :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (IsPullback.of_hasPullback p' q') ((innerFibration_iff p').1 inferInstance))
  let : (pullback p' q').Quasicategory := quasicategory_of_innerFibration (pullback.snd p' q')
  have hπY_comp : simplicialUndercategoryChange (r := kL ≫ pCone ≫ f) (pCone ≫ f) kL (𝟙 _)
      (by simp) ≫ πY = simplicialUndercategoryProjection pf := by
    simpa only [Category.comp_id] using
      simplicialUndercategoryChange_projection (r := kL ≫ pCone ≫ f) (pCone ≫ f) kL (𝟙 _) (by simp)
  have hiD : i ≫ p' = simplicialUndercategoryProjection pf ≫ kD := by
    dsimp only [kD]
    rw [hi, ← hπY_comp, Category.assoc, IsIso.hom_inv_id_assoc]
  -- Construct the vertices `v0'` (`0 → 0`) and `v1'` (`0 → 1`) in `D_{0/}` and `ptP` in `C_{p/}`.
  let eL : (Δ[0] : SSet.{u}) ≅ L :=
    simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})
  have hJoinMap {T : SSet.{u}} (g : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ twoVertexComplex.{u})
      (hg : simplicialJoinInl (Δ[0] : SSet.{u}) T ≫ g = twoVertexPointMap.{u}) :
      simplicialJoinInl L T ≫ simplicialJoinBifunctor.map (eL.inv ×ₘ 𝟙 T) ≫ g = pf := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hg]
    have hL : eL.inv = pCone := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hL]
  let mkUnder0 (σ : twoVertexComplex.{u} _⦋1⦌) (h0 : σ.1.obj 0 = WalkingIso.zero) :
      (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory pf :=
    (simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u})).symm
      ⟨simplicialJoinBifunctor.map (eL.inv ×ₘ 𝟙 Δ[0]) ≫ (simplicialJoinStdIso 0 0).hom ≫
        SSet.yonedaEquiv.symm σ,
        hJoinMap ((simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm σ) (by
          rw [← Category.assoc, simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
          exact twoVertexComplex_ext fun t ↦ by fin_cases t; exact h0)⟩
  have hmkUnder0_proj (σ : twoVertexComplex.{u} _⦋1⦌) (h0 : σ.1.obj 0 = WalkingIso.zero) :
      mkUnder0 σ h0 ≫ simplicialUndercategoryProjection pf =
        SSet.yonedaEquiv.symm (twoVertexComplex.{u}.δ (0 : Fin 2) σ) := by
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [mkUnder0]
    rw [Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      ← Category.assoc, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact twoVertexComplex_ext fun t ↦ by fin_cases t; rfl
  let s00 : twoVertexComplex.{u} _⦋1⦌ := twoVertexComplex.{u}.σ (0 : Fin 1) twoVertexZero
  let v0' : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory pf := mkUnder0 s00 rfl
  let v1' : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory pf := mkUnder0 twoVertexEdge01 rfl
  let ptP : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory pCone :=
    (simplicialUndercategoryHomEquiv pCone (Δ[0] : SSet.{u})).symm
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hCpTerm : IsTerminal (simplicialUndercategory pCone) := by
    refine IsTerminal.ofUniqueHom
      (fun T ↦ (simplicialUndercategoryHomEquiv pCone T).symm
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
      fun T z ↦ ?_
    apply (simplicialUndercategoryHomEquiv pCone T).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have : (simplicialUndercategory pCone).Quasicategory := by
    have : InnerFibration (𝟙 (simplicialUndercategory pCone)) :=
      (innerFibration_iff _).2 (innerHornInclusions.rlp.of_isIso _)
    exact (quasicategory_iff_of_isTerminal (𝟙 _) hCpTerm).2 inferInstance
  have hptP_a : ptP ≫ aMap = v0' := by
    apply (simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u})).injective
    apply Subtype.ext
    have h1 : (simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u}) (ptP ≫ aMap)).val =
        SSet.const twoVertexZero.{u} := by
      dsimp only [aMap]
      rw [simplicialUndercategoryHomEquiv_change]
      dsimp only [ptP]
      rw [Equiv.apply_symm_apply]
      dsimp only [f, twoVertexPointMap]
      exact SSet.comp_const _ _
    have h2 : (simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u}) v0').val =
        SSet.const twoVertexZero.{u} := by
      rw [← cancel_mono (coherentIso.{u}.skeleton 3).ι]
      apply (coherentIso.homEquivVertices _).injective
      funext w
      rcases simplicialJoin_vertex_mem_range L (Δ[0] : SSet.{u}) w with ⟨uL, rfl⟩ | ⟨uR, rfl⟩
      · have hL := (simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u}) v0').property
        have hL' : simplicialJoinInl L (Δ[0] : SSet.{u}) ≫
            ((simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u}) v0').val ≫
              (coherentIso.{u}.skeleton 3).ι) =
            simplicialJoinInl L (Δ[0] : SSet.{u}) ≫
              (SSet.const twoVertexZero.{u} ≫ (coherentIso.{u}.skeleton 3).ι) := by
          rw [← Category.assoc, hL, ← Category.assoc, SSet.comp_const]
          dsimp only [pf, f, twoVertexPointMap]; rw [SSet.comp_const]
        exact congrFun (congrArg (coherentIso.homEquivVertices L) hL') uL
      · have hR : simplicialJoinInr L (Δ[0] : SSet.{u}) ≫
            (simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u}) v0').val =
            SSet.const twoVertexZero.{u} := by
          rw [← simplicialUndercategoryProjection_homEquiv, hmkUnder0_proj s00 rfl]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
          exact twoVertexComplex_ext fun t ↦ by dsimp only [s00]; fin_cases t; rfl
        have hR' : simplicialJoinInr L (Δ[0] : SSet.{u}) ≫
            ((simplicialUndercategoryHomEquiv pf (Δ[0] : SSet.{u}) v0').val ≫
              (coherentIso.{u}.skeleton 3).ι) =
            simplicialJoinInr L (Δ[0] : SSet.{u}) ≫
              (SSet.const twoVertexZero.{u} ≫ (coherentIso.{u}.skeleton 3).ι) := by
          rw [← Category.assoc, hR, ← Category.assoc, SSet.comp_const]
        exact congrFun (congrArg (coherentIso.homEquivVertices (Δ[0] : SSet.{u})) hR') uR
    rw [h1, h2]
  -- Lift the equivalence edge `twoVertexEdge10 ≫ kD` in `Y'` along `p'` from `v1' ≫ i`.
  let e10 : (Δ[1] : SSet.{u}) ⟶ Y' := SSet.yonedaEquiv.symm twoVertexEdge10.{u} ≫ kD
  have he10_src : (v1' ≫ i) ≫ p' = stdSimplex.δ (1 : Fin 2) ≫ e10 := by
    rw [Category.assoc, hiD, ← Category.assoc, hmkUnder0_proj twoVertexEdge01 rfl]
    dsimp only [e10]
    rw [← Category.assoc (stdSimplex.δ (1 : Fin 2))]
    apply congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ twoVertexComplex.{u} ↦ m ≫ kD)
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact twoVertexComplex_ext fun t ↦ by fin_cases t; rfl
  have he10_inv : Nonempty (Edge.mk' (SSet.yonedaEquiv e10)).InvStruct := by
    have heq : SSet.yonedaEquiv e10 = kD.app (op ⦋1⦌) twoVertexEdge10.{u} := by
      dsimp only [e10]; rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [heq]
    have hnat_d (m : ℕ) (r : Fin (m + 2)) (s : twoVertexComplex.{u} _⦋m + 1⦌) :
        Y'.δ r (kD.app (op ⦋m + 1⦌) s) = kD.app (op ⦋m⦌) (twoVertexComplex.{u}.δ r s) :=
      (ConcreteCategory.congr_hom (kD.naturality (SimplexCategory.δ r).op) s).symm
    have hnat_s (s : twoVertexComplex.{u} _⦋0⦌) :
        Y'.σ (0 : Fin 1) (kD.app (op ⦋0⦌) s) = kD.app (op ⦋1⦌) (twoVertexComplex.{u}.σ 0 s) :=
      (ConcreteCategory.congr_hom (kD.naturality (SimplexCategory.σ (0 : Fin 1)).op) s).symm
    refine ⟨{
      inv := Edge.mk (kD.app (op ⦋1⦌) twoVertexEdge01.{u})
        (by rw [hnat_d 0 1, hnat_d 0 0, twoVertexEdge01_d₁, twoVertexEdge10_d₀])
        (by rw [hnat_d 0 0, hnat_d 0 1, twoVertexEdge01_d₀, twoVertexEdge10_d₁])
      homInvId :=
        { simplex := kD.app (op ⦋2⦌) twoVertexTri101.{u}
          d₂ := by change Y'.δ 2 _ = _; rw [hnat_d 1 2, twoVertexTri101_d₂]; rfl
          d₀ := by change Y'.δ 0 _ = _; rw [hnat_d 1 0, twoVertexTri101_d₀]; rfl
          d₁ := by
            change Y'.δ 1 _ = Y'.σ 0 _
            rw [hnat_d 1 1, twoVertexTri101_d₁, hnat_d 0 1, twoVertexEdge10_d₁, hnat_s] }
      invHomId :=
        { simplex := kD.app (op ⦋2⦌) twoVertexTri010.{u}
          d₂ := by change Y'.δ 2 _ = _; rw [hnat_d 1 2, twoVertexTri010_d₂]; rfl
          d₀ := by change Y'.δ 0 _ = _; rw [hnat_d 1 0, twoVertexTri010_d₀]; rfl
          d₁ := by
            change Y'.δ 1 _ = Y'.σ 0 _
            rw [hnat_d 1 1, twoVertexTri010_d₁, hnat_d 0 0, twoVertexEdge10_d₀, hnat_s] } }⟩
  obtain ⟨l, hl_src, hl_p, ⟨hlInv⟩⟩ := hp'Lift (v1' ≫ i) e10 he10_src he10_inv
  -- Endpoint `z = d₀ l` lies over `kD(0) = b0 ≫ q'`, giving a vertex `zPB` in `pullback p' q'`.
  let gap := joyalPullbackGapOver ⟨hCart.w⟩ k i j hi hj
  let wPB : (Δ[0] : SSet.{u}) ⟶ pullback p' q' := ptP ≫ gap
  have hwPB_fst : wPB ≫ pullback.fst p' q' = v0' ≫ i := by
    dsimp only [wPB, gap]; rw [Category.assoc, joyalPullbackGapOver_fst, reassoc_of% hptP_a]
  let b0 : (Δ[0] : SSet.{u}) ⟶ B' := wPB ≫ pullback.snd p' q'
  let z : (Δ[0] : SSet.{u}) ⟶ X' := stdSimplex.δ (0 : Fin 2) ≫ l
  have hz_compat : z ≫ p' = b0 ≫ q' := by
    have hb0_q : b0 ≫ q' = twoVertexPointMap.{u} ≫ kD := by
      dsimp only [b0]
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, hwPB_fst,
        Category.assoc, hiD, ← Category.assoc, hmkUnder0_proj s00 rfl]
      apply congrArg (· ≫ kD)
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact twoVertexComplex_ext fun t ↦ by dsimp only [s00]; fin_cases t; rfl
    rw [hb0_q]
    dsimp only [z]
    rw [Category.assoc, hl_p]
    dsimp only [e10]
    rw [← Category.assoc]
    apply congrArg (· ≫ kD)
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact twoVertexComplex_ext fun t ↦ by fin_cases t; rfl
  let zPB : (Δ[0] : SSet.{u}) ⟶ pullback p' q' := pullback.lift z b0 hz_compat
  -- `mapHomotopyCategory gap` is an equivalence, hence essentially surjective, so `wPB ≅ zPB`.
  have : (mapHomotopyCategory gap).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hgapEq
  obtain ⟨uP, ⟨isoU⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := mapHomotopyCategory gap)
      (HomotopyCategory.mk (SSet.yonedaEquiv zPB))
  have ⟨isoPB⟩ : Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv wPB) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv zPB)) := by
    induction uP using HomotopyCategory.rec with
    | mk xP =>
      have hxP_eq : xP = SSet.yonedaEquiv ptP := by
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        exact hCpTerm.hom_ext _ _
      have hobj_w : (mapHomotopyCategory gap).obj (HomotopyCategory.mk xP) =
          HomotopyCategory.mk (SSet.yonedaEquiv wPB) := by
        rw [hxP_eq]
        change HomotopyCategory.mk (gap.app (op ⦋0⦌) (SSet.yonedaEquiv ptP)) = _
        rw [← SSet.yonedaEquiv_comp]
      exact ⟨eqToIso hobj_w.symm ≪≫ isoU⟩
  -- Project `isoPB` to `X'` to get `i(v0') ≅ z` in `X'.HomotopyCategory`.
  have hfst_w : (mapHomotopyCategory (pullback.fst p' q')).obj
      (HomotopyCategory.mk (SSet.yonedaEquiv wPB)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (v0' ≫ i)) := by
    change HomotopyCategory.mk ((pullback.fst p' q').app (op ⦋0⦌) (SSet.yonedaEquiv wPB)) = _
    rw [← SSet.yonedaEquiv_comp, hwPB_fst]
  have hfst_z : (mapHomotopyCategory (pullback.fst p' q')).obj
      (HomotopyCategory.mk (SSet.yonedaEquiv zPB)) =
      HomotopyCategory.mk (SSet.yonedaEquiv z) := by
    change HomotopyCategory.mk ((pullback.fst p' q').app (op ⦋0⦌) (SSet.yonedaEquiv zPB)) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
  let iso_v0_z : HomotopyCategory.mk (SSet.yonedaEquiv (v0' ≫ i)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv z) :=
    eqToIso hfst_w.symm ≪≫
      (mapHomotopyCategory (pullback.fst p' q')).mapIso isoPB ≪≫
      eqToIso hfst_z
  -- From `hlInv` we get `i(v1') ≅ z` in `X'.HomotopyCategory`, hence `i(v0') ≅ i(v1')`.
  let iso_l : HomotopyCategory.mk (X'.δ (1 : Fin 2) (SSet.yonedaEquiv l)) ≅
      HomotopyCategory.mk (X'.δ (0 : Fin 2) (SSet.yonedaEquiv l)) :=
    { hom := HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv l))
      inv := HomotopyCategory.homMk hlInv.inv
      hom_inv_id := (HomotopyCategory.homMk_comp_homMk hlInv.homInvId).trans
        (HomotopyCategory.homMk_id _)
      inv_hom_id := (HomotopyCategory.homMk_comp_homMk hlInv.invHomId).trans
        (HomotopyCategory.homMk_id _) }
  have hl_src_v : X'.δ (1 : Fin 2) (SSet.yonedaEquiv l) = SSet.yonedaEquiv (v1' ≫ i) := by
    rw [← yonedaEquiv_δ_comp, hl_src]
  have hl_tgt_v : X'.δ (0 : Fin 2) (SSet.yonedaEquiv l) = SSet.yonedaEquiv z := by
    rw [← yonedaEquiv_δ_comp]
  let iso_v1_z : HomotopyCategory.mk (SSet.yonedaEquiv (v1' ≫ i)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv z) :=
    eqToIso (congrArg HomotopyCategory.mk hl_src_v.symm) ≪≫ iso_l ≪≫
      eqToIso (congrArg HomotopyCategory.mk hl_tgt_v)
  let iso_v0_v1 : HomotopyCategory.mk (SSet.yonedaEquiv (v0' ≫ i)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (v1' ≫ i)) :=
    iso_v0_z ≪≫ iso_v1_z.symm
  -- Lift `twoVertexUndercategoryToRetract` along `i` using `hiEq` and `nerve TwoObjRetract`.
  obtain ⟨zC, hzC⟩ := (hiEq (nerve TwoObjRetract.{u})).2
    (functionSpaceIsoClass twoVertexUndercategoryToRetract.{u})
  obtain ⟨G, rfl⟩ := functionSpaceIsoClass_surjective X' (nerve TwoObjRetract.{u}) zC
  rw [pre_functionSpaceIsoClass] at hzC
  obtain ⟨aCoh, haCoh₀, haCoh₁⟩ :=
    (functionSpaceIsoClass_eq_iff_exists_coherentHomotopy (i ≫ G)
      twoVertexUndercategoryToRetract.{u}).1 hzC
  let natIso : mapHomotopyCategory (i ≫ G) ≅
      mapHomotopyCategory twoVertexUndercategoryToRetract.{u} :=
    hoFunctorMapIsoOfCoherentHomotopy aCoh haCoh₀ haCoh₁
  have hobj_iG (v : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory pf) :
      (mapHomotopyCategory (i ≫ G)).obj (HomotopyCategory.mk (SSet.yonedaEquiv v)) =
        (mapHomotopyCategory G).obj (HomotopyCategory.mk (SSet.yonedaEquiv (v ≫ i))) := by
    change HomotopyCategory.mk ((i ≫ G).app (op ⦋0⦌) (SSet.yonedaEquiv v)) =
      HomotopyCategory.mk (G.app (op ⦋0⦌) (SSet.yonedaEquiv (v ≫ i)))
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc]
  let isoNerve :
      (mapHomotopyCategory twoVertexUndercategoryToRetract.{u}).obj
        (HomotopyCategory.mk (SSet.yonedaEquiv v0')) ≅
      (mapHomotopyCategory twoVertexUndercategoryToRetract.{u}).obj
        (HomotopyCategory.mk (SSet.yonedaEquiv v1')) :=
    (natIso.app _).symm ≪≫
      eqToIso (hobj_iG v0') ≪≫
      (mapHomotopyCategory G).mapIso iso_v0_v1 ≪≫
      eqToIso (hobj_iG v1').symm ≪≫
      natIso.app _
  let desc : (nerve TwoObjRetract.{u}).HomotopyCategory ⥤ TwoObjRetract.{u} :=
    Truncated.HomotopyCategory.descOfTruncation (𝟙 ((truncation 2).obj (nerve TwoObjRetract.{u})))
  have hdesc_v0 : desc.obj ((mapHomotopyCategory twoVertexUndercategoryToRetract.{u}).obj
      (HomotopyCategory.mk (SSet.yonedaEquiv v0'))) = ULift.up false := by
    have hv0_proj : (simplicialUndercategoryProjection pf).app (op ⦋0⦌) (SSet.yonedaEquiv v0') =
        twoVertexZero.{u} := by
      rw [← SSet.yonedaEquiv_comp, hmkUnder0_proj s00 rfl, Equiv.apply_symm_apply]
      exact twoVertexComplex_ext fun t ↦ by dsimp only [s00]; fin_cases t; rfl
    change nerveEquiv (twoVertexUndercategoryToRetract.{u}.app (op ⦋0⦌) (SSet.yonedaEquiv v0')) = _
    change ULift.up (WalkingIso.equivBool
      (((simplicialUndercategoryProjection pf).app (op ⦋0⦌) (SSet.yonedaEquiv v0')).1.obj 0)) = _
    rw [hv0_proj]; rfl
  have hdesc_v1 : desc.obj ((mapHomotopyCategory twoVertexUndercategoryToRetract.{u}).obj
      (HomotopyCategory.mk (SSet.yonedaEquiv v1'))) = ULift.up true := by
    have hv1_proj : (simplicialUndercategoryProjection pf).app (op ⦋0⦌) (SSet.yonedaEquiv v1') =
        twoVertexOne.{u} := by
      rw [← SSet.yonedaEquiv_comp, hmkUnder0_proj twoVertexEdge01 rfl, Equiv.apply_symm_apply]
      exact twoVertexComplex_ext fun t ↦ by fin_cases t; rfl
    change nerveEquiv (twoVertexUndercategoryToRetract.{u}.app (op ⦋0⦌) (SSet.yonedaEquiv v1')) = _
    change ULift.up (WalkingIso.equivBool
      (((simplicialUndercategoryProjection pf).app (op ⦋0⦌) (SSet.yonedaEquiv v1')).1.obj 0)) = _
    rw [hv1_proj]; rfl
  exact not_iso_twoObjRetract ⟨eqToIso hdesc_v0.symm ≪≫ desc.mapIso isoNerve ≪≫ eqToIso hdesc_v1⟩

end

end HigherToposTheory
