/-
The proof of `isPCartesianEdge_const` dualizes that of `isCocartesianEdge_const` in
LeanFormalizations/Quasicategories/CocartesianInverseEdges.lean at
8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.CartesianEdges
public import HigherToposTheory.Chapter2.LeftFibrationEquivalences
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import LeanFormalizations.Quasicategories.CartesianFibrations
public import LeanFormalizations.Quasicategories.CartesianLastOuterHorn
import LeanFormalizations.Quasicategories.CartesianBaseChange
import LeanFormalizations.Quasicategories.CartesianComposition
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.CartesianKanFiberCriterion
import LeanFormalizations.Quasicategories.CartesianTriangleCancellation
import LeanFormalizations.Quasicategories.RightFibrationCartesianCriterion

/-!
# Cartesian edges and Cartesian fibrations

HTT Proposition 2.4.1.3, Remark 2.4.1.4, Proposition 2.4.1.5,
Corollary 2.4.1.6 and Proposition 2.4.1.7 (April 9, 2017, printed
pp. 115–117, [PDF pp. 133–135](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=133)),
and Definition 2.4.2.1 and Propositions 2.4.2.3 and 2.4.2.4 (printed
pp. 121–122, PDF pp. 139–140).

The statements use the Book predicate `IsCartesianEdge` of HTT Definition
2.4.1.1. It agrees with the
[shared Cartesian edge predicate](https://github.com/higher-category-formalization/lean-formalizations/blob/df2ec519b7c4e00f5102a66cdfff5681f5431e63/LeanFormalizations/Quasicategories/CartesianEdges.lean)
by `isCartesianEdge_iff_shared`. The Book Cartesian fibrations agree with the
[shared Cartesian fibrations](https://github.com/higher-category-formalization/lean-formalizations/blob/df2ec519b7c4e00f5102a66cdfff5681f5431e63/LeanFormalizations/Quasicategories/CartesianFibrations.lean),
whose theorems we reuse.

Both directions of Proposition 2.4.1.3 (3) reuse the shared composition
law, its converse and the combined equivalence in
`LeanFormalizations.Quasicategories.CartesianComposition`. The shared converse
(lean-formalizations PR 690) replaces the proof that this file used to give.

In Propositions 2.4.1.5 and 2.4.1.7 and Corollary 2.4.1.6 the source assumes
an inner fibration `p : C ⟶ D` between ∞-categories. We assume that `p` is an
inner fibration and `D` is a quasicategory. Then `C` is a quasicategory by
`SSet.quasicategory_of_innerFibration`, so these hypotheses are equivalent to
the source's.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Proposition 2.4.1.3 -/

/-- HTT Proposition 2.4.1.3 (1). Every edge of `X` is Cartesian for an
isomorphism `p : X ⟶ S`. -/
theorem isCartesianEdge_of_isIso {X S : SSet.{u}} (p : X ⟶ S) [IsIso p]
    (f : (Δ[1] : SSet.{u}) ⟶ X) : IsCartesianEdge p f :=
  (isCartesianEdge_iff_shared p f).2
    (LeanFormalizations.Quasicategories.isCartesianEdge_of_rightFibrations p
      (rlp_of_isIso _ p) f)

/-- HTT Proposition 2.4.1.3 (2). For a pullback square with `q : X' ⟶ X` over
`S' ⟶ S`, an edge `f` of `X'` is `p'`-Cartesian if `q(f)` is `p`-Cartesian.
This holds for every pullback square of simplicial sets. -/
theorem isCartesianEdge_of_isPullback {X' X S' S : SSet.{u}}
    {q : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (pb : IsPullback q p' p g)
    (f : (Δ[1] : SSet.{u}) ⟶ X') (hf : IsCartesianEdge p (f ≫ q)) : IsCartesianEdge p' f :=
  (isCartesianEdge_iff_shared p' f).2
    (LeanFormalizations.Quasicategories.isCartesianEdge_of_isPullback pb f
      ((isCartesianEdge_iff_shared p (f ≫ q)).1 hf))

/-- The "only if" direction of HTT Proposition 2.4.1.3 (3): if `f` is
`p`-Cartesian and `p(f)` is `q`-Cartesian, then `f` is `(q ∘ p)`-Cartesian.
This holds for all maps of simplicial sets. -/
theorem isCartesianEdge_comp {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    (f : (Δ[1] : SSet.{u}) ⟶ X) (hp : IsCartesianEdge p f)
    (hq : IsCartesianEdge q (f ≫ p)) : IsCartesianEdge (p ≫ q) f :=
  (isCartesianEdge_iff_shared (p ≫ q) f).2
    (LeanFormalizations.Quasicategories.isCartesianEdge_comp p q f
      ((isCartesianEdge_iff_shared p f).1 hp) ((isCartesianEdge_iff_shared q (f ≫ p)).1 hq))

/-- The "if" direction of HTT Proposition 2.4.1.3 (3): for an inner fibration
`p`, if `p(f)` is `q`-Cartesian and `f` is `(q ∘ p)`-Cartesian, then `f` is
`p`-Cartesian. The map `q` may be arbitrary. -/
theorem isCartesianEdge_of_isCartesianEdge_comp {X Y Z : SSet.{u}} (p : X ⟶ Y)
    [InnerFibration p] (q : Y ⟶ Z) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hq : IsCartesianEdge q (f ≫ p)) (hpq : IsCartesianEdge (p ≫ q) f) :
    IsPCartesianEdge p f :=
  (isPCartesianEdge_iff_shared p f).2
    (LeanFormalizations.Quasicategories.isCartesianEdge_of_isCartesianEdge_comp p q f
      ((isCartesianEdge_iff_shared q (f ≫ p)).1 hq)
      ((isCartesianEdge_iff_shared (p ≫ q) f).1 hpq))

/-- HTT Proposition 2.4.1.3 (3). Let `p : X ⟶ Y` be an inner fibration and
`q : Y ⟶ Z` a map, and let `f` be an edge of `X` such that `p(f)` is
`q`-Cartesian. Then `f` is `p`-Cartesian if and only if `f` is
`(q ∘ p)`-Cartesian. The source also assumes that `q` is an inner fibration. -/
theorem isPCartesianEdge_iff_isCartesianEdge_comp {X Y Z : SSet.{u}} (p : X ⟶ Y)
    [InnerFibration p] (q : Y ⟶ Z) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hq : IsCartesianEdge q (f ≫ p)) :
    IsPCartesianEdge p f ↔ IsCartesianEdge (p ≫ q) f :=
  (isPCartesianEdge_iff_shared p f).trans
    ((LeanFormalizations.Quasicategories.isCartesianEdge_comp_iff p q f
      ((isCartesianEdge_iff_shared q (f ≫ p)).1 hq)).symm.trans
        (isCartesianEdge_iff_shared (p ≫ q) f).symm)

/-! ### Remark 2.4.1.4 -/

/-- HTT Remark 2.4.1.4. An edge `f` is `p`-Cartesian if and only if, for
every `n ≥ 2`, every last outer horn `Λⁿₙ ⟶ X` whose edge `Δ^{n-1,n}` is `f`
extends to `Δⁿ` over every given `n`-simplex of `S`. Here the dimension is
`0 + n + 2` for `n : ℕ`, and `LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n`
is the edge between the last two vertices. This holds for every map `p`. -/
theorem isCartesianEdge_iff_hasLift_lastOuterHorn {X S : SSet.{u}} (p : X ⟶ S)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge p f ↔
      ∀ (n : ℕ) {d : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ X}
        {c : Δ[0 + n + 2] ⟶ S} (sq : CommSq d (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p c),
        LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ d = f → sq.HasLift :=
  (isCartesianEdge_iff_shared p f).trans
    (LeanFormalizations.Quasicategories.isCartesianEdge_iff_hasLift_lastOuterHorn p f)

/-- HTT Remark 2.4.1.4 (∗). Let `C` be an ∞-category and `p : C ⟶ S` a map
to a terminal simplicial set, such as `Δ[0]`. A morphism `f` of `C` is
`p`-Cartesian if and only if it is an equivalence, that is, an isomorphism
in the homotopy category. -/
theorem isCartesianEdge_iff_isIso_homMk_of_isTerminal {C S : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ S) (hS : IsTerminal S) {x y : C _⦋0⦌} (f : Edge x y) :
    IsCartesianEdge p (yonedaEquiv.symm f.edge) ↔ IsIso (HomotopyCategory.homMk f) :=
  (isCartesianEdge_iff_shared p _).trans
    ((LeanFormalizations.Quasicategories.isCartesianEdge_iff_invStruct_of_isTerminal p hS f).trans
      (isIso_homMk_iff_nonempty_invStruct f).symm)

/-! ### Proposition 2.4.1.5, Corollary 2.4.1.6 and Proposition 2.4.1.7 -/

/-- HTT Proposition 2.4.1.5. Let `p : C ⟶ D` be an inner fibration between
∞-categories and `f` a morphism of `C`. Then `f` is an equivalence if and only
if `f` is `p`-Cartesian and `p(f)` is an equivalence in `D`. -/
theorem isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map {C D : SSet.{u}}
    [D.Quasicategory] (p : C ⟶ D) [InnerFibration p] {x y : C _⦋0⦌} (f : Edge x y) :
    IsIso (HomotopyCategory.homMk f) ↔
      IsPCartesianEdge p (yonedaEquiv.symm f.edge) ∧
        IsIso (HomotopyCategory.homMk (f.map p)) := by
  have : C.Quasicategory := quasicategory_of_innerFibration p
  rw [isIso_homMk_iff_nonempty_invStruct, isIso_homMk_iff_nonempty_invStruct,
    isPCartesianEdge_iff_shared]
  exact LeanFormalizations.Quasicategories.invStruct_iff_isCartesianEdge_and_invStruct_map p f

/-- HTT Corollary 2.4.1.6. For an inner fibration `p : C ⟶ D` between
∞-categories, every degenerate edge of `C`, that is, every identity morphism,
is `p`-Cartesian. The degenerate edge at `x` is the constant map
`Δ[1] ⟶ C` at `x`. -/
theorem isPCartesianEdge_const {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D)
    [InnerFibration p] (x : C _⦋0⦌) :
    IsPCartesianEdge p (SSet.const (X := Δ[1]) x) := by
  rw [isPCartesianEdge_iff_shared]
  apply LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct
  refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
  rw [Edge.mk'_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rfl

/-- HTT Corollary 2.4.1.6 for the identity morphism `id_x : x ⟶ x`, the
edge `s₀(x)`. -/
theorem isPCartesianEdge_id {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D)
    [InnerFibration p] (x : C _⦋0⦌) :
    IsPCartesianEdge p (yonedaEquiv.symm (Edge.id x).edge) := by
  have h : yonedaEquiv.symm (Edge.id x).edge = SSet.const (X := Δ[1]) x := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, yonedaEquiv_const]
  rw [h]
  exact isPCartesianEdge_const p x

/-- HTT Proposition 2.4.1.7. Let `p : C ⟶ D` be an inner fibration between
∞-categories and `σ : Δ[2] ⟶ C` a 2-simplex with edges `f : C₀ ⟶ C₁`,
`g : C₁ ⟶ C₂` and `h : C₀ ⟶ C₂`, the faces opposite the vertices `2`, `0` and
`1`. If `g` is `p`-Cartesian, then `f` is `p`-Cartesian if and only if `h` is
`p`-Cartesian. The base must be a quasicategory: the shared
`exists_innerFibration_cartesian_triangle_cancellation_counterexample` is an
inner fibration over a base that is not a quasicategory for which the
cancellation fails. -/
theorem isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last {C D : SSet.{u}}
    [D.Quasicategory] (p : C ⟶ D) [InnerFibration p] (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (hg : IsPCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsPCartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ) ↔
      IsPCartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  rw [isPCartesianEdge_iff_shared, isPCartesianEdge_iff_shared]
  exact LeanFormalizations.Quasicategories.isCartesianEdge_first_iff_long_of_isCartesianEdge_last
    p σ ((isPCartesianEdge_iff_shared p _).1 hg)

/-! ### Definition 2.4.2.1 -/

/-- HTT Definition 2.4.2.1. A map `p : X ⟶ S` is a Cartesian fibration if
(1) `p` is an inner fibration and (2) for every edge `f : x ⟶ y` of `S` and
every vertex `ỹ` of `X` with `p(ỹ) = y` there is a `p`-Cartesian edge
`f̃ : x̃ ⟶ ỹ` with `p(f̃) = f`. The target of an edge is its restriction along
`δ 0 : Δ[0] ⟶ Δ[1]`. Under (1), `IsCartesianEdge p` is `IsPCartesianEdge p`. -/
def IsCartesianFibration {X S : SSet.{u}} (p : X ⟶ S) : Prop :=
  InnerFibration p ∧
    ∀ (f : (Δ[1] : SSet.{u}) ⟶ S) (y : (Δ[0] : SSet.{u}) ⟶ X),
      y ≫ p = stdSimplex.δ (0 : Fin 2) ≫ f →
      ∃ f' : (Δ[1] : SSet.{u}) ⟶ X,
        stdSimplex.δ (0 : Fin 2) ≫ f' = y ∧ f' ≫ p = f ∧ IsCartesianEdge p f'

/-- HTT Definition 2.4.2.1. A map `p` is a coCartesian fibration if its
opposite `pᵒᵖ : Xᵒᵖ ⟶ Sᵒᵖ` is a Cartesian fibration. -/
def IsCocartesianFibration {X S : SSet.{u}} (p : X ⟶ S) : Prop :=
  IsCartesianFibration (opFunctor.map p)

/-- The Book Cartesian fibrations are the shared Cartesian fibrations. -/
theorem isCartesianFibration_iff_shared {X S : SSet.{u}} (p : X ⟶ S) :
    IsCartesianFibration p ↔ LeanFormalizations.Quasicategories.cartesianFibrations p := by
  unfold IsCartesianFibration LeanFormalizations.Quasicategories.cartesianFibrations
  simp only [isCartesianEdge_iff_shared, innerFibration_iff]
  exact and_congr_right fun _ ↦ forall_comm

/-- The Book coCartesian fibrations are the shared cocartesian fibrations,
which the shared library defines through outgoing cocartesian lifts. -/
theorem isCocartesianFibration_iff_shared {X S : SSet.{u}} (p : X ⟶ S) :
    IsCocartesianFibration p ↔ LeanFormalizations.Quasicategories.cocartesianFibrations p :=
  (isCartesianFibration_iff_shared _).trans
    (LeanFormalizations.Quasicategories.cocartesianFibrations_iff_op_cartesianFibrations p).symm

/-- A Cartesian fibration is an inner fibration. -/
theorem IsCartesianFibration.innerFibration {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) : InnerFibration p :=
  hp.1

/-! ### Proposition 2.4.2.3 -/

/-- HTT Proposition 2.4.2.3 (1). Every isomorphism is a Cartesian fibration. -/
theorem isCartesianFibration_of_isIso {X S : SSet.{u}} (p : X ⟶ S) [IsIso p] :
    IsCartesianFibration p :=
  (isCartesianFibration_iff_shared p).2
    (LeanFormalizations.Quasicategories.cartesianFibrations_of_isIso p)

/-- HTT Proposition 2.4.2.3 (2). Cartesian fibrations are stable under base
change. -/
theorem isCartesianFibration_of_isPullback {X' X S' S : SSet.{u}}
    {q : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (pb : IsPullback q p' p g)
    (hp : IsCartesianFibration p) : IsCartesianFibration p' :=
  (isCartesianFibration_iff_shared p').2
    (LeanFormalizations.Quasicategories.cartesianFibrations_of_isPullback pb
      ((isCartesianFibration_iff_shared p).1 hp))

/-- Dual of HTT Proposition 2.4.2.3 (2). CoCartesian fibrations are stable
under base change: the opposite of a pullback square is a pullback square. -/
theorem isCocartesianFibration_of_isPullback {X' X S' S : SSet.{u}}
    {q : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (pb : IsPullback q p' p g)
    (hp : IsCocartesianFibration p) : IsCocartesianFibration p' :=
  isCartesianFibration_of_isPullback (SSet.opEquivalence.{u}.functor.map_isPullback pb) hp

/-- HTT Proposition 2.4.2.3 (3). A composite of Cartesian fibrations is a
Cartesian fibration. -/
theorem isCartesianFibration_comp {X Y Z : SSet.{u}} {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) :
    IsCartesianFibration (p ≫ q) :=
  (isCartesianFibration_iff_shared (p ≫ q)).2
    (LeanFormalizations.Quasicategories.cartesianFibrations_comp p q
      ((isCartesianFibration_iff_shared p).1 hp) ((isCartesianFibration_iff_shared q).1 hq))

/-! ### Proposition 2.4.2.4 -/

/-- HTT Proposition 2.4.2.4, (1) ⇔ (2). A map is a right fibration if and
only if it is a Cartesian fibration and every edge is Cartesian. The source
assumes an inner fibration, which each side implies. -/
theorem isRightFibration_iff_isCartesianFibration_and_isCartesianEdge {X S : SSet.{u}}
    (p : X ⟶ S) :
    IsRightFibration p ↔
      IsCartesianFibration p ∧ ∀ f : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p f := by
  rw [isRightFibration_iff_rightFibrations, isCartesianFibration_iff_shared]
  simp only [isCartesianEdge_iff_shared]
  exact LeanFormalizations.Quasicategories.rightFibrations_iff_cartesianFibrations_and_all_edges p

/-- HTT Proposition 2.4.2.4, (2) ⇔ (3). A map `p : X ⟶ S` is a right
fibration if and only if it is a Cartesian fibration and every fiber
`X ×_S {s}` over a vertex `s` of `S` is a Kan complex. The fiber is the
actual pullback along the vertex `Δ[0] ⟶ S`. -/
theorem isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber {X S : SSet.{u}}
    (p : X ⟶ S) :
    IsRightFibration p ↔
      IsCartesianFibration p ∧
        ∀ s : S _⦋0⦌, (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).KanComplex := by
  rw [isRightFibration_iff_rightFibrations, isCartesianFibration_iff_shared,
    LeanFormalizations.Quasicategories.rightFibrations_iff_cartesianFibrations_and_kanFibers]
  refine and_congr_right fun _ ↦ ⟨fun h s ↦ h _, fun h y ↦ ?_⟩
  have hy : y = SSet.const (yonedaEquiv y) := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  exact hy ▸ h (yonedaEquiv y)

/-- HTT Proposition 2.4.2.4. For an inner fibration `p : X ⟶ S` the
following are equivalent: (1) `p` is a Cartesian fibration and every edge of
`X` is `p`-Cartesian; (2) `p` is a right fibration; (3) `p` is a Cartesian
fibration and every fiber of `p` over a vertex of `S` is a Kan complex. -/
theorem isCartesianFibration_tfae {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    List.TFAE
      [IsCartesianFibration p ∧ ∀ f : (Δ[1] : SSet.{u}) ⟶ X, IsPCartesianEdge p f,
        IsRightFibration p,
        IsCartesianFibration p ∧
          ∀ s : S _⦋0⦌, (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).KanComplex] := by
  tfae_have 2 ↔ 1 := isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p
  tfae_have 2 ↔ 3 := isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber p
  tfae_finish

end

end HigherToposTheory
