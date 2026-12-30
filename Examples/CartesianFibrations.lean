import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CartesianTriangleCounterexample

/-! Cartesian edges and Cartesian fibrations of HTT §§2.4.1–2.4.2.
The shared counterexample module is not imported by the Book root. Build it first with
`lake build LeanFormalizations.Quasicategories.CartesianTriangleCounterexample`, then run
`lake env lean -DwarningAsError=true Examples/CartesianFibrations.lean`. -/

open CategoryTheory Limits MorphismProperty HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CartesianFibrationsTests

noncomputable section

/-! Statements of the credited rows. -/

-- Proposition 2.4.1.3 (1).
example {X S : SSet.{u}} (p : X ⟶ S) [IsIso p] (f : (Δ[1] : SSet.{u}) ⟶ X) :
    let : InnerFibration p := ⟨innerFibrations.of_isIso p⟩
    IsPCartesianEdge p f :=
  isCartesianEdge_of_isIso p f

-- Proposition 2.4.1.3 (2), for the source's inner fibration.
example {X' X S' S : SSet.{u}} {q : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    [InnerFibration p] [InnerFibration p'] (pb : IsPullback q p' p g)
    (f : (Δ[1] : SSet.{u}) ⟶ X') (hf : IsPCartesianEdge p (f ≫ q)) : IsPCartesianEdge p' f :=
  isCartesianEdge_of_isPullback pb f hf

-- Proposition 2.4.1.3 (3).
example {X Y Z : SSet.{u}} (p : X ⟶ Y) [InnerFibration p] (q : Y ⟶ Z) [InnerFibration q]
    (f : (Δ[1] : SSet.{u}) ⟶ X) (hq : IsPCartesianEdge q (f ≫ p)) :
    IsPCartesianEdge p f ↔ IsCartesianEdge (p ≫ q) f :=
  isPCartesianEdge_iff_isCartesianEdge_comp p q f hq

example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsPCartesianEdge p f ↔
      ∀ (n : ℕ) {d : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ X}
        {c : Δ[0 + n + 2] ⟶ S} (sq : CommSq d (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p c),
        LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ d = f → sq.HasLift :=
  isCartesianEdge_iff_hasLift_lastOuterHorn p f

-- Remark 2.4.1.4 (∗) for the projection to `Δ[0]`.
example {C : SSet.{u}} [C.Quasicategory] (p : C ⟶ Δ[0]) {x y : C _⦋0⦌} (f : Edge x y) :
    IsCartesianEdge p (yonedaEquiv.symm f.edge) ↔ IsIso (HomotopyCategory.homMk f) :=
  isCartesianEdge_iff_isIso_homMk_of_isTerminal p stdSimplex.isTerminalObj₀ f

-- Proposition 2.4.1.5 with the source's hypotheses on both ∞-categories.
example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    {x y : C _⦋0⦌} (f : Edge x y) :
    IsIso (HomotopyCategory.homMk f) ↔
      IsPCartesianEdge p (yonedaEquiv.symm f.edge) ∧
        IsIso (HomotopyCategory.homMk (f.map p)) :=
  isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p f

-- Corollary 2.4.1.6: the degenerate edge at `x` is the identity edge.
example {C : SSet.{u}} (x : C _⦋0⦌) :
    yonedaEquiv.symm (Edge.id x).edge = SSet.const (X := Δ[1]) x := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, yonedaEquiv_const]

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (x : C _⦋0⦌) : IsPCartesianEdge p (yonedaEquiv.symm (Edge.id x).edge) :=
  isPCartesianEdge_id p x

/-! A Cartesian fibration that is not a right fibration: `Δ[1] ⟶ Δ[0]`. -/

local instance : Quasicategory (Δ[0] : SSet.{u}) :=
  (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
    ⟨innerFibrations.of_isIso _⟩

private abbrev toPoint : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

local instance : InnerFibration toPoint.{u} :=
  (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance

-- Each vertex has a Cartesian lift of the unique edge of the base: its degenerate edge.
theorem isCartesianFibration_toPoint : IsCartesianFibration toPoint.{u} := by
  refine ⟨inferInstance, fun f y _ ↦ ⟨SSet.const (yonedaEquiv y), ?_,
    stdSimplex.isTerminalObj₀.hom_ext _ _, isPCartesianEdge_const toPoint _⟩⟩
  rw [SSet.comp_const, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private theorem noDescendingEdge {a b : (Δ[1] : SSet.{u}) _⦋0⦌} (e : Edge a b)
    (ha : a 0 = 1) (hb : b 0 = 0) : False := by
  have hs : e.edge 0 = 1 := (congrArg (fun z : Δ[1] _⦋0⦌ ↦ z 0) e.src_eq).trans ha
  have ht : e.edge 1 = 0 := (congrArg (fun z : Δ[1] _⦋0⦌ ↦ z 0) e.tgt_eq).trans hb
  have le : e.edge 0 ≤ e.edge 1 := stdSimplex.monotone_apply e.edge (by decide : (0 : Fin 2) ≤ 1)
  rw [hs, ht] at le
  exact absurd le (by decide)

-- An edge that is not Cartesian: the nondegenerate edge `0 ⟶ 1` is not an
-- equivalence, so by Remark 2.4.1.4 (∗) it is not Cartesian over the point.
theorem not_isCartesianEdge_toPoint_id : ¬ IsCartesianEdge toPoint.{u} (𝟙 (Δ[1] : SSet.{u})) := by
  intro h
  let f := Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have hf : yonedaEquiv.symm f.edge = 𝟙 (Δ[1] : SSet.{u}) := Equiv.symm_apply_apply _ _
  rw [← hf, isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀] at h
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 h
  exact noDescendingEdge I.inv rfl rfl

-- Proposition 2.4.2.4 (1) ⇒ (2) fails without every edge being Cartesian.
theorem not_isRightFibration_toPoint : ¬ IsRightFibration toPoint.{u} := fun h ↦
  not_isCartesianEdge_toPoint_id
    (((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 h).2 _)

example : IsCartesianFibration toPoint.{u} ∧ ¬ IsRightFibration toPoint.{u} :=
  ⟨isCartesianFibration_toPoint, not_isRightFibration_toPoint⟩

-- Proposition 2.4.1.3 (3) needs `p(f)` to be `q`-Cartesian: for `p = 𝟙` and
-- `q = toPoint` the edge `0 ⟶ 1` is `p`-Cartesian but not `(q ∘ p)`-Cartesian.
example : ¬ ∀ {X Y Z : SSet.{u}} (p : X ⟶ Y) [InnerFibration p] (q : Y ⟶ Z)
    (f : (Δ[1] : SSet.{u}) ⟶ X), IsPCartesianEdge p f ↔ IsCartesianEdge (p ≫ q) f := by
  intro h
  let : InnerFibration (𝟙 (Δ[1] : SSet.{u})) := ⟨innerFibrations.of_isIso _⟩
  have hpq := (h (𝟙 (Δ[1] : SSet.{u})) toPoint (𝟙 _)).1 (isCartesianEdge_of_isIso _ _)
  rw [Category.id_comp] at hpq
  exact not_isCartesianEdge_toPoint_id hpq

-- The hypothesis fails there: the image of the edge under `p = 𝟙` is not
-- `toPoint`-Cartesian.
example : ¬ IsCartesianEdge toPoint.{u} (𝟙 (Δ[1] : SSet.{u}) ≫ 𝟙 _) := by
  rw [Category.comp_id]
  exact not_isCartesianEdge_toPoint_id

-- By Proposition 2.4.2.4 (2) ⇔ (3), some fiber of this Cartesian fibration is not Kan.
example : ¬ ∀ s : (Δ[0] : SSet.{u}) _⦋0⦌,
    (pullback toPoint.{u} (SSet.const s : (Δ[0] : SSet.{u}) ⟶ Δ[0])).KanComplex := fun h ↦
  not_isRightFibration_toPoint
    ((isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber _).2
      ⟨isCartesianFibration_toPoint, h⟩)

-- A right fibration is a Cartesian fibration with every edge Cartesian and Kan fibers.
example : IsCartesianFibration (𝟙 (Δ[1] : SSet.{u})) ∧
    ∀ f : (Δ[1] : SSet.{u}) ⟶ Δ[1], IsCartesianEdge (𝟙 (Δ[1] : SSet.{u})) f :=
  ⟨isCartesianFibration_of_isIso _, isCartesianEdge_of_isIso _⟩

/-! Proposition 2.4.1.7 needs the base to be a quasicategory. The shared
counterexample is an inner fibration with a triangle whose second and long
edges are Cartesian and whose first edge is not. By Proposition 2.4.1.7 its base
is not a quasicategory. -/

example : ∃ (A B : SSet.{0}) (p : A ⟶ B), InnerFibration p ∧ ¬ B.Quasicategory := by
  obtain ⟨A, B, p, s, -, hp, hg, hh, hf⟩ :=
    LeanFormalizations.Quasicategories.exists_innerFibration_cartesian_triangle_cancellation_counterexample
  have : InnerFibration p := ⟨hp⟩
  refine ⟨A, B, p, this, fun hB ↦ hf ?_⟩
  rw [← isPCartesianEdge_iff_shared] at hg hh ⊢
  exact (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p s hg).2 hh

end

/-! Orientation regressions for Definition 2.4.2.1: with the source and target
conventions swapped, each of these maps would be accepted. -/

theorem delta_ne : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≠ stdSimplex.δ 1 :=
  stdSimplex_δ_zero_ne_δ_one

/-- No edge of the point maps onto the identity edge of Δ[1]. -/
theorem no_section {e : (Δ[1] : SSet.{u}) ⟶ Δ[0]} (i : Fin 2)
    (he : e ≫ stdSimplex.δ i = 𝟙 _) : False := by
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ e ≫ stdSimplex.δ i = stdSimplex.δ 0 := by
    rw [he, Category.comp_id]
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ e ≫ stdSimplex.δ i = stdSimplex.δ 1 := by
    rw [he, Category.comp_id]
  have t : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ e :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc, t, Category.assoc, h1] at h0
  exact delta_ne.{u} h0.symm

/-- The inclusion of the target vertex {1} ⊆ Δ¹ is not a Cartesian fibration:
the edge 0 → 1 has no lift ending at 1. -/
theorem not_isCartesianFibration_δ0 :
    ¬ IsCartesianFibration (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rintro ⟨-, h⟩
  obtain ⟨f', -, hf, -⟩ := h (𝟙 _) (𝟙 _) (by simp)
  exact no_section 0 hf

/-- The inclusion of the source vertex {0} ⊆ Δ¹ is not a coCartesian fibration:
the edge 0 → 1 has no lift starting at 0. -/
theorem not_isCocartesianFibration_δ1 :
    ¬ IsCocartesianFibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [isCocartesianFibration_iff_shared]
  rintro ⟨-, h⟩
  obtain ⟨e, -, he, -⟩ := h (𝟙 _) (𝟙 _) (by simp)
  exact no_section 1 he

end CartesianFibrationsTests
