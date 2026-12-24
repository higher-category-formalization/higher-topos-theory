module

import HigherToposTheory.Chapter3.OppositeDiagramNotation
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# Examples for HTT Notation 3.2.5.9

Objectwise opposite diagrams `fᵒᵖ` of simplicial and marked simplicial sets:

1. Exact object and morphism action equations, functoriality, involutive autoequivalence,
   and compatibility with `MarkedSSet.forget`, `flat`, `sharp`, and `natural` markings.
2. Positive witness on `C = Fin 2` (`ComposableArrows _ 1`): for the arrow picking vertex `0`
   inside `Δ[1]`, `oppositeSimplicialDiagram` preserves the indexing arrow `0 ⟶ 1` in `Fin 2`
   while reversing the edge orientation on values so that vertex `0` becomes the target of the
   reversed edge of `Δ[1]ᵒᵖ`.
3. Moving negative control for unmarked simplicial diagrams: on `K = nerve WalkingSpan`
   (`left ← zero → right`), the arrow diagram `D : Fin 2 ⥤ SSet` picking `zero : Δ[0] ⟶ K`
   satisfies `IsEmpty (D ≅ oppositeSimplicialDiagram D)` (whereas `Δ[n]ᵒᵖ ≅ Δ[n]` for every `n`).
4. Moving negative controls for marked simplicial diagrams:
   * via `flat`, `sharp`, and `naturalQuasicategoryDiagram` applied to `D` (inheriting asymmetry
     from `K ≇ Kᵒᵖ`);
   * a purely marked asymmetry with self-opposite values: the arrow diagram
     `M : Fin 2 ⥤ MarkedSSet` given by `lastHornInclusion 0 : {1}♭ ⟶ (Δ¹)♯` has
     `M.obj 0 ≅ (M.obj 0).op` and `M.obj 1 ≅ (M.obj 1).op`, yet
     `IsEmpty (M ≅ oppositeMarkedDiagram M)` because `M.map (0 ⟶ 1)` is marked anodyne while
     `(oppositeMarkedDiagram M).map (0 ⟶ 1)` is not (HTT Remark 3.1.1.2).
-/

open CategoryTheory CategoryTheory.Limits HigherToposTheory Opposite SSet
open scoped Simplicial

universe u v w

namespace OppositeDiagramNotationExamples

noncomputable section

/-! ### 1. Core API and compatibility checks -/

section CoreAPI

variable {C : Type u} [Category.{w} C]

example (f : C ⥤ SSet.{v}) (c : C) :
    (oppositeSimplicialDiagram f).obj c = (f.obj c).op :=
  oppositeSimplicialDiagram_obj f c

example (f : C ⥤ SSet.{v}) {c d : C} (g : c ⟶ d) :
    (oppositeSimplicialDiagram f).map g = SSet.opFunctor.map (f.map g) :=
  oppositeSimplicialDiagram_map f g

example (f : C ⥤ SSet.{v}) :
    oppositeSimplicialDiagram (oppositeSimplicialDiagram f) ≅ f :=
  oppositeSimplicialDiagramOpOpIso f

example : (C ⥤ SSet.{v}) ≌ (C ⥤ SSet.{v}) :=
  oppositeSimplicialDiagramEquivalence C

example (f : C ⥤ MarkedSSet.{v}) (c : C) :
    (oppositeMarkedDiagram f).obj c = (f.obj c).op :=
  oppositeMarkedDiagram_obj f c

example (f : C ⥤ MarkedSSet.{v}) {c d : C} (g : c ⟶ d) :
    (oppositeMarkedDiagram f).map g = MarkedSSet.oppositeFunctor.map (f.map g) :=
  oppositeMarkedDiagram_map f g

example (f : C ⥤ MarkedSSet.{v}) :
    oppositeMarkedDiagram (oppositeMarkedDiagram f) ≅ f :=
  oppositeMarkedDiagramOpOpIso f

example : (C ⥤ MarkedSSet.{v}) ≌ (C ⥤ MarkedSSet.{v}) :=
  oppositeMarkedDiagramEquivalence C

example (f : C ⥤ MarkedSSet.{v}) :
    oppositeMarkedDiagram f ⋙ MarkedSSet.forget =
      oppositeSimplicialDiagram (f ⋙ MarkedSSet.forget) :=
  oppositeMarkedDiagram_comp_forget f

example (f : C ⥤ SSet.{v}) :
    oppositeMarkedDiagram (f ⋙ MarkedSSet.flat) ≅
      oppositeSimplicialDiagram f ⋙ MarkedSSet.flat :=
  oppositeMarkedDiagramFlatIso f

example (f : C ⥤ SSet.{v}) :
    oppositeMarkedDiagram (f ⋙ MarkedSSet.sharp) ≅
      oppositeSimplicialDiagram f ⋙ MarkedSSet.sharp :=
  oppositeMarkedDiagramSharpIso f

example (f : C ⥤ SSet.{v}) (hf : ∀ c, (f.obj c).Quasicategory) :
    oppositeMarkedDiagram (naturalQuasicategoryDiagram f hf) ≅
      naturalQuasicategoryDiagram (oppositeSimplicialDiagram f)
        (fun c ↦ letI := hf c; HigherToposTheory.quasicategory_op) :=
  oppositeMarkedDiagramNaturalQuasicategoryIso f hf

end CoreAPI

/-! ### 2. Positive witness: orientation reversal on values with `Fin 2` fixed -/

/-- The `Fin 2`-indexed diagram `Δ[0] ⟶ Δ[1]` picking the initial vertex `0` of `Δ[1]`. -/
def initialVertexDiagram : ComposableArrows SSet.{0} 1 :=
  ComposableArrows.mk₁ (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1])

/-- The nonidentity arrow `0 ⟶ 1` in `Fin 2`. -/
abbrev arrow01 : (0 : Fin 2) ⟶ (1 : Fin 2) :=
  homOfLE (by decide)

/-- The indexing category `Fin 2` has no morphism `1 ⟶ 0`, and `oppositeSimplicialDiagram`
keeps `Fin 2` unchanged rather than passing to `(Fin 2)ᵒᵖ`. -/
example : IsEmpty ((1 : Fin 2) ⟶ (0 : Fin 2)) :=
  ⟨fun h ↦ by cases leOfHom h⟩

/-- In `initialVertexDiagram`, the morphism `0 ⟶ 1` lands on the source (`δ 1`) of the
nondegenerate edge `𝟙 Δ[1]`. -/
example : initialVertexDiagram.map arrow01 = stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{0}) := by
  simp [initialVertexDiagram, arrow01]

/-- In `oppositeSimplicialDiagram initialVertexDiagram`, the indexing arrow is still `0 ⟶ 1`
in `Fin 2`, while on values the image of `Δ[0]ᵒᵖ` becomes the target (`δ 0`) of the reversed
nondegenerate edge `(stdSimplex.opIso ⦋1⦌).inv : Δ[1] ⟶ Δ[1]ᵒᵖ`. -/
theorem oppositeInitialVertexDiagram_lands_at_target :
    (stdSimplex.opIso.{0} ⦋0⦌).inv ≫
        (oppositeSimplicialDiagram initialVertexDiagram).map arrow01 =
      stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso.{0} ⦋1⦌).inv := by
  have hnat := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{0}
    (SimplexCategory.δ (0 : Fin 2))
  rw [SimplexCategory.rev_map_δ, show (0 : Fin 2).rev = 1 from rfl] at hnat
  exact hnat.symm

/-- On the naturally marked quasicategory diagram `Δ[0]♮ ⟶ Δ[1]♮`, the reversed nondegenerate edge
of `Δ[1]ᵒᵖ` is not marked, whereas in the `sharp` diagram it is marked. -/
theorem naturalInitialVertexDiagram_reversedEdge_not_marked :
    (stdSimplex.opIso.{0} ⦋1⦌).inv ∉
      ((oppositeMarkedDiagram (naturalQuasicategoryDiagram initialVertexDiagram (fun i ↦ by
        fin_cases i
        · exact HigherToposTheory.quasicategory_stdSimplex 0
        · exact HigherToposTheory.quasicategory_stdSimplex 1))).obj (1 : Fin 2)).marked := by
  intro h
  change MarkedSSet.unopEdge (stdSimplex.opIso.{0} ⦋1⦌).inv ∈
    (MarkedSSet.natural (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}))
      (MarkedSSet.isCartesianFibration_toPoint (Δ[1] : SSet.{0}))).marked at h
  have hunop : MarkedSSet.unopEdge (stdSimplex.opIso.{0} ⦋1⦌).inv = 𝟙 (Δ[1] : SSet.{0}) := by
    apply SSet.yonedaEquiv.injective
    rw [MarkedSSet.yonedaEquiv_unopEdge]
    refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
    fin_cases i <;> rfl
  rw [hunop] at h
  exact MarkedSSet.not_isCartesianEdge_toPoint h

example :
    (stdSimplex.opIso.{0} ⦋1⦌).inv ∈
      ((oppositeMarkedDiagram (initialVertexDiagram ⋙ MarkedSSet.sharp)).obj (1 : Fin 2)).marked :=
  trivial

/-! ### 3. Negative control for unmarked simplicial diagrams (`nerve WalkingSpan`) -/

/-- Every standard simplex is self-opposite, so `Δ[n]` alone cannot witness `X ≇ Xᵒᵖ`. -/
example (n : ℕ) : (Δ[n] : SSet.{0}).op ≅ Δ[n] :=
  stdSimplex.opIso ⦋n⦌

/-- The nerve of the walking span `left ← zero → right`. -/
abbrev forkNerve : SSet.{0} := nerve WalkingSpan

private def forkVert (f : forkNerve ⟶ forkNerve.op) (x : WalkingSpan) : WalkingSpan :=
  (SSet.opObjEquiv (f.app (op ⦋0⦌) (ComposableArrows.mk₀ x))).obj 0

private theorem forkRevEdge (f : forkNerve ⟶ forkNerve.op) {x y : WalkingSpan} (u : x ⟶ y) :
    Nonempty (forkVert f y ⟶ forkVert f x) := by
  let e := SSet.opObjEquiv (f.app (op ⦋1⦌) (ComposableArrows.mk₁ u))
  have hh (i : Fin 2) : f.app (op ⦋0⦌) (forkNerve.δ i (ComposableArrows.mk₁ u)) =
      forkNerve.op.δ i (f.app (op ⦋1⦌) (ComposableArrows.mk₁ u)) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_naturality f i) _
  have h0 : forkNerve.δ 0 (ComposableArrows.mk₁ u) = ComposableArrows.mk₀ y :=
    ComposableArrows.ext₀ rfl
  have h1 : forkNerve.δ 1 (ComposableArrows.mk₁ u) = ComposableArrows.mk₀ x :=
    ComposableArrows.ext₀ rfl
  have H0 := hh 0
  have H1 := hh 1
  rw [h0, SSet.op_δ] at H0
  rw [h1, SSet.op_δ] at H1
  have hs : e.obj 0 = forkVert f y :=
    (congrArg (fun v : forkNerve.op _⦋0⦌ ↦ (SSet.opObjEquiv v).obj 0) H0).symm
  have ht : e.obj 1 = forkVert f x :=
    (congrArg (fun v : forkNerve.op _⦋0⦌ ↦ (SSet.opObjEquiv v).obj 0) H1).symm
  exact ⟨eqToHom hs.symm ≫ e.map' 0 1 ≫ eqToHom ht⟩

private theorem forkVert_surj (s : forkNerve ≅ forkNerve.op) :
    Function.Surjective (forkVert s.hom) := by
  intro y
  let v : forkNerve.op _⦋0⦌ := SSet.opObjEquiv.symm (ComposableArrows.mk₀ y)
  let w := s.inv.app (op ⦋0⦌) v
  refine ⟨w.obj 0, ?_⟩
  have hw : ComposableArrows.mk₀ (w.obj 0) = w := ComposableArrows.ext₀ rfl
  unfold forkVert
  rw [hw]
  exact congrArg (fun t : forkNerve.op _⦋0⦌ ↦ (SSet.opObjEquiv t).obj 0)
    ((s.app (op ⦋0⦌)).toEquiv.apply_symm_apply v)

private def forkFromZero (z : WalkingSpan) : WalkingSpan.zero ⟶ z := by
  cases z with
  | none => exact 𝟙 _
  | some i => exact WidePushoutShape.Hom.init i

/-- The nerve of the walking span is not isomorphic to its opposite: `zero` has arrows to all
three vertices, whereas no vertex of the walking span receives arrows from both `left` and
`right`. -/
theorem forkNerve_not_self_opposite : IsEmpty (forkNerve ≅ forkNerve.op) := by
  constructor
  intro s
  have every (y : WalkingSpan) : Nonempty (y ⟶ forkVert s.hom WalkingSpan.zero) := by
    obtain ⟨x, rfl⟩ := forkVert_surj s y
    exact forkRevEdge s.hom (forkFromZero x)
  have l := every WalkingSpan.left
  have r := every WalkingSpan.right
  cases h : forkVert s.hom WalkingSpan.zero with
  | none =>
    rw [h] at l
    obtain ⟨a⟩ := l
    change WidePushoutShape.Hom (some WalkingPair.left) none at a
    cases a
  | some k =>
    cases k with
    | left =>
      rw [h] at r
      obtain ⟨a⟩ := r
      change WidePushoutShape.Hom (some WalkingPair.right) (some WalkingPair.left) at a
      cases a
    | right =>
      rw [h] at l
      obtain ⟨a⟩ := l
      change WidePushoutShape.Hom (some WalkingPair.left) (some WalkingPair.right) at a
      cases a

/-- The `Fin 2`-indexed simplicial diagram `Δ[0] ⟶ nerve WalkingSpan` picking `WalkingSpan.zero`. -/
def forkArrowDiagram : ComposableArrows SSet.{0} 1 :=
  ComposableArrows.mk₁
    (SSet.const (Y := forkNerve) (ComposableArrows.mk₀ WalkingSpan.zero) :
      (Δ[0] : SSet.{0}) ⟶ forkNerve)

/-- Moving negative control (unmarked case): `forkArrowDiagram` is not isomorphic to its
objectwise opposite `oppositeSimplicialDiagram forkArrowDiagram`. -/
theorem forkArrowDiagram_not_self_opposite :
    IsEmpty (forkArrowDiagram ≅ oppositeSimplicialDiagram forkArrowDiagram) :=
  ⟨fun i ↦ forkNerve_not_self_opposite.false (i.app (1 : Fin 2))⟩

/-! ### 4. Negative controls for marked simplicial diagrams -/

/-- Marked negative control inherited from `forkNerve ≇ forkNerveᵒᵖ` via `flat`. -/
theorem flatForkArrowDiagram_not_self_opposite :
    IsEmpty ((forkArrowDiagram ⋙ MarkedSSet.flat) ≅
      oppositeMarkedDiagram (forkArrowDiagram ⋙ MarkedSSet.flat)) :=
  ⟨fun i ↦ forkArrowDiagram_not_self_opposite.false
    (Functor.isoWhiskerRight i MarkedSSet.forget ≪≫
      oppositeMarkedDiagramForgetIso (forkArrowDiagram ⋙ MarkedSSet.flat))⟩

/-- Marked negative control inherited from `forkNerve ≇ forkNerveᵒᵖ` via `sharp`. -/
theorem sharpForkArrowDiagram_not_self_opposite :
    IsEmpty ((forkArrowDiagram ⋙ MarkedSSet.sharp) ≅
      oppositeMarkedDiagram (forkArrowDiagram ⋙ MarkedSSet.sharp)) :=
  ⟨fun i ↦ forkArrowDiagram_not_self_opposite.false
    (Functor.isoWhiskerRight i MarkedSSet.forget ≪≫
      oppositeMarkedDiagramForgetIso (forkArrowDiagram ⋙ MarkedSSet.sharp))⟩

/-- Marked negative control inherited from `forkNerve ≇ forkNerveᵒᵖ` via the natural
quasicategory marking `c ↦ f(c)♮`. -/
theorem naturalForkArrowDiagram_not_self_opposite :
    let hf : ∀ i, (forkArrowDiagram.obj i).Quasicategory := fun i ↦ by
      fin_cases i
      · exact HigherToposTheory.quasicategory_stdSimplex 0
      · change (nerve WalkingSpan).Quasicategory
        infer_instance
    IsEmpty (naturalQuasicategoryDiagram forkArrowDiagram hf ≅
      oppositeMarkedDiagram (naturalQuasicategoryDiagram forkArrowDiagram hf)) := by
  intro hf
  exact ⟨fun i ↦ forkArrowDiagram_not_self_opposite.false
    (Functor.isoWhiskerRight i MarkedSSet.forget ≪≫
      oppositeMarkedDiagramForgetIso (naturalQuasicategoryDiagram forkArrowDiagram hf))⟩

/-- The `Fin 2`-indexed marked diagram `{1}♭ ⟶ (Δ¹)♯` given by `MarkedSSet.lastHornInclusion 0`. -/
def markedGeneratorDiagram : ComposableArrows MarkedSSet.{0} 1 :=
  ComposableArrows.mk₁ (MarkedSSet.lastHornInclusion.{0} 0)

/-- Purely marked moving negative control: even though `(Δ¹)♯` is self-opposite,
`markedGeneratorDiagram` is not isomorphic to `oppositeMarkedDiagram markedGeneratorDiagram`,
because its arrow is marked anodyne while its objectwise opposite arrow is not (HTT Remark
3.1.1.2). -/
theorem markedGeneratorDiagram_not_self_opposite :
    IsEmpty (markedGeneratorDiagram ≅ oppositeMarkedDiagram markedGeneratorDiagram) := by
  constructor
  intro e
  have hnat :
      markedGeneratorDiagram.map arrow01 ≫ e.hom.app (1 : Fin 2) =
        e.hom.app (0 : Fin 2) ≫ (oppositeMarkedDiagram markedGeneratorDiagram).map arrow01 :=
    e.hom.naturality arrow01
  have hma : MarkedSSet.markedAnodyne (markedGeneratorDiagram.map arrow01) := by
    simpa [markedGeneratorDiagram, arrow01] using MarkedSSet.markedAnodyne_lastHornInclusion.{0} 0
  have hret : RetractArrow ((oppositeMarkedDiagram markedGeneratorDiagram).map arrow01)
      (markedGeneratorDiagram.map arrow01) :=
    { i := Arrow.homMk (e.inv.app (0 : Fin 2)) (e.inv.app (1 : Fin 2)) (by
        exact (e.inv.naturality arrow01).symm)
      r := Arrow.homMk (e.hom.app (0 : Fin 2)) (e.hom.app (1 : Fin 2)) hnat.symm
      retract := by
        apply Arrow.hom_ext
        · exact Iso.inv_hom_id_app e (0 : Fin 2)
        · exact Iso.inv_hom_id_app e (1 : Fin 2) }
  have hop : MarkedSSet.markedAnodyne
      ((oppositeMarkedDiagram markedGeneratorDiagram).map arrow01) :=
    MorphismProperty.of_retract hret hma
  exact MarkedSSet.not_markedAnodyne_oppositeFunctor_map_lastHornInclusion_zero
    (by simpa [markedGeneratorDiagram, arrow01] using hop)

end

end OppositeDiagramNotationExamples
