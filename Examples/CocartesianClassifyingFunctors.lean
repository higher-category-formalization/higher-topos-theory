module

import HigherToposTheory.Chapter5.RelativeNerveClassifyingFunctors
import HigherToposTheory.Chapter5.AdjunctionEquivalences

/-!
# What classifies a coCartesian fibration

Examples for `HigherToposTheory.Chapter5.CocartesianClassifyingFunctors` and
`HigherToposTheory.Chapter5.RelativeNerveClassifyingFunctors`
([HTT](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=229) Definition 3.3.2.2).

Let `P` be the poset `{a, b, t}` with `a ≤ t` and `b ≤ t`. It has a greatest element and no least
element, so `N(P)` is not equivalent to `N(P)ᵒᵖ`.

* The coCartesian fibration `N(P) ⟶ Δ⁰` is classified by the vertex `N(P)` of `Cat∞`. With the
  printed clause of the definition it is classified by the vertex `N(P)ᵒᵖ`, and not by `N(P)`.
* The projection `N(P) × S ⟶ S` is classified by the constant functor with value `N(P)`.
* The relative nerve of the inclusion `{t} ⟶ P` is classified by the edge `Δ⁰ ⟶ N(P)` of `Cat∞`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open HigherToposTheory.PresentableFibrations LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CocartesianClassifyingFunctors

noncomputable section

/-- The poset `a ≤ t ≥ b`: the nonempty subsets of a set with two elements. -/
abbrev Wedge := {x : Bool × Bool // x ≠ (false, false)}

/-- The greatest element. -/
abbrev wedgeTop : Wedge := ⟨(true, true), by decide⟩

theorem le_wedgeTop (x : Wedge) : x ≤ wedgeTop := by revert x; decide

theorem not_exists_least : ¬ ∃ x : Wedge, ∀ y, x ≤ y := by decide

/-- The nerve of the poset, as a vertex of `Cat∞`. -/
def wedge : SmallQuasicategory.{0} := ⟨nerve Wedge, inferInstance⟩

private theorem le_of_edge {x y : (nerve Wedge) _⦋0⦌} (e : Edge x y) :
    nerveEquiv x ≤ nerveEquiv y := by
  let s : ComposableArrows Wedge 1 := e.edge
  have h₀ : nerveEquiv x = s.obj 0 := by rw [← e.src_eq]; rfl
  have h₁ : nerveEquiv y = s.obj 1 := by rw [← e.tgt_eq]; rfl
  rw [h₀, h₁]
  exact leOfHom (s.map (homOfLE (by decide)))

private def opEdge {x y : Wedge} (h : x ≤ y) :
    Edge (X := (nerve Wedge).op) (opObjEquiv.symm (nerveEquiv.symm y))
      (opObjEquiv.symm (nerveEquiv.symm x)) :=
  Edge.mk (opObjEquiv.symm (ComposableArrows.mk₁ (homOfLE h) : (nerve Wedge) _⦋1⦌))
    (by
      apply opObjEquiv.injective
      apply nerveEquiv.injective
      rfl)
    (by
      apply opObjEquiv.injective
      apply nerveEquiv.injective
      rfl)

/-- `N(P)ᵒᵖ` is not equivalent to `N(P)`. -/
theorem not_exists_equivalence_op_wedge :
    ¬ ∃ F : (nerve Wedge).op ⟶ nerve Wedge, SimplicialMap.IsCategoricalEquivalence F := by
  rintro ⟨F, hF⟩
  have : (nerve Wedge).op.Quasicategory := quasicategory_op
  obtain ⟨G, -, hG⟩ := (categoricalEquivalences_iff_exists_inverse F).1 hF.categoricalEquivalences
  obtain ⟨β, -⟩ := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hG).exists_homotopy
  refine not_exists_least ⟨nerveEquiv (F.app (op ⦋0⦌) (opObjEquiv.symm (nerveEquiv.symm wedgeTop))),
    fun y ↦ ?_⟩
  let z : (nerve Wedge).op _⦋0⦌ := G.app (op ⦋0⦌) (nerveEquiv.symm y)
  have h₁ : nerveEquiv (F.app (op ⦋0⦌) z) ≤ y :=
    le_of_edge (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy (nerveEquiv.symm y))
  have h₂ := le_of_edge ((opEdge (le_wedgeTop (nerveEquiv (opObjEquiv z)))).map F)
  have hz : opObjEquiv.symm (nerveEquiv.symm (nerveEquiv (opObjEquiv z))) = z :=
    (congrArg opObjEquiv.symm (nerveEquiv.symm_apply_apply _)).trans (opObjEquiv.symm_apply_apply z)
  rw [hz] at h₂
  exact h₂.trans h₁

/-- `N(P)` over a point is classified by the vertex `N(P)`. -/
theorem classifiesCocartesianFibration_wedge :
    ClassifiesCocartesianFibration (stdSimplex.isTerminalObj₀.from (nerve Wedge))
      (pointClassifier wedge) :=
  (classifiesCocartesianFibration_point_iff _ _).2 ⟨𝟙 (nerve Wedge), .of_isIso (𝟙 (nerve Wedge))⟩

/-- The printed clause of HTT Definition 3.3.2.2 fails for `N(P)` over a point and the vertex
`N(P)`, which has the correct value. -/
theorem not_literal_wedge :
    ¬ ClassifiesCartesianFibration (S := (Δ[0] : SSet.{0}).op)
      (opFunctor.map (stdSimplex.isTerminalObj₀.from (nerve Wedge)))
      (opFunctor.map (pointClassifier wedge) ≫ catInfinity.oppositeIso.hom) := fun h ↦
  not_exists_equivalence_op_wedge ((classifiesCartesianFibration_op_point_iff _ _).1 h)

/-- The printed clause holds for the vertex `N(P)ᵒᵖ`, which does not classify `N(P)`. -/
example : ClassifiesCartesianFibration (S := (Δ[0] : SSet.{0}).op)
      (opFunctor.map (stdSimplex.isTerminalObj₀.from (nerve Wedge)))
      (opFunctor.map (pointClassifier (oppositeQuasicategory wedge)) ≫
        catInfinity.oppositeIso.hom) ∧
    ¬ ClassifiesCocartesianFibration (stdSimplex.isTerminalObj₀.from (nerve Wedge))
      (pointClassifier (oppositeQuasicategory wedge)) :=
  ⟨(classifiesCartesianFibration_op_point_iff _ _).2
      ⟨(opFunctorCompOpFunctorIso.app (nerve Wedge)).hom,
        @SimplicialMap.IsCategoricalEquivalence.of_isIso _ _ _ (Iso.isIso_hom _)⟩,
    fun h ↦ not_exists_equivalence_op_wedge ((classifiesCocartesianFibration_point_iff _ _).1 h)⟩

/-- The projection `N(P) × S ⟶ S` is classified by the constant functor with value `N(P)`. -/
example (S : SSet.{0}) : ClassifiesCocartesianFibration (snd (nerve Wedge) S)
    (SSet.const (catInfinity.vertexEquiv.symm wedge)) := by
  have pb : IsPullback (fst (nerve Wedge) S) (snd (nerve Wedge) S)
      (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from S) :=
    IsPullback.of_is_product (tensorProductIsBinaryProduct _ _) stdSimplex.isTerminalObj₀
  exact classifiesCocartesianFibration_wedge.of_isPullback pb

/-- The diagram `{t} ⟶ P` of ∞-categories, indexed by `0 < 1`. -/
abbrev topDiagram : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (SSet.const (nerveEquiv.symm wedgeTop) : (Δ[0] : SSet.{0}) ⟶ nerve Wedge)

theorem quasicategory_topDiagram (i : Fin 2) : (topDiagram.obj i).Quasicategory := by
  fin_cases i
  · exact quasicategory_stdSimplex 0
  · exact (inferInstance : (nerve Wedge).Quasicategory)

/-- The relative nerve of `{t} ⟶ P` is classified by `N` of the diagram. Its literal opposite does
not classify the opposite fibration, since the values at `1` are not equivalent. -/
example : ClassifiesCocartesianFibration (relativeNerveProjection topDiagram)
      (strictQuasicategoryDiagramNerve topDiagram quasicategory_topDiagram) ∧
    ¬ ClassifiesCartesianFibration (S := (nerve (Fin 2)).op)
      (opFunctor.map (relativeNerveProjection topDiagram))
      (opFunctor.map (strictQuasicategoryDiagramNerve topDiagram quasicategory_topDiagram) ≫
        catInfinity.oppositeIso.hom) := by
  have h := classifiesCocartesianFibration_relativeNerveProjection topDiagram
    quasicategory_topDiagram
  refine ⟨h, fun h' ↦ not_exists_equivalence_op_wedge ?_⟩
  have h₂ := (classifiesCocartesianFibration_comp_catInfinityOpposite_iff.2 h').of_areHomotopic
    (areHomotopic_strictQuasicategoryDiagramNerve_comp_catInfinityOpposite _ _)
  have : InnerFibration (relativeNerveProjection topDiagram) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 h.1).1
  let fib := strictFiber (relativeNerveProjection topDiagram) (nerveEquiv.symm (1 : Fin 2))
  have : fib.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  have key {χ : (SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)) ⟶ catInfinity.{0}}
      (hχ : ClassifiesCocartesianFibration (relativeNerveProjection topDiagram) χ)
      {D : SmallQuasicategory.{0}} (hD : catInfinity.vertexEquiv
        (χ.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (1 : Fin 2)))) = D) :
      ∃ F : D.1 ⟶ fib, SimplicialMap.IsCategoricalEquivalence F :=
    hD ▸ hχ.exists_fiber_equivalence (nerveEquiv.symm 1)
  obtain ⟨F, hF⟩ := key h (strictQuasicategoryDiagramNerve_vertex _ _ 1)
  obtain ⟨F', hF'⟩ := key h₂ (strictQuasicategoryDiagramNerve_vertex _ _ 1)
  have : (topDiagram.obj 1).Quasicategory := quasicategory_topDiagram 1
  obtain ⟨G, h₃, h₄⟩ := (categoricalEquivalences_iff_exists_inverse F).1 hF.categoricalEquivalences
  exact ⟨F' ≫ G, .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
    hF'.categoricalEquivalences
      ((categoricalEquivalences_iff_exists_inverse G).2 ⟨F, h₄, h₃⟩))⟩

end

end HigherToposTheory.Examples.CocartesianClassifyingFunctors
