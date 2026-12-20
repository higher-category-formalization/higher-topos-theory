module

public import HigherToposTheory.Chapter2.NerveInnerFibrations
public import HigherToposTheory.Chapter2.NerveSimplices
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Unequal strict fibers of an inner fibration

For HTT Example 2.3.0.1 (April 2017, printed p. 96), take the nerve of the functor from
the one-object category that selects `false` in the codiscrete category on `Bool`.
The two base objects are isomorphic, but the strict pullback over `false` has a vertex
and the strict pullback over `true` has none.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace HigherToposTheory.UnequalStrictFibers

/-- The functor from the terminal category that selects `false`. -/
def selectFalse : Codiscrete Unit ⥤ Codiscrete Bool :=
  Codiscrete.functorOfFun (fun _ ↦ false)

/-- The two distinct objects specifying the base points are isomorphic. -/
def baseIso : Codiscrete.mk false ≅ Codiscrete.mk true :=
  Codiscrete.iso _ _

/-- The nerve of the selection functor is an inner fibration. -/
theorem innerFibration : SSet.InnerFibration (nerveMap selectFalse) :=
  innerFibration_nerveMap selectFalse

/-- The strict simplicial fiber over the point represented by `b`. -/
noncomputable abbrev fiber (b : Bool) : SSet.{0} :=
  pullback (nerveMap selectFalse) (NerveSimplices.point (Codiscrete.mk b))

/-- The unique object of the source supplies a vertex over `false`. -/
noncomputable def falseVertex : (fiber false) _⦋0⦌ :=
  SSet.yonedaEquiv
    (pullback.lift (NerveSimplices.point (Codiscrete.mk ())) (𝟙 _)
      ((NerveSimplices.point_map selectFalse _).trans (Category.id_comp _).symm))

/-- A vertex over `true` would project to an object sent to `true` by `selectFalse`. -/
theorem isEmpty_trueVertices : IsEmpty ((fiber true) _⦋0⦌) := by
  refine ⟨fun v ↦ ?_⟩
  let t := SSet.yonedaEquiv.symm v
  obtain ⟨x, hx⟩ := NerveSimplices.point_surjective (t ≫ pullback.fst _ _)
  have hs : t ≫ pullback.snd (nerveMap selectFalse)
      (NerveSimplices.point (Codiscrete.mk true)) = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h : NerveSimplices.point (selectFalse.obj x) =
      NerveSimplices.point (Codiscrete.mk true) := by
    rw [← NerveSimplices.point_map, hx, Category.assoc, pullback.condition,
      ← Category.assoc, hs, Category.id_comp]
  exact Bool.false_ne_true (congrArg Codiscrete.as (NerveSimplices.point_injective h))

/-- The actual strict fibers cannot be isomorphic, since a map would send the vertex over
`false` to a vertex over `true`. -/
theorem not_nonempty_iso : ¬ Nonempty (fiber false ≅ fiber true) := by
  rintro ⟨e⟩
  exact isEmpty_trueVertices.false (e.hom.app (op ⦋0⦌) falseVertex)

end HigherToposTheory.UnequalStrictFibers
