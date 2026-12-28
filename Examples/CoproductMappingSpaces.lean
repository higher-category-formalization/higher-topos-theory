module

import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.CoproductMappingSpaces
import all HigherToposTheory.Chapter4.StrongRetractionColimit

/-!
# Examples for the mapping space characterization of coproducts (HTT §4.4.1)

- The hypothesis can be met: in every ∞-category the constant cone at an object `v` over a family
  with one member is a coproduct diagram. So precomposition with its leg is an isomorphism
  `Map(v, z) ⟶ ∏ Map(v, z)` in the homotopy category of spaces, for every `z`.
- The converse direction accepts the hypothesis written with the composition law
  `cylinderPostcomposition`, because `cylinderPrecomposition` is exposed.
- The criterion detects cones which are not coproduct diagrams: in `Δ¹` a cone over the empty
  family with cone point `1` is not a coproduct diagram, since `Map(1, 0)` is empty and the empty
  product is a point. In other words `1` is not an initial object of `Δ¹`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CoproductMappingSpaces

universe u

/-- The constant cone at `v` over a family with one member is a coproduct diagram. -/
theorem isCoproductDiagram_const {A : Type u} [Unique A] {C : SSet.{u}} [C.Quasicategory]
    (v : C _⦋0⦌) :
    IsCoproductDiagram
      (SSet.const v : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C) := by
  let e : nerve (Discrete A) ≅ (Δ[0] : SSet.{u}) :=
    discreteNerveIsoCoproduct A ≪≫ coproductUniqueIso _
  have h := (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) _).1
    (isColimitDiagram_constPoint v)
  rwa [SSet.comp_const] at h

/-- Precomposition with the leg of the constant cone is an isomorphism in the homotopy category
of spaces. -/
example {A : Type u} [Unique A] {C : SSet.{u}} [C.Quasicategory] (v z : C _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (Pi.lift fun α : A ↦ cylinderPrecomposition
      (colimitConeLeg (SSet.const v : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C)
        (discreteVertex α)) z)) :=
  (isCoproductDiagram_iff_isIso_cylinderPrecomposition _).1 (isCoproductDiagram_const v) z

/-- The converse direction applies to a hypothesis stated with the composition law: the
definition of `cylinderPrecomposition` unfolds for a module which imports it. -/
example {A : Type u} {C : SSet.{u}} [C.Quasicategory]
    (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C)
    (h : ∀ z : C _⦋0⦌, IsIso (toKanHomotopyCategory.map (Pi.lift fun α : A ↦
      CartesianMonoidalCategory.lift
        (edgeFamily _ (colimitConeLeg q (discreteVertex α))) (𝟙 _) ≫
          cylinderPostcomposition _ _ z))) :
    IsCoproductDiagram q :=
  (isCoproductDiagram_iff_isIso_cylinderPrecomposition q).2 h

/-- There is no edge from `1` to `0` in `Δ¹`. -/
private theorem isEmpty_edge_one_zero :
    IsEmpty ((Δ[1] : SSet.{u}).Edge (stdSimplex.obj₀Equiv.symm 1)
      (stdSimplex.obj₀Equiv.symm 0)) := by
  refine ⟨fun e ↦ ?_⟩
  have h₀ := DFunLike.congr_fun e.src_eq 0
  have h₁ := DFunLike.congr_fun e.tgt_eq 0
  have hm := (stdSimplex.asOrderHom e.edge).monotone (show (0 : Fin 2) ≤ 1 by decide)
  have a : stdSimplex.asOrderHom e.edge 0 = 1 := h₀
  have b : stdSimplex.asOrderHom e.edge 1 = 0 := h₁
  rw [a, b] at hm
  exact absurd hm (by decide)

/-- A cone in `Δ¹` over the empty family with cone point `1` is not a coproduct diagram. -/
theorem not_isCoproductDiagram_empty {A : Type u} [IsEmpty A]
    (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (hq : colimitConeApex q = stdSimplex.obj₀Equiv.symm 1) : ¬ IsCoproductDiagram q := by
  intro h
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hz := (isCoproductDiagram_iff_isIso_cylinderPrecomposition q).1 h z
  have (α : A) : (cylinderMappingFiber
      ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex α)) z).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  have := kanComplex_pi (fun α : A ↦ cylinderMappingFiber
      ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex α)) z) inferInstance
  have := cylinderMappingFiber_kanComplex (colimitConeApex q) z
  obtain ⟨g, -, -⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 hz
  let x : (Δ[0] : SSet.{u}) ⟶ cylinderMappingFiber (colimitConeApex q) z :=
    Pi.lift (fun α : A ↦ isEmptyElim α) ≫ g
  have e := cylinderMappingFiberVertexEquiv _ _ (SSet.yonedaEquiv x)
  rw [hq] at e
  exact isEmpty_edge_one_zero.false e

end HigherToposTheory.Examples.CoproductMappingSpaces
