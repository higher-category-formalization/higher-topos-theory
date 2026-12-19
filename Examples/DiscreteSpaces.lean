import HigherToposTheory.Chapter1.DiscreteSpaces

open CategoryTheory CartesianMonoidalCategory EnrichedCategory EnrichedOrdinaryCategory
  HigherToposTheory MonoidalCategory Opposite
open scoped Simplicial

namespace DiscreteSpacesExamples

noncomputable section

universe u

-- The nerve and the space of Kan complexes use the same larger universe.
example : nerve (Type u) ⟶ spaces.{u} := discreteSpaces

example : discreteSpaces.{0}.app (op ⦋0⦌) (nerveEquiv.symm Bool) =
    spaces.ofKan (discreteKan Bool) := discreteSpaces_vertex Bool

private def flip : Bool ⟶ Bool := ↾Bool.not
private def forget : Bool ⟶ Bool := ↾fun _ ↦ false

-- Distinct functions give distinct edges in the actual space of Kan complexes.
example : discreteSpaces.{0}.app (op ⦋1⦌) (ComposableArrows.mk₁ flip) ≠
    discreteSpaces.{0}.app (op ⦋1⦌) (ComposableArrows.mk₁ forget) := by
  let e := discreteSpaces.{0}.app (op ⦋1⦌) (ComposableArrows.mk₁ flip)
  let e' := discreteSpaces.{0}.app (op ⦋1⦌) (ComposableArrows.mk₁ forget)
  let i : SimplicialThickening (ULift.{0} (Fin 2)) := ⟨⟨0⟩⟩
  let j : SimplicialThickening (ULift.{0} (Fin 2)) := ⟨⟨1⟩⟩
  change e ≠ e'
  intro h
  have hm : HEq (e.map i j) (e'.map i j) := by
    generalize e = x at h ⊢
    generalize e' = y at h ⊢
    subst y
    rfl
  let p : 𝟙_ SSet.{0} ⟶ (i ⟶[SSet.{0}] j) :=
    SSet.const (nerveEquiv.symm (thickeningEndpointPath i.as j.as (by decide)))
  have he : p ≫ e.map i j = p ≫ e'.map i j := congrArg (p ≫ ·) (eq_of_heq hm)
  have hfun : discreteKanFunctor.map flip = discreteKanFunctor.map forget :=
    (eHomEquiv SSet.{0}).injective
      ((discreteSpaces_edge_endpoint flip).symm.trans (he.trans (discreteSpaces_edge_endpoint forget)))
  have hap := congrArg (fun k : discreteKan Bool ⟶ discreteKan Bool ↦ k.hom.app (op ⦋0⦌) false) hfun
  exact (by decide : true ≠ false) hap

private abbrev triangle : spaces.{0} _⦋2⦌ :=
  discreteSpaces.{0}.app (op ⦋2⦌) (ComposableArrows.mk₂ flip forget)

-- The middle face of the actual triangle is the edge of the composite.
example : spaces.{0}.δ 1 triangle =
    discreteSpaces.{0}.app (op ⦋1⦌) (ComposableArrows.mk₁ (flip ≫ forget)) :=
  ((discreteSpaces.{0}.naturality_apply (SimplexCategory.δ 1).op
    (ComposableArrows.mk₂ flip forget)).symm).trans
      (congrArg (discreteSpaces.{0}.app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq flip forget))

-- The full Hom map over the long interval reflects the same composite.
example : triangle.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ =
    toUnit _ ≫ eHomEquiv SSet.{0} (discreteKanFunctor.map (flip ≫ forget)) := by
  let c : ComposableArrows KanCat.{0} 2 := ComposableArrows.mk₂ flip forget ⋙ discreteKanFunctor
  change (ordinaryChainSimplex c).map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ = _
  exact ordinaryChainSimplex_map c ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ (by decide)

end

end DiscreteSpacesExamples
