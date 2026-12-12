import HigherToposTheory

open CategoryTheory EnrichedCategory MonoidalCategory SSet Simplicial HigherToposTheory
open LeanFormalizations.Quasicategories.SimplicialComponents

namespace SimplicialOrdinaryActionTests
noncomputable section

-- Each hom is the walking arrow. Composition takes the maximum and
-- a round trip through the other object always has value one.
private abbrev I : SSet.{0} := Δ[1]
private def v (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private def turn (x y z : Bool) : Fin 2 := if x ≠ y ∧ y ≠ z then 1 else 0

private def mul (x y z : Bool) : I ⊗ I ⟶ I where
  app _ := ↾fun p ↦ stdSimplex.objMk
    (((stdSimplex.objEquiv p.1).toOrderHom ⊔ (stdSimplex.objEquiv p.2).toOrderHom) ⊔
      OrderHom.const _ (turn x y z))
  naturality _ _ _ := rfl

private theorem mul_left : ∀ x y (a : Fin 2), (0 ⊔ a) ⊔ turn x x y = a := by decide
private theorem mul_right : ∀ x y (a : Fin 2), (a ⊔ 0) ⊔ turn x y y = a := by decide
private theorem mul_assoc : ∀ x y z w (a b c : Fin 2),
    (a ⊔ ((b ⊔ c) ⊔ turn y z w)) ⊔ turn x y w =
    (((a ⊔ b) ⊔ turn x y z) ⊔ c) ⊔ turn x z w := by decide

local instance : EnrichedCategory SSet.{0} Bool where
  Hom _ _ := I
  id _ := SSet.const (v 0)
  comp := mul
  id_comp x y := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact mul_left x y ((stdSimplex.objEquiv a).toOrderHom i)
  comp_id x y := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact mul_right x y ((stdSimplex.objEquiv a).toOrderHom i)
  assoc x y z w := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    apply stdSimplex.objEquiv.injective
    ext i : 3
    symm
    exact mul_assoc x y z w ((stdSimplex.objEquiv a.1).toOrderHom i)
      ((stdSimplex.objEquiv a.2.1).toOrderHom i) ((stdSimplex.objEquiv a.2.2).toOrderHom i)

private def F : EnrichedFunctor SSet.{0} Bool Bool where
  obj _ := false
  map _ _ := SSet.const (v 0)
  map_id _ := rfl
  map_comp _ _ _ := rfl

private theorem segment : Joined (realizedVertex (v 1)) (realizedVertex (v 0)) := by
  let e : I.Edge (v 0) (v 1) := Edge.mk (stdSimplex.edge 1 0 1 (by decide))
    (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)
  have h := congrArg (realizationComponentEquiv I) (π₀.sound e).symm
  rw [realizationComponentEquiv_mk, realizationComponentEquiv_mk] at h
  exact Quotient.exact h

private theorem reach : SimplicialFunctor.IsEssentiallySurjective F := by
  apply (SimplicialFunctor.isEssentiallySurjective_iff F).2
  rintro (_ | _)
  · exact ⟨false, v 0, v 0, Joined.refl _, Joined.refl _⟩
  · exact ⟨false, v 0, v 0, segment, segment⟩

-- Between different objects there are no strict inverse vertices.
example (f : (false ⟶[SSet.{0}] true) _⦋0⦌) (g : (true ⟶[SSet.{0}] false) _⦋0⦌) :
    (eComp SSet.{0} false true false).app _ (f, g) ≠ (eId SSet.{0} false).app _ PUnit.unit := by
  intro h
  have z : ((stdSimplex.obj₀Equiv f ⊔ stdSimplex.obj₀Equiv g) ⊔ 1 : Fin 2) = 0 :=
    congrArg stdSimplex.obj₀Equiv h
  exact (by decide : ∀ a b : Fin 2, (a ⊔ b) ⊔ 1 ≠ 0) _ _ z

-- The collapse is a geometric equivalence on homs and misses the other object.
example : (componentFunctor F).IsEquivalence ∧ ¬ Function.Surjective F.obj := by
  have h : SimplicialFunctor.IsFullyFaithful F := by
    intro x y
    exact Localization.inverts _ simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_stdSimplex (m := ⦋1⦌) (n := ⦋1⦌) (F.map x y))
  refine ⟨(h.isEquivalence_iff F).2 reach, fun hs ↦ ?_⟩
  obtain ⟨x, hx⟩ := hs true
  exact Bool.false_ne_true hx

-- A map into the walking arrow which misses its final object has no such inverse pair.
private def point := SimplicialThickening.functor (OrderHom.const (Fin 1) (0 : Fin 2))

example : ¬ SimplicialFunctor.IsEssentiallySurjective point := by
  intro h
  obtain ⟨x, _, g, _, _⟩ := (SimplicialFunctor.isEssentiallySurjective_iff point).1 h ⟨1⟩
  exact (by decide : ¬ (1 : Fin 2) ≤ 0)
    (SimplicialThickening.Path.le (show SimplicialThickening.Path (1 : Fin 2) 0 from g.obj 0))

#print axioms HigherToposTheory.localizedSimplexProduct_apply
#print axioms HigherToposTheory.SimplicialFunctor.localizedHomEquiv_comp
#print axioms HigherToposTheory.SimplicialFunctor.isEssentiallySurjective_iff
#print axioms HigherToposTheory.SimplicialFunctor.IsFullyFaithful.isEquivalence_iff

end
end SimplicialOrdinaryActionTests
