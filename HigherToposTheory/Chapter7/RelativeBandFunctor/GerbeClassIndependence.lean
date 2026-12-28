module

public import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# Independence of the projected gerbe class (HTT Remark 7.2.2.28)

For a fixed universal vertex, projecting an edge into it gives a morphism in the
homotopy category of the base. Finality alone suffices for independence, even
without assuming that the projection is a right fibration.
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

private theorem cancelVertical {X : SSet.{u}} {x y t k : X _⦋0⦌}
    (a : Edge x k) (b : Edge y k) (e : Edge x y) (hx : x = t) (hy : y = t)
    (he : e.ofEq hx hy = Edge.id t) (h : homMk a = homMk e ≫ homMk b) :
    homMk (a.ofEq hx rfl) = homMk (b.ofEq hy rfl) := by
  subst x y
  change e = Edge.id t at he
  rw [he, HomotopyCategory.homMk_id, Category.id_comp] at h
  exact h

variable {E X : SSet.{u}} (p : E ⟶ X) {v z w : E _⦋0⦌} (hv : IsFinal E v)
    {t : X _⦋0⦌}

include hv

/-- Moving the source along an edge over the identity of `t` preserves the class. -/
public theorem projectedClass_eq_of_vertical (hz : p.app (op ⦋0⦌) z = t)
    (hw : p.app (op ⦋0⦌) w = t) (e : Edge z w)
    (he : (e.map p).ofEq hz hw = Edge.id t) (a : Edge z v) (b : Edge w v) :
    homMk ((a.map p).ofEq hz rfl) = homMk ((b.map p).ofEq hw rfl) := by
  apply cancelVertical _ _ _ hz hw he
  obtain ⟨h⟩ := (SimplicialMap.isHFinal_of_isFinal hv).isTerminal_homotopyCategory
  have hcomp := congrArg (SSet.mapHomotopyCategory p).map
    (h.hom_ext (homMk a) (homMk e ≫ homMk b))
  rw [Functor.map_comp] at hcomp
  exact hcomp

/-- The projected class is independent of the edge chosen into the universal vertex. -/
public theorem projectedClass_eq (hz : p.app (op ⦋0⦌) z = t) (a b : Edge z v) :
    homMk ((a.map p).ofEq hz rfl) = homMk ((b.map p).ofEq hz rfl) := by
  apply projectedClass_eq_of_vertical p hv hz hz (Edge.id z) _ a b
  subst t
  exact Edge.map_id _ _

end HigherToposTheory.RelativeBandFunctor
