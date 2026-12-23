module

public import HigherToposTheory.Chapter3.OrdinaryFreshIdentityFunctor
public import HigherToposTheory.Chapter3.MarkedMixedDiagonalWeakEquivalence
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityFunctor

public section

open CategoryTheory HomotopicalAlgebra Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.FreshIdentity

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev N := nerveFunctor.{u, u}

/-- The original ordinary nerve in each vertical degree. -/
def ordinaryNerves : SimplicialObject Cat.{u, u} ⥤ SimplicialObject SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj N

/-- The nerve with fresh horizontal identities in each vertical degree. -/
def freshNerves : SimplicialObject Cat.{u, u} ⥤ SimplicialObject SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (catFunctor.{u} ⋙ N)

/-- The ordinary collapse is natural over all vertical operators and
all original maps of simplicial diagrams of categories. -/
def collapseNerves : freshNerves.{u} ⟶ ordinaryNerves.{u} where
  app X := {
    app d := N.map (catCollapse.app (X.obj d))
    naturality _ _ f := by
      change N.map (catFunctor.map (X.map f)) ≫ N.map (catCollapse.app _) =
        N.map (catCollapse.app _) ≫ N.map (X.map f)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg N.map (catCollapse.naturality (X.map f)) }
  naturality _ _ f := by
    apply NatTrans.ext
    funext d
    change N.map (catFunctor.map (f.app d)) ≫ N.map (catCollapse.app _) =
      N.map (catCollapse.app _) ≫ N.map (f.app d)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg N.map (catCollapse.naturality (f.app d))

/-- The simultaneous collapse of the original full and core rows. -/
def collapseNervesArrow (X : Arrow (SimplicialObject Cat.{u, u})) :
    Arrow.mk (freshNerves.map X.hom) ⟶ Arrow.mk (ordinaryNerves.map X.hom) :=
  Arrow.homMk (collapseNerves.app X.left) (collapseNerves.app X.right)
    (collapseNerves.naturality X.hom).symm

theorem geometricWeakEquivalences_collapseNerves_app (X : SimplicialObject Cat.{u, u})
    (d : SimplexCategoryᵒᵖ) :
    simplicialGeometricWeakEquivalences ((collapseNerves.app X).app d) :=
  geometricWeakEquivalences_collapse (C := X.obj d)

/-- The genuine geometric collapse of a pair of ordinary nerves induces
a marked Cartesian equivalence on the original mixed marking. -/
theorem weakEquivalence_mixedDiagonalMarking_collapseNervesArrow [ModelCategory MarkedSSet.{u}]
    (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u})
    (X : Arrow (SimplicialObject Cat.{u, u})) :
    WeakEquivalence (MarkedSSet.mixedDiagonalMarkingFunctor.map (collapseNervesArrow X)) :=
  MarkedSSet.weakEquivalence_mixedDiagonalMarkingMap hC hW _
    (geometricWeakEquivalences_collapseNerves_app X.left)
    (geometricWeakEquivalences_collapseNerves_app X.right)

end

end HigherToposTheory.FreshIdentity
