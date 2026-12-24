module

import HigherToposTheory.Chapter6.SpacesPullbacks
import HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupsDetermined
import all Examples.SimplicialHomotopyGroups
import all Examples.SpacesHomotopyGroupFibres

/-!
# The comparison of homotopy groups is determined

Let `σ : X ^ Sⁿ ⟶ t` be the truncation which defines `πₙ(X)`, and let `E` be the bijection from
`πₙ(X, x)` to the path components of `x^* t` which is characterized by `σ`. We check that no other
bijection has the same property: if `s` is a permutation of `πₙ(X, x)` and `E ∘ s` has the property
of `E`, then `s` is the identity. For `X = B(ℤ/5)` and `n = 1` this excludes the permutations of
`ℤ/5` which fix `0` and are not the identity.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SimplicialHomotopyGroups
open HigherToposTheory.Examples.SpacesHomotopyGroupFibres
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.DeterminedHomotopyGroupComparison

variable {X : KanCat.{u}} {n : ℕ} {x : X.obj _⦋0⦌}
  {t : (simplicialOvercategory
    (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
  (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const (spaces.ofKan X))
    (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge))

/-- The property which characterizes the bijection given by `σ`. -/
def IsComparison (σ : Edge (sphereVertex X n) t) (E : SimplicialHomotopyGroup X.obj n x ≃
    spacesπ₀.obj (HomotopyCategory.mk (sliceTotalSpace (P.functor.app (op ⦋0⦌) t)))) : Prop :=
  ∀ κ, κ ≫ homMk (P.overEdge t) =
      homMk (pointedSphereSquare X n x) ≫ homMk (σ.map (ArrowsOver.ofTarget _)) →
    ∀ g, E g = pointedSphereComponents κ (equivPointedSphereMapSpace X x n g)

/-- A permutation of `πₙ(X, x)` which preserves the property is the identity. -/
theorem IsComparison.perm_eq_refl {σ : Edge (sphereVertex X n) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    {E : SimplicialHomotopyGroup X.obj n x ≃
      spacesπ₀.obj (HomotopyCategory.mk (sliceTotalSpace (P.functor.app (op ⦋0⦌) t)))}
    (hE : IsComparison P σ E) (s : Equiv.Perm (SimplicialHomotopyGroup X.obj n x))
    (hs : IsComparison P σ (s.trans E)) : s = Equiv.refl _ := by
  have h := (existsUnique_equiv_simplicialHomotopyGroup P hσ).unique hs hE
  exact Equiv.ext fun g ↦ E.injective (Equiv.congr_fun h g)

/-- The space `B(ℤ/5)`. The permutation of its fundamental group which exchanges the classes of `1`
and `2` fixes the neutral element, but it does not preserve the property. -/
example {t : (simplicialOvercategory (SSet.const (spaces.ofKan (bgSpace
      (Multiplicative (ZMod 5)))) : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌}
    (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{0})) (SSet.const (spaces.ofKan _))
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom
        (pointHom (Y := bgSpace (Multiplicative (ZMod 5))) (pt _))).edge))
    {σ : Edge (sphereVertex _ 1) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    {E : SimplicialHomotopyGroup (bgSpace (Multiplicative (ZMod 5))).obj 1 (pt _) ≃
      spacesπ₀.obj (HomotopyCategory.mk (sliceTotalSpace (P.functor.app (op ⦋0⦌) t)))}
    (hE : IsComparison P σ E)
    [DecidableEq (SimplicialHomotopyGroup (bgSpace (Multiplicative (ZMod 5))).obj 1 (pt _))] :
    ¬ IsComparison P σ ((Equiv.swap
      (SimplicialHomotopyGroup.mk (edge (Multiplicative.ofAdd (1 : ZMod 5))))
      (SimplicialHomotopyGroup.mk (edge (Multiplicative.ofAdd (2 : ZMod 5))))).trans E) := by
  intro hs
  have h := hE.perm_eq_refl P hσ _ hs
  rw [Equiv.swap_eq_refl_iff] at h
  exact absurd (mk_edge_injective h) (by decide)

end HigherToposTheory.Examples.DeterminedHomotopyGroupComparison
