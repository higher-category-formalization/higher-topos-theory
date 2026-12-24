module

import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupIsomorphism

/-!
# The homotopy groups of a space and of the corresponding object of the ∞-topos of spaces

Let `X` be a Kan complex and `n ≥ 1`. The object `X` of the ∞-topos of spaces has a homotopy group
`(t, b)` in the sense of HTT Definition 6.5.1.1, and for every vertex `x` of `X` the path components
of the fibre `x^* t` form a group which is isomorphic to the simplicial homotopy group `πₙ(X, x)`.
The multiplication on the components of the fibre is induced by the one of the group object `t`.
In particular, all these fibres are connected if and only if the simplicial homotopy groups of `X`
in degree `n` are trivial for all base points.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet
open MonoidalCategory CartesianMonoidalCategory
open SSet.HomotopyCategory (homMk)
open scoped Simplicial MonObj

universe u

namespace HigherToposTheory.Examples.SpacesHomotopyGroupsAsGroups

/-- The homotopy group of `X` in the ∞-topos of spaces has the simplicial homotopy groups of `X` as
its fibres. The group structures on the components of the fibres are induced by the multiplication
of one group object `t`. -/
theorem exists_homotopyGroup_mulEquiv (X : KanCat.{u}) (n : ℕ)
    (k : (∂Δ[n + 1 + 1] : SSet.{u + 1}) _⦋0⦌) :
    letI := X.property
    letI D := simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
    haveI hD : IsInfinityTopos.{u, u + 1} D :=
      isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces _
    letI := hD.hasFiniteProducts_homotopyCategory
    letI : CartesianMonoidalCategory D.HomotopyCategory := .ofHasFiniteProducts
    ∃ (t : D _⦋0⦌) (b : Edge (overcategoryVertex (Edge.id (spaces.ofKan X))) t)
      (_ : GrpObj (HomotopyCategory.mk t)),
      IsSphereHomotopyGroup (n + 1) k b ∧
      ∀ (x : X.obj _⦋0⦌) (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u}))
          (SSet.const (spaces.ofKan X))
            (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge)),
        ∃ _ : Group ((fibreComponentsFunctor P).obj (HomotopyCategory.mk t)),
          (∀ c, (fibreComponentsFunctor P).map μ[HomotopyCategory.mk t] c =
            (fibreComponentsFunctor P).map (fst _ _) c *
              (fibreComponentsFunctor P).map (snd _ _) c) ∧
          (∀ c, (fibreComponentsFunctor P).map (homMk b) c = 1) ∧
          Nonempty (SimplicialHomotopyGroup X.obj (n + 1) x ≃*
            (fibreComponentsFunctor P).obj (HomotopyCategory.mk t)) := by
  let := X.property
  let D := simplicialOvercategory
    (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  have hD : IsInfinityTopos.{u, u + 1} D :=
    isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces _
  let := hD.hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory D.HomotopyCategory := .ofHasFiniteProducts
  obtain ⟨t, b, hb⟩ := isInfinityTopos_spaces.exists_isSphereHomotopyGroup (spaces.ofKan X)
    (n + 1) k
  obtain ⟨q, κ, h, hlim, -⟩ := id hb
  obtain ⟨G, _, _, _, -, -, -, -, H⟩ :=
    hb.exists_mulEquiv_simplicialHomotopyGroup h.inr_comp_target hlim
  refine ⟨t, b, G, hb, fun x P ↦ ?_⟩
  obtain ⟨M, hM, h₁, E, -⟩ := H x P
  exact ⟨M, hM, h₁, ⟨E⟩⟩

/-- The fibres of the homotopy group are connected if and only if the simplicial homotopy groups are
trivial. -/
example (X : KanCat.{u}) (n : ℕ) (k : (∂Δ[n + 1 + 1] : SSet.{u + 1}) _⦋0⦌) :
    ∃ (t : (simplicialOvercategory
        (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id (spaces.ofKan X))) t),
      IsSphereHomotopyGroup (n + 1) k b ∧
      ∀ (x : X.obj _⦋0⦌) (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u}))
          (SSet.const (spaces.ofKan X))
            (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge)),
        Subsingleton (fibreComponents P t) ↔
          Subsingleton (SimplicialHomotopyGroup X.obj (n + 1) x) := by
  let := X.property
  obtain ⟨t, b, _, hb, h⟩ := exists_homotopyGroup_mulEquiv X n k
  refine ⟨t, b, hb, fun x P ↦ ?_⟩
  obtain ⟨_, -, -, ⟨E⟩⟩ := h x P
  exact E.toEquiv.subsingleton_congr.symm

end HigherToposTheory.Examples.SpacesHomotopyGroupsAsGroups
