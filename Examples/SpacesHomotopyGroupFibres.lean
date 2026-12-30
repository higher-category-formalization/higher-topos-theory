module

import HigherToposTheory.Chapter6.SpacesPullbacks
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SpacesSphereHomotopyGroups
import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
import all Examples.SimplicialHomotopyGroups

/-!
# The fibre of `π₁(BG)`

For a group `G`, the nerve `BG` of the one-object groupoid is an Eilenberg–MacLane space `K(G, 1)`.
We consider the homotopy group `π₁(BG)` of HTT Definition 6.5.1.1, an object of the slice of
`spaces` over `BG`. By HTT Remark 6.5.1.6, its pullback to the point is a discrete space. We show
that this space has the elements of `G` as path components, and that its base point is `1`. So the
fibre is not a point if `G` is not trivial.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SimplicialHomotopyGroups
open scoped Simplicial

namespace HigherToposTheory.Examples.SpacesHomotopyGroupFibres

variable (G : Type) [Group G]

instance : (BG G).KanComplex := by
  refine (kanComplex_iff_quasicategory_and_homotopyGroupoid _).2 ⟨inferInstance, ⟨fun f ↦ ?_⟩⟩
  let E : (nerve (SingleObj G)).HomotopyCategory ≌ SingleObj G :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of (SingleObj G)))
  have : IsIso (E.functor.map f) := inferInstance
  exact isIso_of_fully_faithful E.functor f

/-- The Eilenberg–MacLane space `K(G, 1)`. -/
abbrev bgSpace : KanCat.{0} := KanCat.of (BG G)

variable {G}

/-- Every pointed edge of `BG` is given by an element of `G`. -/
theorem edge_arrow (p : (BG G).PtSimplex 1 (pt G)) : edge (arrow p) = p := by
  ext : 1
  apply yonedaEquiv.injective
  exact ComposableArrows.ext₁ rfl rfl (by simp [edge, arrow]; rfl)

theorem bijective_mk_edge :
    Function.Bijective fun g : G ↦ SimplicialHomotopyGroup.mk (edge g) := by
  refine ⟨mk_edge_injective, fun c ↦ ?_⟩
  induction c using SimplicialHomotopyGroup.induction_on with | h p =>
  exact ⟨arrow p, congrArg _ (edge_arrow p)⟩

variable (G) in
/-- The fibre of `π₁(BG)` over the point is discrete with set of components `G`, and its base point
is the neutral element. -/
theorem exists_π₁_fibre (k : (∂Δ[2] : SSet.{1}) _⦋0⦌) :
    ∃ (t : (simplicialOvercategory
        (SSet.const (spaces.ofKan (bgSpace G)) : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id (spaces.ofKan (bgSpace G)))) t)
      (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{0}))
        (SSet.const (spaces.ofKan (bgSpace G)))
        (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom (Y := bgSpace G) (pt G))).edge)),
      IsSphereHomotopyGroup 1 k b ∧ IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) t) ∧
      ∃ e : G ≃ spacesπ₀.obj (HomotopyCategory.mk
          (sliceTotalSpace (P.functor.app (op ⦋0⦌) t))),
        ∀ c, spacesπ₀.map
          (homMk ((b.map P.functor).map (simplicialOvercategoryProjection _))) c = e 1 := by
  obtain ⟨t, b, hb⟩ :=
    isInfinityTopos_spaces.{0}.exists_isSphereHomotopyGroup (spaces.ofKan (bgSpace G)) 1 k
  obtain ⟨P⟩ := nonempty_slicePullback spaces_arrowTarget_isCartesianFibration
    (spacesEdgeOfHom (pointHom (Y := bgSpace G) (pt G)))
  obtain ⟨ht, -, -, E, -, -, -, hE⟩ := hb.exists_equiv_simplicialHomotopyGroup P
  refine ⟨t, b, P, hb, ht, (Equiv.ofBijective _ bijective_mk_edge).trans E, fun c ↦ ?_⟩
  have h : edge (1 : G) = .const := by
    rw [← edge_arrow .const, arrow_const]
  exact (hE c).trans (congrArg (fun p ↦ E (SimplicialHomotopyGroup.mk p)) h.symm)

/-- For `G = ℤ/2` the fibre has two path components. -/
example (k : (∂Δ[2] : SSet.{1}) _⦋0⦌) :
    ∃ (t : (simplicialOvercategory (SSet.const (spaces.ofKan (bgSpace
        (Multiplicative (ZMod 2)))) : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id _)) t)
      (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{0})) (SSet.const (spaces.ofKan _))
        (SSet.yonedaEquiv.symm (spacesEdgeOfHom
          (pointHom (Y := bgSpace (Multiplicative (ZMod 2))) (pt _))).edge)),
      IsSphereHomotopyGroup 1 k b ∧ Nat.card (spacesπ₀.obj (HomotopyCategory.mk
          (sliceTotalSpace (P.functor.app (op ⦋0⦌) t)))) = 2 := by
  obtain ⟨t, b, P, hb, -, e, -⟩ := exists_π₁_fibre (Multiplicative (ZMod 2)) k
  exact ⟨t, b, P, hb, (Nat.card_congr e).symm.trans (Nat.card_zmod 2)⟩

end HigherToposTheory.Examples.SpacesHomotopyGroupFibres
