module

import HigherToposTheory.Chapter7.HomotopyGroupGrp
import all Examples.EilenbergMacLaneClassification
import all Examples.HomotopyGroupCommGrp

/-!
# The fundamental group of an Eilenberg-MacLane space

Every group `G` is the fundamental group `π₁(x)` of a pointed space `v : 1 ⟶ x` in `EM_1(𝒮)`. Here
`π₁(x)` is the group object of the slice over `x` in Definition 6.5.1.1 of HTT, with the group
structure of `x ^ S¹ ⟶ x`, and its pullback along `v` is the discrete space `G`, as a group object.
We take the symmetric group on three letters, which is not commutative.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.EilenbergMacLaneClassification
open scoped Simplicial MonObj

namespace HigherToposTheory.Examples.HomotopyGroupGrp

noncomputable section

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts

/-- Every group object of the category of discrete spaces is the fundamental group of an
Eilenberg-MacLane space of degree `1`, with the group structure of the homotopy group. -/
theorem exists_homotopyGroup_iso (A : Grp Disc.{0}) :
    ∃ v : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) _⦋0⦌,
      ∀ [CartesianMonoidalCategory (simplicialOvercategory (SSet.const ((arrowEndpoint spaces.{0}
          1).app (op ⦋0⦌) v.1) : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).HomotopyCategory]
        (P : SlicePullback (SSet.const _) (SSet.const _)
          (SSet.yonedaEquiv.symm (arrowVertexEdge v.1).edge)) [P.fibreFunctor.Monoidal]
        (k : (∂Δ[2] : SSet.{1}) _⦋0⦌)
        {t : (simplicialOvercategory (SSet.const ((arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) v.1) :
          (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌}
        {b : Edge (overcategoryVertex (Edge.id _)) t} (_ : IsSphereHomotopyGroup 1 k b)
        {q : simplicialJoin (Δ[0] : SSet.{1}) (∂Δ[2] : SSet.{1}) ⟶ spaces.{0}}
        (hq : simplicialJoinInr _ _ ≫ q = SSet.const _) (hlim : IsLimitDiagram q),
        letI := sphereEvaluationGrpObj (n := 0) hq hlim
        ∃ (_ : GrpObj (HomotopyCategory.mk t))
          (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex 1)) t),
          IsMonHom (homMk τ) ∧ Nonempty (P.fibreFunctor.mapGrp.obj ⟨HomotopyCategory.mk t⟩ ≅
            (discreteObjectsInclusion spaces.{0}).mapGrp.obj A) := by
  have := spacesAmbient.{0}.quasicategory
  have : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects _ _
  obtain ⟨F, hF, h⟩ := isInfinityTopos_spaces.{0}.exists_homotopyGroupFunctor_grp
  have := hF.isEquivalence_mapHomotopyCategory
  let y : (nerve (Grp Disc.{0})) _⦋0⦌ := nerveEquiv.symm A
  obtain ⟨p, ⟨e⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := mapHomotopyCategory F) (HomotopyCategory.mk y)
  obtain ⟨j⟩ := nonempty_iso_of_homotopyCategory (D := Grp Disc.{0})
    (x := F.app (op ⦋0⦌) (HomotopyCategory.objEquiv p)) (y := y) ⟨e⟩
  refine ⟨HomotopyCategory.objEquiv p, fun P _ k t b hb q hq hlim ↦ ?_⟩
  obtain ⟨G, τ, -, hG, -, ⟨i⟩⟩ := h (HomotopyCategory.objEquiv p) P k hb hq hlim
  exact ⟨G, τ, hG, ⟨i.symm ≪≫ (discreteObjectsInclusion spaces.{0}).mapGrp.mapIso j⟩⟩

-- There is a group object of the category of discrete spaces for the symmetric group on three
-- letters, and its group is not commutative.
example : ∃ A : Grp Disc.{0}, Nonempty (groupOfDiscrete.obj A ≃* Equiv.Perm (Fin 3)) ∧
    ∃ a b : groupOfDiscrete.obj A, a * b ≠ b * a := by
  obtain ⟨A, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := groupOfDiscrete.{0})
    (GrpCat.of (Equiv.Perm (Fin 3)))
  let φ : groupOfDiscrete.obj A ≃* Equiv.Perm (Fin 3) := e.groupIsoToMulEquiv
  refine ⟨A, ⟨φ⟩, φ.symm (Equiv.swap 0 1), φ.symm (Equiv.swap 1 2), fun h ↦ ?_⟩
  rw [← map_mul, ← map_mul] at h
  exact absurd (φ.symm.injective h) (by decide)

end

end HigherToposTheory.Examples.HomotopyGroupGrp
