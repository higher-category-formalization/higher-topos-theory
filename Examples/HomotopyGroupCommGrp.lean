module

import HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
import all Examples.EilenbergMacLaneClassification

/-!
# The second homotopy group of an Eilenberg-MacLane space

Every commutative group `G` is the homotopy group `π₂(x)` of a pointed space `v : 1 ⟶ x` in
`EM_2(𝒮)`. Here `π₂(x)` is the group object of the slice over `x` in Definition 6.5.1.1 of HTT, with
the group structure of `x ^ S² ⟶ x`, and its pullback along `v` is the discrete space `G`, as a
group object. We take `G = ℤ/2`, and check that the group object `G` is not trivial.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.EilenbergMacLaneClassification
open scoped Simplicial MonObj

namespace HigherToposTheory.Examples.HomotopyGroupCommGrp

noncomputable section

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

/-- Every commutative group comes from a commutative group object of the category of discrete
spaces. -/
theorem exists_commGrp (G : Type) [CommGroup G] :
    ∃ A : CommGrp Disc.{0}, Nonempty (groupOfDiscrete.obj A.toGrp ≃* G) := by
  let E : Disc.{0} ≌ Type := components.{0}.asEquivalence
  let _ : E.functor.Braided := .ofChosenFiniteProducts _
  let _ : E.inverse.Braided := .ofChosenFiniteProducts _
  let B : CommGrp Type := commGrpTypeEquivalenceCommGrp.inverse.obj (CommGrpCat.of G)
  let i : E.functor.mapGrp.obj (E.inverse.mapCommGrp.obj B).toGrp ≅ B.toGrp :=
    (CommGrp.forget₂Grp _).mapIso (E.mapCommGrp.counitIso.app B)
  let j : groupOfDiscrete.obj (E.inverse.mapCommGrp.obj B).toGrp ≅ GrpCat.of G :=
    GrpTypeEquivalenceGrp.functor.mapIso i ≪≫ grpTypeEquivalenceGrp.counitIso.app (GrpCat.of G)
  exact ⟨E.inverse.mapCommGrp.obj B, ⟨j.groupIsoToMulEquiv⟩⟩

instance : HasFiniteProducts spaces.{0}.HomotopyCategory :=
  isInfinityTopos_spaces.hasFiniteProducts_homotopyCategory

instance : (discreteObjectsInclusion spaces.{0}).Monoidal :=
  have := spacesAmbient.{0}.quasicategory
  have := preservesFiniteProducts_discreteObjectsInclusion spacesAmbient.{0}.admitsFiniteColimits_op
  .ofChosenFiniteProducts _

/-- Every commutative group object of the category of discrete spaces is the second homotopy group
of an Eilenberg-MacLane space of degree `2`, with the group structure of the homotopy group. -/
theorem exists_homotopyGroup_iso (A : CommGrp Disc.{0}) :
    ∃ v : (eilenbergMacLaneObjects spaces.{0} 2 : SSet.{1}) _⦋0⦌,
      ∀ [CartesianMonoidalCategory (simplicialOvercategory (SSet.const ((arrowEndpoint spaces.{0}
          1).app (op ⦋0⦌) v.1) : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).HomotopyCategory]
        (P : SlicePullback (SSet.const _) (SSet.const _)
          (SSet.yonedaEquiv.symm (arrowVertexEdge v.1).edge)) [P.fibreFunctor.Monoidal]
        (k : (∂Δ[3] : SSet.{1}) _⦋0⦌)
        {t : (simplicialOvercategory (SSet.const ((arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) v.1) :
          (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌}
        {b : Edge (overcategoryVertex (Edge.id _)) t} (_ : IsSphereHomotopyGroup 2 k b)
        {q : simplicialJoin (Δ[0] : SSet.{1}) (∂Δ[3] : SSet.{1}) ⟶ spaces.{0}}
        (hq : simplicialJoinInr _ _ ≫ q = SSet.const _) (hlim : IsLimitDiagram q),
        letI := sphereEvaluationGrpObj hq hlim
        ∃ (_ : GrpObj (HomotopyCategory.mk t))
          (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex 2)) t),
          IsMonHom (homMk τ) ∧ Nonempty (P.fibreFunctor.mapGrp.obj ⟨HomotopyCategory.mk t⟩ ≅
            (discreteObjectsInclusion spaces.{0}).mapGrp.obj A.toGrp) := by
  have := spacesAmbient.{0}.quasicategory
  have : (eilenbergMacLaneObjects spaces.{0} 2 : SSet.{1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects _ _
  obtain ⟨F, hF, h⟩ := isInfinityTopos_spaces.{0}.exists_homotopyGroupFunctor_commGrp 0
  have := hF.isEquivalence_mapHomotopyCategory
  let y : (nerve (CommGrp Disc.{0})) _⦋0⦌ := nerveEquiv.symm A
  obtain ⟨p, ⟨e⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := mapHomotopyCategory F) (HomotopyCategory.mk y)
  obtain ⟨j⟩ := nonempty_iso_of_homotopyCategory (D := CommGrp Disc.{0})
    (x := F.app (op ⦋0⦌) (HomotopyCategory.objEquiv p)) (y := y) ⟨e⟩
  refine ⟨HomotopyCategory.objEquiv p, fun P _ k t b hb q hq hlim ↦ ?_⟩
  obtain ⟨G, τ, -, hG, -, ⟨i⟩⟩ := h (HomotopyCategory.objEquiv p) P k hb hq hlim
  exact ⟨G, τ, hG, ⟨i.symm ≪≫ (discreteObjectsInclusion spaces.{0}).mapGrp.mapIso
    ((CommGrp.forget₂Grp _).mapIso j)⟩⟩

-- The group `ℤ/2` comes from a commutative group object of the category of discrete spaces, and the
-- underlying object is not a point.
example : ∃ A : CommGrp Disc.{0},
    Nonempty (groupOfDiscrete.obj A.toGrp ≃* Multiplicative (ZMod 2)) ∧
    IsEmpty (IsTerminal A.X) := by
  obtain ⟨A, ⟨φ⟩⟩ := exists_commGrp (Multiplicative (ZMod 2))
  refine ⟨A, ⟨φ⟩, ⟨fun h ↦ ?_⟩⟩
  let e := (h.isTerminalObj components.{0}).uniqueUpToIso Types.isTerminalPUnit
  have : Subsingleton (components.obj A.X) := e.toEquiv.subsingleton
  have h01 : (Multiplicative.ofAdd 0 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 :=
    φ.symm.injective (Subsingleton.elim (α := components.obj A.X) _ _)
  exact absurd h01 (by decide)

end

end HigherToposTheory.Examples.HomotopyGroupCommGrp
