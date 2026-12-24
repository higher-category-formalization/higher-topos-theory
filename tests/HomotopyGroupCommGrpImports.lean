module

import HigherToposTheory.Chapter7.HomotopyGroupCommGrp

/-!
A `module` import of `HigherToposTheory.Chapter7.HomotopyGroupCommGrp` exposes the comparison of the
group structures of the homotopy groups with those of HTT Proposition 7.2.2.12 in degrees at least
two.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``SlicePullback.fibreFunctor, ``SlicePullback.preservesFiniteProducts_fibreFunctor,
    ``SlicePullback.fibreFunctorAt, ``discreteObjectsInclusion,
    ``preservesFiniteProducts_discreteObjectsInclusion, ``eilenbergMacLaneCommGrpFunctor,
    ``eilenbergMacLaneCommGrpFunctor_obj, ``isEquivalence_eilenbergMacLaneCommGrpFunctor,
    ``exists_natIso_eilenbergMacLaneCommGrpFunctor,
    ``IsInfinityTopos.nonempty_iso_eilenbergMacLaneToCommGrp,
    ``IsInfinityTopos.exists_homotopyGroupFunctor_commGrp,
    ``IsInfinityTopos.exists_iso_eilenbergMacLaneToCommGrp_comultiplication]

-- The fibre functor is visible: on objects it is the pullback of slices and the projection.
example {C : SSet.{u}} {s t : C _⦋0⦌} {z : SSet.Edge s t}
    (P : SlicePullback (SSet.const s) (SSet.const t) (SSet.yonedaEquiv.symm z.edge))
    (a : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    P.fibreFunctor.obj (HomotopyCategory.mk a) = HomotopyCategory.mk
      ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a)) :=
  rfl

-- The functor on homotopy categories is determined by `eilenbergMacLaneToCommGrp`, here on an edge.
example {C : SSet.{u}} [CartesianMonoidalCategory (discreteObjectsCategory C)]
    [BraidedCategory (discreteObjectsCategory C)] (hC : ConnectivityAmbient C)
    (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U) (n : ℕ)
    {v w : (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) _⦋0⦌} (f g : SSet.Edge v w)
    (h : f.map (eilenbergMacLaneToCommGrp hC hEffective n) =
      g.map (eilenbergMacLaneToCommGrp hC hEffective n)) :
    (eilenbergMacLaneCommGrpFunctor hC hEffective n).map (HomotopyCategory.homMk f) =
      (eilenbergMacLaneCommGrpFunctor hC hEffective n).map (HomotopyCategory.homMk g) := by
  rw [eilenbergMacLaneCommGrpFunctor_map, eilenbergMacLaneCommGrpFunctor_map, h]

-- It is the functor on homotopy categories induced by `eilenbergMacLaneToCommGrp`.
example {C : SSet.{u}} [CartesianMonoidalCategory (discreteObjectsCategory C)]
    [BraidedCategory (discreteObjectsCategory C)] (hC : ConnectivityAmbient C)
    (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U) (n : ℕ) :
    eilenbergMacLaneCommGrpFunctor hC hEffective n =
      mapHomotopyCategory (eilenbergMacLaneToCommGrp hC hEffective n) ⋙
        (nerveAdjunction.counit.app (Cat.of (CommGrp (discreteObjectsCategory C)))).toFunctor :=
  eilenbergMacLaneCommGrpFunctor_eq hC hEffective n
