module

import HigherToposTheory.Chapter7.HomotopyGroupGrpNatural
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.SliceTopoi
import all Examples.EilenbergMacLaneClassification
import all Examples.HomotopyGroupCommGrpNatural

/-!
# The functor `π₁` on Eilenberg-MacLane spaces

On the pointed spaces `v : 1 ⟶ x` in `EM_1(𝒮)` the functor `π₁`, the pullback along `v` of the
homotopy group of Definition 6.5.1.1 of HTT, lifts to an equivalence with the category of group
objects of discrete spaces. We construct all the data which occur in the general theorem, so its
hypotheses can be satisfied. The values of the lift are the pullbacks of the group objects `π₁(x)`.
It follows that the functor `π₁` to discrete spaces is faithful on the homotopy category of
`EM_1(𝒮)`. One of its values is the set underlying the symmetric group on three letters.
-/

open CategoryTheory Limits Opposite SSet MonoidalClosed HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.EilenbergMacLaneClassification
open HigherToposTheory.Examples.HomotopyGroupCommGrpNatural
open scoped Simplicial MonObj

namespace HigherToposTheory.Examples.HomotopyGroupGrpNatural

noncomputable section

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts

/-- The functor `π₁` on `EM_1(𝒮)` with values in group objects of discrete spaces: a
functor `L` to pointed spaces which is `π₁`, and an equivalence `F` with the same underlying functor
`D`. The group object `F(v)` is the pullback along `v` of a group object `t` of the slice, the
homotopy group `π₁(x)`. -/
theorem exists_piOne (k : (∂Δ[2] : SSet.{1}) _⦋0⦌) :
    letI := spacesAmbient.{0}.quasicategory
    ∃ (L : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) ⟶
        (pointedObjects spaces.{0} : SSet.{1}))
      (D : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) ⟶
        (truncatedObjects 0 spaces.{0} : SSet.{1}))
      (F : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) ⟶ nerve (Grp Disc.{0})),
      IsPointedHomotopyGroupFunctor 1 k
        (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 1)) L ∧
      D ≫ (truncatedObjects 0 spaces.{0}).ι = L ≫ pointedObjectsTarget spaces.{0} ∧
      F ≫ nerveMap (Grp.forget _) = D ≫ truncatedObjectsZeroToNerve spaces.{0} ∧
      SimplicialMap.IsCategoricalEquivalence F ∧
      ∀ z : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) _⦋0⦌,
        ∃ (s x : spaces.{0} _⦋0⦌) (e : Edge s x)
          (_ : CartesianMonoidalCategory (simplicialOvercategory
            (SSet.const x : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).HomotopyCategory)
          (P : SlicePullback (SSet.const s) (SSet.const x) (SSet.yonedaEquiv.symm e.edge))
          (_ : P.fibreFunctor.Monoidal)
          (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌)
          (b : Edge (overcategoryVertex (Edge.id x)) t) (_ : GrpObj (HomotopyCategory.mk t)),
          (arrowVertexEdge z.1).edge = e.edge ∧ IsSphereHomotopyGroup 1 k b ∧
            Nonempty ((discreteObjectsInclusion spaces.{0}).mapGrp.obj
                (nerveEquiv (F.app (op ⦋0⦌) z)) ≅
              P.fibreFunctor.mapGrp.obj ⟨HomotopyCategory.mk t⟩) := by
  have hX := isInfinityTopos_spaces.{0}
  have hC := spacesAmbient.{0}
  have := hC.quasicategory
  let Z : SSet.{1} := eilenbergMacLaneObjects spaces.{0} 1
  let g : ((ihom Z).obj spaces.{0}) _⦋0⦌ := eilenbergMacLaneTargetVertex spaces.{0} 1
  have hcone (K : SSet.{1}) [K.Finite] (d : K ⟶ spaces.{0}) := hC.exists_isLimitDiagram K d
  have hcart : IsCartesianFibration (arrowEndpoint spaces.{0} 1) :=
    isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun d ↦
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC.admitsFiniteColimits_op) _ d
  -- The homotopy group in the slice of `Fun(EM_1(𝒮), 𝒮)`, its pullback, and the cotensor.
  obtain ⟨t, b, hb⟩ := hX.exists_isSphereHomotopyGroupFamily 1 k g
  obtain ⟨P⟩ := nonempty_slicePullback
    (SliceClassification.isCartesianFibration_arrowEndpoint_functor hcart Z)
    (basePointEdge (Subcomplex.homOfLE
      (eilenbergMacLaneObjects_le_pointedObjects (C := spaces.{0}) 1)))
  obtain ⟨q, hq, hlim, hq'⟩ := exists_pointwiseLimitDiagram
    (SSet.const g : (∂Δ[2] : SSet.{1}) ⟶ (ihom Z).obj spaces.{0}) fun z ↦
      hcone (∂Δ[2] : SSet.{1}) _
  obtain ⟨τ, L, D, F, -, hL, hD, hF, -, hE, h⟩ :=
    hX.exists_homotopyGroupFunctor_grp_natural hb P hq hlim
  refine ⟨L, D, F, hL, hD, hF, hE, fun z ↦ ?_⟩
  let x : spaces.{0} _⦋0⦌ := (evalAtVertex z spaces.{0}).app (op ⦋0⦌) g
  let e := (basePointEdge (Subcomplex.homOfLE
    (eilenbergMacLaneObjects_le_pointedObjects (C := spaces.{0}) 1))).map (evalAtVertex z _)
  obtain ⟨P'⟩ := nonempty_slicePullback hcart e
  have := (isInfinityTopos_simplicialOvercategory hX x).hasFiniteProducts_homotopyCategory
  let I : CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).HomotopyCategory := .ofHasFiniteProducts
  have hz := map_basePointEdge_edge (C := spaces.{0}) (Subcomplex.homOfLE
    (eilenbergMacLaneObjects_le_pointedObjects (C := spaces.{0}) 1)) z
  have := P'.preservesFiniteProducts_fibreFunctor hC.admitsFiniteColimits_op (by
    rw [← e.src_eq, hz, (arrowVertexEdge _).src_eq]
    exact isFinal_of_mem_pointedObjects
      (eilenbergMacLaneObjects_le_pointedObjects (C := spaces.{0}) 1 _ z.2))
  let J : P'.fibreFunctor.Monoidal := .ofChosenFiniteProducts _
  obtain ⟨θ⟩ := P.nonempty_fibreFunctorAt_iso hC.admitsFiniteColimits_op z rfl P'
  obtain ⟨-, G, -, -, -, hobj, hG⟩ := h z ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ evalAtVertex z spaces.{0}) hq).trans (SSet.const_comp _ _))) (hq' z)
  have hhom := hG P' θ
  exact ⟨_, x, e, I, P', J, sliceValueAt z t, slicePointAt z b, G, hz.symm,
    hb.isSphereHomotopyGroup hC z,
    ⟨Grp.mkIso (eqToIso hobj ≪≫ θ.app (HomotopyCategory.mk t)) hhom.one_hom hhom.mul_hom⟩⟩

/-- **The functor `π₁` detects morphisms.** The functor `D` which underlies `π₁` on `EM_1(𝒮)` is
faithful on homotopy categories: two morphisms of `EM_1(𝒮)` which agree on `π₁` agree up to
homotopy. One of its values is a discrete space with six components, the set underlying the
symmetric group on three letters. -/
theorem exists_faithful_piOne (k : (∂Δ[2] : SSet.{1}) _⦋0⦌) :
    letI := spacesAmbient.{0}.quasicategory
    ∃ (L : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) ⟶
        (pointedObjects spaces.{0} : SSet.{1}))
      (D : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) ⟶
        (truncatedObjects 0 spaces.{0} : SSet.{1})),
      IsPointedHomotopyGroupFunctor 1 k
        (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 1)) L ∧
      D ≫ (truncatedObjects 0 spaces.{0}).ι = L ≫ pointedObjectsTarget spaces.{0} ∧
      (∀ {v w : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) _⦋0⦌} (f g : Edge v w),
        homMk (f.map D) = homMk (g.map D) → homMk f = homMk g) ∧
      ∃ v, Nonempty (components.{0}.obj (HomotopyCategory.mk (D.app (op ⦋0⦌) v)) ≃
        Equiv.Perm (Fin 3)) := by
  have := spacesAmbient.{0}.quasicategory
  have : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects _ _
  obtain ⟨L, D, F, hL, hD, hF, hE, -⟩ := exists_piOne k
  have := hE.isEquivalence_mapHomotopyCategory
  refine ⟨L, D, hL, hD, fun {v w} f g h ↦ ?_, ?_⟩
  · have hedge (e : Edge v w) : ((e.map F).map (nerveMap (Grp.forget _))).edge =
        ComposableArrows.mk₁ (homMk (e.map D)) :=
      (congrArg (fun p : _ ⟶ nerve Disc.{0} ↦ p.app (op ⦋1⦌) e.edge) hF).trans
        (nerveUnit_edge (e.map D))
    have hFfg : f.map F = g.map F :=
      edge_eq_of_nerveMap (Grp.forget Disc.{0}) (by rw [hedge, hedge, h])
    exact (mapHomotopyCategory F).map_injective (congrArg homMk hFfg)
  · obtain ⟨A, ⟨φ⟩⟩ := Functor.EssSurj.mem_essImage (F := groupOfDiscrete.{0})
      (GrpCat.of (Equiv.Perm (Fin 3)))
    obtain ⟨p, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory F)
      (HomotopyCategory.mk (nerveEquiv.symm A))
    let v := HomotopyCategory.objEquiv p
    obtain ⟨j⟩ := nonempty_iso_of_homotopyCategory (D := Grp Disc.{0})
      (x := F.app (op ⦋0⦌) v) (y := nerveEquiv.symm A) ⟨e⟩
    have hv : (nerveEquiv (F.app (op ⦋0⦌) v)).X = HomotopyCategory.mk (D.app (op ⦋0⦌) v) :=
      (congrArg (fun p : _ ⟶ nerve Disc.{0} ↦ nerveEquiv (p.app (op ⦋0⦌) v)) hF).trans
        (nerveAdjunction_unit_vertex _)
    let i : HomotopyCategory.mk (D.app (op ⦋0⦌) v) ≅ A.X :=
      eqToIso hv.symm ≪≫ (Grp.forget _).mapIso j
    exact ⟨v, ⟨(components.{0}.mapIso i).toEquiv.trans
      φ.groupIsoToMulEquiv.toEquiv⟩⟩

end

end HigherToposTheory.Examples.HomotopyGroupGrpNatural
