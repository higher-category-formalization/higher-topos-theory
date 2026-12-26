module

public import HigherToposTheory.Chapter7.GroupObjectMultiplication
public import HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
import HigherToposTheory.Chapter7.LoopGroupComparison
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrp

/-!
# The group `π₁` and the equivalence `EM₁(X) ≃ N(Grp(Disc X))`

[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=780), clause (2): the
equivalence from the Eilenberg-MacLane objects of degree `1` of an ∞-topos to the group objects of
the category of discrete objects is given by the homotopy group `π₁`.

- `ConnectivityAmbient.exists_iso_cotensorEvaluation_grp`: the value of `eilenbergMacLaneOneToGrp`
  at `z : 1 ⟶ x` is the pullback along `z` of the group object `x ^ S¹ ⟶ x`.
- `IsInfinityTopos.nonempty_iso_eilenbergMacLaneOneToGrp`: it is the pullback along `z` of the
  homotopy group `π₁(x)` with its group structure.
- `IsInfinityTopos.exists_homotopyGroupFunctor_grp`: the equivalence given by `π₁`.

The comparison is stated for each `z` separately. It is natural in `z` by
`HigherToposTheory.Chapter7.HomotopyGroupGrpNatural`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section

section EilenbergMacLane

variable {C : SSet.{u}} [C.Quasicategory] [CartesianMonoidalCategory (discreteObjectsCategory C)]
  [CartesianMonoidalCategory C.HomotopyCategory] (hC : ConnectivityAmbient C)

/-- **The group of an Eilenberg-MacLane object of degree `1`.** The value at `z : 1 ⟶ x` of the
functor `eilenbergMacLaneOneToGrp` to `Grp(Disc C)` is the pullback along `z` of the group object
`x ^ S¹ ⟶ x`. The morphism `z` is given as an edge `e : s ⟶ x`. -/
theorem ConnectivityAmbient.exists_iso_cotensorEvaluation_grp
    [(discreteObjectsInclusion C).Monoidal]
    (z : (eilenbergMacLaneObjects C 1 : SSet.{u}) _⦋0⦌) {s x : C _⦋0⦌} {e : Edge s x}
    (he : (arrowVertexEdge z.1).edge = e.edge)
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    (P : SlicePullback (SSet.const s) (SSet.const x) (SSet.yonedaEquiv.symm e.edge))
    [P.fibreFunctor.Monoidal]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[2] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    letI := sphereEvaluationGrpObj (n := 0) hq hlim
    letI := (discreteObjectsInclusion C).monObjObj
      (nerveEquiv ((eilenbergMacLaneOneToGrp hC).app (op ⦋0⦌) z)).X
    letI := P.fibreFunctor.monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1)))
    ∃ i : (discreteObjectsInclusion C).obj
        (nerveEquiv ((eilenbergMacLaneOneToGrp hC).app (op ⦋0⦌) z)).X ≅
      P.fibreFunctor.obj (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1))),
      IsMonHom i.hom := by
  let G := nerveEquiv ((eilenbergMacLaneOneToGrp hC).app (op ⦋0⦌) z)
  let _ := sphereEvaluationGrpObj (n := 0) hq hlim
  let _ := P.fibreFunctor.monObjObj
    (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1)))
  let _ : GrpObj ((discreteObjectsInclusion C).obj G.X) :=
    (discreteObjectsInclusion C).grpObjObj
  let W : AugmentedSimplicialObjectIn C :=
    (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm
      ((cechNerveFunctor C hC.hasZeroTruncationLimits).app (op ⦋0⦌) z.1)
  have hW₀ := isCechNerveOf_cechNerveFunctor C hC.hasZeroTruncationLimits z.1
  have hs : IsFinal C s := by
    have h : s = (arrowEndpoint C 0).app (op ⦋0⦌) z.1 := by
      rw [← e.src_eq, ← he, (arrowVertexEdge z.1).src_eq]
    rw [h]
    exact isFinal_of_mem_pointedObjects (eilenbergMacLaneObjects_le_pointedObjects 1 _ z.2)
  have hW : IsCechNerveOf W e := ⟨hW₀.1, hW₀.2.trans he⟩
  obtain ⟨U, hU, hm⟩ := exists_hasFaceMultiplication_eilenbergMacLaneOneToGrp hC z
  have hU' : U ≫ (truncatedObjects 0 C).ι = W.forget :=
    hU.trans (cechUnderlyingGroupoid_vertex_eq C hC.hasZeroTruncationLimits z.1)
  have hN : HasFaceMultiplication (homotopySimplicialObject W.forget)
      ((discreteObjectsInclusion C).obj G.X) :=
    hU' ▸ (hm.map (discreteObjectsInclusion C)).of_iso (homotopySimplicialObjectCompIso U _)
  obtain ⟨i, hi⟩ := hW.exists_iso_cotensorEvaluation
    (isCartesianFibration_of_admits hC.admitsFiniteColimits_op) hs P hq hlim hN
  exact ⟨i.symm, inferInstanceAs (IsMonHom i.inv)⟩

end EilenbergMacLane

section InfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory] {s x : X _⦋0⦌} {e : Edge s x}
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
  [(discreteObjectsInclusion X).Monoidal]

/-- **HTT Proposition 7.2.2.12, clause (2), the values.** Let `v : 1 ⟶ x` be an Eilenberg-MacLane
object of degree `1` of an ∞-topos, given as an edge `e : s ⟶ x`. Let `t` be the homotopy group
`π₁(x)` of [HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676), the
`0`-truncation `τ : x ^ S¹ ⟶ t` in the slice over `x`, with the group structure for which `τ` is a
homomorphism. Then the group object of `Disc X` which belongs to `v` is the pullback of the group
object `t` along `v`. -/
theorem IsInfinityTopos.nonempty_iso_eilenbergMacLaneOneToGrp (hX : IsInfinityTopos.{u, u + 1} X)
    (v : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}) _⦋0⦌)
    (he : (arrowVertexEdge v.1).edge = e.edge)
    (P : SlicePullback (SSet.const s) (SSet.const x) (SSet.yonedaEquiv.symm e.edge))
    [P.fibreFunctor.Monoidal]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[2] : SSet.{u + 1}) ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {τ : Edge (cotensorEvaluation q hq (boundaryLastVertex 1)) t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge))
    [GrpObj (HomotopyCategory.mk t)]
    (hG : letI := sphereEvaluationGrpObj (n := 0) hq hlim; IsMonHom (homMk τ)) :
    Nonempty ((discreteObjectsInclusion X).mapGrp.obj
        (nerveEquiv ((eilenbergMacLaneOneToGrp hX.connectivityAmbient).app (op ⦋0⦌) v)) ≅
      P.fibreFunctor.mapGrp.obj ⟨HomotopyCategory.mk t⟩) := by
  let _ := sphereEvaluationGrpObj (n := 0) hq hlim
  let W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1))
  let G := nerveEquiv ((eilenbergMacLaneOneToGrp hX.connectivityAmbient).app (op ⦋0⦌) v)
  have hs : IsFinal X s := by
    have h : s = (arrowEndpoint X 0).app (op ⦋0⦌) v.1 := by
      rw [← e.src_eq, ← he, (arrowVertexEdge v.1).src_eq]
    rw [h]
    exact isFinal_of_mem_pointedObjects (eilenbergMacLaneObjects_le_pointedObjects 1 _ v.2)
  obtain ⟨i, hi⟩ := hX.connectivityAmbient.exists_iso_cotensorEvaluation_grp v he P hq hlim
  have hiso : IsIso (P.fibreFunctor.map (homMk τ)) := by
    have h := isLocalizationMorphism_arrow hX hs P hτ
    refine isIso_homMk_of_isLocalizationMorphism_zero h ?_
    exact isTruncatedObject_of_iso_discrete _ i
  let j := i ≪≫ @asIso _ _ _ _ _ hiso
  have hj : letI := P.fibreFunctor.monObjObj (HomotopyCategory.mk t)
      letI := (discreteObjectsInclusion X).monObjObj G.X
      IsMonHom j.hom := by
    let _ := P.fibreFunctor.monObjObj W
    let _ := P.fibreFunctor.monObjObj (HomotopyCategory.mk t)
    let _ := (discreteObjectsInclusion X).monObjObj G.X
    have := hG
    have h : IsMonHom (P.fibreFunctor.map (homMk τ)) := inferInstance
    exact isMonHom_comp hi h
  exact ⟨Grp.mkIso j hj.one_hom hj.mul_hom⟩

omit [CartesianMonoidalCategory
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory] in
/-- **HTT Proposition 7.2.2.12, clause (2), for each vertex.** Let `X` be an ∞-topos. There is an
equivalence `F` from `EM₁(X)` to the nerve of the category of group objects of `Disc X`, whose value
at `v : 1 ⟶ x` is the homotopy group `π₁(x)` with its group structure: for every homotopy group
`(t, b)` of `x` in the sense of
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676), the object `t`
has the group structure given by a `0`-truncation `τ : x ^ S¹ ⟶ t`, with unit `b`, and `F(v)` is the
pullback along `v` of this group object. The functor `F` is `eilenbergMacLaneOneToGrp`. -/
theorem IsInfinityTopos.exists_homotopyGroupFunctor_grp (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ F : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}) ⟶ nerve (Grp (discreteObjectsCategory X)),
      SimplicialMap.IsCategoricalEquivalence F ∧
      ∀ (v : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}) _⦋0⦌)
        [CartesianMonoidalCategory (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app
          (op ⦋0⦌) v.1) : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
        (P : SlicePullback (SSet.const _) (SSet.const _)
          (SSet.yonedaEquiv.symm (arrowVertexEdge v.1).edge)) [P.fibreFunctor.Monoidal]
        (k : (∂Δ[2] : SSet.{u + 1}) _⦋0⦌)
        {t : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) v.1) :
          (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
        {b : Edge (overcategoryVertex (Edge.id _)) t} (_ : IsSphereHomotopyGroup 1 k b)
        {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[2] : SSet.{u + 1}) ⟶ X}
        (hq : simplicialJoinInr _ _ ≫ q = SSet.const _) (hlim : IsLimitDiagram q),
        letI := sphereEvaluationGrpObj (n := 0) hq hlim
        ∃ (_ : GrpObj (HomotopyCategory.mk t))
          (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex 1)) t),
          IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge) ∧
          IsMonHom (homMk τ) ∧ homMk b = toUnit _ ≫ η[HomotopyCategory.mk t] ∧
          Nonempty ((discreteObjectsInclusion X).mapGrp.obj (nerveEquiv (F.app (op ⦋0⦌) v)) ≅
            P.fibreFunctor.mapGrp.obj ⟨HomotopyCategory.mk t⟩) := by
  refine ⟨_, hX.connectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneOneToGrp
    (SiteSheafUniversalProperty.giraud hX).2.2.2, ?_⟩
  intro v _ P _ k t b hb q hq hlim
  obtain ⟨G, τ, hτ, hG, hη⟩ := IsSphereHomotopyGroup.exists_grpObj (n := 0) hX hb hq hlim
  exact ⟨G, τ, hτ, hG, hη, hX.nonempty_iso_eilenbergMacLaneOneToGrp v rfl P hq hlim hτ hG⟩

end InfinityTopos

end

end HigherToposTheory
