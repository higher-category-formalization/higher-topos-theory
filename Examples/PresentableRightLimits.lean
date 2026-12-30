module

import HigherToposTheory.Chapter5.PresentableRightLimits
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.Order.CompleteLattice.Basic

/-!
# Examples for limits in `Pr^R` (HTT Theorem 5.5.3.18)

1. **Negative control for edge-determined subcomplexes.** The boundary `∂Δ[2] ⊆ Δ[2]` contains
   every edge of `Δ[2]` but not its nondegenerate 2-simplex, so it is not determined by its edges
   (`IsEdgeDeterminedSubcomplex`). In contrast, `Pr^R ⊆ Ĉat∞` is determined by its edges
   (`isEdgeDeterminedSubcomplex_prR`), so a 2-simplex of `Ĉat∞` whose edges are morphisms of
   `Pr^R` is a 2-simplex of `Pr^R`.
2. **Edges of a join.** In `Δ[0] ⋆ Δ[1]`, the edge from the cone point to the vertex `1` of the
   base is the join of the cone point with that vertex, as in the third case of
   `simplicialJoin_edge_mem_range_cases`.
3. **Evaluation at a cone point.** For the identity Cartesian fibration of the right cone
   `Δ[1]^▷`, evaluation of Cartesian sections at the cone point is a trivial Kan fibration,
   as for the cone legs in the proof of HTT Theorem 5.5.3.18.
4. **The conditional theorem.** Under the two hypotheses of
   `prR_admitsSmallLimits_and_preservesSmallLimits` (HTT Propositions 5.5.3.3(1) and 5.5.3.17),
   every small diagram in `Pr^R` has a limit cone in `Pr^R` whose image in `Ĉat∞` is a limit
   cone.
5. **A concrete diagram in `Pr^R`.** The functor `topInclusion : [0] → {false < true}`,
   `() ↦ true`, between nerves of finite lattices is an accessible right adjoint, so it is an
   edge of `Pr^R` and a nonconstant diagram `Δ[1] → Pr^R`. It lies in the description of `Pr^R`
   by `catInfinitySubcategory` (`prRAt_eq_catInfinitySubcategory`), and under the hypotheses of
   the conditional theorem it has a limit cone in `Pr^R` whose image in `Ĉat∞` is a limit cone.
   It is not a morphism of `Pr^L`: it does not preserve the initial object.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.Examples

/-- The boundary of `Δ[2]` contains every edge of `Δ[2]` but not its nondegenerate 2-simplex. -/
theorem not_isEdgeDeterminedSubcomplex_boundary_two :
    ¬ IsEdgeDeterminedSubcomplex (boundary.{u} 2) := by
  intro h
  apply stdSimplex.notMem_boundary.{u} 2
  refine h (𝟙 (Δ[2] : SSet.{u})) (fun e ↦ ?_) _ ⟨stdSimplex.objEquiv.symm (𝟙 ⦋2⦌), rfl⟩
  rw [Category.comp_id, Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
    boundary_obj_eq_univ 1 2 (by omega)]
  trivial

/-- A 2-simplex of `Ĉat∞` whose edges are morphisms of `Pr^R` belongs to `Pr^R`. -/
example (σ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hσ : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ Δ[2], SSet.yonedaEquiv (e ≫ σ) ∈ prR.{u}.obj (op ⦋1⦌)) :
    SSet.yonedaEquiv σ ∈ prR.{u}.obj (op ⦋2⦌) := by
  rw [← Subcomplex.ofSimplex_le_iff, ← Subcomplex.range_eq_ofSimplex]
  refine isEdgeDeterminedSubcomplex_prR σ fun e ↦ ?_
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  exact hσ e

/-- The edge of `Δ[0] ⋆ Δ[1]` from the cone point to the vertex `1` of the base. -/
noncomputable def coneLegToOne : (simplicialJoin (Δ[0] : SSet.{u}) Δ[1]) _⦋1⦌ :=
  SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      SSet.const (stdSimplex.obj₀Equiv.symm 1)))

/-- `coneLegToOne` is the join of two vertices. -/
example : ∃ (x : (Δ[0] : SSet.{u}) _⦋0⦌) (y : (Δ[1] : SSet.{u}) _⦋0⦌),
    coneLegToOne.{u} ∈ Set.range ((simplicialJoinBifunctor.map
      ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ×ₘ
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).app (op ⦋1⦌)) := by
  refine ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1,
    SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv, ?_⟩
  have hx : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ := by
    ext
  rw [hx]
  exact (SSet.yonedaEquiv_comp _ _).symm

/-- Evaluation of Cartesian sections of the identity of `Δ[1]^▷` at the cone point is a trivial
Kan fibration. -/
example : trivialKanFibrations
    (cartesianSectionsEvaluation
      (𝟙 (simplicialRightCone (Δ[1] : SSet.{u})))
      (simplicialRightConeVertex (Δ[1] : SSet.{u}))) := by
  refine trivialKanFibrations_cartesianSectionsEvaluation_of_rightAnodyne _
    (isCartesianFibration_of_isIso _) _ ?_
  have hb : SSet.const (simplicialRightConeVertex (Δ[1] : SSet.{u})) =
      simplicialRightConePoint.app (Δ[1] : SSet.{u}) :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  rw [hb]
  exact (isRightAnodyne_iff_rightAnodyneExtensions _).1
    (isRightAnodyne_simplicialRightConePoint _)

/-- Under the hypotheses of the conditional HTT Theorem 5.5.3.18, every small diagram in `Pr^R`
has a limit in `Pr^R` which is also a limit in `Ĉat∞`. -/
example (h3 : PresentableFibrationClassification.{u}) (h17 : SectionPresentability.{u})
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (d : K ⟶ (prR.{u} : SSet.{u + 2})) :
    ∃ q : simplicialLeftCone K ⟶ (prR.{u} : SSet.{u + 2}),
      simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q ∧
        IsLimitDiagram (q ≫ prR.{u}.ι) := by
  obtain ⟨hAdm, hPres⟩ := prR_admitsSmallLimits_and_preservesSmallLimits h3 h17
  obtain ⟨q, hq, hlim⟩ := hAdm d
  exact ⟨q, hq, hlim, hPres q hlim⟩

/-! ### A concrete nonconstant diagram in `Pr^R`

The finite-lattice witnesses below are those of `Examples.PresentableSubcategories`. -/

noncomputable section

private theorem admitsSmallColimits_nerve_completeLattice (P : Type 1) [CompleteLattice P] :
    PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve P) := by
  intro K _ p
  let s : P := sSup (Set.range (posetNerveEval p))
  let pt : (Δ[0] : SSet.{1}) ⟶ nerve P := SSet.const (nerveEquiv.symm s)
  have hLe : ∀ y z, posetNerveEval p y ≤ posetNerveEval pt z := fun y _ ↦ by
    change posetNerveEval p y ≤ s
    exact le_sSup (Set.mem_range_self y)
  let c : simplicialRightCone K ⟶ nerve P :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) P).symm ⟨(p, pt), hLe⟩
  have hBase : simplicialRightConeDiagram.app K ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ c = pt :=
    nervePosetJoinHomEquiv_symm_inr _
  refine ⟨c, hBase, (isColimitDiagram_nerve_iff c).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ c) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  exact isLUB_sSup _

private theorem isPresentable_nerve_finiteCompleteLattice (P : Type 0) [CompleteLattice P]
    [Finite P] :
    IsPresentableQuasicategory.{0, 1} (nerve (ULift.{1} P)) := by
  have hSmall : IsEssentiallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    ⟨nerve (ULift.{1} P), small_nerve_liftedPoset P, inferInstance, 𝟙 _,
      SSet.categoricalEquivalences.id_mem _⟩
  have hLoc : IsLocallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    fun x y ↦ essentiallySmall_rightMappingSpace hSmall x y
  have hCard : HasCardinalLT P Cardinal.aleph0.{0} := by
    unfold HasCardinalLT
    simp
  have hAcc : IsKappaAccessibleQuasicategory.{1, 0, 0} (nerve (ULift.{1} P)) Cardinal.aleph0.{0} :=
    isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hCard
      (SSet.categoricalEquivalences.id_mem _)
  exact ⟨⟨hLoc, ⟨Cardinal.aleph0.{0}, hAcc⟩⟩,
    admitsSmallColimits_nerve_completeLattice (ULift.{1} P)⟩

private theorem isAccessibleFunctor_nerve_finitePoset {P Q : Type 0}
    [PartialOrder P] [Finite P] [PartialOrder Q] (f : ULift.{1} P →o ULift.{1} Q) :
    IsAccessibleFunctor.{0, 1} (nerveMap f.monotone.functor) := by
  have hCard : HasCardinalLT (ULift.{1} P) Cardinal.aleph0.{0} := by
    unfold HasCardinalLT
    rw [Cardinal.mk_uLift]
    simp
  exact ⟨Cardinal.aleph0.{0},
    (isKappaContinuous_nerveMap Cardinal.isRegular_aleph0 hCard f).of_indexSize⟩

private abbrev unitCat : SmallQuasicategory.{1} :=
  ⟨nerve (ULift.{1} PUnit.{1}), inferInstance⟩

private abbrev boolCat : SmallQuasicategory.{1} :=
  ⟨nerve (ULift.{1} Bool), inferInstance⟩

private def toUnitHom : ULift.{1} Bool →o ULift.{1} PUnit.{1} :=
  ⟨fun _ ↦ ULift.up PUnit.unit, fun _ _ _ ↦ le_rfl⟩

private def topHom : ULift.{1} PUnit.{1} →o ULift.{1} Bool :=
  ⟨fun _ ↦ ULift.up true, fun _ _ _ ↦ le_rfl⟩

private abbrev toUnitFunctor : boolCat.1 ⟶ unitCat.1 := nerveMap toUnitHom.monotone.functor
private abbrev topInclusion : unitCat.1 ⟶ boolCat.1 := nerveMap topHom.monotone.functor

private theorem toUnit_adj_topInclusion :
    IsQuasicategoryLeftAdjoint toUnitFunctor topInclusion :=
  isQuasicategoryLeftAdjoint_nerveMap
    (GaloisConnection.adjunction (l := toUnitHom) (u := topHom) fun b _ ↦ by
      change PUnit.unit.{1} ≤ PUnit.unit.{1} ↔ b.down ≤ true
      simp)

/-- The edge of `Ĉat∞` represented by `topInclusion`. -/
private abbrev topEdge : (Δ[1] : SSet.{2}) ⟶ largeCatInfinity.{0} :=
  ((catInfinity.edgeEquiv unitCat boolCat).symm topInclusion).val

/-- `topInclusion` is a morphism of `Pr^R`. -/
theorem topEdge_mem_prR : SSet.yonedaEquiv topEdge ∈ prR.{0}.obj (op ⦋1⦌) :=
  mem_prR_of_isQuasicategoryLeftAdjoint (isPresentable_nerve_finiteCompleteLattice Bool)
    (isPresentable_nerve_finiteCompleteLattice PUnit.{1}) toUnit_adj_topInclusion
    (isAccessibleFunctor_nerve_finitePoset topHom)

/-- The diagram `Δ[1] → Pr^R` given by `topInclusion`. -/
abbrev topDiagram : (Δ[1] : SSet.{2}) ⟶ (prR.{0} : SSet.{2}) :=
  SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv topEdge, topEdge_mem_prR⟩

theorem topDiagram_ι : topDiagram ≫ prR.{0}.ι = topEdge := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- The diagram is not constant: its source and target are `[0]` and `{false < true}`. -/
example : catInfinityEdgeSource topEdge = unitCat ∧ catInfinityEdgeTarget topEdge = boolCat := by
  constructor
  · change catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint topEdge 0)) = unitCat
    rw [edgeEndpointPoint_zero]
    exact ((catInfinity.edgeEquiv unitCat boolCat).symm topInclusion).property.1
  · change catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint topEdge 1)) = boolCat
    rw [edgeEndpointPoint_one]
    exact ((catInfinity.edgeEquiv unitCat boolCat).symm topInclusion).property.2

/-- The edge lies in the description of `Pr^R` as the subcategory of HTT §1.2.11 on the
presentable ∞-categories and the accessible functors preserving small limit diagrams. -/
example : SSet.yonedaEquiv topEdge ∈ (catInfinitySubcategory.{1}
    (fun C ↦ IsPresentableQuasicategory.{0, 1} C.1)
    (fun _ _ G ↦ (∃ κ : Cardinal.{0}, IsSmallKappaContinuous.{1, 0, 0} G κ) ∧
      PreservesSmallLimitDiagrams.{0} G)).obj (op ⦋1⦌) :=
  (mem_prRAt_one_iff_mem_catInfinitySubcategory.{0, 1} _).1 topEdge_mem_prR

private theorem small_stdSimplex_one : FunctorToTypes.Small.{0} (Δ[1] : SSet.{2}) := by
  intro d
  let : Finite ((Δ[1] : SSet.{2}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

/-- Under the hypotheses of the conditional HTT Theorem 5.5.3.18, the diagram `topInclusion` in
`Pr^R` has a limit cone in `Pr^R` whose image in `Ĉat∞` is a limit cone. -/
example (h3 : PresentableFibrationClassification.{0}) (h17 : SectionPresentability.{0}) :
    ∃ q : simplicialLeftCone (Δ[1] : SSet.{2}) ⟶ (prR.{0} : SSet.{2}),
      simplicialLeftConeDiagram.app _ ≫ q = topDiagram ∧ IsLimitDiagram q ∧
        IsLimitDiagram (q ≫ prR.{0}.ι) := by
  let : FunctorToTypes.Small.{0} (Δ[1] : SSet.{2}) := small_stdSimplex_one
  obtain ⟨hAdm, hPres⟩ := prR_admitsSmallLimits_and_preservesSmallLimits h3 h17
  obtain ⟨q, hq, hlim⟩ := hAdm topDiagram
  exact ⟨q, hq, hlim, hPres q hlim⟩

end

end HigherToposTheory.Examples
