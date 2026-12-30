module

import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionPath
import all HigherToposTheory.Chapter5.UndercategoryMappingFiber
import all HigherToposTheory.Chapter5.UndercategoryTriangles
import all HigherToposTheory.Chapter5.UndercategoryHomFibers
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionSquareHelpers
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter6.SpacesArrowExactnessModel

section
/-! Fixed fiber in the representable test for HTT Remark 6.3.5.26, p. 630.
The base of the full pullback is the lifted mapping space from W to the final object.
We keep the bottom fibration chosen for the comparison throughout. -/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SiteSheaves (uliftEdge)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal
noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance : ModelCategory SSet.{u + 2} := kanQuillenModelCategory

private def fiberInclusion26 {E B D : SSet.{u + 2}} (q : E ⟶ D) (a : B ⟶ D)
    (v : Δ[0] ⟶ B) {b : Δ[0] ⟶ D} (h : v ≫ a = b) :
    pullback q b ⟶ pullback q a :=
  pullback.lift (pullback.fst q b) (pullback.snd q b ≫ v)
    (by rw [pullback.condition, Category.assoc, h])

private theorem fiberInclusion26_weak {E B D : SSet.{u + 2}} (q : E ⟶ D) [Fibration q]
    (a : B ⟶ D) (v : Δ[0] ⟶ B) {b : Δ[0] ⟶ D} (h : v ≫ a = b)
    (hc : IsWeaklyContractible B) :
    WeakEquivalence (fiberInclusion26 q a v h) := by
  let p := stdSimplex.isTerminalObj₀.from B
  have : WeakEquivalence p := (weakEquivalence_iff p).2 hc
  have : WeakEquivalence (v ≫ p) := by
    rw [show v ≫ p = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _]
    infer_instance
  have hv := weakEquivalence_of_postcomp v p
  have sq : IsPullback (fiberInclusion26 q a v h) (pullback.snd q b) (pullback.snd q a) v := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q a)
    rw [fiberInclusion26, pullback.lift_fst, h]
    exact IsPullback.of_hasPullback _ _
  have hp : Fibration (pullback.snd q a) :=
    (fibration_iff _).2 ((fibrations _).of_isPullback (IsPullback.of_hasPullback q a)
      (mem_fibrations _))
  exact (isRightProper_iff _).1 KanModelStructure.rightProper sq.flip hp hv

variable {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) {W X t : Z _⦋0⦌}

private abbrev fixedVertex26 (w : Z.Edge W t) :=
  SSet.unitHomEquiv _ (singularEdgePoint (A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z)
    (x := ULift.up W) (y := ULift.up t) (uliftEdge w))

private abbrev actionBase26 (W t : Z _⦋0⦌) :=
  RightMappingComparison.homMap (realizationSingularFunctor (etaleSliceOpFunctor hZ))
    (realizationSingularFunctor_obj (etaleSliceOpFunctor hZ) (ULift.up W))
    (realizationSingularFunctor_obj (etaleSliceOpFunctor hZ) (ULift.up t))

private theorem fixedVertex26_image (w : Z.Edge W t) :
    SSet.const (fixedVertex26 w) ≫ actionBase26 hZ W t =
      SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv _ _ (nerveEdge26 hZ w)) := by
  rw [SSet.const_comp, SSet.yonedaEquiv_symm_zero, nerveEdge26,
    coherentNerveEdgeEquiv_realizationSingularNerveEdge]
  exact congrArg SSet.const (congrArg (SSet.unitHomEquiv _)
    (singularEdgePoint_map (etaleSliceOpFunctor hZ) (uliftEdge w)))

private theorem fixedVertex26_class [Z.Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory] (w : Z.Edge W t) :
    hoEquivRS ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up W) (ULift.up t)
      (hoULiftHomEquiv Z W t (SSet.HomotopyCategory.homMk w)) = π₀.mk (fixedVertex26 w) :=
  hoEquivRS_hoULiftHomEquiv_homMk Z w

private abbrev fixedFiberMap26 (w : Z.Edge W t) {E : SSet.{u + 2}}
    (q : E ⟶ (obj26 hZ W ⟶[SSet.{u + 2}] obj26 hZ t)) :=
  fiberInclusion26 q (actionBase26 hZ W t) (SSet.const (fixedVertex26 w))
    (fixedVertex26_image hZ w)

private theorem fixedFiber26 (w : Z.Edge W t)
    (ht : let : Z.Quasicategory := hZ.quasicategory; IsFinal Z t)
    {E : SSet.{u + 2}} (q : E ⟶ (obj26 hZ W ⟶[SSet.{u + 2}] obj26 hZ t)) [Fibration q] :
    WeakEquivalence (fixedFiberMap26 hZ w q) ∧
      Function.Bijective (SSet.mapπ₀ (fixedFiberMap26 hZ w q)) := by
  let : Z.Quasicategory := hZ.quasicategory
  have he := fiberInclusion26_weak q (actionBase26 hZ W t) _ (fixedVertex26_image hZ w)
    (isWeaklyContractible_rs_of_isFinal ht W)
  exact ⟨he, RelativeHomotopySequence.bijective_mapπ₀_of_weakEquivalence _⟩

open HigherToposTheory.UndercategoryMappingFiber in
/-- Both maps start at the very same fiber for the supplied factorization of
postcomposition by f. The projections specify how to use a fixed-fiber point
in the full pullback without replacing the comparison fibration. -/
private theorem fixedFiberAction26 (f : Z.Edge X t) (w : Z.Edge W t)
    (ht : let : Z.Quasicategory := hZ.quasicategory; IsFinal Z t)
    {E : SSet.{u + 2}} {k : (obj26 hZ W ⟶[SSet.{u + 2}] obj26 hZ X) ⟶ E}
    {q : E ⟶ (obj26 hZ W ⟶[SSet.{u + 2}] obj26 hZ t)} [Fibration q]
    (hk : SSet.categoricalEquivalences k)
    (hkq : k ≫ q = enrichedHomPostcompose (obj26 hZ W)
      (singularEdgePoint ((uliftEdge f).map (etaleSliceOpFunctor hZ)))) :
    let a := arrowCone (transportedEdge26 hZ f)
    let b := arrowCone (transportedEdge26 hZ w)
    let h := (source26 hZ w).trans (source26 hZ f).symm
    let point := (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv _ _ (nerveEdge26 hZ w)))
    let P := pullback q point
    let i : P ⟶ pullback q (actionBase26 hZ W t) := fixedFiberMap26 hZ w q
    (∃ Θ : P ⟶ leftMappingSpace (sliceArrow a a rfl) (sliceArrow a b h),
      SSet.categoricalEquivalences Θ) ∧
    i ≫ pullback.fst _ _ = pullback.fst q point ∧
    i ≫ pullback.snd _ _ = pullback.snd q point ≫ SSet.const (fixedVertex26 w) ∧
    WeakEquivalence i ∧ Function.Bijective (SSet.mapπ₀ i) := by
  intro a b h point P i
  obtain ⟨Θ, hΘ, -⟩ := actionPath26 hZ f w hk hkq
  exact ⟨⟨Θ, hΘ⟩, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, fixedFiber26 hZ w ht q⟩

end
end HigherToposTheory.EtaleRepresentableUniversal

end
