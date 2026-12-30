module

public import HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
public import HigherToposTheory.Chapter7.ToposShape.LTopCoefficientFibrations

import all HigherToposTheory.Chapter2.CoherentFirstFiberComparison
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentUnstraighteningFiber
import all HigherToposTheory.Chapter2.EnrichedCartesianSquares
import all HigherToposTheory.Chapter2.RepresentableCoherentUnstraightening
import all HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import all HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter6.SliceClassifyingTopos
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# Identity vertex of the universal classifier coefficient map

This small auxiliary module isolates the single place where internal fiber-factorization lemmas of
`HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison`
(`evaluationCoefficientMap_fiber_factor`, `classifierCoefficientRepresentableIso`, and
`cartesianClassifierPullbackIso`) are opened via `import all` so that all downstream
shape-adjunction modules remain free of `import all`.

It proves:
* `rightFibrationPointwiseEquivalence_classifierCoefficientPullbackMap`: the literal pullback
  comparison `classifierCoefficientPullbackMap p C` is a pointwise equivalence of right fibrations.
* `isCategoricalEquivalence_universalClassifierCoeff_id`: for any small quasicategory `C`, the
  universal coefficient map `classifierCoefficientPullbackMap (𝟙 catInfinity.op) C` sends the
  identity (final) vertex of `(catInfinity.op)_{/ Cᵒᵖ}` to a vertex of
  `MarkedSSet.coefficientProjection (catInfinity.lift C) (cartesianClassifierPullback (𝟙 catInfinity.op))`
  whose associated functor `catInfinity.lift C ⟶ F_{Cᵒᵖ}` is a categorical equivalence.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

/-- The literal pullback comparison `classifierCoefficientPullbackMap p C` is a pointwise homotopy
equivalence of right fibrations over `S`. -/
theorem rightFibrationPointwiseEquivalence_classifierCoefficientPullbackMap
    {S : SSet.{u + 1}} (p : S ⟶ catInfinity.{u}.op) (C : SmallQuasicategory.{u}) :
    RightFibrationPointwiseEquivalence (classifierCoefficientPullbackMap p C) := by
  let P := classifierCoefficientOver p C
  let K := catInfinity.lift C
  let R := MarkedSSet.coefficientOverFunctor S K
  let Z₀ := cartesianClassifierPullback p
  let e := cartesianClassifierPullbackIso p
  have h₀ : MarkedSSet.markedAnodyne.rlp Z₀.hom := cartesianClassifierPullback_rlp p
  have hU : MarkedSSet.markedAnodyne.rlp (evaluationFibration p).hom := by
    rw [← MarkedSSet.markedAnodyne.rlp.cancel_left_of_respectsIso e.hom.left, Over.w e.hom]
    exact h₀
  let f := simplicialOvercategoryProjection
    (SSet.const (categoricalClassifierVertex C) : (Δ[0] : SSet.{u + 1}) ⟶ _)
  let : catInfinity.{u}.op.Quasicategory := quasicategory_op
  have hf : rightFibrations f := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)
  have hP : rightFibrations P.hom := rightFibrations.pullback_snd _ _ hf
  have hQ : rightFibrations (R.obj Z₀).hom := MarkedSSet.rightFibrations_coefficientProjection K Z₀ h₀
  let m := evaluationCoefficientMap p C
  have hm := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence m
    (rightFibrations_evaluationRepresentableOver p C)
    (MarkedSSet.rightFibrations_coefficientProjection K (evaluationFibration p) hU)).1
      (evaluationCoefficientMap_pointwise p C hU)
  refine (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hP hQ).2 ?_
  rw [classifierCoefficientPullbackMap_eq]
  change SimplicialMap.IsCategoricalEquivalence
    ((classifierCoefficientRepresentableIso p C).hom.left ≫ m.left ≫ (R.map e.inv).left)
  let e' := (Over.forget S).mapIso (R.mapIso e)
  let e'' := (Over.forget S).mapIso (classifierCoefficientRepresentableIso p C)
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso e''.hom).comp
    (hm.comp (SimplicialMap.IsCategoricalEquivalence.of_isIso e'.inv))

set_option backward.isDefEq.respectTransparency false in
private theorem normalizedHomComparison_local {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (s : S _⦋0⦌) (a : B) :
    coherentFirstFiberMap s (coherentRepresentableUnstraighteningComparison φ a) ≫
      (coherentUnstraighteningFiberIso (φ ≫ 𝟙 B) a s).hom =
    (coherentUnstraighteningFunctorFiberIso φ (coherentRepresentableDiagram a) s).hom := by
  let F : SimplicialPresheafDiagram B := coherentRepresentableDiagram a
  let U := (coherentUnstraighteningFunctor φ).obj F
  let m : Over.mk U.hom ⟶ U := Over.homMk (𝟙 _) (Category.id_comp _)
  let j := coherentRepresentableUnstraighteningComparison φ a
  let g := (coherentUnstraighteningHomEquiv U.hom φ
    (SimplicialPresheaf.Correspondence.inclusion F.presheaf)
    (SimplicialPresheaf.Correspondence.apex F.presheaf)) m
  have hval : (coherentUnstraighteningHomEquiv U.hom φ (𝟙 B) a (m ≫ j)).val =
      (relativeEvalMarked U.hom φ (𝟙 B) a g).val := by
    rw [show m ≫ j = _ from coherentHomUnstraighteningComparison_probe φ (𝟙 B) a U.hom m]
    exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hcomponent :
      SimplicialPresheafDiagram.component
        (((coherentStraighteningAdjunction φ).homEquiv (Over.mk U.hom) F).symm m)
        (coherentUnstraighteningLabel φ s) =
      homMap (coherentUnstraighteningHomEquiv U.hom φ (𝟙 B) a (m ≫ j)).val
        (congrArg (fun k : B ⟶ B ↦ k.obj (coherentUnstraighteningLabel φ s))
          (coherentUnstraighteningHomEquiv U.hom φ (𝟙 B) a (m ≫ j)).property.1)
        (coherentUnstraighteningHomEquiv U.hom φ (𝟙 B) a (m ≫ j)).property.2 := by
    rw [coherentStraighteningAdjunction_homEquiv_symm, coherentStraighteningHomEquiv_mk_component]
    change markedMap_forward U.hom φ (homRep (𝟙 B) a) g (coherentUnstraighteningLabel φ s) = _
    have hg : coherentUnstraighteningHomEquiv U.hom φ (𝟙 B) a (m ≫ j) =
        relativeEvalMarked U.hom φ (𝟙 B) a g := Subtype.ext hval
    rw [hg, relativeEvalMarked_forward]
  have h₁ := coherentFirstFiberComparison_mate U.hom φ s F m
  have h₂ := coherentFirstFiberComparison_specifiedMate U.hom φ s (𝟙 B) a (m ≫ j)
  dsimp only at h₂
  rw [← hcomponent, ← h₁] at h₂
  have hid : coherentFirstFiberMap s m ≫ (coherentUnstraighteningFunctorFiberIso φ F s).hom =
      (coherentUnstraighteningFunctorFiberIso φ F s).hom := by
    have h : coherentFirstFiberMap s m = 𝟙 _ := by
      change ((Over.pullback _).map (𝟙 U)).left = 𝟙 _
      rw [CategoryTheory.Functor.map_id]
      rfl
    rw [h, Category.id_comp]
  apply (coherentRightMappingAdjunction.homEquiv _ _).symm.injective
  rw [hid] at h₂
  have hm : m ≫ j = j := Over.OverMorphism.ext (Category.id_comp _)
  rw [hm] at h₂
  exact h₂

/-- The canonical identity vertex of `classifierCoefficientOver (𝟙 catInfinity.{u}.op) C`, lying
over `categoricalClassifierVertex C`. -/
def universalClassifierIdVertex (C : SmallQuasicategory.{u}) :
    (classifierCoefficientOver (𝟙 catInfinity.{u}.op) C).left _⦋0⦌ :=
  let w := categoricalClassifierVertex C
  let vId : (simplicialOvercategory (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u}.op)) _⦋0⦌ :=
    overcategoryVertex (Edge.id w)
  SSet.yonedaEquiv (pullback.lift (SSet.const vId) (SSet.const w) (by
    change SSet.const vId ≫ simplicialOvercategoryProjection (SSet.const w) = SSet.const w ≫ 𝟙 _
    rw [SSet.const_comp, Category.comp_id]
    congr 1
    exact simplicialOvercategoryProjection_overcategoryVertex (Edge.id w)))

theorem universalClassifierIdVertex_proj (C : SmallQuasicategory.{u}) :
    (classifierCoefficientOver (𝟙 catInfinity.{u}.op) C).hom.app (op ⦋0⦌)
        (universalClassifierIdVertex C) =
      categoricalClassifierVertex C := by
  let w := categoricalClassifierVertex C
  have h : SSet.const (X := (Δ[0] : SSet.{u + 1})) (universalClassifierIdVertex C) ≫
      (classifierCoefficientOver (𝟙 catInfinity.{u}.op) C).hom = SSet.const w := by
    have hDef : SSet.const (X := (Δ[0] : SSet.{u + 1})) (universalClassifierIdVertex C) =
        pullback.lift (SSet.const (overcategoryVertex (Edge.id w))) (SSet.const w) (by
          change SSet.const _ ≫ simplicialOvercategoryProjection (SSet.const w) = SSet.const w ≫ 𝟙 _
          rw [SSet.const_comp, Category.comp_id]
          congr 1
          exact simplicialOvercategoryProjection_overcategoryVertex (Edge.id w)) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
    rw [hDef]
    exact pullback.lift_snd _ _ _
  have hy := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hy
  exact hy

theorem universalClassifierIdVertex_fst (C : SmallQuasicategory.{u}) :
    SSet.const (X := (Δ[0] : SSet.{u + 1})) (universalClassifierIdVertex C) ≫
        pullback.fst (simplicialOvercategoryProjection
          (SSet.const (categoricalClassifierVertex C) : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u}.op))
          (𝟙 catInfinity.{u}.op) =
      SSet.const (overcategoryVertex (Edge.id (categoricalClassifierVertex C))) := by
  let B := catInfinity.{u}.op
  let w := categoricalClassifierVertex C
  have hDef : SSet.const (X := (Δ[0] : SSet.{u + 1})) (universalClassifierIdVertex C) =
      pullback.lift (SSet.const (overcategoryVertex (Edge.id w))) (SSet.const w) (by
        change SSet.const _ ≫ simplicialOvercategoryProjection (SSet.const w) = SSet.const w ≫ 𝟙 B
        rw [SSet.const_comp, Category.comp_id]
        congr 1
        exact simplicialOvercategoryProjection_overcategoryVertex (Edge.id w)) := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
  rw [hDef]
  exact pullback.lift_fst _ _ _

theorem isFinal_universalClassifierIdVertex (C : SmallQuasicategory.{u}) :
    IsFinal (classifierCoefficientOver (𝟙 catInfinity.{u}.op) C).left
      (universalClassifierIdVertex C) := by
  let B := catInfinity.{u}.op
  let w := categoricalClassifierVertex C
  let : B.Quasicategory := quasicategory_op
  let π := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ B)
  let : (simplicialOvercategory (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ B)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hRight : IsRightFibration (pullback.snd π (𝟙 B)) :=
    (isRightFibration_iff_rightFibrations _).2
      (rightFibrations.pullback_snd _ _
        ((isRightFibration_iff_rightFibrations _).1
          (isRightFibration_simplicialOvercategoryProjection _)))
  have : InnerFibration (pullback.snd π (𝟙 B)) := hRight.innerFibration
  have : (classifierCoefficientOver (𝟙 B) C).left.Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd π (𝟙 B))
  let e : (classifierCoefficientOver (𝟙 B) C).left ≅
      simplicialOvercategory (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ B) :=
    { hom := pullback.fst (Over.mk π).hom (𝟙 B)
      inv := pullback.lift (𝟙 _) π (by rw [Category.id_comp, Category.comp_id]; rfl)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]; rfl
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
          simpa using (pullback.condition (f := (Over.mk π).hom) (g := 𝟙 B))
      inv_hom_id := pullback.lift_fst _ _ _ }
  have hApp : e.hom.app (op ⦋0⦌) (universalClassifierIdVertex C) = overcategoryVertex (Edge.id w) := by
    have h1 : SSet.const (X := (Δ[0] : SSet.{u + 1})) (universalClassifierIdVertex C) ≫ e.hom =
        SSet.const (overcategoryVertex (Edge.id w)) := by
      have hDef : SSet.const (X := (Δ[0] : SSet.{u + 1})) (universalClassifierIdVertex C) =
          pullback.lift (SSet.const (overcategoryVertex (Edge.id w))) (SSet.const w) (by
            change SSet.const _ ≫ simplicialOvercategoryProjection (SSet.const w) = SSet.const w ≫ 𝟙 _
            rw [SSet.const_comp, Category.comp_id]
            congr 1
            exact simplicialOvercategoryProjection_overcategoryVertex (Edge.id w)) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
      rw [hDef]
      exact pullback.lift_fst _ _ _
    have hy := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hy
    exact hy
  rw [← isFinal_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom), hApp]
  exact isFinal_overcategoryVertex_id w

set_option backward.isDefEq.respectTransparency false in
private theorem coherentNerveRightMappingIsoOfObjects_id_vertex {D : SmallSimplicialCategory.{u}}
    (a : D) :
    let v_a := (coherentNerveVertexEquiv D).symm a
    let id_a : (rightMappingSpace v_a v_a) _⦋0⦌ := (rightMappingSpaceEdgeEquiv v_a v_a).symm (Edge.id v_a)
    let f_id : (a ⟶[SSet.{u}] a) _⦋0⦌ := SSet.unitHomEquiv (a ⟶[SSet.{u}] a) (eId SSet.{u} a)
    (coherentNerveRightMappingIsoOfObjects a a).hom.app (op ⦋0⦌) id_a =
      ((coherentRightMappingAdjunction.homEquiv _ _)
        (coherentRightMappingProjection.app (a ⟶[SSet.{u}] a))).app (op ⦋0⦌) f_id := by
  intro v_a id_a f_id
  let V := coherentRealizationObjectsIso.{u}
  apply (rightMappingSingularSimplexEquiv V (a ⟶[SSet.{u}] a) ⦋0⦌).injective
  have hLHS := coherentNerveRightMappingIsoOfObjects_app a a (SSet.yonedaEquiv.symm id_a)
  rw [Equiv.apply_symm_apply] at hLHS
  rw [hLHS]
  -- Compute the RHS via naturality of `coherentRightMappingProjection`.
  have hRHS : rightMappingSingularSimplexEquiv V (a ⟶[SSet.{u}] a) ⦋0⦌
      (((coherentRightMappingAdjunction.homEquiv _ _)
        (coherentRightMappingProjection.app (a ⟶[SSet.{u}] a))).app (op ⦋0⦌) f_id) =
      (CartesianMonoidalCategory.isTerminalTensorUnit.from _) ≫ eId SSet.{u} a := by
    have h0 := rightMappingAdjunction_homEquiv_app V
      (coherentRightMappingProjection.app (a ⟶[SSet.{u}] a)) f_id
    refine h0.trans ?_
    have hNat := coherentRightMappingProjection.naturality (SSet.yonedaEquiv.symm f_id)
    change (LeanFormalizations.Quasicategories.rightMappingRealization coherentRealization V).map
          (SSet.yonedaEquiv.symm f_id) ≫
        coherentRightMappingProjection.app (a ⟶[SSet.{u}] a) =
      coherentRightMappingProjection.app Δ[0] ≫ SSet.yonedaEquiv.symm f_id at hNat
    rw [hNat]
    have hUnit : SSet.yonedaEquiv.symm f_id =
        (CartesianMonoidalCategory.isTerminalTensorUnit.from Δ[0]) ≫ eId SSet.{u} a := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hUnit, ← Category.assoc, ← Category.assoc]
    congr 1
  rw [hRHS]
  -- Compute the LHS by factoring `markedFunctor a a (yonedaEquiv.symm id_a)` through `Δ[0]`.
  have hConstEdge : rightMappingMarkedMap v_a v_a (SSet.yonedaEquiv.symm id_a) =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm v_a := by
    have h1 := rightMappingSpaceHomEquiv_vertex id_a
    rw [Equiv.apply_symm_apply] at h1
    have h2 : SSet.yonedaEquiv.symm (Edge.id v_a).edge =
        (SSet.const v_a : (Δ[1] : SSet.{u}) ⟶ _) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
        ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      change (simplicialNerveFunctor.obj D).map (SimplexCategory.σ (0 : Fin 1)).op v_a =
        (simplicialNerveFunctor.obj D).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v_a
      rw [hσ]
    have h3 : (rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) v_a v_a
        (SSet.yonedaEquiv.symm id_a)).val = SSet.const v_a := by
      rw [h1, h2, SSet.comp_const]
    have hRHS_v : stdSimplex.isTerminalObj₀.from (rightMappingWeight.obj ⦋0⦌) ≫
        SSet.yonedaEquiv.symm v_a = SSet.const v_a := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hRHS_v]
    apply pushout.hom_ext
    · change pushout.inl _ _ ≫ rightMappingMarkedMap v_a v_a (SSet.yonedaEquiv.symm id_a) =
        pushout.inl _ _ ≫ SSet.const v_a
      rw [SSet.comp_const]
      unfold HigherToposTheory.rightMappingMarkedMap LeanFormalizations.Quasicategories.rightMappingMarkedMap
      exact (rightMappingConeDescEquiv_inl Δ[0] v_a v_a _).trans
        ((rightMappingSpaceIso_probe v_a v_a (SSet.yonedaEquiv.symm id_a)).trans h3)
    · change pushout.inr _ _ ≫ rightMappingMarkedMap v_a v_a (SSet.yonedaEquiv.symm id_a) =
        pushout.inr _ _ ≫ SSet.const v_a
      rw [SSet.comp_const]
      exact (rightMappingSpaceConeEquiv Δ[0] v_a v_a
        (SSet.yonedaEquiv.symm id_a ≫ (rightMappingSpaceIso v_a v_a).hom)).property.1
  let G : coherentRealization.obj (rightMappingWeight.obj ⦋0⦌) ⟶ coherentRealization.obj Δ[0] :=
    coherentRealization.map (stdSimplex.isTerminalObj₀.from _)
  let H : coherentRealization.obj Δ[0] ⟶ D :=
    (coherentRealizationAdjunction.homEquiv Δ[0] D).symm (SSet.yonedaEquiv.symm v_a)
  have hFac : markedFunctor a a (SSet.yonedaEquiv.symm id_a) = G ≫ H := by
    change (coherentRealizationAdjunction.homEquiv _ D).symm
        (rightMappingMarkedMap v_a v_a (SSet.yonedaEquiv.symm id_a)) = _
    rw [hConstEdge, coherentRealizationAdjunction.homEquiv_naturality_left_symm]
  let p0 : coherentRealization.obj Δ[0] := (coherentRealizationStdSimplexIso.app ⦋0⦌).inv.obj
    (SimplicialThickening.mk (ULift.up (0 : Fin 1)))
  have hUnique : ∀ y : coherentRealization.obj Δ[0], y = p0 := fun y ↦ by
    let z := (coherentRealizationStdSimplexIso.app ⦋0⦌).hom.obj y
    have hz : z = SimplicialThickening.mk (ULift.up (0 : Fin 1)) := by
      rcases z with ⟨⟨i⟩⟩; fin_cases i; rfl
    calc y = (coherentRealizationStdSimplexIso.app ⦋0⦌).inv.obj z := by
            change y = ((coherentRealizationStdSimplexIso.app ⦋0⦌).hom ≫
              (coherentRealizationStdSimplexIso.app ⦋0⦌).inv).obj y
            rw [Iso.hom_inv_id]; rfl
      _ = p0 := congrArg _ hz
  have hG0 : G.obj (RightMappingComparison.vertex coherentRealization V (RightMappingComparison.source ⦋0⦌)) = p0 :=
    hUnique _
  have hG1 : G.obj (RightMappingComparison.vertex coherentRealization V (RightMappingComparison.target ⦋0⦌)) = p0 :=
    hUnique _
  have hH0 : H.obj p0 = a := by
    have h1 := markedFunctor_source a a (SSet.yonedaEquiv.symm id_a)
    rw [hFac] at h1
    change H.obj (G.obj _) = a at h1
    rwa [hG0] at h1
  rw [← RightMappingComparison.homMap_comp hFac.symm hG0 hG1 hH0 hH0
    (markedFunctor_source a a (SSet.yonedaEquiv.symm id_a))
    (markedFunctor_target a a (SSet.yonedaEquiv.symm id_a))]
  have hSub : Subsingleton (SimplicialThickening.Path (0 : Fin 1) 0) :=
    SimplicialThickening.Path.subsingleton_of_forall_not_lt fun _ h₀ h₁ ↦
      absurd (lt_trans h₀ h₁) (lt_irrefl _)
  have hMapG : homMap G hG0 hG1 =
      CartesianMonoidalCategory.isTerminalTensorUnit.from _ ≫ eId SSet.{u} p0 := by
    let e0 := (coherentRealizationStdSimplexIso.app ⦋0⦌).hom
    let e0inv := (coherentRealizationStdSimplexIso.app ⦋0⦌).inv
    let q0 : cosimplicialThickening.{u}.obj ⦋0⦌ := SimplicialThickening.mk (ULift.up (0 : Fin 1))
    have hp0 : e0.obj p0 = q0 := by
      change (e0inv ≫ e0).obj q0 = q0
      rw [Iso.inv_hom_id]; rfl
    have hInv : e0inv.obj (e0.obj p0) = p0 := by
      change (e0 ≫ e0inv).obj p0 = p0
      rw [Iso.hom_inv_id]; rfl
    have hIsoMap : ∀ {X : SSet.{u}} (f₁ f₂ : X ⟶ (p0 ⟶[SSet.{u}] p0)),
        f₁ ≫ e0.map p0 p0 = f₂ ≫ e0.map p0 p0 → f₁ = f₂ := by
      intro X f₁ f₂ hf
      have h2 := congrArg (· ≫ e0inv.map (e0.obj p0) (e0.obj p0) ≫
        eqToHom (show (e0inv.obj (e0.obj p0) ⟶[SSet.{u}] e0inv.obj (e0.obj p0)) = (p0 ⟶[SSet.{u}] p0) by
          rw [hInv])) hf
      have hComp : e0.map p0 p0 ≫ e0inv.map (e0.obj p0) (e0.obj p0) ≫
          eqToHom (show (e0inv.obj (e0.obj p0) ⟶[SSet.{u}] e0inv.obj (e0.obj p0)) = (p0 ⟶[SSet.{u}] p0) by
            rw [hInv]) = 𝟙 (p0 ⟶[SSet.{u}] p0) := by
        have hcomp0 : e0.map p0 p0 ≫ e0inv.map (e0.obj p0) (e0.obj p0) = (e0 ≫ e0inv).map p0 p0 := rfl
        rw [← Category.assoc, hcomp0]
        have hId : ∀ (F : coherentRealization.obj Δ[0] ⟶ coherentRealization.obj Δ[0])
            (hF : F = 𝟙 _),
            F.map p0 p0 ≫ eqToHom (show (F.obj p0 ⟶[SSet.{u}] F.obj p0) = (p0 ⟶[SSet.{u}] p0) by
              rw [hF]; rfl) = 𝟙 (p0 ⟶[SSet.{u}] p0) := by
          rintro _ rfl; change 𝟙 _ ≫ eqToHom _ = _; simp
        exact hId (e0 ≫ e0inv) (coherentRealizationStdSimplexIso.app ⦋0⦌).hom_inv_id
      simpa only [Category.assoc, hComp, Category.comp_id] using h2
    apply hIsoMap
    have hEqQ : ∀ (y : cosimplicialThickening.{u}.obj ⦋0⦌) (hy : y = q0)
        {X : SSet.{u}} (a₁ a₂ : X ⟶ (y ⟶[SSet.{u}] y)), a₁ = a₂ := by
      rintro _ rfl _ a₁ a₂
      exact SimplicialThickening.hom_ext_of_subsingleton a₁ a₂
    exact hEqQ (e0.obj p0) hp0 _ _
  rw [hMapG, Category.assoc]
  congr 1
  simp only [RightMappingComparison.homMap]
  rw [← Category.assoc, H.map_id p0]
  have hFin : ∀ (x : D) (hx : x = a) (h : (x ⟶[SSet.{u}] x) = (a ⟶[SSet.{u}] a)),
      eId SSet.{u} x ≫ eqToHom h = eId SSet.{u} a := by rintro _ rfl _; simp
  exact hFin _ hH0 _

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientOverFunctor_map_eq_post {B : SSet.{v}} (K : SSet.{v})
    {Z₁ Z₂ : MarkedSSetOver B} (f : Z₁ ⟶ Z₂) :
    (MarkedSSet.coefficientOverFunctor B K).map f = coefficientProjectionPost K f := by
  apply ((MarkedSSet.coefficientOverAdjunction B K).homEquiv _ _).symm.injective
  rw [← Category.id_comp ((MarkedSSet.coefficientOverFunctor B K).map f),
    (MarkedSSet.coefficientOverAdjunction B K).homEquiv_naturality_right_symm]
  simp only [MarkedSSet.coefficientOverAdjunction_homEquiv]
  apply Over.OverMorphism.ext
  change ((β_ (MarkedSSet.flat.obj K) _).inv ≫
      MonoidalClosed.uncurry
        ((MarkedSSet.sharpHomEquivMarkedCore _ _).symm (𝟙 _) ≫ pullback.fst _ _)) ≫ f.left =
    (β_ (MarkedSSet.flat.obj K) _).inv ≫
      MonoidalClosed.uncurry
        ((MarkedSSet.sharpHomEquivMarkedCore _ _).symm (coefficientProjectionPost K f).left ≫
          pullback.fst _ _)
  rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right]
  congr 2
  apply MarkedSSet.hom_ext
  have hSharp : ∀ {A : SSet.{v}} {M : MarkedSSet.{v}} (g : A ⟶ MarkedSSet.markedCore M),
      ((MarkedSSet.sharpHomEquivMarkedCore A M).symm g).hom = g ≫ (MarkedSSet.markedCore M).ι :=
    fun _ ↦ rfl
  rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom, hSharp, hSharp,
    Category.id_comp, Category.assoc, Category.assoc]
  exact (coefficientProjectionPost_left_ι_fst K f).symm

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientVertexCoreIso_comp_eq_fiberCoreIso {B : SSet.{v}} (K : SSet.{v})
    (Z : MarkedSSetOver B) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (b : (Δ[0] : SSet.{v}) ⟶ B) :
    let eObj : (MarkedSSet.coefficientPointPullback b Z).left.obj ≅ pullback Z.hom.hom b :=
      ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map MarkedSSet.forget).isoPullback
    (MarkedSSet.coefficientVertexCoreIso K Z hZ b).hom ≫
        equivalenceCoreMap ((ihom K).map eObj.hom) =
      (coefficientFiberCoreIso K Z hZ b).hom := by
  intro eObj
  have hMonoEv : Mono (pullback.fst Z.hom.hom b) := by
    have hm : Mono b := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact (IsPullback.of_hasPullback Z.hom.hom b).mono_fst_of_mono hm
  apply (cancel_mono (equivalenceCore ((ihom K).obj (pullback Z.hom.hom b))).ι).1
  apply (cancel_mono ((ihom K).map (pullback.fst Z.hom.hom b))).1
  apply MonoidalClosed.uncurry_injective
  have hFst : eObj.hom ≫ pullback.fst Z.hom.hom b =
      (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom :=
    IsPullback.isoPullback_hom_fst _
  rw [Category.assoc, Category.assoc, equivalenceCoreMap_ι_assoc, ← (ihom K).map_comp,
    hFst, ← Category.assoc (MarkedSSet.coefficientVertexCoreIso K Z hZ b).hom,
    MonoidalClosed.uncurry_natural_right,
    ← Category.id_comp ((MarkedSSet.coefficientVertexCoreIso K Z hZ b).hom ≫ _),
    MarkedSSet.coefficientVertexCoreIso_family K Z hZ b (𝟙 _)]
  rw [Category.assoc, coefficientFiberCoreIso_hom_comp_fst K Z hZ b]
  have hEv : MonoidalClosed.uncurry (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj K) Z.left).ι =
      ((ihom.ev (MarkedSSet.flat.obj K)).app Z.left).hom := by
    change _ = MarkedSSet.tensorHomUnderlying (MarkedSSet.uncurryHom (𝟙 _))
    rw [MarkedSSet.tensorHomUnderlying_uncurryHom, MarkedSSet.id_hom, Category.id_comp]
  change (β_ K _).hom ≫ ((β_ K _).inv ≫
      (K ◁ (pullback.fst (MarkedSSet.coefficientProjection K Z) b ≫ (MarkedSSet.markedCore _).ι ≫
        (pullback.fst ((ihom (MarkedSSet.flat.obj K)).map Z.hom)
          (curry (snd (MarkedSSet.flat.obj K) (MarkedSSet.sharp.obj B)))).hom)) ≫
      ((ihom.ev (MarkedSSet.flat.obj K)).app Z.left).hom) = _
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, ← hEv,
    ← MonoidalClosed.uncurry_natural_left, Category.assoc, Category.assoc]

private theorem evaluatedLabel_id_eq (C : SmallQuasicategory.{u}) :
    (show SmallQuasicategory.{u}ᵒᵖ from
      evaluatedLabel (𝟙 catInfinity.{u}.op) (categoricalClassifierVertex C)).unop = C := by
  let B := catInfinity.{u}.op
  let w := categoricalClassifierVertex C
  have h1 := coherentTranspose_point (ambientClassifierLabel (𝟙 B)) w
  have h2 : (coherentRealizationAdjunction.homEquiv B ambientOppositeQuasicategories.{u})
      (ambientClassifierLabel (𝟙 B)) = 𝟙 B ≫ catInfinity.oppositeIso.hom :=
    Equiv.apply_symm_apply _ _
  rw [h2, Category.id_comp] at h1
  have h3 := congrArg (fun t ↦ (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
    (SSet.yonedaEquiv t)).unop) h1
  have h4 : (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (SSet.yonedaEquiv (SSet.const w ≫ catInfinity.oppositeIso.hom))).unop = C := by
    have hc := coefficientPoint_comp_oppositeIso C
    have h5 := congrArg (fun t ↦ (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (SSet.yonedaEquiv t)).unop) hc
    simpa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using h5
  have h3' : (show SmallQuasicategory.{u}ᵒᵖ from evaluatedLabel (𝟙 B) w).unop =
      (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv (SSet.const w ≫ catInfinity.oppositeIso.hom))).unop := by
    simpa [evaluatedLabel, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using h3.symm
  exact h3'.trans h4

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem universalClassifierIdVertex_repComp (C : SmallQuasicategory.{u}) :
    let B := catInfinity.{u}.op
    let φ := ambientClassifierLabel (𝟙 B)
    let a : ambientOppositeQuasicategories.{u} := coefficientObject C
    (classifierCoefficientRepresentableIso (𝟙 B) C).hom ≫
      coherentRepresentableUnstraighteningComparison φ a =
      Over.homMk
        (pullback.lift
          (pullback.fst _ _ ≫ (coefficientPointSliceIso C).hom)
          (pullback.snd _ _) (by
            change (pullback.fst _ _ ≫ (coefficientPointSliceIso C).hom) ≫
                simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a) = _
            rw [Category.assoc, coefficientPointSliceIso_projection, ← Category.assoc]
            have hcond : pullback.fst (Over.mk (simplicialOvercategoryProjection
                (SSet.const (categoricalClassifierVertex C) : (Δ[0] : SSet.{u + 1}) ⟶ B))).hom (𝟙 B) ≫
                simplicialOvercategoryProjection (SSet.const (categoricalClassifierVertex C)) =
                pullback.snd (Over.mk (simplicialOvercategoryProjection
                  (SSet.const (categoricalClassifierVertex C) : (Δ[0] : SSet.{u + 1}) ⟶ B))).hom (𝟙 B) ≫ 𝟙 B :=
              pullback.condition
            rw [hcond, Category.comp_id]
            have hg : (coherentRealizationAdjunction.homEquiv B _) (φ ≫ 𝟙 _) =
                𝟙 B ≫ catInfinity.oppositeIso.hom := by
              rw [Category.comp_id]; exact Equiv.apply_symm_apply _ _
            rw [hg, Category.id_comp]))
        (pullback.lift_snd _ _ _) := by
  intro B φ a
  dsimp only [classifierCoefficientRepresentableIso, Iso.trans_hom, Iso.symm_hom,
    coherentRepresentableUnstraighteningIso, coherentHomUnstraighteningIso, asIso_inv]
  apply Over.OverMorphism.ext
  have hIso1 : ((coherentHomUnstraighteningIso φ (𝟙 _) a ≪≫
      eqToIso (congrArg (fun ψ ↦ coherentUnstraightening ψ a) (Category.comp_id φ))).inv ≫
      coherentRepresentableUnstraighteningComparison φ a).left =
    (eqToIso (congrArg (fun ψ ↦ coherentUnstraightening ψ a) (Category.comp_id φ))).inv.left := by
    change ((eqToIso (congrArg (fun ψ ↦ coherentUnstraightening ψ a) (Category.comp_id φ))).inv ≫
      (coherentHomUnstraighteningIso φ (𝟙 _) a).inv ≫
      (coherentHomUnstraighteningIso φ (𝟙 _) a).hom).left = _
    rw [Iso.inv_hom_id]
    exact congrArg Over.Hom.left (Category.comp_id _)
  simp only [Over.comp_left, Category.assoc]
  change _ ≫ ((coherentHomUnstraighteningIso φ (𝟙 _) a ≪≫
    eqToIso (congrArg (fun ψ ↦ coherentUnstraightening ψ a) (Category.comp_id φ))).inv ≫
    coherentRepresentableUnstraighteningComparison φ a).left = _
  rw [hIso1]
  apply pullback.hom_ext
  · have heq : ∀ (ψ₁ ψ₂ : coherentRealization.obj B ⟶ ambientOppositeQuasicategories.{u})
        (hψ : ψ₁ = ψ₂),
        (eqToIso (congrArg (fun ψ ↦ coherentUnstraightening ψ a) hψ)).inv.left ≫
          pullback.fst (Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))).hom
            ((coherentRealizationAdjunction.homEquiv B _) ψ₁) =
        pullback.fst (Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))).hom
          ((coherentRealizationAdjunction.homEquiv B _) ψ₂) := by
      rintro _ _ rfl; simp
    rw [Category.assoc, heq _ _ (Category.comp_id φ)]
    exact (IsPullback.isoPullback_hom_fst _).trans (pullback.lift_fst _ _ _).symm
  · have heq : ∀ (ψ₁ ψ₂ : coherentRealization.obj B ⟶ ambientOppositeQuasicategories.{u})
        (hψ : ψ₁ = ψ₂),
        (eqToIso (congrArg (fun ψ ↦ coherentUnstraightening ψ a) hψ)).inv.left ≫
          pullback.snd (Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))).hom
            ((coherentRealizationAdjunction.homEquiv B _) ψ₁) =
        pullback.snd (Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))).hom
          ((coherentRealizationAdjunction.homEquiv B _) ψ₂) := by
      rintro _ _ rfl; simp
    rw [Category.assoc, heq _ _ (Category.comp_id φ)]
    exact (IsPullback.isoPullback_hom_snd _).trans (pullback.lift_snd _ _ _).symm

private theorem overcategoryVertex_homEquiv_val {X : SSet.{v}} {c d : X _⦋0⦌} (e : X.Edge c d) :
    (simplicialOvercategoryHomEquiv (SSet.const d : (Δ[0] : SSet.{v}) ⟶ X) Δ[0]
      (SSet.const (X := (Δ[0] : SSet.{v})) (overcategoryVertex e))).val =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge := by
  rw [← SSet.yonedaEquiv_symm_zero (overcategoryVertex e),
    ← simplicialOvercategoryVertexEquiv_apply_val (SSet.const d : (Δ[0] : SSet.{v}) ⟶ X)]
  exact simplicialOvercategoryVertexEquiv_overcategoryVertex e

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coefficientPointSliceIso_id (C : SmallQuasicategory.{u}) :
    let w := categoricalClassifierVertex C
    let a : ambientOppositeQuasicategories.{u} := coefficientObject C
    let v_a := (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}).symm a
    SSet.const (X := (Δ[0] : SSet.{u + 1})) (overcategoryVertex (Edge.id w)) ≫
        (coefficientPointSliceIso C).hom =
      SSet.const (overcategoryVertex (Edge.id v_a)) := by
  intro w a v_a
  apply (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) Δ[0]).injective
  apply Subtype.ext
  have hSliceHom : (coefficientPointSliceIso C).hom =
      simplicialOvercategoryPostcomp (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u}.op)
        catInfinity.oppositeIso.hom ≫
      (eqToIso (congrArg simplicialOvercategory (coefficientPoint_comp_oppositeIso C))).hom := by
    apply (cancel_mono (simplicialOvercategoryIsoShared _).hom).1
    have hPost := simplicialOvercategoryIsoShared_postcomp
      (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u}.op) catInfinity.oppositeIso.hom
    dsimp only [coefficientPointSliceIso, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hAmb : ∀ (q₂ : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
        (hq : (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u}.op) ≫ catInfinity.oppositeIso.hom = q₂),
        (ambientOvercategoryIso catInfinity.oppositeIso (SSet.const w) q₂ hq).hom =
          leftJoinExtensionsPostcomp (SSet.const w) catInfinity.oppositeIso.hom ≫
          (eqToIso (congrArg leftJoinExtensions hq)).hom := by
      rintro _ rfl
      simp [ambientOvercategoryIso, leftJoinExtensionsPostcomp]
      rfl
    rw [hAmb _ (coefficientPoint_comp_oppositeIso C), ← Category.assoc, ← hPost, Category.assoc]
    have hNat : ∀ {q₁ q₂ : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}} (hq : q₁ = q₂),
        (simplicialOvercategoryIsoShared q₁).hom ≫ (eqToIso (congrArg leftJoinExtensions hq)).hom =
          (eqToIso (congrArg simplicialOvercategory hq)).hom ≫ (simplicialOvercategoryIsoShared q₂).hom := by
      rintro _ _ rfl; simp
    rw [hNat (coefficientPoint_comp_oppositeIso C), Category.assoc]
  rw [hSliceHom, ← Category.assoc]
  have hPostEq : ∀ {q₁ q₂ : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}} (hq : q₁ = q₂)
      (f : (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory q₁),
      (simplicialOvercategoryHomEquiv q₂ Δ[0] (f ≫ (eqToIso (congrArg simplicialOvercategory hq)).hom)).val =
        (simplicialOvercategoryHomEquiv q₁ Δ[0] f).val := by
    rintro _ _ rfl _; simp
  rw [hPostEq (coefficientPoint_comp_oppositeIso C), simplicialOvercategoryHomEquiv_postcomp]
  have hIdW : (simplicialOvercategoryHomEquiv (SSet.const w) Δ[0]
      (SSet.const (overcategoryVertex (Edge.id w)))).val = SSet.const w := by
    have h2 : SSet.yonedaEquiv.symm (Edge.id w).edge = SSet.const w := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
        ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      change (catInfinity.{u}.op).map (SimplexCategory.σ (0 : Fin 1)).op w =
        (catInfinity.{u}.op).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op w
      rw [hσ]
    rw [overcategoryVertex_homEquiv_val (Edge.id w), h2, SSet.comp_const]
  have hIdA : (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) Δ[0]
      (SSet.const (overcategoryVertex (Edge.id v_a)))).val = SSet.const v_a := by
    have h2 : SSet.yonedaEquiv.symm (Edge.id v_a).edge = SSet.const v_a := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
        ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      change ambientOppositeCatInfinity.{u}.map (SimplexCategory.σ (0 : Fin 1)).op v_a =
        ambientOppositeCatInfinity.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v_a
      rw [hσ]
    rw [overcategoryVertex_homEquiv_val (Edge.id v_a), h2, SSet.comp_const]
  rw [hIdW, hIdA, SSet.const_comp]
  congr 1
  have hcp := congrArg SSet.yonedaEquiv (coefficientPoint_comp_oppositeIso C)
  simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hcp

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem universalClassifierIdVertex_hRM (C : SmallQuasicategory.{u}) :
    let B := catInfinity.{u}.op
    let w := categoricalClassifierVertex C
    let b : (Δ[0] : SSet.{u + 1}) ⟶ B := SSet.const w
    let id_fib : (pullback (classifierCoefficientOver (𝟙 B) C).hom b) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const (universalClassifierIdVertex C)) (𝟙 Δ[0]) (by
        rw [SSet.const_comp, Category.id_comp, universalClassifierIdVertex_proj]))
    let φ := ambientClassifierLabel (𝟙 B)
    let a : ambientOppositeQuasicategories.{u} := coefficientObject C
    let v_a := (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}).symm a
    (coherentUnstraighteningFiberRightMappingIso (φ ≫ 𝟙 _) a w).hom.app (op ⦋0⦌)
      ((coherentFirstFiberMap w (coherentRepresentableUnstraighteningComparison φ a)).app (op ⦋0⦌)
        (((Over.pullback b).map (classifierCoefficientRepresentableIso (𝟙 B) C).hom).left.app (op ⦋0⦌) id_fib)) =
      (eqToIso (show rightMappingSpace v_a v_a =
        rightMappingSpace ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}).symm
          (coherentUnstraighteningLabel (φ ≫ 𝟙 _) w)) v_a by
            rw [show coherentUnstraighteningLabel (φ ≫ 𝟙 _) w = a from by
              simpa [Category.comp_id] using congrArg Opposite.op (evaluatedLabel_id_eq C)])).hom.app (op ⦋0⦌)
        ((rightMappingSpaceEdgeEquiv v_a v_a).symm (Edge.id v_a)) := by
  intro B w b id_fib φ a v_a
  have hLabelEq : evaluatedLabel (𝟙 B) w = a := congrArg Opposite.op (evaluatedLabel_id_eq C)
  let π_a := simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)
  have hMonoFst : Mono (pullback.fst π_a
      (coherentUnstraighteningNervePoint (coherentUnstraighteningLabel (φ ≫ 𝟙 _) w))) := by
    have hm : Mono (coherentUnstraighteningNervePoint (coherentUnstraighteningLabel (φ ≫ 𝟙 _) w)) :=
      ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact (IsPullback.of_hasPullback _ _).mono_fst_of_mono hm
  apply SSet.yonedaEquiv.symm.injective
  apply (cancel_mono (pullback.fst π_a
    (coherentUnstraighteningNervePoint (coherentUnstraighteningLabel (φ ≫ 𝟙 _) w)))).1
  have hRepInv : ((Over.pullback b).map (classifierCoefficientRepresentableIso (𝟙 B) C).hom).left ≫
      coherentFirstFiberMap w (coherentRepresentableUnstraighteningComparison φ a) =
      ((Over.pullback b).map
        ((classifierCoefficientRepresentableIso (𝟙 B) C).hom ≫
          coherentRepresentableUnstraighteningComparison φ a)).left := by
    change ((Over.pullback b).map _).left ≫ ((Over.pullback b).map _).left = _
    rw [← Over.comp_left, ← (Over.pullback b).map_comp]
  have hLHS_eq : SSet.yonedaEquiv.symm
        ((coherentUnstraighteningFiberRightMappingIso (φ ≫ 𝟙 _) a w).hom.app (op ⦋0⦌)
          ((coherentFirstFiberMap w (coherentRepresentableUnstraighteningComparison φ a)).app (op ⦋0⦌)
            (((Over.pullback b).map (classifierCoefficientRepresentableIso (𝟙 B) C).hom).left.app (op ⦋0⦌) id_fib))) ≫
        pullback.fst π_a (coherentUnstraighteningNervePoint (coherentUnstraighteningLabel (φ ≫ 𝟙 _) w)) =
      SSet.const (overcategoryVertex (Edge.id w)) ≫ (coefficientPointSliceIso C).hom := by
    have hSym1 : SSet.yonedaEquiv.symm
        ((coherentUnstraighteningFiberRightMappingIso (φ ≫ 𝟙 _) a w).hom.app (op ⦋0⦌)
          ((coherentFirstFiberMap w (coherentRepresentableUnstraighteningComparison φ a)).app (op ⦋0⦌)
            (((Over.pullback b).map (classifierCoefficientRepresentableIso (𝟙 B) C).hom).left.app (op ⦋0⦌) id_fib))) =
        SSet.yonedaEquiv.symm id_fib ≫
          (((Over.pullback b).map (classifierCoefficientRepresentableIso (𝟙 B) C).hom).left ≫
            coherentFirstFiberMap w (coherentRepresentableUnstraighteningComparison φ a)) ≫
          (coherentUnstraighteningFiberRightMappingIso (φ ≫ 𝟙 _) a w).hom := by
      rw [← Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      rfl
    rw [hSym1, Category.assoc, Category.assoc, coherentUnstraighteningFiber_restriction (φ ≫ 𝟙 _) a w,
      ← Category.assoc _ (pullback.fst _ b), hRepInv]
    have hFst1 : ∀ {X Y : Over B} (u : X ⟶ Y),
        ((Over.pullback b).map u).left ≫ pullback.fst Y.hom b =
          pullback.fst X.hom b ≫ u.left := fun _ ↦ pullback.lift_fst _ _ _
    have hPullLift : ((classifierCoefficientRepresentableIso (𝟙 B) C).hom ≫
        coherentRepresentableUnstraighteningComparison φ a).left ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
          ((coherentRealizationAdjunction.homEquiv B ambientOppositeQuasicategories.{u}) (φ ≫ 𝟙 _)) =
        pullback.fst (Over.mk (simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ B))).hom
          (𝟙 B) ≫ (coefficientPointSliceIso C).hom := by
      rw [universalClassifierIdVertex_repComp C]
      exact pullback.lift_fst _ _ _
    rw [hFst1, Category.assoc, hPullLift, ← Category.assoc, ← Category.assoc]
    have hidFst : SSet.yonedaEquiv.symm id_fib ≫ pullback.fst _ b =
        SSet.const (universalClassifierIdVertex C) := by
      have : SSet.yonedaEquiv.symm id_fib = pullback.lift (SSet.const (universalClassifierIdVertex C)) (𝟙 Δ[0]) _ :=
        Equiv.symm_apply_apply _ _
      rw [this, pullback.lift_fst]
    rw [hidFst]
    have huvFst : SSet.const (X := (Δ[0] : SSet.{u + 1})) (universalClassifierIdVertex C) ≫
        pullback.fst _ (𝟙 B) = SSet.const (overcategoryVertex (Edge.id w)) := by
      have : SSet.const (X := (Δ[0] : SSet.{u + 1})) (universalClassifierIdVertex C) =
          pullback.lift (SSet.const (overcategoryVertex (Edge.id w))) (SSet.const w) (by
            change SSet.const _ ≫ simplicialOvercategoryProjection (SSet.const w) = SSet.const w ≫ 𝟙 B
            rw [SSet.const_comp, Category.comp_id]
            exact congrArg SSet.const (simplicialOvercategoryProjection_overcategoryVertex (Edge.id w))) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
      rw [this, pullback.lift_fst]
    rw [huvFst]
  have hRHS_eq : SSet.yonedaEquiv.symm
        ((eqToIso (show rightMappingSpace v_a v_a =
          rightMappingSpace ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}).symm
            (coherentUnstraighteningLabel (φ ≫ 𝟙 _) w)) v_a by
              rw [show coherentUnstraighteningLabel (φ ≫ 𝟙 _) w = a from by
                simpa [Category.comp_id] using hLabelEq])).hom.app (op ⦋0⦌)
          ((rightMappingSpaceEdgeEquiv v_a v_a).symm (Edge.id v_a))) ≫
        pullback.fst π_a (coherentUnstraighteningNervePoint (coherentUnstraighteningLabel (φ ≫ 𝟙 _) w)) =
      SSet.const (overcategoryVertex (Edge.id v_a)) := by
    have hEqTr : ∀ (y : ambientOppositeQuasicategories.{u}) (hy : y = a),
        SSet.yonedaEquiv.symm ((eqToIso (show rightMappingSpace v_a v_a =
          rightMappingSpace ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}).symm y) v_a by
            rw [hy])).hom.app (op ⦋0⦌)
          ((rightMappingSpaceEdgeEquiv v_a v_a).symm (Edge.id v_a))) ≫
          pullback.fst π_a (coherentUnstraighteningNervePoint y) =
        SSet.const (overcategoryVertex (Edge.id v_a)) := by
      rintro y rfl
      simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
      apply (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) Δ[0]).injective
      apply Subtype.ext
      have h1 := rightMappingSpaceHomEquiv_vertex ((rightMappingSpaceEdgeEquiv v_a v_a).symm (Edge.id v_a))
      rw [Equiv.apply_symm_apply] at h1
      exact h1.trans (overcategoryVertex_homEquiv_val (Edge.id v_a)).symm
    exact hEqTr _ (by simpa [Category.comp_id] using hLabelEq)
  rw [hLHS_eq, hRHS_eq]
  exact coefficientPointSliceIso_id C

set_option backward.isDefEq.respectTransparency false in
private theorem representable_fib_of_hRM {B : SSet.{u + 1}}
    (φ : coherentRealization.obj B ⟶ ambientOppositeQuasicategories.{u})
    (w : B _⦋0⦌) (C : SmallQuasicategory.{u})
    (v : (pullback ((coherentUnstraighteningFunctor φ).obj (coefficientRepresentable C)).hom
      (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ B)) _⦋0⦌)
    (hx : (show SmallQuasicategory.{u}ᵒᵖ from coherentUnstraighteningLabel φ w).unop = C)
    (hRM : (coherentUnstraighteningFiberRightMappingIso (φ ≫ 𝟙 _) (coefficientObject C) w).hom.app (op ⦋0⦌)
        ((coherentFirstFiberMap w (coherentRepresentableUnstraighteningComparison φ (coefficientObject C))).app (op ⦋0⦌) v) =
      (eqToIso (show rightMappingSpace
          ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}).symm (coefficientObject C))
          ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}).symm (coefficientObject C)) =
        rightMappingSpace ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}).symm
          (coherentUnstraighteningLabel (φ ≫ 𝟙 _) w))
          ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}).symm (coefficientObject C)) by
            rw [show coherentUnstraighteningLabel (φ ≫ 𝟙 _) w = coefficientObject C from by
              rw [Category.comp_id]; exact congrArg Opposite.op hx])).hom.app (op ⦋0⦌)
        ((rightMappingSpaceEdgeEquiv _ _).symm (Edge.id _))) :
    let x : SmallQuasicategory.{u} :=
      (show SmallQuasicategory.{u}ᵒᵖ from coherentUnstraighteningLabel φ w).unop
    let f_id : (C ⟶[SSet.{u + 1}] x) _⦋0⦌ :=
      (eqToIso (show (C ⟶[SSet.{u + 1}] C) = (C ⟶[SSet.{u + 1}] x) by
        rw [show x = C from hx])).hom.app (op ⦋0⦌)
        (SSet.unitHomEquiv (C ⟶[SSet.{u + 1}] C) (eId SSet.{u + 1} C))
    v = (coherentUnstraighteningFunctorFiberComparison φ (coefficientRepresentable C) w).app (op ⦋0⦌) f_id := by
  intro x f_id
  let F := coefficientRepresentable C
  let a : ambientOppositeQuasicategories.{u} := coefficientObject C
  let v_a := (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}).symm a
  apply SSet.yonedaEquiv.symm.injective
  apply (cancel_mono (coherentUnstraighteningFunctorFiberIso φ F w).hom).1
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc,
    coherentUnstraighteningFunctorFiberComparison_comp_iso φ F w,
    ← normalizedHomComparison_local φ w a,
    ← Category.assoc, coherentUnstraighteningFiberIso_hom, ← Category.assoc,
    SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hRM]
  have hStep : ∀ (y : SmallQuasicategory.{u}) (hy : C = y),
      SSet.yonedaEquiv.symm ((eqToIso (show rightMappingSpace v_a v_a =
          rightMappingSpace ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}).symm
            (Opposite.op y : ambientOppositeQuasicategories.{u})) v_a by
            rw [← hy])).hom.app (op ⦋0⦌)
          ((rightMappingSpaceEdgeEquiv v_a v_a).symm (Edge.id v_a))) ≫
        (coherentNerveRightMappingIsoOfObjects (Opposite.op y : ambientOppositeQuasicategories.{u}) a).hom =
      SSet.yonedaEquiv.symm ((eqToIso (show (C ⟶[SSet.{u + 1}] C) = (C ⟶[SSet.{u + 1}] y) by
          rw [← hy])).hom.app (op ⦋0⦌)
          (SSet.unitHomEquiv (C ⟶[SSet.{u + 1}] C) (eId SSet.{u + 1} C))) ≫
        (coherentRightMappingAdjunction.homEquiv _ _)
          (coherentRightMappingProjection.app (C ⟶[SSet.{u + 1}] y)) := by
    rintro y rfl
    simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, ConcreteCategory.id_apply]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact coherentNerveRightMappingIsoOfObjects_id_vertex a
  exact hStep x hx.symm

private theorem universalClassifierIdVertex_representable_fib (C : SmallQuasicategory.{u}) :
    let B := catInfinity.{u}.op
    let w := categoricalClassifierVertex C
    let b : (Δ[0] : SSet.{u + 1}) ⟶ B := SSet.const w
    let id_fib : (pullback (classifierCoefficientOver (𝟙 B) C).hom b) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const (universalClassifierIdVertex C)) (𝟙 Δ[0]) (by
        rw [SSet.const_comp, Category.id_comp, universalClassifierIdVertex_proj]))
    let x : SmallQuasicategory.{u} :=
      (show SmallQuasicategory.{u}ᵒᵖ from evaluatedLabel (𝟙 B) w).unop
    let f_id : (C ⟶[SSet.{u + 1}] x) _⦋0⦌ :=
      (eqToIso (show (C ⟶[SSet.{u + 1}] C) = (C ⟶[SSet.{u + 1}] x) by
        rw [show x = C from evaluatedLabel_id_eq C])).hom.app (op ⦋0⦌)
        (SSet.unitHomEquiv (C ⟶[SSet.{u + 1}] C) (eId SSet.{u + 1} C))
    ((Over.pullback b).map (classifierCoefficientRepresentableIso (𝟙 B) C).hom).left.app (op ⦋0⦌) id_fib =
      (coherentUnstraighteningFunctorFiberComparison (ambientClassifierLabel (𝟙 B))
        (coefficientRepresentable C) w).app (op ⦋0⦌) f_id :=
  representable_fib_of_hRM (ambientClassifierLabel (𝟙 catInfinity.{u}.op))
    (categoricalClassifierVertex C) C _ (evaluatedLabel_id_eq C) (universalClassifierIdVertex_hRM C)

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientVertexFunctor_comp_fst_generic {B K : SSet.{v}} {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (z : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor K Z).left : SSet.{v}) _⦋0⦌) :
    let s := SSet.const (X := (Δ[0] : SSet.{v})) ((MarkedSSet.coefficientProjection K Z).app (op ⦋0⦌) z)
    SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K Z.left.obj
        (coefficientVertexFunctor hZ z ≫ pullback.fst Z.hom.hom s)) =
      SSet.const (X := (Δ[0] : SSet.{v})) z ≫ (MarkedSSet.markedCore _).ι ≫
        (pullback.fst ((ihom (MarkedSSet.flat.obj K)).map Z.hom)
          (curry (snd (MarkedSSet.flat.obj K) (MarkedSSet.sharp.obj B)))).hom ≫
        (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj K) Z.left).ι := by
  intro s
  let z_s : (pullback (MarkedSSet.coefficientProjection K Z) s) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const z) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]))
  have hFun : SSet.const (X := (Δ[0] : SSet.{v})) (functionSpaceVertexEquiv K (pullback Z.hom.hom s)
        (coefficientVertexFunctor hZ z)) =
      SSet.const (X := (Δ[0] : SSet.{v})) z_s ≫ (coefficientFiberCoreIso K Z hZ s).hom ≫
        (equivalenceCore ((ihom K).obj (pullback Z.hom.hom s))).ι := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact functionSpaceVertexEquiv_coefficientVertexFunctor hZ z
  have h1 : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K Z.left.obj
        (coefficientVertexFunctor hZ z ≫ pullback.fst Z.hom.hom s)) =
      SSet.const (X := (Δ[0] : SSet.{v})) (functionSpaceVertexEquiv K (pullback Z.hom.hom s)
        (coefficientVertexFunctor hZ z)) ≫ (ihom K).map (pullback.fst Z.hom.hom s) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact (functionSpaceVertexEquiv_post _ _).symm
  rw [h1, hFun, Category.assoc, Category.assoc, coefficientFiberCoreIso_hom_comp_fst K Z hZ s]
  have hz_fst : SSet.const (X := (Δ[0] : SSet.{v})) z_s ≫
      pullback.fst (MarkedSSet.coefficientProjection K Z) s = SSet.const z := by
    have hdef : SSet.const (X := (Δ[0] : SSet.{v})) z_s =
        pullback.lift (SSet.const z) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    rw [hdef, pullback.lift_fst]
  rw [← Category.assoc (SSet.const (X := (Δ[0] : SSet.{v})) z_s), hz_fst]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The universal coefficient comparison `classifierCoefficientPullbackMap (𝟙 catInfinity.{u}.op) C`
sends the identity (final) vertex of `(catInfinity.{u}.op)_{/ Cᵒᵖ}` to a vertex whose associated
functor `catInfinity.lift C ⟶ F_{Cᵒᵖ}` is a categorical equivalence. -/
theorem isCategoricalEquivalence_universalClassifierCoeff_id (C : SmallQuasicategory.{u}) :
    let B := catInfinity.{u}.op
    let m := classifierCoefficientPullbackMap (𝟙 B) C
    SSet.categoricalEquivalences
      (coefficientVertexFunctor (cartesianClassifierPullback_rlp (𝟙 B))
        (m.left.app (op ⦋0⦌) (universalClassifierIdVertex C))) := by
  intro B m
  let w : B _⦋0⦌ := categoricalClassifierVertex C
  let b : (Δ[0] : SSet.{u + 1}) ⟶ B := SSet.const w
  let K : SSet.{u + 1} := catInfinity.lift C
  let Z₀ := cartesianClassifierPullback (𝟙 B)
  let h₀ : MarkedSSet.markedAnodyne.rlp Z₀.hom := cartesianClassifierPullback_rlp (𝟙 B)
  let Z_ev := evaluationFibration (𝟙 B)
  let e_pb : Z₀ ≅ Z_ev := cartesianClassifierPullbackIso (𝟙 B)
  have hU : MarkedSSet.markedAnodyne.rlp Z_ev.hom := by
    rw [← MarkedSSet.markedAnodyne.rlp.cancel_left_of_respectsIso e_pb.hom.left, Over.w e_pb.hom]
    exact h₀
  let x : SmallQuasicategory.{u} := (show SmallQuasicategory.{u}ᵒᵖ from evaluatedLabel (𝟙 B) w).unop
  have hx : x = C := evaluatedLabel_id_eq C
  let id_fib : (pullback (classifierCoefficientOver (𝟙 B) C).hom b) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const (universalClassifierIdVertex C)) (𝟙 Δ[0]) (by
      rw [SSet.const_comp, Category.id_comp, universalClassifierIdVertex_proj]))
  let f_id : (C ⟶[SSet.{u + 1}] x) _⦋0⦌ :=
    (eqToIso (show (C ⟶[SSet.{u + 1}] C) = (C ⟶[SSet.{u + 1}] x) by rw [hx])).hom.app (op ⦋0⦌)
      (SSet.unitHomEquiv (C ⟶[SSet.{u + 1}] C) (eId SSet.{u + 1} C))
  let v_ev : (pullback (evaluationRepresentableOver (𝟙 B) C).hom b) _⦋0⦌ :=
    (coherentUnstraighteningFunctorFiberComparison (ambientClassifierLabel (𝟙 B))
      (coefficientRepresentable C) w).app (op ⦋0⦌) f_id
  have hFibMatch := universalClassifierIdVertex_representable_fib C
  have hFactor := ConcreteCategory.congr_hom
    (NatTrans.congr_app (evaluationCoefficientMap_fiber_factor (𝟙 B) C hU w) (op ⦋0⦌)) f_id
  let z₀ := m.left.app (op ⦋0⦌) (universalClassifierIdVertex C)
  have hz₀_proj : (MarkedSSet.coefficientProjection K Z₀).app (op ⦋0⦌) z₀ = w := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w m) (op ⦋0⦌))
      (universalClassifierIdVertex C)
    exact h1.trans (universalClassifierIdVertex_proj C)
  let e_tr : pullback Z₀.hom.hom (SSet.const ((MarkedSSet.coefficientProjection K Z₀).app (op ⦋0⦌) z₀)) ≅
      pullback Z₀.hom.hom b :=
    eqToIso (congrArg (fun t ↦ pullback Z₀.hom.hom t) (congrArg SSet.const hz₀_proj))
  suffices hSuff : SSet.categoricalEquivalences (coefficientVertexFunctor h₀ z₀ ≫ e_tr.hom) by
    exact SSet.categoricalEquivalences.of_postcomp _ e_tr.hom
      (SSet.categoricalEquivalences.of_isIso _) hSuff
  let eObj_ev : (evaluationVertexFiber (𝟙 B) w).left.obj ≅ pullback Z_ev.hom.hom b :=
    ((IsPullback.of_hasPullback Z_ev.hom (MarkedSSet.sharp.map b)).map MarkedSSet.forget).isoPullback
  let e_pb_w : pullback Z_ev.hom.hom b ≅ pullback Z₀.hom.hom b :=
    { hom := pullback.lift (pullback.fst Z_ev.hom.hom b ≫ e_pb.inv.left.hom)
        (pullback.snd Z_ev.hom.hom b) (by
          have hw : e_pb.inv.left.hom ≫ Z₀.hom.hom = Z_ev.hom.hom :=
            congrArg MarkedSSet.Hom.hom (Over.w e_pb.inv)
          rw [Category.assoc, hw, pullback.condition])
      inv := pullback.lift (pullback.fst Z₀.hom.hom b ≫ e_pb.hom.left.hom)
        (pullback.snd Z₀.hom.hom b) (by
          have hw : e_pb.hom.left.hom ≫ Z_ev.hom.hom = Z₀.hom.hom :=
            congrArg MarkedSSet.Hom.hom (Over.w e_pb.hom)
          rw [Category.assoc, hw, pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, Category.id_comp]
          have hcomp : e_pb.inv.left.hom ≫ e_pb.hom.left.hom = 𝟙 _ :=
            (MarkedSSet.comp_hom _ _).symm.trans
              ((congrArg (fun k : Z_ev ⟶ Z_ev ↦ k.left.hom) e_pb.inv_hom_id).trans (MarkedSSet.id_hom _))
          rw [hcomp, Category.comp_id]
        · simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, Category.id_comp]
          have hcomp : e_pb.hom.left.hom ≫ e_pb.inv.left.hom = 𝟙 _ :=
            (MarkedSSet.comp_hom _ _).symm.trans
              ((congrArg (fun k : Z₀ ⟶ Z₀ ↦ k.left.hom) e_pb.hom_inv_id).trans (MarkedSSet.id_hom _))
          rw [hcomp, Category.comp_id]
        · simp }
  let hCatVal : SSet.categoricalEquivalences (valueToEvaluationVertexFiber (𝟙 B) w) :=
    categoricalEquivalence_valueToEvaluationVertexFiber (𝟙 B) w
  have hFunEq : coefficientVertexFunctor h₀ z₀ ≫ e_tr.hom =
      (eqToIso (show K = (ambientMarkedValue (evaluatedLabel (𝟙 B) w)).obj by
        change catInfinity.lift C = catInfinity.lift x; rw [hx])).hom ≫
        valueToEvaluationVertexFiber (𝟙 B) w ≫ eObj_ev.hom ≫ e_pb_w.hom := by
    have hMonoFst0 : Mono (pullback.fst Z₀.hom.hom b) := by
      have hm : Mono b := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
      exact (IsPullback.of_hasPullback Z₀.hom.hom b).mono_fst_of_mono hm
    apply (cancel_mono (pullback.fst Z₀.hom.hom b)).1
    apply (functionSpaceVertexEquiv K Z₀.left.obj).injective
    apply SSet.yonedaEquiv.symm.injective
    let z₀_fib : (pullback (MarkedSSet.coefficientProjection K Z₀) b) _⦋0⦌ :=
      ((Over.pullback b).map m).left.app (op ⦋0⦌) id_fib
    have hLHS : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K Z₀.left.obj
          ((coefficientVertexFunctor h₀ z₀ ≫ e_tr.hom) ≫ pullback.fst Z₀.hom.hom b)) =
        SSet.yonedaEquiv.symm z₀_fib ≫ (coefficientFiberCoreIso K Z₀ h₀ b).hom ≫
          (equivalenceCore ((ihom K).obj (pullback Z₀.hom.hom b))).ι ≫
          (ihom K).map (pullback.fst Z₀.hom.hom b) := by
      have hTrFst : e_tr.hom ≫ pullback.fst Z₀.hom.hom b =
          pullback.fst Z₀.hom.hom (SSet.const ((MarkedSSet.coefficientProjection K Z₀).app (op ⦋0⦌) z₀)) := by
        have aux : ∀ {t₁ t₂ : (Δ[0] : SSet.{u + 1}) ⟶ B} (ht : t₁ = t₂),
            (eqToIso (congrArg (fun t ↦ pullback Z₀.hom.hom t) ht)).hom ≫ pullback.fst Z₀.hom.hom t₂ =
              pullback.fst Z₀.hom.hom t₁ := by rintro _ _ rfl; simp
        exact aux (congrArg SSet.const hz₀_proj)
      rw [Category.assoc, hTrFst, coefficientFiberCoreIso_hom_comp_fst K Z₀ h₀ b]
      have hz₀_fib_fst : SSet.yonedaEquiv.symm z₀_fib ≫ pullback.fst (MarkedSSet.coefficientProjection K Z₀) b =
          SSet.const z₀ := by
        have hSym : SSet.yonedaEquiv.symm z₀_fib =
            SSet.yonedaEquiv.symm id_fib ≫ ((Over.pullback b).map m).left :=
          (SSet.yonedaEquiv_symm_comp _ _).symm
        rw [hSym, Category.assoc]
        have h1 : ((Over.pullback b).map m).left ≫ pullback.fst (MarkedSSet.coefficientProjection K Z₀) b =
            pullback.fst (classifierCoefficientOver (𝟙 B) C).hom b ≫ m.left :=
          pullback.lift_fst _ _ _
        rw [h1, ← Category.assoc]
        have hidFst : SSet.yonedaEquiv.symm id_fib ≫ pullback.fst (classifierCoefficientOver (𝟙 B) C).hom b =
            SSet.const (universalClassifierIdVertex C) := by
          have : SSet.yonedaEquiv.symm id_fib = pullback.lift (SSet.const (universalClassifierIdVertex C)) (𝟙 Δ[0])
              (by rw [SSet.const_comp, Category.id_comp, universalClassifierIdVertex_proj]) :=
            Equiv.symm_apply_apply _ _
          rw [this, pullback.lift_fst]
        rw [hidFst, SSet.const_comp]; rfl
      rw [← Category.assoc (SSet.yonedaEquiv.symm z₀_fib), hz₀_fib_fst]
      exact coefficientVertexFunctor_comp_fst_generic h₀ z₀
    let z_ev_fib : (pullback (MarkedSSet.coefficientProjection K Z_ev) b) _⦋0⦌ :=
      ((Over.pullback b).map (evaluationCoefficientMap (𝟙 B) C)).left.app (op ⦋0⦌) v_ev
    have hz₀_ev : z₀_fib =
        ((Over.pullback b).map (coefficientProjectionPost K e_pb.inv)).left.app (op ⦋0⦌) z_ev_fib := by
      have hmEq : m = (classifierCoefficientRepresentableIso (𝟙 B) C).hom ≫
          evaluationCoefficientMap (𝟙 B) C ≫ coefficientProjectionPost K e_pb.inv := by
        dsimp only [m]
        rw [classifierCoefficientPullbackMap_eq, coefficientOverFunctor_map_eq_post K e_pb.inv]
      dsimp only [z₀_fib, z_ev_fib]
      rw [hmEq, (Over.pullback b).map_comp, (Over.pullback b).map_comp]
      change ((Over.pullback b).map (coefficientProjectionPost K e_pb.inv)).left.app (op ⦋0⦌)
        (((Over.pullback b).map (evaluationCoefficientMap (𝟙 B) C)).left.app (op ⦋0⦌)
          (((Over.pullback b).map (classifierCoefficientRepresentableIso (𝟙 B) C).hom).left.app (op ⦋0⦌) id_fib)) = _
      rw [hFibMatch]
    have hCoreMatch : (MarkedSSet.coefficientVertexCoreIso K Z_ev hU b).hom ≫
        equivalenceCoreMap ((ihom K).map eObj_ev.hom) =
        (coefficientFiberCoreIso K Z_ev hU b).hom :=
      coefficientVertexCoreIso_comp_eq_fiberCoreIso K Z_ev hU b
    have hCompPost : SSet.yonedaEquiv.symm z₀_fib =
        SSet.yonedaEquiv.symm z_ev_fib ≫ ((Over.pullback b).map (coefficientProjectionPost K e_pb.inv)).left := by
      rw [hz₀_ev]
      exact (SSet.yonedaEquiv_symm_comp _ _).symm
    have hNatPost := coefficientFiberCoreIso_natural_post K hU h₀ e_pb.inv b
    rw [hLHS, hCompPost, Category.assoc, ← Category.assoc ((Over.pullback b).map _).left, hNatPost,
      Category.assoc]
    have hPbMap : pullback.lift (pullback.fst Z_ev.hom.hom b ≫ e_pb.inv.left.hom) (pullback.snd Z_ev.hom.hom b)
        (by
          have hw : e_pb.inv.left.hom ≫ Z₀.hom.hom = Z_ev.hom.hom :=
            congrArg MarkedSSet.Hom.hom (Over.w e_pb.inv)
          rw [Category.assoc, hw, pullback.condition]) = e_pb_w.hom := rfl
    rw [hPbMap, ← hCoreMatch, Category.assoc, Category.assoc,
      equivalenceCoreMap_ι_assoc, equivalenceCoreMap_ι_assoc,
      ← (ihom K).map_comp, ← (ihom K).map_comp,
      ← Category.assoc (SSet.yonedaEquiv.symm z_ev_fib),
      show SSet.yonedaEquiv.symm z_ev_fib ≫ (MarkedSSet.coefficientVertexCoreIso K Z_ev hU b).hom =
        SSet.yonedaEquiv.symm ((MarkedSSet.coefficientVertexCoreIso K Z_ev hU b).hom.app (op ⦋0⦌) z_ev_fib) from
          SSet.yonedaEquiv_symm_comp _ _]
    have hz_ev_eq : (MarkedSSet.coefficientVertexCoreIso K Z_ev hU b).hom.app (op ⦋0⦌) z_ev_fib =
        (equivalenceCoreMap ((ihom K).map (valueToEvaluationVertexFiber (𝟙 B) w))).app (op ⦋0⦌)
          ((catInfinity.homIsoEquivalenceCore C x).hom.app (op ⦋0⦌) f_id) := hFactor
    have hF1 : SSet.yonedaEquiv.symm
        ((MarkedSSet.coefficientVertexCoreIso K Z_ev hU b).hom.app (op ⦋0⦌) z_ev_fib) =
        SSet.yonedaEquiv.symm f_id ≫ (catInfinity.homIsoEquivalenceCore C x).hom ≫
          equivalenceCoreMap ((ihom K).map (valueToEvaluationVertexFiber (𝟙 B) w)) := by
      rw [hz_ev_eq, ← Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      rfl
    rw [hF1, Category.assoc, Category.assoc, equivalenceCoreMap_ι_assoc,
      ← (ihom K).map_comp, ← Category.assoc (catInfinity.homIsoEquivalenceCore C x).hom,
      catInfinity.homIsoEquivalenceCore_hom_ι]
    have hHomId : SSet.yonedaEquiv.symm f_id ≫ catInfinity.homInclusion C x =
        SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K (catInfinity.lift x)
          (eqToIso (show K = catInfinity.lift x by change catInfinity.lift C = catInfinity.lift x; rw [hx])).hom) := by
      have aux : ∀ (y : SmallQuasicategory.{u}) (hy : C = y),
          SSet.yonedaEquiv.symm ((eqToIso (show (C ⟶[SSet.{u + 1}] C) = (C ⟶[SSet.{u + 1}] y) by rw [← hy])).hom.app (op ⦋0⦌)
            (SSet.unitHomEquiv (C ⟶[SSet.{u + 1}] C) (eId SSet.{u + 1} C))) ≫
            catInfinity.homInclusion C y =
          SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K (catInfinity.lift y)
            (eqToIso (show K = catInfinity.lift y by change catInfinity.lift C = catInfinity.lift y; rw [← hy])).hom) := by
        rintro y rfl
        simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, ConcreteCategory.id_apply]
        have hIdPt : SSet.yonedaEquiv.symm (SSet.unitHomEquiv (C ⟶[SSet.{u + 1}] C) (eId SSet.{u + 1} C)) =
            (CartesianMonoidalCategory.isTerminalTensorUnit.from Δ[0]) ≫ catInfinity.homPointEquiv C C (𝟙 C.1) := by
          rw [catInfinity.homPointEquiv_id]
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
        rw [hIdPt, Category.assoc]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        have hInc : catInfinity.homPointEquiv C C (𝟙 C.1) ≫ catInfinity.homInclusion C C =
            curry' (𝟙 K) := by
          rw [catInfinity.homPointEquiv_homInclusion, CategoryTheory.Functor.map_id]
        rw [hInc]
        rfl
      exact aux x hx.symm
    rw [← Category.assoc (SSet.yonedaEquiv.symm f_id), hHomId]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    have hVal : SSet.yonedaEquiv (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K (catInfinity.lift x)
        (eqToIso (show K = catInfinity.lift x by change catInfinity.lift C = catInfinity.lift x; rw [hx])).hom)) =
      functionSpaceVertexEquiv K (ambientMarkedValue (evaluatedLabel (𝟙 B) w)).obj
        (eqToIso (show K = (ambientMarkedValue (evaluatedLabel (𝟙 B) w)).obj by
          change catInfinity.lift C = catInfinity.lift x; rw [hx])).hom :=
      Equiv.apply_symm_apply SSet.yonedaEquiv _
    change ((ihom K).map (valueToEvaluationVertexFiber (𝟙 B) w ≫ eObj_ev.hom ≫ e_pb_w.hom ≫
      pullback.fst Z₀.hom.hom b)).app (op ⦋0⦌) _ = _
    rw [hVal]
    exact (functionSpaceVertexEquiv_post
      (eqToIso (show K = (ambientMarkedValue (evaluatedLabel (𝟙 B) w)).obj by
        change catInfinity.lift C = catInfinity.lift x; rw [hx])).hom
      (valueToEvaluationVertexFiber (𝟙 B) w ≫ eObj_ev.hom ≫ e_pb_w.hom ≫
        pullback.fst Z₀.hom.hom b)).trans (by simp only [Category.assoc])
  rw [hFunEq]
  have : IsIso e_pb_w.hom := e_pb_w.isIso_hom
  have : IsIso eObj_ev.hom := eObj_ev.isIso_hom
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _ hCatVal
      (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.of_isIso _)))

end

end HigherToposTheory.ToposShape
