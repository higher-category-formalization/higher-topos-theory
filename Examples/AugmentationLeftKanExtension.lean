module

import HigherToposTheory.Chapter6.AugmentationLeftKanExtension
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter4.FiberwiseKanExtensionCriterion
import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import all HigherToposTheory.Chapter4.LeftKanExtensionAtObject

/-! A nonconstant augmentation into the nerve of the two-element order. -/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.AugmentationLeftKanExample

open AugmentedParallelPair LeftKanExtension PointwiseKanExtension

noncomputable section

private abbrev A := (AsSmall.{0} AugmentedSimplexCategory)ᵒᵖ
private abbrev X := nerve (Fin 2)
private abbrev P := (Δ[0] : SSet.{0})
private abbrev I := (Δ[1] : SSet.{0})
private abbrev δ := indexInclusion.{0}

private def label (a : AugmentedSimplexCategory) : Fin 2 :=
  match a with
  | .star => 1
  | .of _ => 0

private def labels : A ⥤ Fin 2 where
  obj a := label (AsSmall.down.obj a.unop)
  map {a b} f := homOfLE (by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    cases a <;> cases b
    · exact le_rfl
    · exact (by decide : (0 : Fin 2) ≤ 1)
    · exact (WithInitial.false_of_to_star f.unop.down).elim
    · exact le_rfl)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def V : AugmentedSimplicialObjectIn X := nerveMap labels
private def U : index.{0} ⟶ X := δ ≫ V

private abbrev model := cocartesianIntervalCorrespondence δ
private abbrev q := model.projection
private abbrev G := targetCoordinate δ ≫ V
private abbrev j₀ := cylinderComparison δ

private theorem source_eq : LeftExtensionCylinder.sourceIn δ ≫ j₀ ≫ G = U := by
  rw [← Category.assoc, sourceIn_cylinderComparison, ← Category.assoc,
    sourceInclusion_targetCoordinate]
  rfl

private def extension : LeftExtension δ U :=
  LeftExtension.ofCylinder (j₀ ≫ G) source_eq

private theorem extension_target : extension.target = V := by
  rw [extension, LeftExtension.ofCylinder_target, ← Category.assoc,
    targetIn_cylinderComparison, ← Category.assoc, targetInclusion_targetCoordinate, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem augmentation_eq :
    augmentationIndex.{0} ≫ U =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))) := by
  change augmentationIndex.{0} ≫ δ ≫ V = _
  rw [augmentationIndex_inclusion_assoc]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change (nerveMap labels).app (op ⦋1⦌)
    (SSet.yonedaEquiv augmentedSimplicialObjectAugmentation.{0}) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ _))
  let f : (op ⟨WithInitial.of ⦋0⦌⟩ : A) ⟶ op ⟨WithInitial.star⟩ :=
    (AsSmall.up.map (WithInitial.homTo ⦋0⦌)).op
  let edge : I ⟶ nerve A := augmentedSimplicialObjectAugmentation.{0}
  have hAug : SSet.yonedaEquiv edge = ComposableArrows.mk₁ f :=
    Equiv.apply_symm_apply _ _
  change (nerveMap labels).app (op ⦋1⦌) (SSet.yonedaEquiv edge) = _
  rw [hAug, Equiv.apply_symm_apply]
  exact nerveMap_app_mk₁ labels f

private theorem point_over (x : model.total _⦋0⦌) (i : Fin 2)
    (h : q.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm i) :
    SSet.yonedaEquiv.symm x ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const, h]

private def liftPoint (x : model.total _⦋0⦌) (i : Fin 2)
    (h : q.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm i) :
    P ⟶ correspondenceFiber q i :=
  pullback.lift (SSet.yonedaEquiv.symm x) (𝟙 P) (by rw [point_over x i h, Category.id_comp])

private theorem one_label_iff (v : augmentedSimplicialObjectIndex.{0} _⦋0⦌) :
    posetNerveEval V v = 1 ↔ v = δ.app (op ⦋0⦌) (augmentationEndpoint 1) := by
  change (nerve A) _⦋0⦌ at v
  obtain ⟨⟨⟨a⟩⟩, rfl⟩ := nerveEquiv.symm.surjective v
  have hValue : posetNerveEval V (nerveEquiv.symm (op (⟨a⟩ : AsSmall.{0}
      AugmentedSimplexCategory))) = label a := by
    change nerveEquiv ((nerveMap labels).app (op ⦋0⦌) (nerveEquiv.symm _)) = _
    let x : A := op ⟨a⟩
    exact (congrArg nerveEquiv (nerveMap_app_mk₀ labels x)).trans
      (Equiv.apply_symm_apply nerveEquiv (labels.obj x))
  rw [hValue]
  cases a with
  | star =>
    exact iff_of_true rfl rfl
  | of a =>
    constructor
    · intro h
      exact ((by decide : (0 : Fin 2) ≠ 1) h).elim
    · intro h
      have h' := congrArg (fun z : (nerve A) _⦋0⦌ => (AsSmall.down.obj (nerveEquiv z).unop)) h
      change WithInitial.of a = WithInitial.star at h'
      cases h'

private theorem eval_point {K : SSet.{0}} (f : K ⟶ X) (x : K _⦋0⦌) :
    posetNerveEval (SSet.yonedaEquiv.symm x ≫ f) (stdSimplex.obj₀Equiv.symm 0) =
      posetNerveEval f x := by
  rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  rfl

private theorem cylinder_face (x : index.{0} _⦋0⦌) (i : Fin 2) :
    stdSimplex.δ i ≫ IntervalCorrespondence.intervalEdge x =
      SSet.const x ≫ IntervalCorrespondence.intervalFace index.{0} i.rev := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace, SSet.comp_const]
  · fin_cases i <;>
      simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
        stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem exists_leg_at_top (x : model.total _⦋0⦌) (hx : posetNerveEval G x = 1) :
    ∃ (b : P ⟶ zeroFiber q) (g : I ⟶ model.total),
      stdSimplex.δ 1 ≫ g = b ≫ zeroFiberInclusion q ∧
      stdSimplex.δ 0 ≫ g = SSet.yonedaEquiv.symm x ∧
      posetNerveEval (b ≫ zeroFiberInclusion q ≫ G) (stdSimplex.obj₀Equiv.symm 0) = 1 := by
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective (q.app (op ⦋0⦌) x)
  fin_cases i
  · refine ⟨liftPoint x 0 hi.symm, SSet.const x, ?_, ?_, ?_⟩
    · change stdSimplex.δ 1 ≫ SSet.const x = pullback.lift _ _ _ ≫ pullback.fst _ _
      rw [pullback.lift_fst, SSet.comp_const, SSet.yonedaEquiv_symm_zero]
    · rw [SSet.comp_const, SSet.yonedaEquiv_symm_zero]
    · change posetNerveEval ((liftPoint x 0 hi.symm ≫ zeroFiberInclusion q) ≫ G) _ = 1
      rw [show liftPoint x 0 hi.symm ≫ zeroFiberInclusion q = SSet.yonedaEquiv.symm x
        from pullback.lift_fst _ _ _]
      rw [eval_point]
      exact hx
  · let a := SSet.yonedaEquiv.symm x
    let y := liftPoint x 1 hi.symm ≫ inv model.target
    have hy : y ≫ model.targetInclusion = a := by
      change (liftPoint x 1 hi.symm ≫ inv model.target) ≫ model.target ≫ pullback.fst _ _ = a
      rw [Category.assoc, IsIso.inv_hom_id_assoc]
      exact pullback.lift_fst _ _ _
    have hy' : y = a ≫ targetCoordinate δ := by
      rw [← hy, Category.assoc, targetInclusion_targetCoordinate, Category.comp_id]
    have hy₀ : SSet.yonedaEquiv y = δ.app (op ⦋0⦌) (augmentationEndpoint 1) := by
      apply (one_label_iff _).mp
      rw [hy', SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hx
    let w := augmentationEndpoint.{0} 1
    have hy'' : y = SSet.const w ≫ δ := by
      apply SSet.yonedaEquiv.injective
      rw [hy₀, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    refine ⟨SSet.const w ≫ model.source, IntervalCorrespondence.intervalEdge w ≫
      (cocartesianIntervalCylinder δ).hom, ?_, ?_, ?_⟩
    · rw [← Category.assoc, cylinder_face w 1, Category.assoc]
      exact congrArg (SSet.const w ≫ ·) (cocartesianIntervalCylinder δ).atSource
    · rw [← Category.assoc, cylinder_face w 0, Category.assoc]
      rw [show IntervalCorrespondence.intervalFace index.{0} (0 : Fin 2).rev ≫
        (cocartesianIntervalCylinder δ).hom = δ ≫ model.targetInclusion
        from (cocartesianIntervalCylinder δ).atTarget, ← Category.assoc, ← hy'', hy]
    · change posetNerveEval (SSet.const w ≫ model.sourceInclusion ≫ targetCoordinate δ ≫ V)
        (stdSimplex.obj₀Equiv.symm 0) = 1
      rw [← Category.assoc model.sourceInclusion, sourceInclusion_targetCoordinate]
      rw [← SSet.yonedaEquiv_symm_zero, eval_point]
      exact (one_label_iff _).mpr rfl

private theorem colimit (x : model.total _⦋0⦌) :
    IsColimitDiagram (zeroFiberCone q G x) := by
  let c := zeroFiberCone q G x
  have ha : rightConeApex c = posetNerveEval G x := by
    change posetNerveEval (simplicialJoinInr _ P ≫ c) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [zeroFiberCone_inr, eval_point]
  apply (isColimitDiagram_nerve_iff c).2
  constructor
  · rintro _ ⟨v, rfl⟩
    exact (nervePosetJoinHomEquiv _ P (Fin 2) c).property v (stdSimplex.obj₀Equiv.symm 0)
  · intro k hk
    rw [ha]
    rcases (show posetNerveEval G x = 0 ∨ posetNerveEval G x = 1 by
      generalize posetNerveEval G x = n
      fin_cases n <;> simp) with h | h
    · rw [h]
      exact Fin.zero_le _
    · obtain ⟨b, g, h₀, h₁, hG⟩ := exists_leg_at_top x h
      have hInl : simplicialJoinInl P P ≫ (simplicialJoinStdIso 0 0).hom =
          stdSimplex.δ (1 : Fin 2) := by
        rw [simplicialJoinStdIso_inl]
        congr 1
        ext t
        fin_cases t
        rfl
      have hInr : simplicialJoinInr P P ≫ (simplicialJoinStdIso 0 0).hom =
          stdSimplex.δ (0 : Fin 2) := by
        rw [simplicialJoinStdIso_inr]
        congr 1
        ext t
        fin_cases t
        rfl
      let v := linkProbe b ((simplicialJoinStdIso 0 0).hom ≫ g)
        (by rw [← Category.assoc, hInl, h₀])
        (by rw [← Category.assoc, hInr, h₁])
      apply hk
      refine ⟨SSet.yonedaEquiv v, ?_⟩
      change posetNerveEval (simplicialJoinInl _ P ≫ c) (SSet.yonedaEquiv v) = _
      rw [zeroFiberCone_inl]
      have eq : v ≫ linkProjection (zeroFiberInclusion q) (SSet.yonedaEquiv.symm x) = b :=
        linkProbe_projection _ _ _ _
      have hv : SSet.yonedaEquiv.symm (SSet.yonedaEquiv v) ≫
          linkProjection (zeroFiberInclusion q) (SSet.yonedaEquiv.symm x) ≫
            zeroFiberInclusion q ≫ G = b ≫ zeroFiberInclusion q ≫ G := by
        rw [Equiv.symm_apply_apply, ← Category.assoc v, eq]
      rw [← eval_point, hv, hG, h]

private theorem extension_isLeftKan : extension.IsLeftKan := by
  let : index.{0}.Quasicategory := by unfold index; infer_instance
  let : augmentedSimplicialObjectIndex.{0}.Quasicategory := by
    unfold augmentedSimplicialObjectIndex
    infer_instance
  have hQ : model.total.Quasicategory := by
    let : InnerFibration q := ⟨((isCocartesianFibration_iff_shared q).1
      (isCocartesianFibration_cocartesianIntervalCorrespondence δ)).1⟩
    exact quasicategory_of_innerFibration q
  have he : extension.toCylinder = j₀ ≫ G :=
    congrArg Subtype.val (LeftExtension.cylinderEquiv.right_inv ⟨_, source_eq⟩)
  exact ⟨⟨model.total, hQ, q, j₀, categoricalEquivalences_cylinderComparison δ,
    cylinderComparison_over δ, G, he.symm, colimit⟩⟩

/-- The degree-zero and empty-ordinal endpoints are different. -/
example : (augmentationIndex.{0} ≫ U).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ≠
    (augmentationIndex.{0} ≫ U).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  rw [augmentation_eq]
  intro h
  have h' := congrArg (fun a : X _⦋0⦌ => nerveEquiv a) h
  change (0 : Fin 2) = 1 at h'
  exact (by decide : (0 : Fin 2) ≠ 1) h'

/-- The restricted square has the nonidentity augmentation horizontally
and the identity unit vertically, as a single simplicial square. -/
example : uncurry (SSet.yonedaEquiv.symm (augmentationUnit extension).edge) =
    fst I I ≫ (augmentationIndex ≫ U) := by
  rw [augmentationUnit_square, extension, LeftExtension.ofCylinder_edge,
    Equiv.symm_apply_apply, uncurry_curry, ← Category.assoc (LeftExtensionCylinder.prismIn δ),
    prismIn_cylinderComparison]
  change _ ▷ I ≫ (cocartesianIntervalCylinder δ).hom ≫ targetCoordinate δ ≫ V = _
  rw [← Category.assoc (f := (cocartesianIntervalCylinder δ).hom), cylinder_targetCoordinate]
  simp only [whiskerRight_fst_assoc, Category.assoc, U]

example : IsIso (SSet.HomotopyCategory.homMk (augmentationUnit extension)) :=
  isIso_augmentationUnit_of_isLeftKan extension extension_isLeftKan

end
end HigherToposTheory.AugmentationLeftKanExample
