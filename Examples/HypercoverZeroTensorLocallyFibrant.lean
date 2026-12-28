module

import all Examples.VerdierLocalHornRefinement
import all HigherToposTheory.Chapter7.HypercoverZeroTensorBijectivity
import Examples.HypercoverFiniteRefinement

/-!
# Zero-tensor boundary lifts for locally fibrant coefficients

On the two-object site the upper value of the moving coefficient is the standard
interval and the lower value is the coherent interval. The empty boundary gives
a preimage only up to homotopy. The interval boundary requires a genuine
refinement to lift the reverse edge. Equality of classes for the same two
vertices already holds on the original stage.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.LocalHornLiftingExample

open HypercoverFiniteRefinement HypercoverIndex HypercoverZeroTensor
open LocalModelStructure StrictLocalLifting VerdierRelativeLifting
open VerdierRelativeLifting.MovingExample (point interval walk forward)

noncomputable section

private abbrev indexClass := ObjectClass.split topology (1 : Site)

private abbrev upperStage : HypercoverIndex.Index indexClass :=
  ofAugmentation indexClass (𝟙 Upper)
    (HypercoverFiniteRefinementExample.Split.id_isSplitHypercover (1 : Site) topology)

/-- The original other vertex has a preimage on a bounded refinement up to
homotopy, and it has no strict preimage on that refinement. -/
theorem zeroTensor_emptyBoundary_moving :
    ∃ (j : BoundedSplitHypercover.Index topology (1 : Site)) (r : decode indexClass j ⟶ upperStage)
      (a : presheafTensor (decode indexClass j).obj.left point ⟶ LSource),
      zeroTensorClass (a ≫ localMap) =
        zeroTensorClass (presheafTensorMapLeft r.hom.left point ≫ bVertex) ∧
      a ≫ localMap ≠ presheafTensorMapLeft r.hom.left point ≫ bVertex := by
  have hp := strictLocalAcyclic_pathTarget_of_locallyFibrant topology localMap
    (localFibrancyFromCover LSource LeanFormalizations.Quasicategories.kanComplex_standardPoint)
    (localFibrancyFromCover LTarget coherentIso_kanComplex) localMap_isLocalEquivalence
  obtain ⟨j, r, a, ha⟩ :=
    exists_bounded_zeroTensor_preimage_of_strictPathTarget upperStage localMap hp bVertex
  have hr : r.hom.left = j.val.aug := by
    have h : r.hom.left ≫ 𝟙 Upper = j.val.aug := Over.w r.hom
    exact (Category.comp_id _).symm.trans h
  exact ⟨j, r, a, ha, noStrictVertexLift r.hom.left (hr.symm ▸ j.property.1.1) a⟩

private abbrev coherentCoefficient : Siteᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj walk

private abbrev completion : LTarget ⟶ coherentCoefficient :=
  Functor.whiskerLeft reverse
    (ComposableArrows.homMk₁ (F := localTargetDiagram)
      (G := (Functor.const (Fin 2)).obj walk) forward (𝟙 walk) rfl)

private theorem completion_isLocalEquivalence : IsLocalEquivalence topology completion := by
  apply diagramWeakEquivalences_le_localEquivalences topology
  intro T
  obtain ⟨T⟩ := T
  fin_cases T
  · exact MorphismProperty.id_mem simplicialGeometricWeakEquivalences walk
  · exact simplicialGeometricWeakEquivalences_of_isWeaklyContractible forward
      (isWeaklyContractible_stdSimplex ⦋1⦌) coherentIso_isWeaklyContractible

private def walkFamily (e : interval ⟶ walk) : presheafTensor Upper interval ⟶ coherentCoefficient where
  app T := snd (Upper.obj T) interval ≫ e
  naturality T W g := by
    change Upper.map g ▷ interval ≫ snd (Upper.obj W) interval ≫ e =
      (snd (Upper.obj T) interval ≫ e) ≫ 𝟙 walk
    simp

private abbrev backward : interval ⟶ walk := SSet.yonedaEquiv.symm coherentIso.inv.edge
private abbrev upperFirst := presheafTensorMapRight Upper (stdSimplex.δ (1 : Fin 2)) ≫ localBot
private abbrev upperLast := bVertex

private theorem forwardFamily : localBot ≫ completion = walkFamily forward := by
  ext T : 2
  obtain ⟨T⟩ := T
  fin_cases T
  · change (snd (Upper.obj (op 0)) interval ≫ forward) ≫ 𝟙 walk = _
    exact Category.comp_id _
  · change (snd (Upper.obj (op 1)) interval ≫ 𝟙 interval) ≫ forward = _
    rw [Category.comp_id]
    rfl

private theorem reverse_start :
    presheafTensorMapRight Upper (stdSimplex.δ (1 : Fin 2)) ≫ walkFamily backward =
      upperLast ≫ completion := by
  rw [Category.assoc, forwardFamily]
  ext T : 2
  change Upper.obj T ◁ stdSimplex.δ (1 : Fin 2) ≫ snd (Upper.obj T) interval ≫ backward =
    Upper.obj T ◁ stdSimplex.δ (0 : Fin 2) ≫ snd (Upper.obj T) interval ≫ forward
  simp only [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
    coherentIso.inv.src_eq, coherentIso.hom.tgt_eq]

private theorem reverse_end :
    presheafTensorMapRight Upper (stdSimplex.δ (0 : Fin 2)) ≫ walkFamily backward =
      upperFirst ≫ completion := by
  rw [Category.assoc, forwardFamily]
  ext T : 2
  change Upper.obj T ◁ stdSimplex.δ (0 : Fin 2) ≫ snd (Upper.obj T) interval ≫ backward =
    Upper.obj T ◁ stdSimplex.δ (1 : Fin 2) ≫ snd (Upper.obj T) interval ≫ forward
  simp only [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
    coherentIso.inv.tgt_eq, coherentIso.hom.src_eq]

private def atUpper {L : SSet.{0}} (H : presheafTensor Upper L ⟶ LTarget) : L ⟶ interval :=
  lift (SSet.const (𝟙 (1 : Site))) (𝟙 L) ≫ H.app (op (1 : Site))

private theorem atUpper_parameter {K L : SSet.{0}} (i : K ⟶ L)
    (H : presheafTensor Upper L ⟶ LTarget) :
    atUpper (presheafTensorMapRight Upper i ≫ H) = i ≫ atUpper H := by
  let H' : Upper.obj (op (1 : Site)) ⊗ L ⟶ interval := H.app (op (1 : Site))
  change lift (SSet.const (𝟙 (1 : Site))) (𝟙 K) ≫
      ((Upper.obj (op (1 : Site)) ◁ i) ≫ H') =
    i ≫ (lift (SSet.const (𝟙 (1 : Site))) (𝟙 L) ≫ H')
  simp only [← Category.assoc]
  congr 1

private theorem atUpper_localBot : atUpper localBot = 𝟙 interval := by
  change lift (SSet.const (𝟙 (1 : Site))) (𝟙 interval) ≫
    snd (Upper.obj (op (1 : Site))) interval ≫ 𝟙 interval = 𝟙 interval
  simp

private theorem no_reverse_cylinder (H : presheafTensor Upper interval ⟶ LTarget)
    (h₀ : presheafTensorMapRight Upper (stdSimplex.δ (1 : Fin 2)) ≫ H = upperLast)
    (h₁ : presheafTensorMapRight Upper (stdSimplex.δ (0 : Fin 2)) ≫ H = upperFirst) : False := by
  have e₀ := congrArg atUpper h₀
  have e₁ := congrArg atUpper h₁
  change atUpper _ = atUpper (presheafTensorMapRight Upper (stdSimplex.δ (0 : Fin 2)) ≫ localBot) at e₀
  change atUpper _ = atUpper (presheafTensorMapRight Upper (stdSimplex.δ (1 : Fin 2)) ≫ localBot) at e₁
  simp only [atUpper_parameter, atUpper_localBot, Category.comp_id] at e₀ e₁
  have v₀ := congrArg (fun f : point ⟶ interval ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) e₀
  have v₁ := congrArg (fun f : point ⟶ interval ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) e₁
  rw [stdSimplex.yonedaEquiv_δ_comp] at v₀ v₁
  let e : interval _⦋1⦌ := SSet.yonedaEquiv (atUpper H)
  change e (0 : Fin 2) = 1 at v₀
  change e (1 : Fin 2) = 0 at v₁
  have h : e (0 : Fin 2) ≤ e (1 : Fin 2) := stdSimplex.monotone_apply e (by decide)
  rw [v₀, v₁] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

/-- The reverse edge in the coherent interval lifts on a bounded refinement
with its two original endpoints. The original stage admits no such cylinder. -/
theorem zeroTensor_intervalBoundary_moving :
    (∃ (j : BoundedSplitHypercover.Index topology (1 : Site)) (r : decode indexClass j ⟶ upperStage)
      (E : presheafTensor (decode indexClass j).obj.left interval ⟶ LTarget),
      presheafTensorMapRight (decode indexClass j).obj.left (stdSimplex.δ (1 : Fin 2)) ≫ E =
        presheafTensorMapLeft r.hom.left point ≫ upperLast ∧
      presheafTensorMapRight (decode indexClass j).obj.left (stdSimplex.δ (0 : Fin 2)) ≫ E =
        presheafTensorMapLeft r.hom.left point ≫ upperFirst) ∧
    ¬ (∃ E : presheafTensor Upper interval ⟶ LTarget,
      presheafTensorMapRight Upper (stdSimplex.δ (1 : Fin 2)) ≫ E = upperLast ∧
      presheafTensorMapRight Upper (stdSimplex.δ (0 : Fin 2)) ≫ E = upperFirst) := by
  refine ⟨?_, fun ⟨E, h₀, h₁⟩ ↦ no_reverse_cylinder E h₀ h₁⟩
  exact exists_bounded_zeroTensor_cylinder_of_strictPathTarget upperStage completion
    (strictLocalAcyclic_pathTarget_of_locallyFibrant topology completion
      (localFibrancyFromCover LTarget coherentIso_kanComplex)
      (localFibrancyFromCover coherentCoefficient coherentIso_kanComplex) completion_isLocalEquivalence)
    (walkFamily backward) reverse_start reverse_end

/-- A locally fibrant coefficient has equal zero classes with no directed
cylinder joining them in the specified order at the original stage. -/
theorem zeroTensor_class_eq_without_cylinder :
    LocalHornLifts topology (terminal.from LTarget) ∧
    ¬ (simplicialPresheafMappingSpace Upper LTarget).KanComplex ∧
    zeroTensorClass upperLast = zeroTensorClass upperFirst ∧
    ¬ (∃ E : presheafTensor Upper interval ⟶ LTarget,
      presheafTensorMapRight Upper (stdSimplex.δ (1 : Fin 2)) ≫ E = upperLast ∧
      presheafTensorMapRight Upper (stdSimplex.δ (0 : Fin 2)) ≫ E = upperFirst) := by
  have hc : zeroTensorClass upperLast = zeroTensorClass upperFirst :=
    (class_eq_of_cylinder localBot (f := upperFirst) (g := upperLast) rfl rfl).symm
  refine ⟨localFibrancyFromCover LTarget coherentIso_kanComplex, ?_, hc,
    fun ⟨E, h₀, h₁⟩ ↦ no_reverse_cylinder E h₀ h₁⟩
  intro hKan
  let := hKan
  obtain ⟨e⟩ := edge_of_class_eq hc
  let E := family Upper LTarget interval (SSet.yonedaEquiv.symm e.edge)
  apply no_reverse_cylinder E
  · rw [← simplicialPresheafMappingHomEquiv_parameter, e.δ_one_yonedaEquiv_symm, family_point]
  · rw [← simplicialPresheafMappingHomEquiv_parameter, e.δ_zero_yonedaEquiv_symm, family_point]

attribute [local instance] kanQuillenModelCategory

/-- The chosen replacement supplies the reverse cylinder on the original stage.
Its endpoints remain distinct, and the original upper section fails the Kan test. -/
theorem zeroTensor_retainedReplacement_reverse_cylinder
    (M : ModelCategory (Siteᵒᵖ ⥤ SSet))
    (hMcof : let := M; cofibrations (Siteᵒᵖ ⥤ SSet) = injectiveCofibrations Siteᵒᵖ SSet)
    (hMw : let := M; weakEquivalences (Siteᵒᵖ ⥤ SSet) = localEquivalences topology)
    (dM : let := M; FunctorialFactorizationData (trivialCofibrations (Siteᵒᵖ ⥤ SSet))
      (fibrations (Siteᵒᵖ ⥤ SSet))) :
    ¬ (LTarget.obj (op (1 : Site))).KanComplex ∧
    let η := coefficientUnit M dM LTarget
    upperLast ≫ η ≠ upperFirst ≫ η ∧
    ∃ H : presheafTensor Upper interval ⟶ coefficientReplacement M dM LTarget,
      presheafTensorMapRight Upper (stdSimplex.δ (1 : Fin 2)) ≫ H = upperLast ≫ η ∧
      presheafTensorMapRight Upper (stdSimplex.δ (0 : Fin 2)) ≫ H = upperFirst ≫ η := by
  let := M
  let η := coefficientUnit M dM LTarget
  have hc := (dM.hi (Arrow.mk (terminal.from LTarget))).1
  rw [hMcof, injectiveCofibrations_iff] at hc
  let : Mono η := (NatTrans.mono_iff_mono_app η).2
    (fun T => (SSet.modelCategoryQuillen.cofibration_iff _).1 (hc T))
  have hne : upperLast ≫ η ≠ upperFirst ≫ η := by
    intro e
    have h := (cancel_mono η).1 e
    exact no_reverse_cylinder localBot h.symm h
  have heq := congrArg (post Upper η) zeroTensor_class_eq_without_cylinder.2.2.1
  rw [post_zeroTensorClass, post_zeroTensorClass] at heq
  exact ⟨not_pointwiseKan, hne,
    coefficientReplacement_cylinder_of_class_eq M hMcof hMw dM upperStage heq⟩

/-- After restriction along an actual bounded refinement, the localized image of
the first label is the original tensor map for the other label on that refinement. -/
theorem zeroTensor_retainedReplacement_stage
    (M : ModelCategory (Siteᵒᵖ ⥤ SSet))
    (hMcof : let := M; cofibrations (Siteᵒᵖ ⥤ SSet) = injectiveCofibrations Siteᵒᵖ SSet)
    (hMw : let := M; weakEquivalences (Siteᵒᵖ ⥤ SSet) = localEquivalences topology)
    (dM : let := M; FunctorialFactorizationData (trivialCofibrations (Siteᵒᵖ ⥤ SSet))
      (fibrations (Siteᵒᵖ ⥤ SSet))) :
    let := M
    let Q := (weakEquivalences (Siteᵒᵖ ⥤ SSet)).Q
    ∃ (j : BoundedSplitHypercover.Index topology (1 : Site)) (r : decode indexClass j ⟶ upperStage),
      Q.map (presheafTensorMapLeft (decode indexClass j).obj.hom point) ≫
        coefficientZeroComparison M hMcof hMw dM LTarget indexClass
          (colimit.ι (zeroDiagram indexClass LTarget) (op (of.{0} upperStage))
            (zeroTensorClass upperFirst)) =
        Q.map (presheafTensorMapLeft r.hom.left point ≫ upperLast) := by
  dsimp only
  obtain ⟨j, ⟨r⟩⟩ := exists_bounded_refinement upperStage
  refine ⟨j, r, ?_⟩
  erw [← zeroTensor_class_eq_without_cylinder.2.2.1, ← colimit_refine LTarget r upperLast]
  exact coefficientZeroComparison_localized_map M hMcof hMw dM LTarget (decode indexClass j) _

/-- The inverse comparison recovers the class of the first original label from
the localized image of the other label on a bounded refinement. -/
theorem zeroTensor_retainedReplacement_inverse
    (M : ModelCategory (Siteᵒᵖ ⥤ SSet))
    (hMcof : let := M; cofibrations (Siteᵒᵖ ⥤ SSet) = injectiveCofibrations Siteᵒᵖ SSet)
    (hMw : let := M; weakEquivalences (Siteᵒᵖ ⥤ SSet) = localEquivalences topology)
    (dM : let := M; FunctorialFactorizationData (trivialCofibrations (Siteᵒᵖ ⥤ SSet))
      (fibrations (Siteᵒᵖ ⥤ SSet))) :
    let hF := localFibrancyFromCover LTarget coherentIso_kanComplex
    let e := Equiv.ofBijective _ (coefficientZeroComparison_bijective M hMcof hMw dM LTarget hF
      indexClass)
    ∃ (j : BoundedSplitHypercover.Index topology (1 : Site)) (r : decode indexClass j ⟶ upperStage),
      e.symm (coefficientZeroStage M hMcof hMw dM LTarget
        (indexClass.isHypercover _ (decode indexClass j).property)
        (zeroTensorClass (presheafTensorMapLeft r.hom.left point ≫ upperLast))) =
      colimit.ι (zeroDiagram indexClass LTarget) (op (of.{0} upperStage))
        (zeroTensorClass upperFirst) := by
  let hF := localFibrancyFromCover LTarget coherentIso_kanComplex
  let cmp := coefficientZeroComparison M hMcof hMw dM LTarget indexClass
  let e := Equiv.ofBijective cmp
    (coefficientZeroComparison_bijective M hMcof hMw dM LTarget hF indexClass)
  obtain ⟨j, ⟨r⟩⟩ := exists_bounded_refinement upperStage
  let w := decode indexClass j
  let ha := indexClass.isHypercover _ upperStage.property
  let hw := indexClass.isHypercover _ w.property
  refine ⟨j, r, ?_⟩
  change e.symm (coefficientZeroStage M hMcof hMw dM LTarget hw
    (zeroTensorClass (presheafTensorMapLeft r.hom.left point ≫ upperLast))) = _
  apply e.injective
  rw [Equiv.apply_symm_apply]
  change _ = cmp (colimit.ι (zeroDiagram indexClass LTarget) (op (of.{0} upperStage))
    (zeroTensorClass upperFirst))
  calc
    _ = coefficientZeroStage M hMcof hMw dM LTarget hw
        (restrict r.hom.left LTarget (zeroTensorClass upperLast)) :=
      congrArg (coefficientZeroStage M hMcof hMw dM LTarget hw)
        (restrict_zeroTensorClass r.hom.left upperLast).symm
    _ = coefficientZeroStage M hMcof hMw dM LTarget ha (zeroTensorClass upperLast) :=
      coefficientZeroStage_refinement M hMcof hMw dM LTarget ha hw r.hom.left (Over.w r.hom) _
    _ = coefficientZeroStage M hMcof hMw dM LTarget ha (zeroTensorClass upperFirst) :=
      congrArg (coefficientZeroStage M hMcof hMw dM LTarget ha)
        zeroTensor_class_eq_without_cylinder.2.2.1
    _ = _ := (coefficientZeroComparison_stage M hMcof hMw dM LTarget upperStage _).symm

end

end HigherToposTheory.LocalHornLiftingExample
