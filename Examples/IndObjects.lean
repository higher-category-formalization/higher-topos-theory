module

import all HigherToposTheory.Chapter5.IndObjects
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-! A diagram of presheaves on the walking arrow. The first presheaf is
classified by the initial endpoint, and the second by the identity. -/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open CategoryTheory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev C := (Δ[1] : SSet.{0})
private abbrev I := (Δ[1] : SSet.{1})
private abbrev L := SSet.uliftFunctor.{1, 0}
private abbrev S := L.obj C.op
private abbrev q := SSet.opFunctor.map (stdSimplex.δ.{0} (1 : Fin 2))
private abbrev b := smallLeftFibrationDiagram q

private theorem q_left : leftFibrations q :=
  (rightFibrations_iff_op_leftFibrations _).1 rightFibrations_initialEndpoint

private def baseIso : S ≅ I :=
  L.mapIso (stdSimplex.opIso.{0} ⦋1⦌) ≪≫ uliftStdIso.{0, 1} ⦋1⦌

private def sourceIso : L.obj (Δ[0] : SSet.{0}).op ≅ (Δ[0] : SSet.{1}) :=
  L.mapIso (stdSimplex.opIso.{0} ⦋0⦌) ≪≫ uliftStdIso.{0, 1} ⦋0⦌

private def maxMap : I ⊗ I ⟶ I where
  app d := TypeCat.ofHom fun x ↦ stdSimplex.objMk
    ⟨fun j ↦ max (stdSimplex.asOrderHom x.1 j) (stdSimplex.asOrderHom x.2 j),
      fun i j h ↦ max_le_max (stdSimplex.asOrderHom x.1 |>.monotone h)
        (stdSimplex.asOrderHom x.2 |>.monotone h)⟩
  naturality := by
    intro d e f
    ext x
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    rfl

private def threshold : S ⊗ I ⟶ S := (baseIso.hom ▷ I) ≫ maxMap ≫ baseIso.inv
private def diagram : I ⟶ printedPresheaves C := curry (threshold ≫ b)

private abbrev point (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev stage (i : Fin 2) : S ⟶ S := verticalColumn (SSet.const (point i)) ≫ threshold

/-- The two actual columns of the varying presheaf family use the same smooth restriction
and pullback comparison, with the chosen column vertex retained. -/
example (i : Fin 2) :
    let p := (pointedFamily (threshold ≫ b)).hom
    let j : (Δ[0] : SSet.{1}) ⟶ I := SSet.const (point i)
    IsSmooth (columnObject p j).hom ∧
      IsPullback (pullback.snd j (p ≫ snd S I)) (columnObject p j).hom p (verticalColumn j) := by
  dsimp only
  exact ⟨isSmooth_restrictProjection (leftFibrations_pointedFamily (threshold ≫ b)) _,
    isPullback_verticalColumn _ _⟩

private theorem column_whisker (i : Fin 2) :
    verticalColumn (SSet.const (point i)) ≫ (baseIso.hom ▷ I) =
      lift baseIso.hom (SSet.const (point i)) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [verticalColumn, SSet.comp_const]

private theorem q_at_one : sourceIso.inv ≫ L.map q ≫ baseIso.hom = SSet.const (point 1) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply stdSimplex.obj₀Equiv.injective
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem stage_zero : stage 0 = 𝟙 S := by
  apply (cancel_mono baseIso.hom).1
  simp only [stage, threshold, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  rw [← Category.assoc, column_whisker]
  ext d x
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change max (stdSimplex.asOrderHom (baseIso.hom.app d x) j) 0 = _
  exact max_eq_left (Fin.zero_le _)

set_option backward.isDefEq.respectTransparency false in
private theorem stage_one : stage 1 =
    (stdSimplex.isTerminalObj₀.from S ≫ sourceIso.inv) ≫ L.map q := by
  apply (cancel_mono baseIso.hom).1
  simp only [stage, threshold, Category.assoc, Iso.inv_hom_id, Category.comp_id, q_at_one, SSet.comp_const]
  rw [← Category.assoc, column_whisker]
  ext d x
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change max (stdSimplex.asOrderHom (baseIso.hom.app d x) j) 1 = 1
  exact max_eq_right (Fin.le_last _)

private theorem diagram_vertex (i : Fin 2) :
    printedPresheafMap C (diagram.app (op ⦋0⦌) (point i)) = stage i ≫ b := by
  have e := verticalColumn_uncurry diagram (SSet.const (point i))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at e
  change verticalColumn (SSet.const (point i)) ≫ uncurry (curry (threshold ≫ b)) = _ at e
  rw [uncurry_curry, ← Category.assoc] at e
  exact e.symm

private theorem pullback_stage_filtered (i : Fin 2) :
    IsFiltered (pullback (L.map q) (stage i)).op := by
  have hI : IsFiltered I :=
    (isKappaFiltered_iff_shared _ _).2 (isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0)
  let : SSet.opFunctor.{0}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : Mono q := inferInstance
  let : Mono (L.map q) := inferInstance
  fin_cases i
  · change IsFiltered (pullback (L.map q) (stage 0)).op
    have square : IsPullback (𝟙 _) (L.map q) (L.map q) (stage 0) := by
      have h : IsPullback (𝟙 _) (L.map q) (L.map q) (𝟙 S) :=
        IsPullback.of_horiz_isIso ⟨by simp⟩
      rw [stage_zero]
      exact h
    let e := SSet.opFunctor.mapIso square.isoPullback.symm
    change IsKappaFiltered _ Cardinal.aleph0.{1}
    apply (HigherToposTheory.isKappaFiltered_iff_of_iso e _).2
    let e₀ : (L.obj (Δ[0] : SSet.{0}).op).op ≅ (Δ[0] : SSet.{1}) :=
      printedPresheafRightFibrationBaseIso Δ[0] ≪≫ uliftStdIso.{0, 1} ⦋0⦌
    apply (HigherToposTheory.isKappaFiltered_iff_of_iso e₀ _).2
    exact HigherToposTheory.isKappaFiltered_of_retraction Cardinal.isRegular_aleph0
      (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · change IsFiltered (pullback (L.map q) (stage 1)).op
    have square : IsPullback (stdSimplex.isTerminalObj₀.from S ≫ sourceIso.inv) (𝟙 S)
        (L.map q) (stage (1 : Fin 2)) := by
      apply (IsPullback.of_horiz_isIso_mono (fst := 𝟙 S) (g := L.map q) ?_).flip
      exact ⟨(Category.id_comp _).trans stage_one⟩
    change IsKappaFiltered _ Cardinal.aleph0.{1}
    apply (HigherToposTheory.isKappaFiltered_iff_of_iso (SSet.opFunctor.mapIso square.isoPullback) _).1
    exact (HigherToposTheory.isKappaFiltered_iff_of_iso
      (printedPresheafRightFibrationBaseIso C ≪≫ uliftStdIso.{0, 1} ⦋1⦌) _).2 hI

private theorem stage_ind (i : Fin 2) : IsIndObject C Cardinal.aleph0.{1}
    (diagram.app (op ⦋0⦌) (point i)) := by
  let : C.Quasicategory := (isKappaFiltered_stdSimplexOne.{0, 0} Cardinal.isRegular_aleph0).quasicategory
  let : C.op.Quasicategory := quasicategory_op
  let : S.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have comparison := zigzag_pullback (stage i) (smallLeftFibration_classification q q_left)
  have hB := (comparison.isKappaFiltered_op_iff Cardinal.aleph0.{1}).1 (pullback_stage_filtered i)
  let iso := (Over.pullbackComp (stage i) b).symm.app (Over.mk pointedSpacesProjection)
  have h := (HigherToposTheory.isKappaFiltered_iff_of_iso
    (SSet.opFunctor.mapIso ((Over.forget S).mapIso iso)) Cardinal.aleph0.{1}).1 hB
  change IsKappaFiltered (pointedFamily (printedPresheafMap C _)).left.op Cardinal.aleph0.{1}
  rw [diagram_vertex]
  exact h

private theorem classifier_vertex_nonempty (v : (Δ[0] : SSet.{1}) ⟶ S) :
    Nonempty ((pullback (L.map q) v) _⦋0⦌) ↔
      Nonempty ((pullback pointedSpacesProjection (v ≫ b)) _⦋0⦌) := by
  let a := smallLeftFibrationComparison q
  let f : pullback (L.map q) v ⟶ pullback (pullback.snd pointedSpacesProjection b) v :=
    ((Over.pullback v).map a).left
  have hQ : leftFibrations (L.map q) := (rightFibrations_iff_op_leftFibrations _).1
    (rightFibrations_ulift rightFibrations_initialEndpoint)
  let : (Δ[0] : SSet.{1}).KanComplex := kanComplex_standardPoint
  have hP : leftFibrations (pullback.snd pointedSpacesProjection b) :=
    leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection
  let : (pullback (L.map q) v).KanComplex := kanComplex_pullback_of_leftFibrations _ hQ v
  let : (pullback (pullback.snd pointedSpacesProjection b) v).KanComplex :=
    kanComplex_pullback_of_leftFibrations _ hP v
  obtain ⟨g, _, _⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f
      ((covariantHEquivalences_iff_geometric_vertexFibres a hQ hP).1
        (smallLeftFibrationComparison_covariantHEquivalence q q_left) v))
  let e := (IsPullback.of_hasPullback (pullback.snd pointedSpacesProjection b) v).paste_horiz
    (IsPullback.of_hasPullback pointedSpacesProjection b)
  exact ⟨fun ⟨x⟩ ↦ ⟨(f ≫ e.isoPullback.hom).app (op ⦋0⦌) x⟩,
    fun ⟨x⟩ ↦ ⟨(e.isoPullback.inv ≫ g).app (op ⦋0⦌) x⟩⟩

private theorem diagram_nonconstant :
    diagram.app (op ⦋0⦌) (point 0) ≠ diagram.app (op ⦋0⦌) (point 1) := by
  intro h
  let v₀ : (Δ[0] : SSet.{1}) ⟶ S := SSet.const (point 0) ≫ baseIso.inv
  let v₁ : (Δ[0] : SSet.{1}) ⟶ S := sourceIso.inv ≫ L.map q
  have hMaps := congrArg (printedPresheafMap C) h
  rw [diagram_vertex, diagram_vertex, stage_zero, Category.id_comp, stage_one] at hMaps
  have ht : v₀ ≫ stdSimplex.isTerminalObj₀.from S = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hFiber : v₀ ≫ b = v₁ ≫ b := by
    calc
      v₀ ≫ b = v₀ ≫ ((stdSimplex.isTerminalObj₀.from S ≫ sourceIso.inv) ≫ L.map q) ≫ b :=
        congrArg (v₀ ≫ ·) hMaps
      _ = (v₀ ≫ stdSimplex.isTerminalObj₀.from S) ≫ sourceIso.inv ≫ L.map q ≫ b := by
        simp only [Category.assoc]
      _ = v₁ ≫ b := by
        rw [ht, Category.id_comp]
        exact (Category.assoc _ _ _).symm
  have h₁ : Nonempty ((pullback (L.map q) v₁) _⦋0⦌) :=
    ⟨SSet.yonedaEquiv (pullback.lift sourceIso.inv (𝟙 _) (by simp [v₁]))⟩
  have h₁' := (classifier_vertex_nonempty v₁).1 h₁
  have h₀' : Nonempty ((pullback pointedSpacesProjection (v₀ ≫ b)) _⦋0⦌) := by
    change Nonempty ((pointedFamily (v₀ ≫ b)).left _⦋0⦌)
    rw [hFiber]
    exact h₁'
  obtain ⟨x⟩ := (classifier_vertex_nonempty v₀).2 h₀'
  let y := SSet.yonedaEquiv.symm x
  have hf : (y ≫ pullback.fst (L.map q) v₀) ≫ L.map q = v₀ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (y ≫ _) (𝟙 _), Category.id_comp]
  have hy : y ≫ pullback.fst (L.map q) v₀ = sourceIso.inv := by
    apply (cancel_mono sourceIso.hom).1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPoints := congrArg (· ≫ baseIso.hom) hf
  have h₀pt : v₀ ≫ baseIso.hom = SSet.const (point 0) := by simp [v₀]
  rw [hy, Category.assoc, q_at_one, h₀pt] at hPoints
  have h01 := congrArg (fun f ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) hPoints
  simp only [SSet.yonedaEquiv_const, point, Equiv.apply_symm_apply] at h01
  exact (by decide : (1 : Fin 2) ≠ 0) h01

private theorem all_stages_ind (x : I _⦋0⦌) : IsIndObject C Cardinal.aleph0.{1}
    (diagram.app (op ⦋0⦌) x) := by
  simpa only [point, Equiv.symm_apply_apply] using stage_ind (stdSimplex.obj₀Equiv x)

private def originalDiagramInInd : I ⟶ (indObjects C Cardinal.aleph0.{1} : SSet.{1}) :=
  Subcomplex.lift diagram (range_le_fullSubcategory_of_vertices _ diagram
    (fun x ↦ all_stages_ind x))

/-- The varying walking-arrow diagram has a colimit in the original presheaf
quasicategory. Its supplied cone restricts to the same diagram through the
Ind-inclusion, and its apex is in that full subcategory. -/
theorem nonconstantIndColimit :
    diagram.app (op ⦋0⦌) (point 0) ≠ diagram.app (op ⦋0⦌) (point 1) ∧
    ∃ c : simplicialRightCone I ⟶ printedPresheaves C,
      simplicialRightConeDiagram.app I ≫ c = diagram ∧
      simplicialRightConeDiagram.app I ≫ c = originalDiagramInInd ≫ (indObjects C Cardinal.aleph0.{1}).ι ∧
      IsColimitDiagram c ∧
      SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c) ∈ (indObjects C Cardinal.aleph0.{1}).obj (op ⦋0⦌) := by
  have hI : IsFiltered I :=
    (isKappaFiltered_iff_shared _ _).2 (isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0)
  let : FunctorToTypes.Small.{0} I := fun d ↦ small_of_injective stdSimplex.objEquiv.injective
  have hC := isKappaFiltered_stdSimplexOne.{0, 0} Cardinal.isRegular_aleph0
  let : C.Quasicategory := hC.quasicategory
  obtain ⟨c, hbase, hc⟩ := exists_colimitDiagram_functorSpaces diagram
  have hp : simplicialRightConeDiagram.app I ≫ c = originalDiagramInInd ≫ (indObjects C Cardinal.aleph0.{1}).ι :=
    hbase.trans (Subcomplex.lift_ι _ _).symm
  exact ⟨diagram_nonconstant, c, hbase, hp, hc, mem_indObjects_colimitApex hI originalDiagramInInd c hp hc⟩

end
end HigherToposTheory.Examples
