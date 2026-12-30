module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOne
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaChosenFamily
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PrintedCommaCone
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PresheafYonedaChange
import all HigherToposTheory.Chapter4.PointedYonedaTransport

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LeftKanExtension
open scoped Simplicial

universe u v

namespace HigherToposTheory.presheaves

noncomputable section

variable {A B : SSet.{u}} {f : A ⟶ B} (F : PointwiseFamily f)
    (x : A _⦋0⦌) (d : B _⦋0⦌)

private abbrev FaceInterval := (Δ[1] : SSet.{u + 1})

private abbrev sourceFace : originalComma f d ⊗ FaceInterval ⟶ F.shape :=
  (commaProjection f d ▷ FaceInterval) ≫ LeftExtensionCylinder.prismIn (oppositeLift f) ≫ F.fromCylinder

private abbrev targetFace : originalComma f d ⊗ FaceInterval ⟶ F.shape :=
  (pullback.snd (oppositeLift f) (targetOver d) ▷ FaceInterval) ≫
    pointOvercategoryArrowPrism (printedYonedaEvaluationVertex d) ≫
      LeftExtensionCylinder.targetIn (oppositeLift f) ≫ F.fromCylinder

set_option backward.isDefEq.respectTransparency false in
private theorem diagramVertex_eval {C D T : SSet.{v}} (F : T ⟶ (ihom C).obj D) (x : T _⦋0⦌) :
    (functionSpaceVertexEquiv C D).symm (F.app (op ⦋0⦌) x) =
      lift (𝟙 C) (SSet.const x) ≫ uncurry F := by
  let g := (functionSpaceVertexEquiv C D).symm (F.app (op ⦋0⦌) x)
  let v : (Δ[0] : SSet.{v}) ⟶ T := SSet.const x
  have h : v ≫ F = functionSpaceDiagramPoint g := by
    apply SSet.yonedaEquiv.injective
    simp only [v, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, functionSpaceDiagramPoint,
      Equiv.apply_symm_apply, g]
  have he : uncurry (functionSpaceDiagramPoint g) = fst C Δ[0] ≫ g := by
    have hh := uncurry_functionSpaceDiagramPoint g (Δ[0] : SSet.{v})
    rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 _
      from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at hh
    exact hh
  have hC : (lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) : C ⟶ C ⊗ Δ[0]) ≫
        (C ◁ v) = lift (𝟙 C) (SSet.const x) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [v, SSet.comp_const]
  have hEq := congrArg (fun k : (Δ[0] : SSet.{v}) ⟶ _ ↦
    lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫ uncurry k) h
  rw [uncurry_natural_left, he, ← Category.assoc, hC, CartesianMonoidalCategory.lift_fst_assoc,
    Category.id_comp] at hEq
  exact hEq.symm

set_option backward.isDefEq.respectTransparency false in
theorem chosenTimeOne_sourceFace_eval (G : F.shape ⟶ spaces.{u})
    (hG : F.fromCylinder ≫ G = literalDiagram f (ULift.up x)) :
    sourceFace F d ≫ G = printedCommaShortSource f x d := by
  let K := originalComma f d
  let δ := oppositeLift f
  let z : U.obj A _⦋0⦌ := ULift.up x
  let j := commaProjection f d
  let i := LeftExtensionCylinder.prismIn δ
  let D := LeftExtensionCylinder δ
  let H := printedYonedaExtensionFamily f
  let ψ := lift (𝟙 (U.obj A.op ⊗ FaceInterval)) (SSet.const z)
  have hp : i ≫ (literalDiagram f z) = ψ ≫ yonedaPrism f := by
    rw [literalDiagram, diagramVertex_eval]
    change i ≫ lift (𝟙 D) (SSet.const z) ≫ uncurry H = _
    have eq : i ≫ lift (𝟙 D) (SSet.const z) = ψ ≫ (i ▷ U.obj A) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.whiskerRight_fst,
          ψ, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
        exact Category.comp_id i
      · dsimp only [ψ]
        rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, SSet.comp_const]
    rw [← Category.assoc, eq, Category.assoc]
    have h : (i ▷ U.obj A) ≫ uncurry H = yonedaPrism f := by
      dsimp only [H]
      rw [printedYonedaExtensionFamily, uncurry_curry]
      exact (originalCylinderTensorPushout f).inl_desc ..
    rw [h]
  change ((j ▷ FaceInterval) ≫ i ≫ F.fromCylinder) ≫ G = printedCommaShortSource f x d
  simp only [Category.assoc, hG]
  change (j ▷ FaceInterval) ≫ i ≫ literalDiagram f z = _
  rw [hp]
  change (j ▷ FaceInterval) ≫ ψ ≫ yonedaPrismShuffle _ _ ≫ printedYonedaHomPrism f = _
  have eq : (j ▷ FaceInterval) ≫ ψ ≫ yonedaPrismShuffle (U.obj A.op) (U.obj A) =
      lift j (SSet.const z) ▷ FaceInterval := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [yonedaPrismShuffle, ψ]
      · simp [yonedaPrismShuffle, ψ, SSet.comp_const]
    · simp [yonedaPrismShuffle, ψ]
  rw [reassoc_of% eq]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem chosenTimeOne_targetFace_eval (G : F.shape ⟶ spaces.{u})
    (hG : F.fromCylinder ≫ G = literalDiagram f (ULift.up x)) :
    targetFace F d ≫ G = printedCommaShortTarget f x d := by
  let δ := oppositeLift f
  let z : U.obj A _⦋0⦌ := ULift.up x
  let k := LeftExtensionCylinder.targetIn δ
  have ht : k ≫ literalDiagram f z = printedYonedaPresheaf (imageVertex f x) := by
    apply (functionSpaceVertexEquiv _ _).injective
    rw [← functionSpaceVertexEquiv_pre]
    have hz : functionSpaceVertexEquiv _ _ (literalDiagram f z) =
        (printedYonedaExtensionFamily f).app (op ⦋0⦌) z := Equiv.apply_symm_apply _ _
    rw [hz]
    change ((printedYonedaExtensionFamily f ≫ (MonoidalClosed.pre k).app spaces.{u}).app (op ⦋0⦌) z) = _
    rw [printedYonedaExtensionFamily_target, ← printedYonedaPresheaf_asVertex]
    rfl
  let b := pullback.snd δ (targetOver d)
  change ((b ▷ FaceInterval) ≫ pointOvercategoryArrowPrism (printedYonedaEvaluationVertex d) ≫ k ≫
    F.fromCylinder) ≫ G = _
  simp only [Category.assoc, hG]
  change (b ▷ FaceInterval) ≫ pointOvercategoryArrowPrism (printedYonedaEvaluationVertex d) ≫ k ≫ literalDiagram f z = _
  rw [ht]
  rw [← Category.assoc (b ▷ FaceInterval), pointOvercategoryArrowPrism_probe]
  rfl

/-- The two given faces arise from the literal mixed cylinder and the
actual target slice, before passage to a colimit in spaces. -/
theorem chosenTimeOne_faces (G : F.shape ⟶ spaces.{u})
    (hG : F.fromCylinder ≫ G = literalDiagram f (ULift.up x)) :
    sourceFace F d ≫ G = printedCommaShortSource f x d ∧
      targetFace F d ≫ G = printedCommaShortTarget f x d :=
  ⟨chosenTimeOne_sourceFace_eval F x d G hG, chosenTimeOne_targetFace_eval F x d G hG⟩

/-- A triangle in the chosen factorization with both original short faces fixed. -/
structure ChosenTimeOneTriangle where
  simplex : originalComma f d ⊗ (Δ[2] : SSet.{u + 1}) ⟶ F.shape
  source : (originalComma f d ◁ stdSimplex.δ (2 : Fin 3)) ≫ simplex = sourceFace F d
  target : (originalComma f d ◁ stdSimplex.δ (0 : Fin 3)) ≫ simplex = targetFace F d

set_option backward.isDefEq.respectTransparency false in
theorem exists_chosenTimeOne_triangle : Nonempty (ChosenTimeOneTriangle F d) := by
  let p := terminal.from F.shape
  let : F.shape.Quasicategory := F.quasicategory
  let : InnerFibration p := (quasicategory_iff_innerFibration _).1 inferInstance
  have hs : SSet.ι₁ ≫ sourceFace F d =
      commaProjection f d ≫ oppositeLift f ≫ t F := by
    rw [sourceFace, SSet.ι₁_comp_assoc, LeftExtensionCylinder.timeOne_prismIn_assoc]
  have ht : SSet.ι₀ ≫ targetFace F d =
      commaProjection f d ≫ oppositeLift f ≫ t F := by
    rw [targetFace, SSet.ι₀_comp_assoc, reassoc_of% pointOvercategoryArrowPrism_zero]
    change pullback.snd (oppositeLift f) (targetOver d) ≫ targetOver d ≫ t F = _
    rw [← pullback.condition_assoc]
  have h : IntervalCorrespondence.intervalFace (originalComma f d) 1 ≫ sourceFace F d =
      IntervalCorrespondence.intervalFace (originalComma f d) 0 ≫ targetFace F d :=
    hs.trans ht.symm
  obtain ⟨T, _, h₂, h₀⟩ := IntervalCorrespondence.exists_triangleCylinder p
    (terminal.from _) (sourceFace F d) (targetFace F d) h
    (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
  exact ⟨⟨T, h₂, h₀⟩⟩

/-- Evaluating the actual chosen triangle gives precisely the specified
triangle on the original comma. -/
def ChosenTimeOneTriangle.evaluate (T : ChosenTimeOneTriangle F d)
    (G : F.shape ⟶ spaces.{u}) (hG : F.fromCylinder ≫ G = literalDiagram f (ULift.up x)) :
    PrintedCommaTriangle f x d where
  triangle := T.simplex ≫ G
  source := by rw [← Category.assoc, T.source, chosenTimeOne_sourceFace_eval F x d G hG]
  target := by rw [← Category.assoc, T.target, chosenTimeOne_targetFace_eval F x d G hG]

end
end HigherToposTheory.presheaves
