module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedBoundedApex
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedBaseNaturality
import all HigherToposTheory.Chapter7.ClassicalEtaleEvaluationConeLift
import all HigherToposTheory.Chapter7.ClassicalEtaleSourceConeCoefficient
import all HigherToposTheory.Chapter6.SquareCorners

/-! A single comparison of the original bounded bases over a coefficient edge. -/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition SliceClassification

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

private abbrev coefficientInterval {T V : SSet.{v}} {q r : T ⟶ V} (H : SSet.Homotopy q r) :
    (Δ[1] : SSet.{v}) ⟶ (ihom T).obj V :=
  SSet.yonedaEquiv.symm (natTransEdge H).edge

private theorem coefficientInterval_pre {I T V : SSet.{v}} (i : I ⟶ T) {q r : T ⟶ V}
    (H : SSet.Homotopy q r) :
    coefficientInterval H ≫ (MonoidalClosed.pre i).app V =
      coefficientInterval (homotopyPrecomp i H) := by
  change curry H.h ≫ (MonoidalClosed.pre i).app V = curry (i ▷ (Δ[1] : SSet.{v}) ≫ H.h)
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_curry, uncurry_curry]

/-- A commuting square of the given edges gives an equivalence over the interval
with exactly those two endpoint edges. -/
private theorem exists_coefficientIntervalComparison {A : SSet.{v}} [A.Quasicategory]
    {a b c d : A _⦋0⦌} (f : Edge a b) (g : Edge c d) (e₀ : Edge a c) (e₁ : Edge b d)
    (h₀ : IsIso (homMk e₀)) (h₁ : IsIso (homMk e₁))
    (h : homMk f ≫ homMk e₁ = homMk e₀ ≫ homMk g) :
    ∃ e : Edge (functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm f.edge))
        (functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm g.edge)),
      IsIso (homMk e) ∧
        (e.map (arrowEndpoint A 0)).edge = e₀.edge ∧
        (e.map (arrowEndpoint A 1)).edge = e₁.edge := by
  have readback {x y : A _⦋0⦌} (t : Edge x y) :
      t.edge =
        (arrowVertexEdge (functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm t.edge))).edge := by
    rw [arrowVertexEdge_edge_eq]
    have ht : functionSpaceVertexEquiv (Δ[1] : SSet.{v}) A (SSet.yonedaEquiv.symm t.edge) =
        SSet.unitHomEquiv _ (curry' (SSet.yonedaEquiv.symm t.edge)) := by
      simp only [SSet.functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
        Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, SSet.yonedaEquiv_comp]
      rfl
    rw [ht]
    simp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
    change t.edge = SSet.yonedaEquiv (uncurry' (curry' (SSet.yonedaEquiv.symm t.edge)))
    rw [uncurry'_curry', Equiv.apply_symm_apply]
  obtain ⟨s, hs⟩ := exists_square_of_comp_eq f e₀ e₁ g h
  obtain ⟨e, -, he₀, he₁⟩ := HigherToposTheory.exists_edge_of_square hs (readback f) (readback g)
  refine ⟨e, (PointwiseIsomorphisms.isIso_homMk_iff e).2 ?_, he₀.symm, he₁.symm⟩
  intro j
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
  fin_cases i
  · exact isIso_homMk_of_edge_eq e₀ (e.map (arrowEndpoint A 0)) he₀ h₀
  · exact isIso_homMk_of_edge_eq e₁ (e.map (arrowEndpoint A 1)) he₁ h₁

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C}

private abbrev liftedCoefficientInterval {Y Z : KanCat.{u}} (f : Y ⟶ Z) :=
  coefficientInterval (liftedIndConeHomotopy (originalEvaluationHomotopy J X f))

private abbrev sourceCoefficientInterval {Y Z : KanCat.{u}} (f : Y ⟶ Z) :=
  coefficientInterval (boundedSourceConeCoefficientHomotopy J X f)

private abbrev boundedIntervalBase :=
  (MonoidalClosed.pre (simplicialRightConeDiagram.app (UL.obj (BoundedMappingIndex J X)))).app
    spaces.{u + 1}

variable (hX : IsTerminal X)
  (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

set_option maxHeartbeats 900000 in
/-- The actual evaluated and source base cylinders are compared by one edge.
Its restrictions are the existing charted base edges at both coefficients. -/
private theorem exists_chartedBoundedBaseInterval {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    let p := boundedIntervalBase J (X := X)
    ∃ e : Edge (functionSpaceVertexEquiv _ _ (liftedCoefficientInterval J (X := X) f ≫ p))
        (functionSpaceVertexEquiv _ _ (sourceCoefficientInterval J (X := X) f ≫ p)),
      IsIso (homMk e) ∧
        (e.map (arrowEndpoint _ 0)).edge = (chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Y).edge ∧
        (e.map (arrowEndpoint _ 1)).edge = (chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Z).edge := by
  let e₀ := chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Y
  let e₁ := chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Z
  let H := liftedIndConeHomotopy (originalEvaluationHomotopy J X f)
  let K := boundedSourceConeCoefficientHomotopy J X f
  let i := simplicialRightConeDiagram.app (UL.obj (BoundedMappingIndex J X))
  let a := natTransEdge (homotopyPrecomp i H)
  let b := natTransEdge (homotopyPrecomp i K)
  have hA : homMk a = chartedEvaluatedCoefficient J (X := X) f :=
    liftedOriginalEvaluationHomotopy_base_class J (X := X) f
  have hB : homMk b = chartedSourceCoefficient J (X := X) f :=
    boundedSourceConeCoefficientHomotopy_base_class J (X := X) f
  have hs : homMk a ≫ homMk e₁ = homMk e₀ ≫ homMk b := by
    rw [hA, hB, show homMk e₀ = (chartedBoundedSourceBaseIso J hX I hIcof hIw dI Y).hom from
        chartedBoundedSourceBaseEdge_class J hX I hIcof hIw dI Y,
      show homMk e₁ = (chartedBoundedSourceBaseIso J hX I hIcof hIw dI Z).hom from
        chartedBoundedSourceBaseEdge_class J hX I hIcof hIw dI Z]
    exact chartedBoundedSourceBase_naturality J hX I hIcof hIw dI f
  obtain ⟨e, he, he₀, he₁⟩ := exists_coefficientIntervalComparison a b e₀ e₁
    (chartedBoundedSourceBaseEdge_isIso J hX I hIcof hIw dI Y)
    (chartedBoundedSourceBaseEdge_isIso J hX I hIcof hIw dI Z) hs
  let ha := congrArg (functionSpaceVertexEquiv _ _) (coefficientInterval_pre i H).symm
  let hb := congrArg (functionSpaceVertexEquiv _ _) (coefficientInterval_pre i K).symm
  exact ⟨e.ofEq ha hb, isIso_homMk_of_edge_eq e _ rfl he, he₀, he₁⟩

end

end HigherToposTheory.HoyoisTestSpaceNaturality
