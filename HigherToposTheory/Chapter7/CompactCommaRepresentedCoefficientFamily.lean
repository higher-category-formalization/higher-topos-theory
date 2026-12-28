module

public import HigherToposTheory.Chapter7.CompactCommaFixedCoefficientDiagram
import all HigherToposTheory.Chapter7.CompactCommaClassifierSlice
import all HigherToposTheory.Chapter7.CompactCommaClassifierPullbackSquares
import all HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import all HigherToposTheory.Chapter7.FunctorFilteredColimits

/-! The original family of internal left fibrations can be based on the
literal fully faithful image of a represented coefficient diagram. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
/-- A coherent representation of the same fixed classifier lets the actual
family land over the literal presheaf image of the native diagram. Its
underlying family of arrows still agrees with the original classifier. -/
theorem exists_parameterizedCompactCommaInternalLeftFibrationFamily_at_image
    {S X Y : SSet.{u + 1}}
    {c₀ : S.op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ) ⟶ spaces.{u}}
    {c : (S ⊗ X).op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2) ⟶ spaces.{u}}
    (R : Y ⟶ functorSimplicialSet S spaces.{u})
    (I : (simplexCategoryNerve.{u + 1}).op ⟶ Y)
    (hI : AreHomotopic (I ≫ R) (compactCommaPresheafClassifierDiagram c₀))
    (h : AreHomotopic (((S ⊗ X).op.op ◁ nerveMap (unpointedDegreeCoreIndex.{u + 1})) ≫ c)
      ((opFunctor.map (opFunctor.map (fst S X)) ▷ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ)) ≫ c₀))
    (hLim : ∀ n, IsLimitDiagram (chosenSmallRelativeNerveClassifyingCone
      (((S ⊗ X).op.op ◁ nerveMap (finalVertexSquareIndex n)) ≫ c))) :
    let K := (simplexCategoryNerve.{u + 1}).op
    let I' := InternalLeftFibration.imageDiagram R ((functorSimplicialSetVertexEquiv K Y).symm I)
    ∃ d : X ⟶ (InternalLeftFibration.overSimplicialObject I' : SSet.{u + 1}),
      AreHomotopic (d ≫ (InternalLeftFibration.overSimplicialObject I').ι ≫ overcategoryArrow (SSet.const I'))
        (curry (parameterizedCompactCommaPresheafDiagramArrow c)) := by
  intro K I'
  let P := functorSimplicialSet S spaces.{u}
  let W := functorSimplicialSet K P
  let a := curry (parameterizedCompactCommaPresheafDiagramArrow c)
  let v := (functorSimplicialSetVertexEquiv K P).symm (compactCommaPresheafClassifierDiagram c₀)
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : W.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hv : (functorSimplicialSetVertexEquiv K P).symm (I ≫ R) = I' := by
    apply (functorSimplicialSetVertexEquiv K P).injective
    rw [Equiv.apply_symm_apply]
    have eq := FunctorFilteredColimits.vertexEquiv_post ((functorSimplicialSetVertexEquiv K Y).symm I) R
    exact ((congrArg (· ≫ R)
      ((functorSimplicialSetVertexEquiv K Y).apply_symm_apply I)).symm.trans eq.symm)
  change Nonempty (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K P).symm (I ≫ R)) ≅
    HomotopyCategory.mk v) at hI
  rw [hv] at hI
  obtain ⟨e⟩ := hI
  have hFixed : AreHomotopic (SSet.const v : X ⟶ W) (SSet.const I') := by
    simpa only [SSet.comp_const] using
      (FunctorAccessibility.areHomotopic_const_of_iso e.symm).comp_left (stdSimplex.isTerminalObj₀.from X)
  have hTarget : AreHomotopic (a ≫ arrowEndpoint W 1) (SSet.const v) := by
    change AreHomotopic (curry (parameterizedCompactCommaPresheafDiagramArrow c) ≫ arrowEndpoint W 1) _
    rw [curry_arrowEndpoint]
    exact areHomotopic_parameterizedCompactCommaPresheafDiagramArrow_target h
  obtain ⟨b, d, -, -, hab, hdb⟩ := exists_arrowFamily_in_fixedTargetSlice a I' (hTarget.trans hFixed)
  have hd := hdb.trans hab.symm
  have hRange : Subcomplex.range d ≤ InternalLeftFibration.overSimplicialObject I' :=
    InternalLeftFibration.range_le_diagrams_of_vertices _ _ d fun x n ↦
      isPullbackSquare_comparisonSquare_of_originalClassifier c hLim d hd x n
  refine ⟨Subcomplex.lift d hRange, ?_⟩
  rw [← Category.assoc, Subcomplex.lift_ι]
  exact hd

end HigherToposTheory
