module

public import HigherToposTheory.Chapter7.CompactCommaClassifierSlice
public import HigherToposTheory.Chapter7.FinalVertexSquareChart
import HigherToposTheory.Chapter7.PresheafReflections
import all HigherToposTheory.Chapter7.CompactCommaClassifierShape
import all HigherToposTheory.Chapter7.InternalLeftFibrationInclusion
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-! The actual initial-vertex squares of the presheaf family are the
original limiting final-vertex rectangles of its degree-core classifier. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
theorem initialVertex_comp_compactCommaClassifierArrowShape (n : ℕ) :
    (InternalLeftFibration.initialVertex n ▷ (Δ[1] : SSet.{u})) ≫
      compactCommaClassifierArrowShape.{u} =
      squareIsoNerve.{u}.hom ≫ nerveMap (finalVertexRectangle n) := by
  rw [compactCommaClassifierArrowShape, ← Category.assoc,
    whiskerRight_comp_tensorHom, initialVertex_comp_compactCommaClassifierDegreeShape]
  apply SSet.hom_ext
  rintro ⟨⟨k⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private def compactCommaPresheafArrowSquare {S X : SSet.{u + 1}}
    (c : (S ⊗ X).op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2) ⟶ spaces.{u})
    (x : X _⦋0⦌) (n : ℕ) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ functorSimplicialSet S spaces.{u} :=
  (InternalLeftFibration.initialVertex n ▷ (Δ[1] : SSet.{u + 1})) ≫
    uncurry (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const x) ≫ parameterizedCompactCommaPresheafDiagramArrow c)

set_option backward.isDefEq.respectTransparency false in
private theorem compactCommaPresheafArrowSquare_eq
    {S X : SSet.{u + 1}}
    (c : (S ⊗ X).op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2) ⟶ spaces.{u})
    (x : X _⦋0⦌) (n : ℕ) :
    let η : S ⟶ (S ⊗ X).op.op := lift (𝟙 S) (SSet.const x) ≫ (opFunctorCompOpFunctorIso.app (S ⊗ X)).inv
    compactCommaPresheafArrowSquare c x n =
      squareIsoNerve.{u + 1}.hom ≫ nerveMap (finalVertexRectangle n) ≫ curry c ≫ (pre η).app spaces.{u} := by
  intro η
  rw [compactCommaPresheafArrowSquare]
  rw [← Category.assoc (squareIsoNerve.{u + 1}).hom,
    ← initialVertex_comp_compactCommaClassifierArrowShape]
  apply uncurry_injective
  simp only [← Category.assoc, uncurry_natural_left,
    parameterizedCompactCommaPresheafDiagramArrow, uncurry_curry]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro y
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem isPullbackSquare_compactCommaPresheafArrowSquare
    {S X : SSet.{u + 1}}
    (c : (S ⊗ X).op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2) ⟶ spaces.{u})
    (hLim : ∀ n, IsLimitDiagram (chosenSmallRelativeNerveClassifyingCone
      (((S ⊗ X).op.op ◁ nerveMap (finalVertexSquareIndex n)) ≫ c)))
    (x : X _⦋0⦌) (n : ℕ) :
    IsPullbackSquare (compactCommaPresheafArrowSquare c x n) := by
  let η : S ⟶ (S ⊗ X).op.op := lift (𝟙 S) (SSet.const x) ≫ (opFunctorCompOpFunctorIso.app (S ⊗ X)).inv
  let σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ functorSimplicialSet ((S ⊗ X).op.op) spaces.{u} :=
    squareIsoNerve.{u + 1}.hom ≫ nerveMap (finalVertexRectangle n) ≫ curry c
  have he : compactCommaPresheafArrowSquare c x n = σ ≫ (pre η).app spaces.{u} := by
    simpa only [σ, Category.assoc] using compactCommaPresheafArrowSquare_eq c x n
  have hσ : IsPullbackSquare σ :=
    (isLimitDiagram_chosenSmallRelativeNerveClassifyingCone_finalVertexSquareIndex_iff c n).1 (hLim n)
  have hη : IsLeftExact ((pre η).app spaces.{u}) := isLeftExact_pre_spaces η
  rw [he]
  exact hη.isPullbackSquare_comp σ hσ

set_option backward.isDefEq.respectTransparency false in
private theorem isPullbackSquare_comparisonSquare_of_originalClassifier
    {S X : SSet.{u + 1}}
    (c : (S ⊗ X).op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2) ⟶ spaces.{u})
    (hLim : ∀ n, IsLimitDiagram (chosenSmallRelativeNerveClassifyingCone
      (((S ⊗ X).op.op ◁ nerveMap (finalVertexSquareIndex n)) ≫ c)))
    {I : (functorSimplicialSet (simplexCategoryNerve.{u + 1}).op
      (functorSimplicialSet S spaces.{u})) _⦋0⦌}
    (d : X ⟶ InternalLeftFibration.DiagramSlice I)
    (h : AreHomotopic (d ≫ overcategoryArrow (SSet.const I))
      (curry (parameterizedCompactCommaPresheafDiagramArrow c)))
    (x : X _⦋0⦌) (n : ℕ) :
    IsPullbackSquare (InternalLeftFibration.comparisonSquare I (d.app (op ⦋0⦌) x)
      (InternalLeftFibration.initialVertex n)) := by
  let P := functorSimplicialSet S spaces.{u}
  let K := (simplexCategoryNerve.{u + 1}).op
  let T := (Δ[1] : SSet.{u + 1})
  let e := InternalLeftFibration.initialVertex n
  let o := overcategoryArrow (SSet.const I)
  let a := parameterizedCompactCommaPresheafDiagramArrow c
  let j := lift (𝟙 T) (SSet.const x)
  let J : T ⊗ T ⟶ K ⊗ (T ⊗ X) := (e ▷ T) ≫ (K ◁ j)
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet K P).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h₁ : AreHomotopic (uncurry (d ≫ o)) a :=
    (areHomotopic_curry_iff _ _).1 (by simpa only [curry_uncurry] using h)
  have h₂ : AreHomotopic (uncurry (uncurry (d ≫ o))) (uncurry a) :=
    (areHomotopic_curry_iff _ _).1 (by simpa only [curry_uncurry] using h₁)
  have hRight : J ≫ uncurry a = compactCommaPresheafArrowSquare c x n := by
    rw [compactCommaPresheafArrowSquare, uncurry_natural_left]
    rfl
  have hLeft : J ≫ uncurry (uncurry (d ≫ o)) =
      InternalLeftFibration.comparisonSquare I (d.app (op ⦋0⦌) x) e := by
    rw [InternalLeftFibration.comparisonSquare, InternalLeftFibration.arrowVertexEquiv_app]
    change ((e ▷ T) ≫ K ◁ j) ≫ uncurry (uncurry (d ≫ o)) = _
    have hj : j ≫ (T ◁ d) = lift (𝟙 T) (SSet.const (d.app (op ⦋0⦌) x)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [j]
      · simp [j]
    rw [Category.assoc, ← uncurry_natural_left, uncurry_natural_left d,
      ← Category.assoc j, hj]
    rfl
  have hComp := h₂.comp_left J
  rw [hLeft, hRight] at hComp
  exact (isLimitDiagram_iff_of_areHomotopic (hComp.comp_left horn22LeftConeIsoSquare.hom)).2
    (isPullbackSquare_compactCommaPresheafArrowSquare c hLim x n)

set_option backward.isDefEq.respectTransparency false in
/-- The actual presheaf diagram arrows of the original compact comma land in
internal left fibrations over the fixed presheaf diagram. The supplied limits
are the literal original final-vertex cones of the same small classifier. -/
theorem exists_parameterizedCompactCommaInternalLeftFibrationFamily
    {S X : SSet.{u + 1}}
    {c₀ : S.op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ) ⟶ spaces.{u}}
    {c : (S ⊗ X).op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2) ⟶ spaces.{u}}
    (h : AreHomotopic (((S ⊗ X).op.op ◁ nerveMap (unpointedDegreeCoreIndex.{u + 1})) ≫ c)
      ((opFunctor.map (opFunctor.map (fst S X)) ▷ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ)) ≫ c₀))
    (hLim : ∀ n, IsLimitDiagram (chosenSmallRelativeNerveClassifyingCone
      (((S ⊗ X).op.op ◁ nerveMap (finalVertexSquareIndex n)) ≫ c))) :
    let K := (simplexCategoryNerve.{u + 1}).op
    let P := functorSimplicialSet S spaces.{u}
    let I := (functorSimplicialSetVertexEquiv K P).symm (compactCommaPresheafClassifierDiagram c₀)
    ∃ d : X ⟶ (InternalLeftFibration.overSimplicialObject I : SSet.{u + 1}),
      AreHomotopic (d ≫ (InternalLeftFibration.overSimplicialObject I).ι ≫ overcategoryArrow (SSet.const I))
        (curry (parameterizedCompactCommaPresheafDiagramArrow c)) := by
  intro K P I
  obtain ⟨b, d, -, -, hab, hdb⟩ := exists_parameterizedCompactCommaPresheafDiagramSlice h
  have hd := hdb.trans hab.symm
  have hRange : Subcomplex.range d ≤ InternalLeftFibration.overSimplicialObject I :=
    InternalLeftFibration.range_le_diagrams_of_vertices _ _ d fun x n ↦
      isPullbackSquare_comparisonSquare_of_originalClassifier c hLim d hd x n
  refine ⟨Subcomplex.lift d hRange, ?_⟩
  rw [← Category.assoc, Subcomplex.lift_ι]
  exact hd

end
end HigherToposTheory
