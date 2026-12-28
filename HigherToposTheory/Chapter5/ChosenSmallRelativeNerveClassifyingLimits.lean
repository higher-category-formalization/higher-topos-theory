module

public import HigherToposTheory.Chapter5.ChosenRelativeNerveClassifyingLimits
public import HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.ChosenRelativeNerveClassifyingLimits
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits
import HigherToposTheory.Chapter4.WeakExponentialLimit.MappingSpaceReflection
import all HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter6.PresheafConnectivity
import HigherToposTheory.Chapter6.SpacesUniverseEmbedding

/-! A selected original-universe classifier is limiting on each actual
reindexed cone whose original model is a covariant homotopy limit. -/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CategoryTheory.MorphismProperty Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The original strict cones on whole diagrams related by an objectwise
covariant equivalence are homotopy limits together. -/
theorem isCovariantHomotopyLimit_relativeNerveConeOfWithInitial_iff_of_pointwise
    {C : SSet.{u}} {J : Type u} [SmallCategory J] {P P' : WithInitial J ⥤ Over C}
    (η : P ⟶ P') (hη : ∀ j, covariantHEquivalences C (η.app j)) :
    IsCovariantHomotopyLimit (relativeNerveConeOfWithInitial P) ↔
      IsCovariantHomotopyLimit (relativeNerveConeOfWithInitial P') := by
  obtain ⟨M, _, hLP, hCof, hW, _, hGen, L, hL, hTriv⟩ := exists_covariantModelCategory C
  let : ModelCategory (Over C) := M
  let : IsLocallyPresentable.{u} (Over C) := hLP
  let : IsSmall.{u} L := hL
  have hBoundary : (covariantBoundaryGenerators C).rlp = trivialFibrations (Over C) := by
    rw [← rlp_weakSaturation, ← hGen, cofibrations_rlp]
  have hAcyclic : L.rlp = fibrations (Over C) := by
    rw [← rlp_weakSaturation, ← hTriv, trivialCofibrations_rlp]
  let ι : J ⥤ WithInitial J := WithInitial.incl
  have hWeak {A B : Over C} (f : A ⟶ B) (hf : covariantHEquivalences C f) :
      WeakEquivalence f := (weakEquivalence_iff f).2 (hW ▸ hf)
  let : WeakEquivalence (η.app WithInitial.star) := hWeak _ (hη _)
  rw [isCovariantHomotopyLimit_iff_isHomotopyLimit hCof hW,
    isCovariantHomotopyLimit_iff_isHomotopyLimit hCof hW]
  exact WeakExponentialLimit.isHomotopyLimit_iff_of_weakEquivalence hBoundary hAcyclic _ _
    (Functor.whiskerLeft ι η) (η.app .star) (fun j ↦ hWeak _ (hη (ι.obj j)))
    (fun j ↦ η.naturality (WithInitial.starInitial.to (ι.obj j)))

/-- The cone obtained from the chosen classifier in the original spaces universe. -/
def chosenSmallRelativeNerveClassifyingCone
    {C : SSet.{u + 1}} {J : Type (u + 1)} [SmallCategory J]
    (Q : C ⊗ nerve (WithInitial J) ⟶ spaces.{u}) :
    simplicialLeftCone (nerve J) ⟶ functorSimplicialSet C spaces.{u} :=
  let ι : J ⥤ WithInitial J := WithInitial.incl
  let t : Cone ι := ⟨WithInitial.star, {
    app _ := WithInitial.starInitial.to _
    naturality _ _ _ := WithInitial.starInitial.hom_ext _ _ }⟩
  nerveLeftCone t ≫ curry Q

set_option backward.isDefEq.respectTransparency false in
/-- The chosen small classifier is limiting when its actual whole relative
nerve is classified after universe lift and the original cone is a homotopy limit. -/
theorem isLimitDiagram_chosenSmallRelativeNerveClassifyingCone
    {C : SSet.{u + 1}} {J : Type (u + 1)} [SmallCategory J]
    {P : WithInitial J ⥤ Over C}
    (hc : IsCovariantHomotopyLimit (relativeNerveConeOfWithInitial P))
    (hP : leftFibrations (relativeNerveOverProjection P))
    (Q : C ⊗ nerve (WithInitial J) ⟶ spaces.{u})
    (hQ : LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{u + 2, u + 1}).map (relativeNerveOverProjection P)))
      (Over.mk (pullback.snd pointedSpacesProjection
        ((SSet.uliftFunctor.{u + 2, u + 1}).map Q ≫ spacesValueUniverseLift.{u})))) :
    IsLimitDiagram (chosenSmallRelativeNerveClassifyingCone Q) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let ι : J ⥤ WithInitial J := WithInitial.incl
  let t : Cone ι := ⟨WithInitial.star, {
    app _ := WithInitial.starInitial.to _
    naturality _ _ _ := WithInitial.starInitial.hom_ext _ _ }⟩
  let qBig := U.map Q ≫ spacesValueUniverseLift.{u}
  have hBig := isLimitDiagram_chosenRelativeNerveClassifyingCone hc hP qBig hQ
  let : FunctorToTypes.Small.{u + 1} (U.obj (nerve J)) :=
    IndAmbient.small_lift.{u + 1, u + 2, u + 1} _
  apply isLimitDiagram_functor_of_pointwise
  intro x
  let a := chosenSmallRelativeNerveClassifyingCone Q ≫ evalAtVertex x spaces.{u}
  have hChosen := (presheaves.isLimitDiagram_functorSpaces_iff
    (chosenRelativeNerveClassifyingCone qBig)).1 hBig (ULift.up x)
  apply (isLimitDiagram_ulift_iff a).1
  let : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  apply isLimitDiagram_of_fullyFaithful spacesValueUniverseLift_isFullyFaithful
  have hEval : chosenRelativeNerveClassifyingCone qBig ≫ evalAtVertex (ULift.up x) spaces.{u + 1} =
      (uliftLeftConeIso.{u + 1, u + 2} (nerve J)).inv ≫ U.map a ≫ spacesValueUniverseLift.{u} := by
    let T := nerve (WithInitial J)
    have hSmallEval : a = nerveLeftCone t ≫ lift (SSet.const (X := T) x) (𝟙 T) ≫ Q := by
      change (nerveLeftCone t ≫ curry Q) ≫ evalAtVertex x spaces.{u} = _
      rw [Category.assoc, comp_evalAtVertex, uncurry_curry]
    have hIso : liftLeftConeIso.{u + 1, u + 2} (nerve J) =
        uliftLeftConeIso.{u + 1, u + 2} (nerve J) := rfl
    change ((liftLeftConeIso.{u + 1, u + 2} (nerve J)).inv ≫ U.map (nerveLeftCone t) ≫
      liftedFamily qBig) ≫ evalAtVertex (liftVertex x) spaces.{u + 1} = _
    simp only [hIso, Category.assoc, liftedFamily_evalAtVertex, SSet.comp_const, qBig, hSmallEval,
      Functor.map_comp]
    rfl
  rw [hEval] at hChosen
  simpa only [Category.assoc] using hChosen

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the one chosen small classifier along any strict cone
subdiagram is limiting when that original cone is a covariant homotopy limit.
The choice of the whole fibrant presentation remains fixed. -/
theorem isLimitDiagram_chosenSmallRelativeNerveClassifyingCone_of_reindex
    {C : SSet.{u + 1}} {J D : Type (u + 1)} [SmallCategory J] [SmallCategory D]
    {F G : D ⥤ Over C} (η : F ⟶ G) (hη : ∀ d, covariantHEquivalences C (η.app d))
    (j : WithInitial J ⥤ D) (hc : IsCovariantHomotopyLimit (relativeNerveConeOfWithInitial (j ⋙ F)))
    (hG : leftFibrations (relativeNerveOverProjection G))
    (Q : C ⊗ nerve D ⟶ spaces.{u})
    (hQ : LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{u + 2, u + 1}).map (relativeNerveOverProjection G)))
      (Over.mk (pullback.snd pointedSpacesProjection
        ((SSet.uliftFunctor.{u + 2, u + 1}).map Q ≫ spacesValueUniverseLift.{u})))) :
    IsLimitDiagram (chosenSmallRelativeNerveClassifyingCone ((C ◁ nerveMap j) ≫ Q)) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  have h := isPullback_relativeNerveOverReindex j G
  have h' := (isCovariantHomotopyLimit_relativeNerveConeOfWithInitial_iff_of_pointwise
    (Functor.whiskerLeft j η) (fun d ↦ hη _)).1 hc
  apply isLimitDiagram_chosenSmallRelativeNerveClassifyingCone h' (leftFibrations.of_isPullback h hG)
  have hRestrict := classified_of_isPullback h hG (U.map Q ≫ spacesValueUniverseLift.{u}) hQ
  have hEq : U.map (C ◁ nerveMap j) ≫ U.map Q ≫ spacesValueUniverseLift.{u} =
      U.map ((C ◁ nerveMap j) ≫ Q) ≫ spacesValueUniverseLift.{u} := by
    rw [Functor.map_comp, Category.assoc]
  let PropOf (c : U.obj (C ⊗ nerve (WithInitial J)) ⟶ spaces.{u + 1}) : Prop :=
    LeftFibrationCovariantZigzag (Over.mk (U.map (relativeNerveOverProjection (j ⋙ G))))
      (Over.mk (pullback.snd pointedSpacesProjection c))
  exact ((congrArg PropOf hEq).mp hRestrict)

end
end HigherToposTheory
