module

import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import HigherToposTheory.Chapter1.SimplicialModelCriterion
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import all HigherToposTheory.Chapter1.DiagramModelPostcomposition
import Mathlib.AlgebraicTopology.ModelCategory.Opposite

open CategoryTheory CategoryTheory.Functor EnrichedCategory EnrichedOrdinaryCategory
open HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.EnrichedTensors

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe s a h

local instance mappingKanModel : ModelCategory SSet.{s} := kanQuillenModelCategory

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] (T : EnrichedTensors SSet.{s} A)

private def homParametrized : T.tensorBifunctor ⊣₂ eHomFunctor SSet.{s} A :=
  ParametrizedAdjunction.mk' T.tensorParameterAdjunction (by
    intro X Y i K Z g
    unfold tensorParameterAdjunction Adjunction.adjunctionOfEquivLeft
    simp only [Adjunction.mkOfHomEquiv_homEquiv]
    change T.homEquiv X K Z (T.coefficientMap i K ≫ g) =
      T.homEquiv Y K Z g ≫ eHomWhiskerRight SSet.{s} i Z
    simp only [homEquiv_apply, eHomWhiskerLeft_comp, Category.assoc, unit_coefficientMap_assoc,
      ← eHom_whisker_exchange])

private theorem fixedSourceHomQuillen (R : EnrichedCotensors SSet.{s} A) (hT : T.IsModelCompatible) (X : A) [IsCofibrant X] :
    IsQuillenAdjunction (T.tensorParameterAdjunction X) where
  map_cofibration _ _ j hj := by
    let (K : SSet.{s}) : (T.tensorBifunctor.flip.obj K).IsLeftAdjoint :=
      (R.tensorCotensorAdjunction T K).isLeftAdjoint
    let P := PushoutObjObj.ofIsInitialLeft T.tensorBifunctor (initial.to X) j initialIsInitial
    exact (hT (initial.to X) j P (mem_cofibrations _) hj).1
  map_trivialCofibration _ _ j hj := by
    let (K : SSet.{s}) : (T.tensorBifunctor.flip.obj K).IsLeftAdjoint :=
      (R.tensorCotensorAdjunction T K).isLeftAdjoint
    let P := PushoutObjObj.ofIsInitialLeft T.tensorBifunctor (initial.to X) j initialIsInitial
    have h := hT (initial.to X) j P (mem_cofibrations _) hj.1
    exact ⟨h.1, h.2 (.inr hj.2)⟩

/-- The original enriched Hom from a cofibrant object to a fibrant object
is Kan, independently of the object universe. -/
theorem nativeKanHom (R : EnrichedCotensors SSet.{s} A) (hT : T.IsModelCompatible)
    (X Y : A) [IsCofibrant X] [IsFibrant Y] : (X ⟶[SSet.{s}] Y).KanComplex := by
  let : (eCoyoneda SSet.{s} X).IsRightAdjoint := (T.tensorParameterAdjunction X).isRightAdjoint
  let F := eCoyoneda SSet.{s} X
  have hTerm := IsTerminal.isTerminalObj F (terminal A) terminalIsTerminal
  let : IsFibrant (F.obj (terminal A)) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) hTerm).2 inferInstance
  let : Fibration (F.map (terminal.from Y)) := (fibration_iff _).2
    ((fixedSourceHomQuillen T R hT X).map_fibration_right _ (mem_fibrations _))
  exact isFibrant_of_fibration (F.map (terminal.from Y))

/-- Postcomposition with a weak equivalence between original fibrant objects
is a geometric weak equivalence on the native Hom out of a cofibrant object. -/
theorem nativePostcompose_weakEquivalence (R : EnrichedCotensors SSet.{s} A) (hT : T.IsModelCompatible) (X : A) [IsCofibrant X]
    {Y Z : A} [IsFibrant Y] [IsFibrant Z] (e : Y ⟶ Z) [WeakEquivalence e] :
    simplicialGeometricWeakEquivalences (eHomWhiskerLeft SSet.{s} X e) :=
  (weakEquivalence_iff _).1 ((fixedSourceHomQuillen T R hT X).map_fibrant_weakEquivalence e)

private theorem fixedTargetHom_lifting (hT : T.IsModelCompatible) (Y : A) [IsFibrant Y]
    {P Q : A} (i : P ⟶ Q) {K L : SSet.{s}} (j : K ⟶ L)
    (hi : cofibrations A i) (hj : cofibrations SSet.{s} j)
    (hw : weakEquivalences A i ∨ weakEquivalences SSet.{s} j) :
    HasLiftingProperty j (eHomWhiskerRight SSet.{s} i Y) := by
  let (X : A) : (T.tensorBifunctor.obj X).IsLeftAdjoint := (T.tensorParameterAdjunction X).isLeftAdjoint
  let P₀ := PushoutObjObj.ofHasPushout T.tensorBifunctor i j
  let (X : A) : ((eHomFunctor SSet.{s} A).obj (op X)).IsRightAdjoint :=
    (T.tensorParameterAdjunction X).isRightAdjoint
  let Q₀ := PullbackObjObj.ofIsTerminal (eHomFunctor SSet.{s} A) i (terminal.from Y) terminalIsTerminal
  change HasLiftingProperty j Q₀.π
  exact ((homParametrized T).hasLiftingProperty_iff P₀ Q₀).1
    (hasLiftingProperty_of_wfs (W₁ := trivialCofibrations A) _ _
      ⟨(hT i j P₀ hi hj).1, (hT i j P₀ hi hj).2 hw⟩ (mem_fibrations _))

private theorem fixedTargetHomQuillen (R : EnrichedCotensors SSet.{s} A)
    (hT : T.IsModelCompatible) (Y : A) [IsFibrant Y] :
    IsQuillenAdjunction (R.cotensorParameterAdjunction Y) where
  map_cofibration _ _ j hj := by
    rw [← trivialFibrations_llp]
    intro P Q p hp
    apply ((R.cotensorParameterAdjunction Y).hasLiftingProperty_iff j p).2
    have hp' : trivialCofibrations A p.unop := by
      rwa [trivialFibrations_op] at hp
    exact fixedTargetHom_lifting T hT Y p.unop j hp'.1 hj (.inl hp'.2)
  map_trivialCofibration _ _ j hj := by
    rw [← fibrations_llp]
    intro P Q p hp
    apply ((R.cotensorParameterAdjunction Y).hasLiftingProperty_iff j p).2
    have hp' : cofibrations A p.unop := by rwa [fibrations_op] at hp
    exact fixedTargetHom_lifting T hT Y p.unop j hp' hj.1 (.inr hj.2)

/-- Precomposition with a weak equivalence between original cofibrant
objects is a geometric weak equivalence into the actual fibrant target. -/
theorem nativePrecompose_weakEquivalence (R : EnrichedCotensors SSet.{s} A)
    (hT : T.IsModelCompatible) (Y : A) [IsFibrant Y]
    {P Q : A} [IsCofibrant P] [IsCofibrant Q] (i : P ⟶ Q) [WeakEquivalence i] :
    simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{s} i Y) := by
  have opFibrant (X : A) [IsCofibrant X] : IsFibrant (op X) :=
    (isFibrant_iff_of_isTerminal (initial.to X).op initialIsInitial.op).2
      ((fibration_iff _).2 ((cofibration_iff (initial.to X)).1 inferInstance))
  let := opFibrant P
  let := opFibrant Q
  let : WeakEquivalence i.op := (weakEquivalence_iff _).2 ((weakEquivalence_iff i).1 inferInstance)
  exact (weakEquivalence_iff _).1 ((fixedTargetHomQuillen T R hT Y).map_fibrant_weakEquivalence i.op)

end

end HigherToposTheory.EnrichedTensors
