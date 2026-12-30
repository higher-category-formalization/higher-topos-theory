module

public import HigherToposTheory.Chapter3.MarkedStraighteningQuillenEquivalence
public import HigherToposTheory.Chapter3.MarkedPresheafChangeOfLabelQuillen
public import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
public import HigherToposTheory.Chapter3.LeftConeClassifierReduction
public import HigherToposTheory.Chapter1.QuillenAdjunctionMates
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter4.BifibrantDiagramNerves
public import HigherToposTheory.Chapter4.CatInfinityMarkedModel
public import Mathlib.CategoryTheory.Join.Basic
import HigherToposTheory.Chapter3.CartesianModelFibrationDistinction
import HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter3.OrdinaryOppositeMarkedPresheaf
import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.MarkedProjectiveColimitRecognition
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter4.OriginalModelSmallColimits
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter3.MarkedCartesianBaseChangeQuillen
import all HigherToposTheory.Chapter3.MarkedPresentability
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.WeakExponentialLimit.BifibrantRealization
import all HigherToposTheory.Chapter4.WeakExponentialLimit.InjectiveLimitReflection
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# Derived-functor comparison over a left cone (HTT Proposition 3.3.4.2)

[HTT Proposition 3.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=236)
(April 9, 2017, printed pp. 218–219), Part (b) of `(1) ⇔ (2)` over the left cone
`N(C)◁` of a small category `C`.

Given a commuting square of labels `ℭ[g] ≫ ψ = φ ≫ i` with `φ` and `ψ` geometric
equivalences, Theorem 3.2.0.1 (`exists_originalMarkedStraighteningQuillenEquivalence`)
gives a square of homotopy categories whose vertical arrows `R Un⁺_ψ` and `R Un⁺_φ`
are equivalences of categories. Consequently, for any projectively fibrant marked
simplicial presheaf diagram `F`, the derived counit of `(extend i ⊣ restrict i)` at
`F` is an isomorphism in the homotopy category if and only if the derived counit of
`(Over.map g♯ ⊣ Over.pullback g♯)` at `Un⁺_ψ(F)` is an isomorphism — i.e., if and
only if the point-set counit `(Un⁺_ψ(F) ×_S T) ⟶ Un⁺_ψ(F)` is a Cartesian
equivalence over `S`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
  HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Abstract derived-functor comparison square via Theorem 3.2.0.1 -/

section AdjunctionSquare

private theorem isIso_counit_iff_of_rightIso
    {A B : Type*} [Category A] [Category B]
    {LA LB : A ⥤ B} {RA RB : B ⥤ A}
    (adjA : LA ⊣ RA) (adjB : LB ⊣ RB) (e : RA ≅ RB) (X : B) :
    IsIso (adjA.counit.app X) ↔ IsIso (adjB.counit.app X) := by
  let β : LB ≅ LA := (conjugateIsoEquiv adjA adjB).symm e
  have hβ : conjugateEquiv adjA adjB β.hom = e.hom := by
    change ((conjugateIsoEquiv adjA adjB) ((conjugateIsoEquiv adjA adjB).symm e)).hom = e.hom
    rw [Equiv.apply_symm_apply]
  have hhom : ∀ (Z : A) (f : LA.obj Z ⟶ X),
      adjB.homEquiv Z X (β.hom.app Z ≫ f) = adjA.homEquiv Z X f ≫ e.hom.app X := by
    intro Z f
    rw [adjB.homEquiv_unit, adjA.homEquiv_unit, Functor.map_comp, ← Category.assoc]
    have hu := unit_conjugateEquiv adjA adjB β.hom Z
    rw [hβ] at hu
    have hnat := e.hom.naturality f
    change RA.map f ≫ e.hom.app X = e.hom.app (LA.obj Z) ≫ RB.map f at hnat
    rw [Category.assoc (adjA.unit.app Z), hnat, ← Category.assoc, hu, Category.assoc]
  let f : LB.obj (RB.obj X) ⟶ X :=
    β.hom.app (RB.obj X) ≫ LA.map (e.inv.app X) ≫ adjA.counit.app X
  have hcA : adjA.homEquiv (RA.obj X) X (adjA.counit.app X) = 𝟙 (RA.obj X) := by
    rw [adjA.homEquiv_unit]
    exact adjA.right_triangle_components X
  have hcB : adjB.homEquiv (RB.obj X) X (adjB.counit.app X) = 𝟙 (RB.obj X) := by
    rw [adjB.homEquiv_unit]
    exact adjB.right_triangle_components X
  have hf : adjB.homEquiv (RB.obj X) X f = 𝟙 (RB.obj X) := by
    rw [hhom, adjA.homEquiv_naturality_left, hcA, Category.comp_id, Iso.inv_hom_id_app]
  have hceq : adjB.counit.app X = f := by
    apply (adjB.homEquiv (RB.obj X) X).injective
    rw [hf, hcB]
  rw [hceq]
  dsimp only [f]
  rw [isIso_comp_left_iff, isIso_comp_left_iff]

/-- In a commutative square of adjunctions whose vertical right adjoints are
equivalences of categories, invertibility of the top counit at `X` is equivalent
to invertibility of the bottom counit at `E₂(X)`. -/
theorem isIso_counit_iff_of_adjunctionSquare
    {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} (adj₁ : L₁ ⊣ R₁)
    {L₂ : C ⥤ D} {R₂ : D ⥤ C} (adj₂ : L₂ ⊣ R₂)
    {E₁ : A ⥤ C} {E₂ : B ⥤ D} [E₁.IsEquivalence] [E₂.IsEquivalence]
    (α : E₂ ⋙ R₂ ≅ R₁ ⋙ E₁) (X : B) :
    IsIso (adj₁.counit.app X) ↔ IsIso (adj₂.counit.app (E₂.obj X)) := by
  let e₁ := E₁.asEquivalence
  let e₂ := E₂.asEquivalence
  let adjLeft : L₂ ⋙ e₂.inverse ⊣ E₂ ⋙ R₂ :=
    adj₂.comp e₂.symm.toAdjunction
  let adjRight : e₁.inverse ⋙ L₁ ⊣ R₁ ⋙ E₁ :=
    e₁.symm.toAdjunction.comp adj₁
  have h1 : IsIso (adjRight.counit.app X) ↔ IsIso (adj₁.counit.app X) := by
    have hcomp : adjRight.counit.app X =
        L₁.map (e₁.symm.toAdjunction.counit.app (R₁.obj X)) ≫ adj₁.counit.app X :=
      Adjunction.comp_counit_app _ _ X
    rw [hcomp]
    exact isIso_comp_left_iff _ _
  have h2 : IsIso (adjLeft.counit.app X) ↔ IsIso (adj₂.counit.app (E₂.obj X)) := by
    have hcomp : adjLeft.counit.app X =
        e₂.inverse.map (adj₂.counit.app (E₂.obj X)) ≫ e₂.symm.toAdjunction.counit.app X :=
      Adjunction.comp_counit_app _ _ X
    rw [hcomp, isIso_comp_right_iff]
    exact ⟨fun _ ↦ isIso_of_reflects_iso _ e₂.inverse, fun _ ↦ e₂.inverse.map_isIso _⟩
  exact h1.symm.trans ((isIso_counit_iff_of_rightIso adjRight adjLeft α.symm X).trans h2)

end AdjunctionSquare

section QuillenDerivedComp

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private theorem isRightDerivedFunctor_comp_rightDerived
    {C D E : Type*} [Category C] [Category D] [Category E]
    [ModelCategory C] [ModelCategory D] [ModelCategory E]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {adj₁ : L₁ ⊣ R₁} (h₁ : IsQuillenAdjunction adj₁)
    {L₂ : D ⥤ E} {R₂ : E ⥤ D} {adj₂ : L₂ ⊣ R₂} (h₂ : IsQuillenAdjunction adj₂) :
    (h₂.rightDerived ⋙ h₁.rightDerived).IsRightDerivedFunctor
      (Functor.whiskerLeft R₂ h₁.rightComparison ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight h₂.rightComparison h₁.rightDerived)
      (weakEquivalences E) := by
  have hFib : ∀ (Y : E) [IsFibrant Y], IsFibrant (R₂.obj Y) := by
    intro Y _
    have htriv : ∀ ⦃A B : D⦄ (i : A ⟶ B), trivialCofibrations D i →
        HasLiftingProperty i (R₂.map (terminal.from Y)) := by
      intro A B i hi
      exact (adj₂.hasLiftingProperty_iff i (terminal.from Y)).1
        (hasLiftingProperty_of_wfs _ _ (h₂.map_trivialCofibration i hi) (mem_fibrations _))
    let := adj₂.isRightAdjoint
    have ht : IsTerminal (R₂.obj (⊤_ E)) := terminalIsTerminal.isTerminalObj R₂
    exact (isFibrant_iff_of_isTerminal (R₂.map (terminal.from Y)) ht).2
      ((fibration_iff _).2 (by rw [← trivialCofibrations_rlp]; exact htriv))
  have hD : (FibrantObject.localizerMorphism E).Derives ((R₂ ⋙ R₁) ⋙ Q[C]) := by
    intro X Y f hf
    change IsIso ((Q[C]).map (R₁.map (R₂.map f.hom)))
    have : WeakEquivalence f.hom := (weakEquivalence_iff f.hom).2 hf
    have : IsFibrant (R₂.obj X.obj) := hFib X.obj
    have : IsFibrant (R₂.obj Y.obj) := hFib Y.obj
    have : WeakEquivalence (R₂.map f.hom) := h₂.map_fibrant_weakEquivalence f.hom
    have : WeakEquivalence (R₁.map (R₂.map f.hom)) := h₁.map_fibrant_weakEquivalence (R₂.map f.hom)
    exact (weakEquivalence_iff_localization_isIso _).1 inferInstance
  exact hD.isRightDerivedFunctor_of_isIso _ (by
    intro Y
    have : IsFibrant (R₂.obj Y.obj) := hFib Y.obj
    change IsIso (h₁.rightComparison.app (R₂.obj Y.obj) ≫
      𝟙 _ ≫ h₁.rightDerived.map (h₂.rightComparison.app Y.obj))
    rw [Category.id_comp]
    infer_instance)

/-- A natural isomorphism between two composites of right Quillen functors
induces a natural isomorphism between the composites of their total right
derived functors. -/
def rightDerivedCompIso
    {C₁ C₂ D₁ D₂ : Type*} [Category C₁] [Category C₂] [Category D₁] [Category D₂]
    [ModelCategory C₁] [ModelCategory C₂] [ModelCategory D₁] [ModelCategory D₂]
    {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁} {adj₁ : L₁ ⊣ R₁} (h₁ : IsQuillenAdjunction adj₁)
    {L₂ : D₁ ⥤ D₂} {R₂ : D₂ ⥤ D₁} {adj₂ : L₂ ⊣ R₂} (h₂ : IsQuillenAdjunction adj₂)
    {L₃ : C₁ ⥤ C₂} {R₃ : C₂ ⥤ C₁} {adj₃ : L₃ ⊣ R₃} (h₃ : IsQuillenAdjunction adj₃)
    {L₄ : C₂ ⥤ D₂} {R₄ : D₂ ⥤ C₂} {adj₄ : L₄ ⊣ R₄} (h₄ : IsQuillenAdjunction adj₄)
    (e : R₂ ⋙ R₁ ≅ R₄ ⋙ R₃) :
    h₂.rightDerived ⋙ h₁.rightDerived ≅ h₄.rightDerived ⋙ h₃.rightDerived := by
  let α₁ : (R₂ ⋙ R₁) ⋙ Q[C₁] ⟶ Q[D₂] ⋙ (h₂.rightDerived ⋙ h₁.rightDerived) :=
    Functor.whiskerLeft R₂ h₁.rightComparison ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight h₂.rightComparison h₁.rightDerived
  let α₂ : (R₄ ⋙ R₃) ⋙ Q[C₁] ⟶ Q[D₂] ⋙ (h₄.rightDerived ⋙ h₃.rightDerived) :=
    Functor.whiskerLeft R₄ h₃.rightComparison ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight h₄.rightComparison h₃.rightDerived
  letI := isRightDerivedFunctor_comp_rightDerived h₁ h₂
  letI := isRightDerivedFunctor_comp_rightDerived h₃ h₄
  let α₂' : (R₂ ⋙ R₁) ⋙ Q[C₁] ⟶ Q[D₂] ⋙ (h₄.rightDerived ⋙ h₃.rightDerived) :=
    Functor.whiskerRight e.hom Q[C₁] ≫ α₂
  have hD : (FibrantObject.localizerMorphism D₂).Derives ((R₂ ⋙ R₁) ⋙ Q[C₁]) := by
    intro X Y f hf
    have : IsIso ((Q[C₁]).map ((R₂ ⋙ R₁).map f.hom)) := by
      have hfib : ∀ (Z : D₂) [IsFibrant Z], IsFibrant (R₂.obj Z) := by
        intro Z _
        let := adj₂.isRightAdjoint
        have ht : IsTerminal (R₂.obj (⊤_ D₂)) := terminalIsTerminal.isTerminalObj R₂
        exact (isFibrant_iff_of_isTerminal (R₂.map (terminal.from Z)) ht).2
          ((fibration_iff _).2 (by
            rw [← trivialCofibrations_rlp]
            intro A B i hi
            exact (adj₂.hasLiftingProperty_iff i (terminal.from Z)).1
              (hasLiftingProperty_of_wfs _ _ (h₂.map_trivialCofibration i hi) (mem_fibrations _))))
      have : WeakEquivalence f.hom := (weakEquivalence_iff f.hom).2 hf
      have : IsFibrant (R₂.obj X.obj) := hfib X.obj
      have : IsFibrant (R₂.obj Y.obj) := hfib Y.obj
      have : WeakEquivalence (R₂.map f.hom) := h₂.map_fibrant_weakEquivalence f.hom
      have : WeakEquivalence (R₁.map (R₂.map f.hom)) := h₁.map_fibrant_weakEquivalence _
      exact (weakEquivalence_iff_localization_isIso ((R₂ ⋙ R₁).map f.hom)).1
        (by change WeakEquivalence (R₁.map (R₂.map f.hom)); infer_instance)
    exact this
  letI : (h₄.rightDerived ⋙ h₃.rightDerived).IsRightDerivedFunctor α₂' (weakEquivalences D₂) :=
    hD.isRightDerivedFunctor_of_isIso _ (by
      intro Y
      have hfib : IsFibrant (R₄.obj Y.obj) := by
        let := adj₄.isRightAdjoint
        have ht : IsTerminal (R₄.obj (⊤_ D₂)) := terminalIsTerminal.isTerminalObj R₄
        exact (isFibrant_iff_of_isTerminal (R₄.map (terminal.from Y.obj)) ht).2
          ((fibration_iff _).2 (by
            rw [← trivialCofibrations_rlp]
            intro A B i hi
            exact (adj₄.hasLiftingProperty_iff i (terminal.from Y.obj)).1
              (hasLiftingProperty_of_wfs _ _ (h₄.map_trivialCofibration i hi) (mem_fibrations _))))
      change IsIso ((Q[C₁]).map (e.hom.app Y.obj) ≫
        (h₃.rightComparison.app (R₄.obj Y.obj) ≫
          𝟙 _ ≫ h₃.rightDerived.map (h₄.rightComparison.app Y.obj)))
      rw [Category.id_comp]
      infer_instance)
  exact Functor.rightDerivedUnique _ _ α₁ α₂' (weakEquivalences D₂)

/-- For a Quillen adjunction `L ⊣ R`, a fibrant object `Y`, and a cofibrant
replacement `q : Q ⟶ R(Y)`, the derived counit at `Y` is an isomorphism in the
homotopy category if and only if the adjoint transpose `L(Q) ⟶ Y` is a weak
equivalence. -/
theorem isIso_derivedCounit_iff_weakEquivalence_transpose
    {C D : Type*} [Category C] [Category D] [ModelCategory C] [ModelCategory D]
    {L : C ⥤ D} {R : D ⥤ C} {adj : L ⊣ R} (h : IsQuillenAdjunction adj)
    {Q : C} [IsCofibrant Q] {Y : D} [IsFibrant Y]
    (q : Q ⟶ R.obj Y) [WeakEquivalence q] :
    IsIso (h.derivedAdjunction.counit.app ((Q[D]).obj Y)) ↔
      WeakEquivalence ((adj.homEquiv Q Y).symm q) := by
  let a : L.obj Q ⟶ Y := (adj.homEquiv Q Y).symm q
  have hcomp := h.derived_homEquiv a
  rw [Equiv.apply_symm_apply] at hcomp
  have hfac : h.leftComparison.app Q ≫ (Q[D]).map a =
      h.leftDerived.map ((Q[C]).map q ≫ h.rightComparison.app Y) ≫
        h.derivedAdjunction.counit.app ((Q[D]).obj Y) := by
    have he := congrArg (h.derivedAdjunction.homEquiv ((Q[C]).obj Q) ((Q[D]).obj Y)).symm hcomp
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit] at he
    exact he
  have : IsIso ((Q[C]).map q) := (weakEquivalence_iff_localization_isIso q).1 inferInstance
  have : IsIso (h.leftDerived.map ((Q[C]).map q ≫ h.rightComparison.app Y)) := inferInstance
  rw [weakEquivalence_iff_localization_isIso a, ← isIso_comp_left_iff (h.leftComparison.app Q),
    hfac, isIso_comp_left_iff]

/-- In a commutative square of Quillen adjunctions where the vertical
adjunctions are Quillen equivalences, for any fibrant `F` and cofibrant
replacement `q : Q ⟶ R₁(F)` in the top right category, the adjoint transpose
`L₁(Q) ⟶ F` is a weak equivalence if and only if for any cofibrant replacement
`q' : Q' ⟶ R₂(E₂(F))` the bottom adjoint transpose `L₂(Q') ⟶ E₂(F)` is a weak
equivalence. -/
theorem weakEquivalence_transpose_iff_of_quillenSquare
    {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    [ModelCategory A] [ModelCategory B] [ModelCategory C] [ModelCategory D]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {adj₁ : L₁ ⊣ R₁} (h₁ : IsQuillenAdjunction adj₁)
    {L₂ : C ⥤ D} {R₂ : D ⥤ C} {adj₂ : L₂ ⊣ R₂} (h₂ : IsQuillenAdjunction adj₂)
    {FL₁ : C ⥤ A} {FR₁ : A ⥤ C} {adjE₁ : FL₁ ⊣ FR₁} (hE₁ : IsQuillenAdjunction adjE₁)
    {FL₂ : D ⥤ B} {FR₂ : B ⥤ D} {adjE₂ : FL₂ ⊣ FR₂} (hE₂ : IsQuillenAdjunction adjE₂)
    [hE₁.leftDerived.IsEquivalence] [hE₂.leftDerived.IsEquivalence]
    (e : FR₂ ⋙ R₂ ≅ R₁ ⋙ FR₁)
    {F : B} [IsFibrant F]
    {Q : A} [IsCofibrant Q] (q : Q ⟶ R₁.obj F) [WeakEquivalence q]
    {Q' : C} [IsCofibrant Q'] (q' : Q' ⟶ R₂.obj (FR₂.obj F)) [WeakEquivalence q'] :
    WeakEquivalence ((adj₁.homEquiv Q F).symm q) ↔
      WeakEquivalence ((adj₂.homEquiv Q' (FR₂.obj F)).symm q') := by
  have : hE₁.rightDerived.IsEquivalence := hE₁.left_isEquivalence_iff_right.1 inferInstance
  have : hE₂.rightDerived.IsEquivalence := hE₂.left_isEquivalence_iff_right.1 inferInstance
  have hFibFR₂ : IsFibrant (FR₂.obj F) := by
    let := adjE₂.isRightAdjoint
    have ht : IsTerminal (FR₂.obj (⊤_ B)) := terminalIsTerminal.isTerminalObj FR₂
    exact (isFibrant_iff_of_isTerminal (FR₂.map (terminal.from F)) ht).2
      ((fibration_iff _).2 (by
        rw [← trivialCofibrations_rlp]
        intro X Y i hi
        exact (adjE₂.hasLiftingProperty_iff i (terminal.from F)).1
          (hasLiftingProperty_of_wfs _ _ (hE₂.map_trivialCofibration i hi) (mem_fibrations _))))
  rw [← isIso_derivedCounit_iff_weakEquivalence_transpose h₁ q,
    ← isIso_derivedCounit_iff_weakEquivalence_transpose h₂ q']
  let α : hE₂.rightDerived ⋙ h₂.rightDerived ≅ h₁.rightDerived ⋙ hE₁.rightDerived :=
    rightDerivedCompIso h₂ hE₂ hE₁ h₁ e
  have hsq := isIso_counit_iff_of_adjunctionSquare h₁.derivedAdjunction h₂.derivedAdjunction α
    ((Q[B]).obj F)
  refine hsq.trans ?_
  have hiso : (Q[D]).obj (FR₂.obj F) ≅ hE₂.rightDerived.obj ((Q[B]).obj F) :=
    asIso (hE₂.rightComparison.app F)
  exact (NatTrans.isIso_app_iff_of_iso h₂.derivedAdjunction.counit hiso).symm

end QuillenDerivedComp

section StraighteningComparison

open MarkedSSet MarkedSimplicialPresheafDiagram

private theorem isCofibrant_markedSlice {S : SSet.{u}}
    [ModelCategory (MarkedSSetOver S)]
    (hC : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (X : MarkedSSetOver S) : IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff, hC]
  apply (cofibrations_iff _).2
  let : PreservesColimits MarkedSSet.forget.{u} :=
    MarkedSSet.sharpAdjunction.leftAdjoint_preservesColimits
  let F : MarkedSSetOver S ⥤ SSet.{u} := Over.forget _ ⋙ MarkedSSet.forget
  change Mono (F.map (initial.to X))
  have h : F.map (initial.to X) = (PreservesInitial.iso F).hom ≫ initial.to (F.obj X) :=
    (isColimitOfHasInitialOfPreservesColimit F).hom_ext _ _
  rw [h]
  infer_instance

/-- **Derived-functor comparison via HTT Theorem 3.2.0.1.**
Let `g : T ⟶ S` be a map of simplicial sets, `i : B ⟶ D` a functor of small
simplicial categories, and `φ : ℭ[T] ⟶ B`, `ψ : ℭ[S] ⟶ D` geometric
equivalences fitting into a commuting square `ℭ[g] ≫ ψ = φ ≫ i`.
For any projectively fibrant `F : MarkedSimplicialPresheafDiagram D` and any
projectively cofibrant replacement `q : Q ⟶ (restrict i).obj F`, the adjoint
transpose `(extend i).obj Q ⟶ F` is a projective weak equivalence if and only
if the base-change counit `(Un⁺_ψ(F) ×_S T) ⟶ Un⁺_ψ(F)` is a Cartesian
equivalence over `S`. -/
theorem projectiveWeakEquivalences_extendTranspose_iff_isCartesianEquivalence_unstraighteningCounit
    {T S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
    (g : T ⟶ S) (i : B ⟶ D)
    (φ : coherentRealization.obj T ⟶ B) (ψ : coherentRealization.obj S ⟶ D)
    (hφ : SimplicialFunctor.IsGeometricEquivalence φ)
    (hψ : SimplicialFunctor.IsGeometricEquivalence ψ)
    (hcomm : coherentRealization.map g ≫ ψ = φ ≫ i)
    (F : MarkedSimplicialPresheafDiagram D)
    (hF : ∀ d : D, (F.value d).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ (F.value d).obj,
        e ∈ (F.value d).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct)
    (Q : MarkedSimplicialPresheafDiagram B)
    (hQ : ∀ {I₀ : MarkedSimplicialPresheafDiagram B} (hI₀ : IsInitial I₀),
      MarkedSimplicialPresheafDiagram.projectiveCofibrations B (hI₀.to Q))
    (q : Q ⟶ (restrict i).obj F) (hq : projectiveWeakEquivalences B q) :
    projectiveWeakEquivalences D (((extendAdjunction i).homEquiv Q F).symm q) ↔
      IsCartesianEquivalence
        ((Over.mapPullbackAdj (MarkedSSet.sharp.map g)).counit.app
          ((coherentMarkedUnstraighteningFunctor ψ).obj F)) := by
  obtain ⟨slice, projective, quillen, hSC, hSW, _, hPC, hPW, hPF, _, hQE⟩ :=
    exists_originalMarkedStraighteningQuillenEquivalence.{u}
  let : ModelCategory (MarkedSSetOver T) := slice T
  let : ModelCategory (MarkedSSetOver S) := slice S
  let : ModelCategory (MarkedSimplicialPresheafDiagram B) := projective B
  let : ModelCategory (MarkedSimplicialPresheafDiagram D) := projective D
  let : (quillen T B φ).leftDerived.IsEquivalence := hQE T B φ hφ
  let : (quillen S D ψ).leftDerived.IsEquivalence := hQE S D ψ hψ
  have hBase : IsQuillenAdjunction (Over.mapPullbackAdj (MarkedSSet.sharp.map g)) :=
    markedCartesianBaseChange_isQuillenAdjunction g (hSC T) (hSC S) (hSW T) (hSW S)
  have hExt : IsQuillenAdjunction (extendAdjunction i) :=
    markedExtension_isQuillenAdjunction i (hPC B) (hPC D) (hPF B) (hPF D)
  have hFibrant : IsFibrant F := by
    obtain ⟨MA, _, _, hAF, hAFib, _⟩ := exists_absoluteMarkedModelCategory.{u}
    rw [isFibrant_iff, fibration_iff, hPF D]
    intro d
    let : ModelCategory MarkedSSet.{u} := MA
    have hfd : IsFibrant (F.value d) := (hAFib (F.value d)).2 (hF d)
    have ht : IsTerminal ((evaluate d).obj (⊤_ (MarkedSimplicialPresheafDiagram D))) := by
      let : (evaluate d).IsRightAdjoint := (freeMarkedEvaluationAdjunction d).isRightAdjoint
      exact terminalIsTerminal.isTerminalObj (evaluate d)
    have hfib : fibrations MarkedSSet.{u} (component (terminal.from F) d) :=
      (fibration_iff _).1 ((isFibrant_iff_of_isTerminal (component (terminal.from F) d) ht).1 hfd)
    rw [hAF, inf_comm] at hfib
    exact hfib
  have hQCof : IsCofibrant Q :=
    (isCofibrant_iff _).2 ((cofibration_iff _).2 (hPC B ▸ hQ initialIsInitial))
  have hqWeak : WeakEquivalence q :=
    (weakEquivalence_iff _).2 (hPW B ▸ hq)
  let Xbar := (coherentMarkedUnstraighteningFunctor ψ).obj F
  have hPullCof : IsCofibrant ((Over.pullback (MarkedSSet.sharp.map g)).obj Xbar) :=
    isCofibrant_markedSlice (hSC T) _
  have hcmp := weakEquivalence_transpose_iff_of_quillenSquare
    hExt hBase (quillen T B φ) (quillen S D ψ)
    (coherentMarkedUnstraighteningPullbackIso g i φ ψ hcomm)
    q (𝟙 ((Over.pullback (MarkedSSet.sharp.map g)).obj Xbar))
  have hcounit : ((Over.mapPullbackAdj (MarkedSSet.sharp.map g)).homEquiv _ Xbar).symm (𝟙 _) =
      (Over.mapPullbackAdj (MarkedSSet.sharp.map g)).counit.app Xbar := by
    rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hcounit, weakEquivalence_iff, weakEquivalence_iff, hPW D, hSW S] at hcmp
  exact hcmp

end StraighteningComparison

/-! ### Section 2: Discrete marked presheaves and the left-cone colimit extension -/

section DiscreteMarkedPresheaves

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.EnrichedCategory CartesianMonoidalCategory MonoidalCategory
  MarkedSSet MarkedSimplicialPresheafDiagram

variable {C : Type u} [SmallCategory C]

abbrev discreteCat (C : Type u) [SmallCategory C] : SmallSimplicialCategory.{u} :=
  discreteSimplicialCategory (Cat.of C)

@[expose] def discretePresheafAction (F : Cᵒᵖ ⥤ SSet.{u}) (x y : discreteCat C) :
    (x ⟶[SSet.{u}] y) ⊗ F.obj (op y) ⟶ F.obj (op x) where
  app d := ↾fun p ↦ (F.map (show (show C from x) ⟶ (show C from y) from p.1).op).app d p.2
  naturality d e α := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, z⟩
    have hf := discreteSimplicialHom_restrict (C := Cat.of C) (x := x) (y := y) α f
    change (F.map (show (show C from x) ⟶ (show C from y) from
      (x ⟶[SSet.{u}] y).map α f).op).app e _ = _
    rw [hf]
    exact ConcreteCategory.congr_hom ((F.map (show (show C from x) ⟶ (show C from y) from f).op).naturality α) z

@[expose] def discreteSimplicialPresheaf (F : Cᵒᵖ ⥤ SSet.{u}) :
    SimplicialPresheaf (discreteCat C) :=
  SimplicialPresheaf.ofAction (fun c ↦ F.obj (op c)) (discretePresheafAction F) (fun x ↦ by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id (op x)) d) z) (fun x y z ↦ by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨f, g, t⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (F.map_comp (show (show C from y) ⟶ (show C from z) from g).op
        (show (show C from x) ⟶ (show C from y) from f).op) d) t)

private theorem discreteSimplicialPresheaf_action (F : Cᵒᵖ ⥤ SSet.{u}) (x y : discreteCat C) :
    (discreteSimplicialPresheaf F).action x y = discretePresheafAction F x y :=
  SimplicialPresheaf.ofAction_action _ _ _ _ x y

private theorem discreteSimplicialPresheaf_translate (F : Cᵒᵖ ⥤ SSet.{u}) {x y : discreteCat C}
    {n : ℕ} (g : (Δ[n] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) (e : (Δ[n] : SSet.{u}) ⟶ F.obj (op y)) :
    (discreteSimplicialPresheaf F).translateSimplex g e =
      e ≫ F.map (show (show C from x) ⟶ (show C from y) from SSet.yonedaEquiv g).op := by
  rw [SimplicialPresheaf.translateSimplex_eq, discreteSimplicialPresheaf_action]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro v
  change (F.map (show (show C from x) ⟶ (show C from y) from g.app d v).op).app d (e.app d v) = _
  rw [RelativeNerve.discreteHomSimplex_app]
  rfl

/-- Enrich an ordinary contravariant marked diagram `F : Cᵒᵖ ⥤ MarkedSSet` into
a `MarkedSimplicialPresheafDiagram` on the discrete simplicial category `C`. -/
@[expose] def discreteMarkedPresheaf (F : Cᵒᵖ ⥤ MarkedSSet.{u}) :
    MarkedSimplicialPresheafDiagram (discreteCat C) where
  diagram := ⟨discreteSimplicialPresheaf (F ⋙ MarkedSSet.forget)⟩
  marked x := (F.obj (op x)).marked
  const_mem x := (F.obj (op x)).const_mem
  action_mem {x y} g {e} he := by
    change (discreteSimplicialPresheaf (F ⋙ MarkedSSet.forget)).translateSimplex g e ∈ _
    rw [discreteSimplicialPresheaf_translate (F ⋙ MarkedSSet.forget)]
    exact (F.map (show (show C from x) ⟶ (show C from y) from SSet.yonedaEquiv g).op).map_mem he

private def discretePresheafMap {F G : Cᵒᵖ ⥤ SSet.{u}} (η : F ⟶ G) :
    (discreteSimplicialPresheaf F).Transformation (discreteSimplicialPresheaf G) :=
  SimplicialPresheaf.Transformation.ofAction
    (P := discreteSimplicialPresheaf F)
    (Q := discreteSimplicialPresheaf G)
    (fun x ↦ η.app (op (show C from x)))
    (fun x y ↦ by
      rw [discreteSimplicialPresheaf_action, discreteSimplicialPresheaf_action]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨f, z⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (η.naturality (show (show C from x) ⟶ (show C from y) from f).op) d) z)

private theorem discretePresheafMap_component {F G : Cᵒᵖ ⥤ SSet.{u}}
    (η : F ⟶ G) (x : discreteCat C) :
    (discretePresheafMap η).mapValue x = η.app (op (show C from x)) :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

/-- The morphism of enriched marked presheaves induced by a natural transformation
of ordinary contravariant marked diagrams. -/
def discreteMarkedPresheafMap {F G : Cᵒᵖ ⥤ MarkedSSet.{u}} (η : F ⟶ G) :
    discreteMarkedPresheaf F ⟶ discreteMarkedPresheaf G where
  hom := discretePresheafMap (Functor.whiskerRight η MarkedSSet.forget)
  map_mem x {e} he := by
    change e ≫ (discretePresheafMap (Functor.whiskerRight η MarkedSSet.forget)).mapValue x ∈
      (G.obj (op (show C from x))).marked
    rw [discretePresheafMap_component]
    exact (η.app (op (show C from x))).map_mem he

/-- The functor viewing contravariant marked diagrams `Cᵒᵖ ⥤ MarkedSSet` as
enriched marked presheaves on the discrete simplicial category `C`. -/
@[expose] def discreteMarkedPresheafFunctor (C : Type u) [SmallCategory C] :
    (Cᵒᵖ ⥤ MarkedSSet.{u}) ⥤ MarkedSimplicialPresheafDiagram (discreteCat C) where
  obj := discreteMarkedPresheaf
  map := discreteMarkedPresheafMap
  map_id F := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext; intro x
    change (discretePresheafMap (Functor.whiskerRight (𝟙 F) MarkedSSet.forget)).mapValue x =
      SimplicialPresheafDiagram.component (𝟙 (discreteMarkedPresheaf F).diagram) x
    rw [discretePresheafMap_component, SimplicialPresheafDiagram.component_id]
    rfl
  map_comp {F G H} η θ := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext; intro x
    change (discretePresheafMap (Functor.whiskerRight (η ≫ θ) MarkedSSet.forget)).mapValue x =
      SimplicialPresheafDiagram.component ((discreteMarkedPresheafMap η).hom ≫
        (discreteMarkedPresheafMap θ).hom) x
    rw [discretePresheafMap_component, SimplicialPresheafDiagram.component_comp]
    change _ = (discretePresheafMap (Functor.whiskerRight η MarkedSSet.forget)).mapValue x ≫
      (discretePresheafMap (Functor.whiskerRight θ MarkedSSet.forget)).mapValue x
    rw [discretePresheafMap_component, discretePresheafMap_component]
    rfl

@[simp]
theorem component_discreteMarkedPresheafFunctor_map {F G : Cᵒᵖ ⥤ MarkedSSet.{u}}
    (η : F ⟶ G) (c : C) :
    component ((discreteMarkedPresheafFunctor C).map η) c = η.app (op c) := by
  apply MarkedSSet.hom_ext
  rw [component_hom]
  exact discretePresheafMap_component (Functor.whiskerRight η MarkedSSet.forget) c

private def discreteArrowAction (D : MarkedSimplicialPresheafDiagram (discreteCat C))
    {x y : C} (f : x ⟶ y) : D.value y ⟶ D.value x :=
  lift ((MarkedSSet.sharpHomEquiv (D.value y) _).symm
      (SSet.const (show (@EnrichedCategory.Hom SSet.{u} _ _ (discreteCat C) _ x y) _⦋0⦌ from f)))
    (𝟙 _) ≫ D.action x y

private theorem discreteArrowAction_app (D : MarkedSimplicialPresheafDiagram (discreteCat C))
    {x y : C} (f : x ⟶ y) (d : SimplexCategoryᵒᵖ) (z : (D.value y).obj.obj d) :
    (discreteArrowAction D f).hom.app d z =
      (D.diagram.presheaf.action x y).app d ⟨f, z⟩ := by
  change (D.diagram.presheaf.action x y).app d ⟨_, z⟩ = _
  congr 2
  exact discreteSimplicialHom_restrict (C := Cat.of C) (x := x) (y := y) _ f

/-- The ordinary contravariant marked diagram underlying a marked simplicial
presheaf on a discrete simplicial category. -/
@[expose] def ordinaryOfDiscreteMarkedPresheaf (D : MarkedSimplicialPresheafDiagram (discreteCat C)) :
    Cᵒᵖ ⥤ MarkedSSet.{u} where
  obj c := D.value c.unop
  map {a b} f :=
    lift ((MarkedSSet.sharpHomEquiv (D.value a.unop) _).symm
        (SSet.const (show (@EnrichedCategory.Hom SSet.{u} _ _ (discreteCat C) _ b.unop a.unop) _⦋0⦌ from f.unop)))
      (𝟙 _) ≫ D.action b.unop a.unop
  map_id a := by
    apply MarkedSSet.hom_ext; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    exact (discreteArrowAction_app D (𝟙 a.unop) d z).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (D.diagram.presheaf.action_id a.unop) d) z)
  map_comp {a b c} f g := by
    apply MarkedSSet.hom_ext; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    refine (discreteArrowAction_app D (g.unop ≫ f.unop) d z).trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (D.diagram.presheaf.action_comp c.unop b.unop a.unop) d)
        ⟨g.unop, f.unop, z⟩).trans ?_)
    refine Eq.trans ?_ (discreteArrowAction_app D g.unop d _).symm
    exact congrArg (fun t ↦ (D.diagram.presheaf.action c.unop b.unop).app d ⟨g.unop, t⟩)
      (discreteArrowAction_app D f.unop d z).symm

private def discreteOrdinaryHom (D : MarkedSimplicialPresheafDiagram (discreteCat C)) :
    (discreteSimplicialPresheaf (ordinaryOfDiscreteMarkedPresheaf D ⋙ MarkedSSet.forget)).Transformation
      D.diagram.presheaf :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ 𝟙 (D.value x).obj) (fun x y ↦ by
    rw [discreteSimplicialPresheaf_action]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨f, z⟩
    exact discreteArrowAction_app D f d z)

private def discreteOrdinaryInv (D : MarkedSimplicialPresheafDiagram (discreteCat C)) :
    D.diagram.presheaf.Transformation
      (discreteSimplicialPresheaf (ordinaryOfDiscreteMarkedPresheaf D ⋙ MarkedSSet.forget)) :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ 𝟙 (D.value x).obj) (fun x y ↦ by
    rw [discreteSimplicialPresheaf_action]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨f, z⟩
    exact (discreteArrowAction_app D f d z).symm)

private theorem discreteOrdinaryHom_component
    (D : MarkedSimplicialPresheafDiagram (discreteCat C)) (x : discreteCat C) :
    (discreteOrdinaryHom D).mapValue x = 𝟙 (D.value x).obj :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private theorem discreteOrdinaryInv_component
    (D : MarkedSimplicialPresheafDiagram (discreteCat C)) (x : discreteCat C) :
    (discreteOrdinaryInv D).mapValue x = 𝟙 (D.value x).obj :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private def discreteOrdinaryIso (D : MarkedSimplicialPresheafDiagram (discreteCat C)) :
    discreteMarkedPresheaf (ordinaryOfDiscreteMarkedPresheaf D) ≅ D where
  hom :=
    { hom := discreteOrdinaryHom D
      map_mem := fun x e he ↦ by
        change e ≫ (discreteOrdinaryHom D).mapValue x ∈ D.marked x
        rw [discreteOrdinaryHom_component]
        have h : (e : (Δ[1] : SSet.{u}) ⟶ (D.value x).obj) ≫ 𝟙 (D.value x).obj = e :=
          Category.comp_id _
        rw [h]
        exact he }
  inv :=
    { hom := discreteOrdinaryInv D
      map_mem := fun x e he ↦ by
        change e ≫ (discreteOrdinaryInv D).mapValue x ∈ D.marked x
        rw [discreteOrdinaryInv_component]
        have h : (e : (Δ[1] : SSet.{u}) ⟶ (D.value x).obj) ≫ 𝟙 (D.value x).obj = e :=
          Category.comp_id _
        rw [h]
        exact he }
  hom_inv_id := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext; intro x
    refine (SimplicialPresheafDiagram.component_comp _ _ x).trans
      (Eq.trans ?_ (SimplicialPresheafDiagram.component_id _ x).symm)
    exact (congrArg₂ (· ≫ ·) (discreteOrdinaryHom_component D x)
      (discreteOrdinaryInv_component D x)).trans (Category.id_comp _)
  inv_hom_id := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext; intro x
    refine (SimplicialPresheafDiagram.component_comp _ _ x).trans
      (Eq.trans ?_ (SimplicialPresheafDiagram.component_id _ x).symm)
    exact (congrArg₂ (· ≫ ·) (discreteOrdinaryInv_component D x)
      (discreteOrdinaryHom_component D x)).trans (Category.id_comp _)

/-- `discreteMarkedPresheafFunctor C` is an equivalence of categories between
ordinary contravariant marked diagrams `Cᵒᵖ ⥤ MarkedSSet` and enriched marked
presheaves on `discreteSimplicialCategory (Cat.of C)`. -/
instance discreteMarkedPresheafFunctor_isEquivalence (C : Type u) [SmallCategory C] :
    (discreteMarkedPresheafFunctor C).IsEquivalence where
  faithful :=
    { map_injective := fun {F G η θ} h ↦ by
        ext c : 2
        have hc := congrArg (fun m ↦ component m c.unop) h
        simpa only [component_discreteMarkedPresheafFunctor_map] using hc }
  full :=
    { map_surjective := fun {F G} a ↦ by
        let η : F ⟶ G :=
          { app := fun c ↦ component a c.unop
            naturality := fun {x y} f ↦ by
              apply MarkedSSet.hom_ext; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
              have hn := ConcreteCategory.congr_hom (NatTrans.congr_app
                (SimplicialPresheaf.Transformation.action_naturality a.hom y.unop x.unop) d)
                  ⟨f.unop, z⟩
              change ((discreteSimplicialPresheaf (F ⋙ MarkedSSet.forget)).action y.unop x.unop ≫
                  a.hom.mapValue y.unop).app d ⟨f.unop, z⟩ =
                (((show discreteCat C from y.unop) ⟶[SSet.{u}] (show discreteCat C from x.unop)) ◁
                  a.hom.mapValue x.unop ≫
                  (discreteSimplicialPresheaf (G ⋙ MarkedSSet.forget)).action y.unop x.unop).app d
                    ⟨f.unop, z⟩ at hn
              rw [discreteSimplicialPresheaf_action, discreteSimplicialPresheaf_action] at hn
              exact hn }
        refine ⟨η, ?_⟩
        apply MarkedSimplicialPresheafDiagram.Hom.ext
        apply SimplicialPresheafDiagram.hom_ext; intro x
        have h := component_discreteMarkedPresheafFunctor_map η x
        exact ((component_hom _ x).symm.trans (congrArg MarkedSSet.Hom.hom h)).trans
          (component_hom a x) }
  essSurj := ⟨fun D ↦ ⟨ordinaryOfDiscreteMarkedPresheaf D, ⟨discreteOrdinaryIso D⟩⟩⟩

private def discreteRestrictHom {I J : Type u} [SmallCategory I] [SmallCategory J]
    (G : I ⥤ J) (F : Jᵒᵖ ⥤ MarkedSSet.{u}) :
    ((SimplicialPresheafDiagram.restrict (discreteSimplicialMap G.toCatHom)).obj
      (discreteMarkedPresheaf F).diagram).presheaf.Transformation
      (discreteSimplicialPresheaf (((Functor.whiskeringLeft Iᵒᵖ Jᵒᵖ MarkedSSet.{u}).obj G.op).obj F ⋙
        MarkedSSet.forget)) :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ 𝟙 (F.obj (op (G.obj x))).obj) (fun x y ↦ by
    rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction]
    have hF : (discreteMarkedPresheaf F).diagram.presheaf.action
        ((discreteSimplicialMap G.toCatHom).obj x) ((discreteSimplicialMap G.toCatHom).obj y) =
        discretePresheafAction (F ⋙ MarkedSSet.forget) (G.obj x) (G.obj y) :=
      discreteSimplicialPresheaf_action (F ⋙ MarkedSSet.forget) (G.obj x) (G.obj y)
    rw [hF, discreteSimplicialPresheaf_action]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨f, z⟩
    rfl)

private def discreteRestrictInv {I J : Type u} [SmallCategory I] [SmallCategory J]
    (G : I ⥤ J) (F : Jᵒᵖ ⥤ MarkedSSet.{u}) :
    (discreteSimplicialPresheaf (((Functor.whiskeringLeft Iᵒᵖ Jᵒᵖ MarkedSSet.{u}).obj G.op).obj F ⋙
        MarkedSSet.forget)).Transformation
      ((SimplicialPresheafDiagram.restrict (discreteSimplicialMap G.toCatHom)).obj
        (discreteMarkedPresheaf F).diagram).presheaf :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ 𝟙 (F.obj (op (G.obj x))).obj) (fun x y ↦ by
    rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction]
    have hF : (discreteMarkedPresheaf F).diagram.presheaf.action
        ((discreteSimplicialMap G.toCatHom).obj x) ((discreteSimplicialMap G.toCatHom).obj y) =
        discretePresheafAction (F ⋙ MarkedSSet.forget) (G.obj x) (G.obj y) :=
      discreteSimplicialPresheaf_action (F ⋙ MarkedSSet.forget) (G.obj x) (G.obj y)
    rw [hF, discreteSimplicialPresheaf_action]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨f, z⟩
    rfl)

private theorem discreteRestrictHom_component {I J : Type u} [SmallCategory I] [SmallCategory J]
    (G : I ⥤ J) (F : Jᵒᵖ ⥤ MarkedSSet.{u}) (x : discreteCat I) :
    (discreteRestrictHom G F).mapValue x = 𝟙 (F.obj (op (G.obj x))).obj :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private theorem discreteRestrictInv_component {I J : Type u} [SmallCategory I] [SmallCategory J]
    (G : I ⥤ J) (F : Jᵒᵖ ⥤ MarkedSSet.{u}) (x : discreteCat I) :
    (discreteRestrictInv G F).mapValue x = 𝟙 (F.obj (op (G.obj x))).obj :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

/-- Restriction of discrete marked presheaves along an ordinary functor `G : I ⥤ J`
matches precomposition with `G.op`. -/
def discreteMarkedPresheafRestrictIso {I J : Type u} [SmallCategory I] [SmallCategory J]
    (G : I ⥤ J) :
    discreteMarkedPresheafFunctor J ⋙ restrict (discreteSimplicialMap G.toCatHom) ≅
      (Functor.whiskeringLeft Iᵒᵖ Jᵒᵖ MarkedSSet.{u}).obj G.op ⋙
        discreteMarkedPresheafFunctor I :=
  NatIso.ofComponents (fun F ↦
    { hom :=
        { hom := discreteRestrictHom G F
          map_mem := fun x e he ↦ by
            change e ≫ (discreteRestrictHom G F).mapValue x ∈ (F.obj (op (G.obj x))).marked
            rw [discreteRestrictHom_component]
            have h : (e : (Δ[1] : SSet.{u}) ⟶ (F.obj (op (G.obj x))).obj) ≫ 𝟙 (F.obj (op (G.obj x))).obj = e :=
              Category.comp_id _
            exact h.symm ▸ he }
      inv :=
        { hom := discreteRestrictInv G F
          map_mem := fun x e he ↦ by
            change e ≫ (discreteRestrictInv G F).mapValue x ∈ (F.obj (op (G.obj x))).marked
            rw [discreteRestrictInv_component]
            have h : (e : (Δ[1] : SSet.{u}) ⟶ (F.obj (op (G.obj x))).obj) ≫ 𝟙 (F.obj (op (G.obj x))).obj = e :=
              Category.comp_id _
            exact h.symm ▸ he }
      hom_inv_id := by
        apply MarkedSimplicialPresheafDiagram.Hom.ext
        apply SimplicialPresheafDiagram.hom_ext; intro x
        refine (SimplicialPresheafDiagram.component_comp _ _ x).trans
          (Eq.trans ?_ (SimplicialPresheafDiagram.component_id _ x).symm)
        exact (congrArg₂ (· ≫ ·) (discreteRestrictHom_component G F x)
          (discreteRestrictInv_component G F x)).trans (Category.id_comp _)
      inv_hom_id := by
        apply MarkedSimplicialPresheafDiagram.Hom.ext
        apply SimplicialPresheafDiagram.hom_ext; intro x
        refine (SimplicialPresheafDiagram.component_comp _ _ x).trans
          (Eq.trans ?_ (SimplicialPresheafDiagram.component_id _ x).symm)
        exact (congrArg₂ (· ≫ ·) (discreteRestrictInv_component G F x)
          (discreteRestrictHom_component G F x)).trans (Category.id_comp _) })
    (fun {F H} η ↦ by
      apply MarkedSimplicialPresheafDiagram.Hom.ext
      apply SimplicialPresheafDiagram.hom_ext; intro x
      change SimplicialPresheafDiagram.component
          (((SimplicialPresheafDiagram.restrict (discreteSimplicialMap G.toCatHom)).map
            ((discreteMarkedPresheafFunctor J).map η).hom) ≫ (discreteRestrictHom G H)) x =
        SimplicialPresheafDiagram.component
          ((discreteRestrictHom G F) ≫ ((discreteMarkedPresheafFunctor I).map
            (Functor.whiskerLeft G.op η)).hom) x
      rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
      change SimplicialPresheafDiagram.component
          ((SimplicialPresheafDiagram.restrict (discreteSimplicialMap G.toCatHom)).map
            ((discreteMarkedPresheafFunctor J).map η).hom) x ≫
          (discreteRestrictHom G H).mapValue x =
        (discreteRestrictHom G F).mapValue x ≫
          SimplicialPresheafDiagram.component ((discreteMarkedPresheafFunctor I).map
            (Functor.whiskerLeft G.op η)).hom x
      rw [SimplicialPresheafDiagram.restrict_component,
        discreteRestrictHom_component, discreteRestrictHom_component]
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change (discretePresheafMap (Functor.whiskerRight η MarkedSSet.forget)).mapValue (G.obj x) =
        (discretePresheafMap (Functor.whiskerRight (Functor.whiskerLeft G.op η) MarkedSSet.forget)).mapValue x
      rw [discretePresheafMap_component, discretePresheafMap_component]
      rfl)

/-- Transporting projective cofibrancy across `discreteMarkedPresheafFunctor C`. -/
theorem projectiveCofibrations_discreteMarkedPresheaf_of_functorCategory
    {I₀ Q : Cᵒᵖ ⥤ MarkedSSet.{u}} (hI₀ : IsInitial I₀)
    (hQ : ((MarkedSSet.cofibrations.rlp).functorCategory Cᵒᵖ).llp (hI₀.to Q))
    {J₀ : MarkedSimplicialPresheafDiagram (discreteCat C)} (hJ₀ : IsInitial J₀) :
    MarkedSimplicialPresheafDiagram.projectiveCofibrations (discreteCat C)
      (hJ₀.to ((discreteMarkedPresheafFunctor C).obj Q)) := by
  let E := discreteMarkedPresheafFunctor C
  have hInit : IsInitial (E.obj I₀) := hI₀.isInitialObj E
  let iso : J₀ ≅ E.obj I₀ := hJ₀.uniqueUpToIso hInit
  have hfac : hJ₀.to (E.obj Q) = iso.hom ≫ E.map (hI₀.to Q) := hJ₀.hom_ext _ _
  rw [hfac]
  intro A B p hp
  have hp' : (MarkedSSet.cofibrations.rlp).functorCategory Cᵒᵖ
      (E.preimage ((discreteOrdinaryIso A).hom ≫ p ≫ (discreteOrdinaryIso B).inv)) := by
    intro c
    have hcomp := component_discreteMarkedPresheafFunctor_map
      (E.preimage ((discreteOrdinaryIso A).hom ≫ p ≫ (discreteOrdinaryIso B).inv)) c.unop
    rw [E.map_preimage] at hcomp
    have hcomp' : component ((discreteOrdinaryIso A).hom ≫ p ≫ (discreteOrdinaryIso B).inv) c.unop =
        component p c.unop := by
      apply MarkedSSet.hom_ext
      refine (component_hom _ _).trans ?_
      change SimplicialPresheafDiagram.component
          ((discreteOrdinaryIso A).hom.hom ≫ p.hom ≫ (discreteOrdinaryIso B).inv.hom) c.unop = _
      rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
      change (discreteOrdinaryHom A).mapValue c.unop ≫
        SimplicialPresheafDiagram.component p.hom c.unop ≫
          (discreteOrdinaryInv B).mapValue c.unop = _
      rw [discreteOrdinaryHom_component, discreteOrdinaryInv_component]
      exact (Category.id_comp _).trans (Category.comp_id _)
    rw [← hcomp, hcomp']
    exact hp c.unop
  have hllp := hQ _ hp'
  constructor
  intro a b sq
  let a' : I₀ ⟶ ordinaryOfDiscreteMarkedPresheaf A :=
    E.preimage (iso.inv ≫ a ≫ (discreteOrdinaryIso A).inv)
  let b' : Q ⟶ ordinaryOfDiscreteMarkedPresheaf B :=
    E.preimage (b ≫ (discreteOrdinaryIso B).inv)
  have sq' : CommSq a' (hI₀.to Q)
      (E.preimage ((discreteOrdinaryIso A).hom ≫ p ≫ (discreteOrdinaryIso B).inv)) b' := by
    constructor
    apply E.map_injective
    simp only [Functor.map_comp, E.map_preimage, a', b']
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc a, sq.w,
      ← Category.assoc iso.inv, ← Category.assoc iso.inv, Iso.inv_hom_id_assoc, Category.assoc]
  let := hllp.sq_hasLift sq'
  refine ⟨⟨{
    l := E.map sq'.lift ≫ (discreteOrdinaryIso A).hom
    fac_left := by
      have hl : E.map (hI₀.to Q) ≫ E.map sq'.lift = E.map a' := by
        rw [← E.map_comp, sq'.fac_left]
      calc
        (iso.hom ≫ E.map (hI₀.to Q)) ≫ E.map sq'.lift ≫ (discreteOrdinaryIso A).hom
            = iso.hom ≫ (E.map (hI₀.to Q) ≫ E.map sq'.lift) ≫ (discreteOrdinaryIso A).hom := by
              simp only [Category.assoc]
        _ = iso.hom ≫ E.map a' ≫ (discreteOrdinaryIso A).hom := by rw [hl]
        _ = iso.hom ≫ (iso.inv ≫ a ≫ (discreteOrdinaryIso A).inv) ≫ (discreteOrdinaryIso A).hom := by
              rw [E.map_preimage]
        _ = a := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
    fac_right := by
      have hr := congrArg E.map sq'.fac_right
      rw [Functor.map_comp, E.map_preimage, E.map_preimage] at hr
      apply (cancel_mono (discreteOrdinaryIso B).inv).1
      simpa only [Category.assoc] using hr }⟩⟩

end DiscreteMarkedPresheaves

section LeftConeExtension

set_option backward.isDefEq.respectTransparency false

open MarkedSSet MarkedSimplicialPresheafDiagram

/-- The small category `C◁ = [0] ⋆ C` obtained by adjoining an initial object to `I`. -/
abbrev LeftConeCat (I : Type u) [SmallCategory I] := Join (ULift.{u} (Fin 1)) I

/-- The adjoined initial object (cone point) of `LeftConeCat I`. -/
abbrev leftConeCatApex (I : Type u) [SmallCategory I] : LeftConeCat I := Join.left (ULift.up 0)

/-- The canonical full inclusion `I ⥤ LeftConeCat I`. -/
abbrev leftConeIncl (I : Type u) [SmallCategory I] : I ⥤ LeftConeCat I :=
  Join.inclRight (ULift.{u} (Fin 1)) I

/-- A contravariant functor `F : (LeftConeCat I)ᵒᵖ ⥤ A` restricts to a cocone on
`F|_{Iᵒᵖ}` with apex `F(cone)`. -/
@[expose] def leftConeCocone {I : Type u} [SmallCategory I] {A : Type*} [Category A]
    (F : (LeftConeCat I)ᵒᵖ ⥤ A) : Cocone ((leftConeIncl I).op ⋙ F) where
  pt := F.obj (op (leftConeCatApex I))
  ι :=
    { app := fun x ↦ F.map (Join.edge (ULift.up 0) x.unop).op
      naturality := fun {x y} f ↦ by
        change F.map ((leftConeIncl I).map f.unop).op ≫ F.map (Join.edge (ULift.up 0) y.unop).op =
          F.map (Join.edge (ULift.up 0) x.unop).op ≫ 𝟙 _
        rw [Category.comp_id, ← F.map_comp]
        congr 1 }

@[expose] def leftConeColimitExtensionOpObj {I : Type u} [SmallCategory I]
    (Q : Iᵒᵖ ⥤ MarkedSSet.{u}) : LeftConeCat I ⥤ MarkedSSet.{u}ᵒᵖ :=
  Join.mkFunctor ((Functor.const _).obj (op (colimit Q))) Q.rightOp
    { app := fun p ↦ (colimit.ι Q (op p.2)).op
      naturality := fun {p q} f ↦ by
        change 𝟙 (op (colimit Q)) ≫ (colimit.ι Q (op q.2)).op =
          (colimit.ι Q (op p.2)).op ≫ (Q.map f.2.op).op
        rw [Category.id_comp, ← op_comp, colimit.w] }

/-- The ordinary left Kan extension of `Q : Iᵒᵖ ⥤ MarkedSSet` along
`(leftConeIncl I).op : Iᵒᵖ ⥤ (LeftConeCat I)ᵒᵖ` sends the cone point to `colimit Q`
and leaves all objects of `Iᵒᵖ` unchanged. -/
@[expose] def leftConeColimitExtension (I : Type u) [SmallCategory I] :
    (Iᵒᵖ ⥤ MarkedSSet.{u}) ⥤ ((LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u}) where
  obj Q := (leftConeColimitExtensionOpObj Q).leftOp
  map {Q R} α :=
    NatTrans.leftOp (Join.mkNatTrans
      (F := leftConeColimitExtensionOpObj R) (F' := leftConeColimitExtensionOpObj Q)
      ((Functor.const _).map (colimMap α).op)
      (NatTrans.rightOp α) (by
        apply NatTrans.ext
        funext ⟨_, x⟩
        change (colimit.ι R (op x)).op ≫ (α.app (op x)).op =
          (colimMap α).op ≫ (colimit.ι Q (op x)).op
        rw [← op_comp, ← op_comp, ι_colimMap]))
  map_id Q := by
    ext z : 2
    cases z with | op z =>
    cases z with
    | left _ =>
      change colimMap (𝟙 Q) = 𝟙 (colimit Q)
      apply colimit.hom_ext; intro x; simp
    | right _ => rfl
  map_comp α β := by
    ext z : 2
    cases z with | op z =>
    cases z with
    | left _ =>
      change colimMap (α ≫ β) = colimMap α ≫ colimMap β
      apply colimit.hom_ext; intro x; simp
    | right _ => rfl

/-- `leftConeColimitExtension I` is left adjoint to restriction along
`(leftConeIncl I).op`. -/
def leftConeColimitExtensionAdjunction (I : Type u) [SmallCategory I] :
    leftConeColimitExtension I ⊣
      (Functor.whiskeringLeft Iᵒᵖ (LeftConeCat I)ᵒᵖ MarkedSSet.{u}).obj (leftConeIncl I).op :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Q F ↦
        { toFun := fun a ↦
            { app := fun ⟨x⟩ ↦ a.app (op (Join.right x))
              naturality := fun {x y} f ↦ by
                cases x; cases y
                exact a.naturality ((leftConeIncl I).map f.unop).op }
          invFun := fun q ↦
            NatTrans.leftOp (Join.mkNatTrans
              (F := F.rightOp) (F' := leftConeColimitExtensionOpObj Q)
              { app := fun a ↦ (colimit.desc Q ((Cocone.precompose q).obj (leftConeCocone F)) ≫
                  eqToHom (congrArg (fun u : ULift.{u} (Fin 1) ↦ F.obj (op (Join.left u)))
                    (Subsingleton.elim (ULift.up 0) a))).op
                naturality := fun {a b} f ↦ by
                  have ha : a = ULift.up 0 := Subsingleton.elim a _
                  have hb : b = ULift.up 0 := Subsingleton.elim b _
                  subst ha hb
                  have hf : f = 𝟙 (ULift.up 0) := Subsingleton.elim f _
                  subst hf
                  change F.rightOp.map ((Join.inclLeft _ _).map (𝟙 _)) ≫ _ = _ ≫ 𝟙 _
                  rw [(Join.inclLeft _ _).map_id, F.rightOp.map_id, Category.id_comp,
                    Category.comp_id] }
              (NatTrans.rightOp q) (by
                apply NatTrans.ext
                funext ⟨a, x⟩
                have ha : a = ULift.up 0 := Subsingleton.elim a _
                subst ha
                change (F.map (Join.edge (ULift.up 0) x).op).op ≫ (q.app (op x)).op =
                  (colimit.desc Q ((Cocone.precompose q).obj (leftConeCocone F)) ≫ 𝟙 _).op ≫
                    (colimit.ι Q (op x)).op
                rw [Category.comp_id, ← op_comp, ← op_comp, colimit.ι_desc]
                rfl)) ≫
            (show F.rightOp.leftOp ⟶ F from
              { app := fun ⟨z⟩ ↦ 𝟙 (F.obj (op z))
                naturality := fun {x y} f ↦ by
                  cases x; cases y
                  change F.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f
                  rw [Category.comp_id, Category.id_comp] })
          left_inv := fun a ↦ by
            ext z : 2
            cases z with | op z =>
            cases z with
            | left b =>
              have hb : b = ULift.up 0 := Subsingleton.elim b _
              subst hb
              change (colimit.desc Q ((Cocone.precompose _).obj (leftConeCocone F)) ≫ 𝟙 _) ≫ 𝟙 _ =
                a.app (op (leftConeCatApex I))
              rw [Category.comp_id, Category.comp_id]
              apply colimit.hom_ext
              intro x
              cases x with | op x =>
              rw [colimit.ι_desc]
              exact (a.naturality (Join.edge (ULift.up 0) x).op).symm
            | right _ => exact Category.comp_id _
          right_inv := fun q ↦ by
            ext x : 2
            cases x
            exact Category.comp_id _ }
      homEquiv_naturality_left_symm := fun {Q Q' F} α q ↦ by
        ext z : 2
        cases z with | op z =>
        cases z with
        | left b =>
          have hb : b = ULift.up 0 := Subsingleton.elim b _
          subst hb
          change (colimit.desc Q ((Cocone.precompose (α ≫ q)).obj (leftConeCocone F)) ≫ 𝟙 _) ≫ 𝟙 _ =
            colimMap α ≫ ((colimit.desc Q' ((Cocone.precompose q).obj (leftConeCocone F)) ≫ 𝟙 _) ≫ 𝟙 _)
          rw [Category.comp_id, Category.comp_id, Category.comp_id, Category.comp_id]
          apply colimit.hom_ext
          intro x
          rw [colimit.ι_desc, ι_colimMap_assoc, colimit.ι_desc]
          rfl
        | right _ =>
          change (α.app _ ≫ q.app _) ≫ 𝟙 _ = α.app _ ≫ (q.app _ ≫ 𝟙 _)
          rw [Category.comp_id, Category.comp_id]
      homEquiv_naturality_right := fun {Q F G} a β ↦ by
        ext x : 2; cases x; rfl }

private theorem leftConeColimitExtensionAdjunction_symm_app_apex
    {I : Type u} [SmallCategory I]
    {Q : Iᵒᵖ ⥤ MarkedSSet.{u}} {F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u}}
    (q : Q ⟶ (leftConeIncl I).op ⋙ F) :
    (((leftConeColimitExtensionAdjunction I).homEquiv Q F).symm q).app (op (leftConeCatApex I)) =
      colimit.desc Q ((Cocone.precompose q).obj (leftConeCocone F)) := by
  unfold leftConeColimitExtensionAdjunction
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change (colimit.desc Q ((Cocone.precompose q).obj (leftConeCocone F)) ≫ 𝟙 _) ≫ 𝟙 _ = _
  rw [Category.comp_id, Category.comp_id]

private theorem leftConeColimitExtensionAdjunction_symm_app_right
    {I : Type u} [SmallCategory I]
    {Q : Iᵒᵖ ⥤ MarkedSSet.{u}} {F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u}}
    (q : Q ⟶ (leftConeIncl I).op ⋙ F) (x : I) :
    (((leftConeColimitExtensionAdjunction I).homEquiv Q F).symm q).app (op (Join.right x)) =
      q.app (op x) := by
  unfold leftConeColimitExtensionAdjunction
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  exact Category.comp_id _

private theorem homEquiv_conjugateIsoEquiv_symm {A B : Type*} [Category A] [Category B]
    {LA LB : A ⥤ B} {RA RB : B ⥤ A} (aA : LA ⊣ RA) (aB : LB ⊣ RB)
    (eR : RA ≅ RB) (Z : A) (X : B) (f : LA.obj Z ⟶ X) :
    aB.homEquiv Z X (((conjugateIsoEquiv aA aB).symm eR).hom.app Z ≫ f) =
      aA.homEquiv Z X f ≫ eR.hom.app X := by
  let β' := (conjugateIsoEquiv aA aB).symm eR
  have hβ' : conjugateEquiv aA aB β'.hom = eR.hom := by
    change ((conjugateIsoEquiv aA aB) ((conjugateIsoEquiv aA aB).symm eR)).hom = eR.hom
    rw [Equiv.apply_symm_apply]
  rw [aB.homEquiv_unit, aA.homEquiv_unit, CategoryTheory.Functor.map_comp, ← Category.assoc]
  have hu' := unit_conjugateEquiv aA aB β'.hom Z
  rw [hβ'] at hu'
  have hnat := eR.hom.naturality f
  change RA.map f ≫ eR.hom.app X = eR.hom.app (LA.obj Z) ≫ RB.map f at hnat
  rw [Category.assoc (aA.unit.app Z), hnat, ← Category.assoc, hu', Category.assoc]

/-- For a diagram `F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet` and a pointwise weak
equivalence `q : Q ⟶ F|_{Iᵒᵖ}`, the enriched extension transpose
`extend(i)(Q) ⟶ F` is a projective weak equivalence if and only if the
colimit comparison map `colimit Q ⟶ F(cone)` is an absolute Cartesian
equivalence. -/
theorem projectiveWeakEquivalences_leftConeExtendTranspose_iff
    {I : Type u} [SmallCategory I]
    (F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u})
    (Q : Iᵒᵖ ⥤ MarkedSSet.{u})
    (q : Q ⟶ (leftConeIncl I).op ⋙ F)
    (hq : ∀ x : Iᵒᵖ, MarkedSSet.absoluteCartesianEquivalences (q.app x)) :
    let i := discreteSimplicialMap (leftConeIncl I).toCatHom
    let q' : (discreteMarkedPresheafFunctor I).obj Q ⟶
        (restrict i).obj ((discreteMarkedPresheafFunctor (LeftConeCat I)).obj F) :=
      (discreteMarkedPresheafFunctor I).map q ≫
        (discreteMarkedPresheafRestrictIso (leftConeIncl I)).inv.app F
    projectiveWeakEquivalences (discreteCat (LeftConeCat I))
      (((extendAdjunction i).homEquiv _ _).symm q') ↔
    MarkedSSet.absoluteCartesianEquivalences
      (colimit.desc Q ((Cocone.precompose q).obj (leftConeCocone F))) := by
  let i := discreteSimplicialMap (leftConeIncl I).toCatHom
  let EI := discreteMarkedPresheafFunctor I
  let EC := discreteMarkedPresheafFunctor (LeftConeCat I)
  let adj₁ := (EI.asEquivalence.symm.toAdjunction.comp (leftConeColimitExtensionAdjunction I)).comp
    EC.asEquivalence.toAdjunction
  let adj₂ := extendAdjunction i
  let resIso : EC ⋙ restrict i ≅
      (Functor.whiskeringLeft Iᵒᵖ (LeftConeCat I)ᵒᵖ MarkedSSet.{u}).obj (leftConeIncl I).op ⋙ EI :=
    discreteMarkedPresheafRestrictIso (leftConeIncl I)
  let eRight : EC.asEquivalence.inverse ⋙
      (Functor.whiskeringLeft Iᵒᵖ (LeftConeCat I)ᵒᵖ MarkedSSet.{u}).obj (leftConeIncl I).op ⋙ EI ≅
      restrict i :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerLeft EC.asEquivalence.inverse resIso.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight EC.asEquivalence.counitIso (restrict i) ≪≫
      Functor.leftUnitor (restrict i)
  let β : extend i ≅
      (EI.asEquivalence.inverse ⋙ leftConeColimitExtension I) ⋙ EC :=
    (conjugateIsoEquiv adj₁ adj₂).symm eRight
  let q' : EI.obj Q ⟶ (restrict i).obj (EC.obj F) := EI.map q ≫ resIso.inv.app F
  let a₁ : (leftConeColimitExtension I).obj Q ⟶ F :=
    ((leftConeColimitExtensionAdjunction I).homEquiv Q F).symm q
  let a₂ : (extend i).obj (EI.obj Q) ⟶ EC.obj F := ((extendAdjunction i).homEquiv _ _).symm q'
  let u : (extend i).obj (EI.obj Q) ≅ EC.obj ((leftConeColimitExtension I).obj Q) :=
    β.app (EI.obj Q) ≪≫ EC.mapIso ((leftConeColimitExtension I).mapIso (EI.asEquivalence.unitIso.symm.app Q))
  have hu : u.hom ≫ EC.map a₁ = a₂ := by
    apply (adj₂.homEquiv (EI.obj Q) (EC.obj F)).injective
    rw [Equiv.apply_symm_apply]
    let f₁ : ((EI.asEquivalence.inverse ⋙ leftConeColimitExtension I) ⋙ EC).obj (EI.obj Q) ⟶ EC.obj F :=
      EC.map ((leftConeColimitExtension I).map (EI.asEquivalence.unitIso.inv.app Q) ≫ a₁)
    have hstep : adj₂.homEquiv (EI.obj Q) (EC.obj F) (u.hom ≫ EC.map a₁) =
        adj₁.homEquiv (EI.obj Q) (EC.obj F) f₁ ≫ eRight.hom.app (EC.obj F) := by
      have heq : u.hom ≫ EC.map a₁ = β.hom.app (EI.obj Q) ≫ f₁ := by
        change (β.hom.app (EI.obj Q) ≫ EC.map ((leftConeColimitExtension I).map
          (EI.asEquivalence.unitIso.inv.app Q))) ≫ EC.map a₁ = _
        rw [Category.assoc, ← EC.map_comp]
      rw [heq]
      exact homEquiv_conjugateIsoEquiv_symm adj₁ adj₂ eRight (EI.obj Q) (EC.obj F) f₁
    rw [hstep]
    change EI.asEquivalence.symm.toAdjunction.homEquiv (EI.obj Q) _
      ((leftConeColimitExtensionAdjunction I).homEquiv _ _
        (EC.asEquivalence.toAdjunction.homEquiv _ (EC.obj F) f₁)) ≫
      eRight.hom.app (EC.obj F) = q'
    have hEC : EC.asEquivalence.toAdjunction.homEquiv
        ((leftConeColimitExtension I).obj (EI.asEquivalence.symm.functor.obj (EI.obj Q))) (EC.obj F) f₁ =
        (leftConeColimitExtension I).map (EI.asEquivalence.unitIso.inv.app Q) ≫ a₁ ≫
          EC.asEquivalence.unit.app F := by
      rw [Adjunction.homEquiv_unit]
      have hnat := EC.asEquivalence.unit.naturality
        ((leftConeColimitExtension I).map (EI.asEquivalence.unitIso.inv.app Q) ≫ a₁)
      exact hnat.symm.trans (Category.assoc _ _ _)
    rw [hEC, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_naturality_right]
    have ha₁ : (leftConeColimitExtensionAdjunction I).homEquiv Q F a₁ = q :=
      Equiv.apply_symm_apply _ _
    have hEI : EI.asEquivalence.symm.toAdjunction.homEquiv (EI.obj Q) Q
        (EI.asEquivalence.unitIso.inv.app Q) = 𝟙 (EI.obj Q) := by
      rw [Adjunction.homEquiv_unit]
      change EI.asEquivalence.counitInv.app (EI.asEquivalence.functor.obj Q) ≫
        EI.asEquivalence.functor.map (EI.asEquivalence.unitInv.app Q) = _
      rw [EI.asEquivalence.counitInv_app_functor, ← EI.asEquivalence.functor.map_comp,
        Iso.hom_inv_id_app, EI.asEquivalence.functor.map_id]
      rfl
    dsimp only [Functor.id_obj]
    rw [ha₁, hEI, Category.id_comp, CategoryTheory.Functor.map_comp, Category.assoc]
    congr 1
    have heR : eRight.hom.app (EC.obj F) =
        resIso.inv.app (EC.asEquivalence.inverse.obj (EC.obj F)) ≫
          (restrict i).map (EC.asEquivalence.counit.app (EC.obj F)) := by
      simp only [eRight, Iso.trans_hom, NatTrans.comp_app, Functor.associator_inv_app,
        Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom,
        Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
        Category.id_comp]
      exact congrArg (resIso.inv.app _ ≫ ·) (Category.comp_id _)
    rw [heR, ← Category.assoc]
    have hnat' : EI.map (((Functor.whiskeringLeft Iᵒᵖ (LeftConeCat I)ᵒᵖ MarkedSSet.{u}).obj
        (leftConeIncl I).op).map (EC.asEquivalence.unit.app F)) ≫
          resIso.inv.app (EC.asEquivalence.inverse.obj (EC.obj F)) =
        resIso.inv.app F ≫ (restrict i).map (EC.map (EC.asEquivalence.unit.app F)) :=
      resIso.inv.naturality (EC.asEquivalence.unit.app F)
    change (EI.map _ ≫ resIso.inv.app _) ≫ _ = _
    have htri : EC.map (EC.asEquivalence.unit.app F) ≫ EC.asEquivalence.counit.app (EC.obj F) =
        𝟙 (EC.obj F) := EC.asEquivalence.functor_unit_comp F
    rw [hnat', Category.assoc, ← (restrict i).map_comp, htri, (restrict i).map_id]
    exact Category.comp_id _
  have hiff : projectiveWeakEquivalences (discreteCat (LeftConeCat I)) a₂ ↔
      projectiveWeakEquivalences (discreteCat (LeftConeCat I)) (EC.map a₁) := by
    rw [← hu]
    refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
    · have hz := h z
      change absoluteCartesianEquivalences ((evaluate z).map (u.hom ≫ EC.map a₁)) at hz
      rw [CategoryTheory.Functor.map_comp] at hz
      have huIso : absoluteCartesianEquivalences ((evaluate z).map u.hom) :=
        isCartesianEquivalence_of_isIso (overPointFunctor.map ((evaluate z).map u.hom))
      exact absoluteCartesianEquivalences.of_precomp _ _ huIso hz
    · change absoluteCartesianEquivalences ((evaluate z).map (u.hom ≫ EC.map a₁))
      rw [CategoryTheory.Functor.map_comp]
      have huIso : absoluteCartesianEquivalences ((evaluate z).map u.hom) :=
        isCartesianEquivalence_of_isIso (overPointFunctor.map ((evaluate z).map u.hom))
      exact absoluteCartesianEquivalences.comp_mem _ _ huIso (h z)
  change projectiveWeakEquivalences (discreteCat (LeftConeCat I)) a₂ ↔ _
  rw [hiff]
  constructor
  · intro h
    have hapex := h (leftConeCatApex I)
    rw [component_discreteMarkedPresheafFunctor_map] at hapex
    rwa [leftConeColimitExtensionAdjunction_symm_app_apex] at hapex
  · intro hapex z
    rw [component_discreteMarkedPresheafFunctor_map]
    cases z with
    | left a =>
      have ha : a = ULift.up 0 := Subsingleton.elim a _
      subst ha
      rwa [leftConeColimitExtensionAdjunction_symm_app_apex]
    | right x =>
      rw [leftConeColimitExtensionAdjunction_symm_app_right]
      exact hq (op x)

end LeftConeExtension

section LeftConeLabelsAndCounit

set_option backward.isDefEq.respectTransparency false

open MarkedSSet MarkedSimplicialPresheafDiagram

private theorem isGeometricEquivalence_of_iso {B D : SmallSimplicialCategory.{u}} (e : B ≅ D) :
    SimplicialFunctor.IsGeometricEquivalence e.hom := by
  rw [← JoyalBergner.bergnerWeakEquivalences_iff]
  refine ⟨fun x y ↦ ?_, ⟨fun y ↦ ?_⟩⟩
  · have hx₁ : e.inv.obj (e.hom.obj x) = x :=
      congrArg (fun k : B ⟶ B ↦ k.obj x) e.hom_inv_id
    have hy₁ : e.inv.obj (e.hom.obj y) = y :=
      congrArg (fun k : B ⟶ B ↦ k.obj y) e.hom_inv_id
    have hx₂ : e.hom.obj (e.inv.obj (e.hom.obj x)) = e.hom.obj x :=
      congrArg (fun k : D ⟶ D ↦ k.obj (e.hom.obj x)) e.inv_hom_id
    have hy₂ : e.hom.obj (e.inv.obj (e.hom.obj y)) = e.hom.obj y :=
      congrArg (fun k : D ⟶ D ↦ k.obj (e.hom.obj y)) e.inv_hom_id
    have hcomp_hom_inv : ∀ (F G : B ⟶ B) (h : F = G) (a b : B),
        F.map a b = G.map a b ≫ eqToHom (congrArg₂ (fun u v : B ↦ u ⟶[SSet.{u}] v)
          (congrArg (fun k : B ⟶ B ↦ k.obj a) h.symm) (congrArg (fun k : B ⟶ B ↦ k.obj b) h.symm)) := by
      rintro F _ rfl a b; simp
    have hcomp_inv_hom : ∀ (F G : D ⟶ D) (h : F = G) (a b : D),
        F.map a b = G.map a b ≫ eqToHom (congrArg₂ (fun u v : D ↦ u ⟶[SSet.{u}] v)
          (congrArg (fun k : D ⟶ D ↦ k.obj a) h.symm) (congrArg (fun k : D ⟶ D ↦ k.obj b) h.symm)) := by
      rintro F _ rfl a b; simp
    have : IsIso (e.hom.map x y) :=
      ⟨e.inv.map (e.hom.obj x) (e.hom.obj y) ≫
          eqToHom (congrArg₂ (fun a b : B ↦ a ⟶[SSet.{u}] b) hx₁ hy₁),
        by
          have h := hcomp_hom_inv (e.hom ≫ e.inv) (𝟙 B) e.hom_inv_id x y
          change e.hom.map x y ≫ e.inv.map (e.hom.obj x) (e.hom.obj y) =
            𝟙 _ ≫ eqToHom _ at h
          rw [← Category.assoc, h, Category.id_comp, eqToHom_trans, eqToHom_refl],
        by
          have h := hcomp_inv_hom (e.inv ≫ e.hom) (𝟙 D) e.inv_hom_id (e.hom.obj x) (e.hom.obj y)
          change e.inv.map (e.hom.obj x) (e.hom.obj y) ≫
              e.hom.map (e.inv.obj (e.hom.obj x)) (e.inv.obj (e.hom.obj y)) =
            𝟙 _ ≫ eqToHom _ at h
          have heq : eqToHom (congrArg₂ (fun a b : B ↦ a ⟶[SSet.{u}] b) hx₁ hy₁) ≫ e.hom.map x y =
              e.hom.map (e.inv.obj (e.hom.obj x)) (e.inv.obj (e.hom.obj y)) ≫
                eqToHom (congrArg₂ (fun a b : D ↦ a ⟶[SSet.{u}] b) hx₂ hy₂) := by
            generalize e.inv.obj (e.hom.obj x) = x' at hx₁ hx₂
            generalize e.inv.obj (e.hom.obj y) = y' at hy₁ hy₂
            subst hx₁ hy₁
            simp
          rw [Category.assoc, heq, ← Category.assoc, h, Category.id_comp, eqToHom_trans,
            eqToHom_refl]⟩
    exact simplicialGeometricWeakEquivalences.of_isIso (e.hom.map x y)
  · refine ⟨SimplicialComponents.of (e.inv.obj y), ⟨eqToIso ?_⟩⟩
    exact congrArg SimplicialComponents.of (congrArg (fun k : D ⟶ D ↦ k.obj y) e.inv_hom_id)

private theorem isGeometricEquivalence_comp {A B C : SmallSimplicialCategory.{u}}
    {f : A ⟶ B} {g : B ⟶ C}
    (hf : SimplicialFunctor.IsGeometricEquivalence f)
    (hg : SimplicialFunctor.IsGeometricEquivalence g) :
    SimplicialFunctor.IsGeometricEquivalence (f ≫ g) := by
  rw [← JoyalBergner.bergnerWeakEquivalences_iff] at hf hg ⊢
  exact JoyalBergner.bergnerWeakEquivalences.comp_mem _ _ hf hg

/-- For any small category `C`, the ordinary augmentation `ℭ[N(C)] ⟶ C` is a
geometric equivalence of simplicial categories. -/
theorem isGeometricEquivalence_coherentRealizationOrdinaryAugmentation
    (C : Type u) [SmallCategory C] :
    SimplicialFunctor.IsGeometricEquivalence (coherentRealizationOrdinaryAugmentation C) := by
  have hkan : ∀ x y : discreteSimplicialCategory (Cat.of C), (x ⟶[SSet.{u}] y).KanComplex := by
    intro x y
    let hom : Type u := (show C from x) ⟶ (show C from y)
    let e : (x ⟶[SSet.{u}] y) ≅ (SimplicialObject.const (Type u)).obj hom :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun α ↦ by
        apply ConcreteCategory.hom_ext; intro f
        exact discreteSimplicialHom_restrict (C := Cat.of C) (x := x) (y := y) α f)
    exact LeanFormalizations.Quasicategories.kanComplex_of_iso e.hom
  have heq : coherentRealizationOrdinaryAugmentation C =
      coherentRealization.map (discreteSimplicialNerveIso C).hom ≫
        coherentRealizationAdjunction.counit.app (discreteSimplicialCategory (Cat.of C)) := by
    unfold coherentRealizationOrdinaryAugmentation
    rw [Adjunction.homEquiv_counit, discreteSimplicialNerveIso_hom]
  rw [heq]
  exact isGeometricEquivalence_comp
    (isGeometricEquivalence_of_iso (coherentRealization.mapIso (discreteSimplicialNerveIso C)))
    (coherentNerveCounit_isGeometricEquivalence (discreteSimplicialCategory (Cat.of C)))

/-- The canonical geometric-equivalence label from `ℭ[N(I)◁]` to the discrete
left-cone category `LeftConeCat I = [0] ⋆ I`. -/
def leftConeDiscreteLabel (I : Type u) [SmallCategory I] :
    coherentRealization.obj (simplicialLeftCone (nerve I)) ⟶
      discreteSimplicialCategory (Cat.of (LeftConeCat I)) :=
  coherentRealization.map (ordinaryLeftConeIso I).inv ≫
    coherentRealizationOrdinaryAugmentation (LeftConeCat I)

/-- `leftConeDiscreteLabel I` is a geometric equivalence of simplicial categories. -/
theorem isGeometricEquivalence_leftConeDiscreteLabel (I : Type u) [SmallCategory I] :
    SimplicialFunctor.IsGeometricEquivalence (leftConeDiscreteLabel I) :=
  isGeometricEquivalence_comp
    (isGeometricEquivalence_of_iso (coherentRealization.mapIso (ordinaryLeftConeIso I).symm))
    (isGeometricEquivalence_coherentRealizationOrdinaryAugmentation (LeftConeCat I))

/-- `leftConeDiscreteLabel I` fits into a strictly commuting label square along
the base inclusion `N(I) ↪ N(I)◁`. -/
theorem leftConeDiscreteLabel_comm (I : Type u) [SmallCategory I] :
    coherentRealization.map (simplicialLeftConeDiagram.app (nerve I)) ≫
        leftConeDiscreteLabel I =
      coherentRealizationOrdinaryAugmentation I ≫
        discreteSimplicialMap (leftConeIncl I).toCatHom := by
  unfold leftConeDiscreteLabel
  rw [← Category.assoc, ← coherentRealization.map_comp]
  have hbase : simplicialLeftConeDiagram.app (nerve I) ≫ (ordinaryLeftConeIso I).inv =
      nerveMap (leftConeIncl I) := by
    rw [Iso.comp_inv_eq]
    exact (ordinaryLeftConeIso_base I).symm
  rw [hbase]
  exact coherentRealizationOrdinaryAugmentation_naturality (leftConeIncl I)

/-- The marked unstraightening over `N(I)◁` of an ordinary contravariant marked
diagram `F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet`. -/
abbrev leftConeUnstraightening {I : Type u} [SmallCategory I]
    (F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u}) :
    MarkedSSetOver (simplicialLeftCone (nerve I)) :=
  (coherentMarkedUnstraighteningFunctor (leftConeDiscreteLabel I)).obj
    ((discreteMarkedPresheafFunctor (LeftConeCat I)).obj F)

/-- The underlying projection `Un⁺(F) ⟶ N(I)◁` of the left-cone unstraightening. -/
abbrev leftConeUnstraighteningProjection {I : Type u} [SmallCategory I]
    (F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u}) :
    (leftConeUnstraightening F).left.obj ⟶ simplicialLeftCone (nerve I) :=
  (leftConeUnstraightening F).hom.hom

private theorem rlp_markedAnodyne_leftConeUnstraightening {I : Type u} [SmallCategory I]
    (F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u})
    (hF : ∀ z : (LeftConeCat I)ᵒᵖ, (F.obj z).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ (F.obj z).obj,
        e ∈ (F.obj z).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    markedAnodyne.rlp (leftConeUnstraightening F).hom := by
  obtain ⟨_, projective, _, _, _, _, _, _, _, _, _⟩ :=
    exists_originalMarkedStraighteningQuillenEquivalence.{u}
  let D := discreteCat (LeftConeCat I)
  let : ModelCategory (MarkedSimplicialPresheafDiagram D) := projective D
  let G := (discreteMarkedPresheafFunctor (LeftConeCat I)).obj F
  have hproj : MarkedSimplicialPresheafDiagram.projectiveFibrations D (terminal.from G) := by
    obtain ⟨MA, _, _, hAF, hAFib, _⟩ := exists_absoluteMarkedModelCategory.{u}
    intro d
    let : ModelCategory MarkedSSet.{u} := MA
    have hfd : IsFibrant (G.value d) := (hAFib (G.value d)).2 (hF (op d))
    have ht : IsTerminal ((evaluate d).obj (⊤_ (MarkedSimplicialPresheafDiagram D))) := by
      let : (evaluate d).IsRightAdjoint := (freeMarkedEvaluationAdjunction d).isRightAdjoint
      exact terminalIsTerminal.isTerminalObj (evaluate d)
    have hfib : fibrations MarkedSSet.{u} (component (terminal.from G) d) :=
      (fibration_iff _).1 ((isFibrant_iff_of_isTerminal (component (terminal.from G) d) ht).1 hfd)
    rw [hAF, inf_comm] at hfib
    exact hfib
  let R := coherentMarkedUnstraighteningFunctor (leftConeDiscreteLabel I)
  let := (coherentMarkedStraighteningAdjunction (leftConeDiscreteLabel I)).rightAdjoint_preservesLimits
  let t := terminalIsTerminal.isTerminalObj R
  let e := t.uniqueUpToIso (Over.mkIdTerminal (X := MarkedSSet.sharp.obj (simplicialLeftCone (nerve I))))
  have he : (R.map (terminal.from G)).left ≫ e.hom.left = (R.obj G).hom := by
    have hw := Over.w (R.map (terminal.from G) ≫ e.hom)
    change ((R.map (terminal.from G)).left ≫ e.hom.left) ≫ 𝟙 _ = (R.obj G).hom at hw
    rwa [Category.comp_id] at hw
  have hrlp := coherentMarkedUnstraightening_rlp_markedAnodyne (leftConeDiscreteLabel I)
    (terminal.from G) hproj
  rw [← he]
  exact (markedAnodyne.rlp.cancel_right_of_respectsIso _ _).2 hrlp

/-- For a pointwise fibrant diagram `F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet`, the
unstraightened projection `Un⁺(F) ⟶ N(I)◁` is a Cartesian fibration. -/
theorem isCartesianFibration_leftConeUnstraighteningProjection {I : Type u} [SmallCategory I]
    (F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u})
    (hF : ∀ z : (LeftConeCat I)ᵒᵖ, (F.obj z).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ (F.obj z).obj,
        e ∈ (F.obj z).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    IsCartesianFibration (leftConeUnstraighteningProjection F) :=
  ((rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1
    (rlp_markedAnodyne_leftConeUnstraightening F hF)).1

/-- For any object `X` over a left cone `K◁` whose structure map has the right
lifting property against marked anodyne maps (in particular, any unstraightening
of a projectively fibrant diagram), the base-change counit `(X ×_{K◁} K) ⟶ X`
is a Cartesian equivalence over `K◁` if and only if the naturally marked
inclusion `leftConeRestrictionInclusion` of its underlying Cartesian fibration
is a Cartesian equivalence over `K◁`. -/
theorem isCartesianEquivalence_counit_leftCone_iff_leftConeRestrictionInclusion
    {K : SSet.{u}} (X : MarkedSSetOver (simplicialLeftCone K))
    (hX : markedAnodyne.rlp X.hom) (hp : IsCartesianFibration X.hom.hom) :
    IsCartesianEquivalence
        ((Over.mapPullbackAdj (MarkedSSet.sharp.map (simplicialLeftConeDiagram.app K))).counit.app X) ↔
      IsCartesianEquivalence (leftConeRestrictionInclusion X.hom.hom hp) := by
  let ι := simplicialLeftConeDiagram.app K
  let p := X.hom.hom
  have hm : X.left = natural p hp := by
    obtain ⟨_, hm'⟩ := (rlp_markedAnodyne_toSharp_iff_eq_natural X.left p).1 hX
    exact hm'
  let N := MarkedSSetOver.mk (natural p hp) p
  let e : X ≅ N := Over.isoMk (eqToIso hm) (by
    apply MarkedSSet.hom_ext
    have hid : (eqToHom hm).hom = 𝟙 X.left.obj := by
      change MarkedSSet.forget.map (eqToHom hm) = _
      rw [eqToHom_map]
      rfl
    exact (congrArg (· ≫ p) hid).trans (Category.id_comp _))
  let L := Over.map (MarkedSSet.sharp.map ι)
  let R := Over.pullback (MarkedSSet.sharp.map ι)
  let adj := Over.mapPullbackAdj (MarkedSSet.sharp.map ι)
  let pb := IsPullback.of_hasPullback p ι
  let hpb := isPullback_naturalHom_of_isPullback pb hp
  let j : MarkedSSetOver.mk (natural (pullback.snd p ι) (isCartesianFibration_leftConeRestriction p hp))
      (pullback.snd p ι) ≅ R.obj N :=
    Over.isoMk hpb.isoPullback hpb.isoPullback_hom_snd
  have hj : L.map j.hom ≫ adj.counit.app N = leftConeRestrictionInclusion p hp := by
    apply Over.OverMorphism.ext
    exact hpb.isoPullback_hom_fst
  have hnat : L.map (R.map e.hom) ≫ adj.counit.app N = adj.counit.app X ≫ e.hom := by
    simpa only [Functor.comp_map, Functor.id_map] using adj.counit.naturality e.hom
  have h1 : IsCartesianEquivalence (adj.counit.app X) ↔ IsCartesianEquivalence (adj.counit.app N) := by
    constructor
    · intro h
      exact (cartesianEquivalences _).of_precomp _ _ (isCartesianEquivalence_of_isIso _)
        (hnat.symm ▸ (cartesianEquivalences _).comp_mem _ _ h (isCartesianEquivalence_of_isIso _))
    · intro h
      exact (cartesianEquivalences _).of_postcomp _ _ (isCartesianEquivalence_of_isIso _)
        (hnat ▸ (cartesianEquivalences _).comp_mem _ _ (isCartesianEquivalence_of_isIso _) h)
  have h2 : IsCartesianEquivalence (adj.counit.app N) ↔
      IsCartesianEquivalence (leftConeRestrictionInclusion p hp) := by
    rw [← hj]
    exact ⟨fun h ↦ (cartesianEquivalences _).comp_mem _ _ (isCartesianEquivalence_of_isIso _) h,
      fun h ↦ (cartesianEquivalences _).of_precomp _ _ (isCartesianEquivalence_of_isIso _) h⟩
  exact h1.trans h2

/-- **Homotopy-colimit ↔ Condition (2) comparison via HTT Theorem 3.2.0.1.**
For any small category `I`, any pointwise-fibrant contravariant marked diagram
`F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet`, and any projectively cofibrant replacement
`q : Q ⟶ F|_{Iᵒᵖ}`, the canonical colimit comparison map `colimit Q ⟶ F(cone)`
is an absolute Cartesian equivalence if and only if the unstraightened
Cartesian fibration `Un⁺(F) ⟶ N(I)◁` satisfies condition (2) of HTT 3.3.4.2. -/
theorem absoluteCartesianEquivalences_colimitDesc_iff_isCartesianEquivalence_leftConeRestrictionInclusion
    {I : Type u} [SmallCategory I]
    (F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u})
    (hF : ∀ z : (LeftConeCat I)ᵒᵖ, (F.obj z).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ (F.obj z).obj,
        e ∈ (F.obj z).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct)
    (Q : Iᵒᵖ ⥤ MarkedSSet.{u})
    (hQ : ∀ {I₀ : Iᵒᵖ ⥤ MarkedSSet.{u}} (hI₀ : IsInitial I₀),
      ((MarkedSSet.cofibrations.rlp).functorCategory Iᵒᵖ).llp (hI₀.to Q))
    (q : Q ⟶ (leftConeIncl I).op ⋙ F)
    (hq : ∀ x : Iᵒᵖ, MarkedSSet.absoluteCartesianEquivalences (q.app x)) :
    MarkedSSet.absoluteCartesianEquivalences
      (colimit.desc Q ((Cocone.precompose q).obj (leftConeCocone F))) ↔
    MarkedSSet.IsCartesianEquivalence
      (MarkedSSet.leftConeRestrictionInclusion
        (leftConeUnstraighteningProjection F)
        (isCartesianFibration_leftConeUnstraighteningProjection F hF)) := by
  let i := discreteSimplicialMap (leftConeIncl I).toCatHom
  let q' : (discreteMarkedPresheafFunctor I).obj Q ⟶
      (restrict i).obj ((discreteMarkedPresheafFunctor (LeftConeCat I)).obj F) :=
    (discreteMarkedPresheafFunctor I).map q ≫
      (discreteMarkedPresheafRestrictIso (leftConeIncl I)).inv.app F
  have hq' : projectiveWeakEquivalences (discreteCat I) q' := by
    intro x
    have hcomp : component q' x = q.app (op x) := by
      apply MarkedSSet.hom_ext
      rw [component_hom]
      change SimplicialPresheafDiagram.component
        (((discreteMarkedPresheafFunctor I).map q).hom ≫
          ((discreteMarkedPresheafRestrictIso (leftConeIncl I)).inv.app F).hom) x = _
      rw [SimplicialPresheafDiagram.component_comp]
      change (discretePresheafMap (Functor.whiskerRight q MarkedSSet.forget)).mapValue x ≫
        (discreteRestrictInv (leftConeIncl I) F).mapValue x = _
      rw [discretePresheafMap_component, discreteRestrictInv_component]
      exact Category.comp_id (q.app (op (show I from x))).hom
    rw [hcomp]
    exact hq (op x)
  have h1 := projectiveWeakEquivalences_leftConeExtendTranspose_iff F Q q hq
  have h2 := projectiveWeakEquivalences_extendTranspose_iff_isCartesianEquivalence_unstraighteningCounit
    (simplicialLeftConeDiagram.app (nerve I)) i
    (coherentRealizationOrdinaryAugmentation I) (leftConeDiscreteLabel I)
    (isGeometricEquivalence_coherentRealizationOrdinaryAugmentation I)
    (isGeometricEquivalence_leftConeDiscreteLabel I)
    (leftConeDiscreteLabel_comm I)
    ((discreteMarkedPresheafFunctor (LeftConeCat I)).obj F)
    (fun d ↦ hF (op d))
    ((discreteMarkedPresheafFunctor I).obj Q)
    (fun hJ₀ ↦ projectiveCofibrations_discreteMarkedPresheaf_of_functorCategory initialIsInitial
      (hQ initialIsInitial) hJ₀)
    q' hq'
  have h3 := isCartesianEquivalence_counit_leftCone_iff_leftConeRestrictionInclusion
    (leftConeUnstraightening F) (rlp_markedAnodyne_leftConeUnstraightening F hF)
    (isCartesianFibration_leftConeUnstraighteningProjection F hF)
  exact h1.symm.trans (h2.trans h3)

end LeftConeLabelsAndCounit

/-! ### Section 3: HTT Theorem 4.2.4.1 full equivalence and ambient nerve comparison -/

section BifibrantCoconeReflection

set_option backward.isDefEq.respectTransparency false

open scoped CategoryTheory.Join CategoryTheory.Prod

private theorem isInitial_homotopyCategory_of_isHInitial {X : SSet.{u}} {y : X _⦋0⦌}
    (h : SimplicialMap.IsHInitial y) :
    Nonempty (IsInitial (HomotopyCategory.mk y)) := by
  rw [SimplicialMap.isHInitial_iff toSimplicialGeometricHomotopyCategory] at h
  have u (x : X _⦋0⦌) : Unique (HomotopyCategory.mk y ⟶ HomotopyCategory.mk x) := by
    let : Unique (toSimplicialGeometricHomotopyCategory.obj Δ[0] ⟶ _) :=
      isTerminalEquivUnique _ _ (h x).some _
    exact (localizedCoherentHomEquiv toSimplicialGeometricHomotopyCategory y x).symm.unique
  have hom (a : X.HomotopyCategory) : Nonempty (HomotopyCategory.mk y ⟶ a) := by
    induction a using HomotopyCategory.rec with
    | mk x => exact ⟨(u x).default⟩
  have sub (a : X.HomotopyCategory) (f g : HomotopyCategory.mk y ⟶ a) : f = g := by
    induction a using HomotopyCategory.rec with
    | mk x => exact (u x).uniq f |>.trans ((u x).uniq g).symm
  exact ⟨IsInitial.ofUniqueHom (fun a ↦ Classical.choice (hom a)) fun a f ↦ sub a _ _⟩

/-- Dual of `WeakExponentialLimit.isIso_limit_apex_edge`: a cocone edge whose
endpoints are both colimit diagrams projects to an invertible edge at the apex. -/
private theorem isIso_colimit_apex_edge {K C : SSet.{u}} [C.Quasicategory]
    (q : simplicialJoin K Δ[1] ⟶ C)
    (h : ∀ i : Fin 2, IsColimitDiagram
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ q)) :
    IsIso (HomotopyCategory.homMk (Edge.mk'
      (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ q)))) := by
  let b := simplicialJoinInl K Δ[1] ≫ q
  let a := (simplicialUndercategoryHomEquiv b Δ[1]).symm ⟨q, rfl⟩
  have ha : (simplicialUndercategoryHomEquiv b Δ[1] a).val = q := by
    rw [show a = _ from rfl, Equiv.apply_symm_apply]
  have initial {p : K ⟶ C} (v : (simplicialUndercategory p) _⦋0⦌)
      (hv : IsColimitDiagram (simplicialUndercategoryVertexEquiv p v).val) :
      SimplicialMap.IsHInitial v := by
    obtain ⟨⟨c, rfl⟩, rfl⟩ := (simplicialUndercategoryVertexEquiv p).symm.surjective v
    rw [Equiv.apply_symm_apply] at hv
    exact (isColimitDiagram_iff_isHInitial c).1 hv
  have hi (i : Fin 2) : Nonempty (IsInitial (HomotopyCategory.mk
      ((simplicialUndercategory b).δ i (SSet.yonedaEquiv a)))) := by
    apply isInitial_homotopyCategory_of_isHInitial
    apply initial
    rw [simplicialUndercategoryVertexEquiv_apply_val, ← stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_apply, simplicialUndercategoryHomEquiv_naturality, ha]
    exact h i
  obtain ⟨hs⟩ := hi 1
  obtain ⟨ht⟩ := hi 0
  let e := Edge.mk' (SSet.yonedaEquiv a)
  let : IsIso (HomotopyCategory.homMk e) :=
    ⟨ht.to _, hs.hom_ext _ _, ht.hom_ext _ _⟩
  rw [← ha, ← simplicialUndercategoryProjection_homEquiv, SSet.yonedaEquiv_comp]
  have aux {x y : C _⦋0⦌} (d : Edge x y) : IsIso (HomotopyCategory.homMk d) →
      IsIso (HomotopyCategory.homMk (Edge.mk' d.edge)) := by
    obtain ⟨s, rfl, rfl⟩ := d
    exact id
  apply aux (e.map (simplicialUndercategoryProjection b))
  exact (SSet.mapHomotopyCategory (simplicialUndercategoryProjection b)).map_isIso
    (HomotopyCategory.homMk e)

private theorem nerve_hom_ext {A B : Type (u + 1)} [SmallCategory A] [SmallCategory B]
    {f g : nerve A ⟶ nerve B}
    (h : ∀ {x y : A} (α : x ⟶ y),
      f.app (op ⦋1⦌) (ComposableArrows.mk₁ α) = g.app (op ⦋1⦌) (ComposableArrows.mk₁ α)) :
    f = g := by
  let E := (Functor.equivCatHom A B).trans nerveFunctor.fullyfaithful.homEquiv
  obtain ⟨F, rfl⟩ := E.surjective f
  obtain ⟨G, rfl⟩ := E.surjective g
  change nerveMap F = nerveMap G
  have hobj : ∀ x : A, F.obj x = G.obj x := fun x ↦
    congrArg (fun c : ComposableArrows B 1 ↦ c.obj 0) (h (𝟙 x))
  have hFG : F = G := by
    refine CategoryTheory.Functor.ext hobj (fun x y α ↦ ?_)
    have hα : (nerveMap F).app (op ⦋1⦌) (ComposableArrows.mk₁ α) =
        (nerveMap G).app (op ⦋1⦌) (ComposableArrows.mk₁ α) := h α
    rw [nerveMap_app_mk₁, nerveMap_app_mk₁] at hα
    exact CategoryTheory.Functor.congr_hom hα (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  rw [hFG]

private def lowerRightConeAsSmall (I : Type u) [SmallCategory I] :
    OrdinaryRightCone (AsSmall.{u + 1} I) ⥤ OrdinaryRightCone I :=
  Join.mapPair AsSmall.down ((Functor.const _).obj (ULift.up 0))

private def lowerRightConeAsSmallNerve (I : Type u) [SmallCategory I] :
    nerve (OrdinaryRightCone (AsSmall.{u + 1} I)) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone I)) where
  app _ := ↾fun σ ↦ ULift.up (σ ⋙ lowerRightConeAsSmall I)
  naturality _ _ _ := rfl

private theorem liftedRightConeIso_apex_general (I : Type u) [SmallCategory I] :
    simplicialRightConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) ≫
        (liftedRightConeIso.{u, u + 1} I).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map
        (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex I)) : Δ[0] ⟶ _) := by
  rw [Iso.comp_inv_eq, Category.assoc, liftedRightConeIso, Iso.trans_hom, Functor.mapIso_hom,
    ← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).map _), ← Functor.map_comp,
    OrdinaryRightCone.nerveIso_hom_apex]
  change _ = _ ≫ (SSet.uliftFunctor.{u + 1, u}).map
    (LeanFormalizations.Quasicategories.simplicialJoinInr (nerve I) Δ[0]) ≫ _
  rw [uliftJoinStdIso, Iso.trans_hom, ← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).map _),
    uliftJoinIso_inr, Iso.eq_inv_comp]
  exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
    (𝟙 ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I))) (uliftStdIso.{u, u + 1} ⦋0⦌).hom).symm

/-- Compatibility of the raised and `AsSmall`-indexed right-cone charts for any
small category `I` (removing the poset assumption of `BifibrantCoconeComparison`). -/
private theorem rightConeChartAsSmall_eq (I : Type u) [SmallCategory I] :
    WeakExponentialLimit.coconeChart (AsSmall.{u + 1} I) ≫ lowerRightConeAsSmallNerve I =
      simplicialRightConeFunctor.map (nerveAsSmallIso.{u, u, u + 1} I).inv ≫
        (liftedRightConeIso.{u, u + 1} I).inv := by
  change (OrdinaryRightCone.nerveIso (AsSmall.{u + 1} I)).inv ≫ lowerRightConeAsSmallNerve I = _
  apply (cancel_epi (OrdinaryRightCone.nerveIso (AsSmall.{u + 1} I)).hom).1
  apply (cancel_mono (nerveAsSmallIso.{u, u, u + 1} (OrdinaryRightCone I)).hom).1
  rw [Iso.hom_inv_id_assoc]
  let lhs : nerve (OrdinaryRightCone (AsSmall.{u + 1} I)) ⟶
      nerve (AsSmall.{u + 1} (OrdinaryRightCone I)) :=
    lowerRightConeAsSmallNerve I ≫ (nerveAsSmallIso.{u, u, u + 1} (OrdinaryRightCone I)).hom
  let rhs : nerve (OrdinaryRightCone (AsSmall.{u + 1} I)) ⟶
      nerve (AsSmall.{u + 1} (OrdinaryRightCone I)) :=
    (OrdinaryRightCone.nerveIso (AsSmall.{u + 1} I)).hom ≫
      simplicialRightConeFunctor.map (nerveAsSmallIso.{u, u, u + 1} I).inv ≫
        (liftedRightConeIso.{u, u + 1} I).inv ≫
          (nerveAsSmallIso.{u, u, u + 1} (OrdinaryRightCone I)).hom
  have hbase : nerveMap (OrdinaryRightCone.incl (AsSmall.{u + 1} I)) ≫ lhs =
      nerveMap (OrdinaryRightCone.incl (AsSmall.{u + 1} I)) ≫ rhs := by
    have hrhs : nerveMap (OrdinaryRightCone.incl (AsSmall.{u + 1} I)) ≫ rhs =
        (nerveAsSmallIso.{u, u, u + 1} I).inv ≫
          (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (OrdinaryRightCone.incl I)) ≫
            (nerveAsSmallIso.{u, u, u + 1} (OrdinaryRightCone I)).hom := by
      dsimp only [rhs]
      rw [← Category.assoc, OrdinaryRightCone.nerveIso_hom_base, ← Category.assoc,
        ← simplicialRightConeDiagram.naturality, Category.assoc, ← liftedRightConeIso_base,
        Category.assoc, Iso.hom_inv_id_assoc]
      rfl
    rw [hrhs]
    ext n σ
    rfl
  have hapex : (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex (AsSmall.{u + 1} I))) :
        Δ[0] ⟶ _) ≫ lhs =
      (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex (AsSmall.{u + 1} I))) :
        Δ[0] ⟶ _) ≫ rhs := by
    have hrhs : (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex (AsSmall.{u + 1} I))) :
          Δ[0] ⟶ _) ≫ rhs =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
          (SSet.uliftFunctor.{u + 1, u}).map
            (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex I)) : Δ[0] ⟶ _) ≫
            (nerveAsSmallIso.{u, u, u + 1} (OrdinaryRightCone I)).hom := by
      dsimp only [rhs]
      rw [← Category.assoc, OrdinaryRightCone.nerveIso_hom_apex, ← Category.assoc,
        ← simplicialRightConePoint.naturality]
      change (𝟙 Δ[0] ≫ simplicialRightConePoint.app _) ≫ _ = _
      rw [Category.id_comp, ← Category.assoc _ (liftedRightConeIso.{u, u + 1} I).inv,
        liftedRightConeIso_apex_general, Category.assoc]
    rw [hrhs]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    apply ComposableArrows.ext₀
    rfl
  have hobj (Z : OrdinaryRightCone (AsSmall.{u + 1} I)) :
      lhs.app (op ⦋0⦌) (nerveEquiv.symm Z) = rhs.app (op ⦋0⦌) (nerveEquiv.symm Z) := by
    cases Z with
    | left x =>
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hbase (op ⦋0⦌)) (nerveEquiv.symm x)
    | right a =>
      have ha : a = ULift.up 0 := Subsingleton.elim a _
      subst ha
      have h0 := congrArg SSet.yonedaEquiv hapex
      rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h0
  change lhs = rhs
  apply nerve_hom_ext
  intro X Y α
  cases X with
  | left x =>
    cases Y with
    | left y =>
      cases α with
      | left _ _ f =>
        simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveMap_app_mk₁] using
          ConcreteCategory.congr_hom (NatTrans.congr_app hbase (op ⦋1⦌)) (ComposableArrows.mk₁ f)
    | right a =>
      have h0L : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 0 =
          (rhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 0 := by
        have hL := ConcreteCategory.congr_hom
          (lhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (ComposableArrows.mk₁ α)
        have hR := ConcreteCategory.congr_hom
          (rhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (ComposableArrows.mk₁ α)
        exact congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0)
          (hL.symm.trans ((hobj _).trans hR))
      have h1L : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 1 =
          (rhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 1 := by
        have hL := ConcreteCategory.congr_hom
          (lhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (ComposableArrows.mk₁ α)
        have hR := ConcreteCategory.congr_hom
          (rhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (ComposableArrows.mk₁ α)
        exact congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0)
          (hL.symm.trans ((hobj _).trans hR))
      refine ComposableArrows.ext₁ h0L h1L ?_
      have hsub : ∀ u v : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).left ⟶
          (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).right, u = v := by
        change ∀ u v : AsSmall.up.{u, u, u + 1}.obj (Join.left (AsSmall.down.obj x)) ⟶
            AsSmall.up.{u, u, u + 1}.obj (OrdinaryRightCone.apex I), u = v
        intro u v
        apply ULift.ext
        change (show PUnit from u.down) = (show PUnit from v.down)
        rfl
      exact hsub _ _
  | right a =>
    cases Y with
    | left y => exact PEmpty.elim α
    | right b =>
      have h0L : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 0 =
          (rhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 0 := by
        have hL := ConcreteCategory.congr_hom
          (lhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (ComposableArrows.mk₁ α)
        have hR := ConcreteCategory.congr_hom
          (rhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (ComposableArrows.mk₁ α)
        exact congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0)
          (hL.symm.trans ((hobj _).trans hR))
      have h1L : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 1 =
          (rhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 1 := by
        have hL := ConcreteCategory.congr_hom
          (lhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (ComposableArrows.mk₁ α)
        have hR := ConcreteCategory.congr_hom
          (rhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (ComposableArrows.mk₁ α)
        exact congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0)
          (hL.symm.trans ((hobj _).trans hR))
      refine ComposableArrows.ext₁ h0L h1L ?_
      have hsub : ∀ u v : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).left ⟶
          (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).right, u = v := by
        change ∀ u v : AsSmall.up.{u, u, u + 1}.obj (OrdinaryRightCone.apex I) ⟶
            AsSmall.up.{u, u, u + 1}.obj (OrdinaryRightCone.apex I), u = v
        intro u v
        apply ULift.ext
        apply ULift.ext
        exact Subsingleton.elim _ _
      exact hsub _ _

/-- Identify `bifibrantCoconeNerve c` with the ordinary `nerveCoconeDiagram`
indexed by `AsSmall.{u + 1} I` composed with `ordinaryToSimplicialNerve`. -/
private theorem bifibrantCoconeNerve_eq_asSmall {I : Type u} [SmallCategory I]
    {A : Type (u + 1)} [Category.{u} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]
    {F : I ⥤ BifibrantObject A} (c : Cocone F) :
    nerveCoconeDiagram (((liftedBifibrantOrdinary A).mapCocone c).whisker AsSmall.down) ≫
        ordinaryToSimplicialNerve (WeakExponentialLimit.BifibrantOrdinary A) =
      simplicialRightConeFunctor.map (nerveAsSmallIso.{u, u, u + 1} I).inv ≫
        bifibrantCoconeNerve c := by
  let d := (liftedBifibrantOrdinary A).mapCocone c
  have eq : coconeJoinExtension ((Functor.const (ULift.{u + 1} (Fin 1))).obj (d.whisker AsSmall.down)) =
      lowerRightConeAsSmall I ⋙ ordinaryRightConeExtension.{u, u + 1} d := by
    refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) (fun x y f ↦ ?_)
    cases f <;> simp only [eqToHom_refl, Category.id_comp, Category.comp_id] <;> rfl
  rw [WeakExponentialLimit.nerveCoconeDiagram_eq_coconeChart, eq, bifibrantCoconeNerve,
    strictCoconeNerve, ← Category.assoc (simplicialRightConeFunctor.map _),
    ← rightConeChartAsSmall_eq, Category.assoc, Category.assoc]
  congr 1

/-- Objectwise and apex weak equivalences between bifibrant cocones on any small
category `I` preserve and reflect `IsColimitDiagram` of their bifibrant cocone
nerves. -/
theorem isColimitDiagram_bifibrantCoconeNerve_iff_of_weakEquivalences
    {I : Type u} [SmallCategory I]
    {A : Type (u + 1)} [Category.{u} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]
    (hA : IsSimplicialModelCategory.{u} A)
    {F F' : I ⥤ BifibrantObject A} {c : Cocone F} {c' : Cocone F'}
    (p : F ⟶ F') (a : c.pt ⟶ c'.pt)
    (w : ∀ j, c.ι.app j ≫ a = p.app j ≫ c'.ι.app j)
    (hp : ∀ j, WeakEquivalence (p.app j).hom) (ha : WeakEquivalence a.hom) :
    IsColimitDiagram (bifibrantCoconeNerve c) ↔ IsColimitDiagram (bifibrantCoconeNerve c') := by
  let : (modelBifibrantNerve.{u, u + 1, u} A).Quasicategory :=
    bifibrantNerve_quasicategory.{u, u + 1, u, 0} A hA
  rw [isColimitDiagram_iff_of_iso (nerveAsSmallIso.{u, u, u + 1} I).symm (bifibrantCoconeNerve c),
    isColimitDiagram_iff_of_iso (nerveAsSmallIso.{u, u, u + 1} I).symm (bifibrantCoconeNerve c')]
  change IsColimitDiagram (simplicialRightConeFunctor.map (nerveAsSmallIso.{u, u, u + 1} I).inv ≫
      bifibrantCoconeNerve c) ↔
    IsColimitDiagram (simplicialRightConeFunctor.map (nerveAsSmallIso.{u, u, u + 1} I).inv ≫
      bifibrantCoconeNerve c')
  have heq : functionSpaceIsoClass
      (simplicialRightConeFunctor.map (nerveAsSmallIso.{u, u, u + 1} I).inv ≫
        bifibrantCoconeNerve c) =
      functionSpaceIsoClass
      (simplicialRightConeFunctor.map (nerveAsSmallIso.{u, u, u + 1} I).inv ≫
        bifibrantCoconeNerve c') := by
    rw [← bifibrantCoconeNerve_eq_asSmall c, ← bifibrantCoconeNerve_eq_asSmall c']
    let L := liftedBifibrantOrdinary A
    refine WeakExponentialLimit.functionSpaceIsoClass_nerveCoconeDiagram_eq
      (Functor.whiskerLeft AsSmall.down.{u, u, u + 1} (Functor.whiskerRight p L)) (L.map a)
      ?_ _ ?_ ?_
    · intro j
      exact (L.map_comp _ _).symm.trans ((congrArg L.map (w (AsSmall.down.obj j))).trans (L.map_comp _ _))
    · intro j
      let := hp (AsSmall.down.obj j)
      exact WeakExponentialLimit.isIso_bifibrantEdge hA (p.app (AsSmall.down.obj j))
    · let := ha
      exact WeakExponentialLimit.isIso_bifibrantEdge hA a
  exact ⟨WeakExponentialLimit.isColimitDiagram_of_functionSpaceIsoClass_eq heq,
    WeakExponentialLimit.isColimitDiagram_of_functionSpaceIsoClass_eq heq.symm⟩

/-- A morphism between two bifibrant cocones on the same small diagram whose
bifibrant cocone nerves are both colimit diagrams is a weak equivalence on apexes. -/
theorem weakEquivalence_of_bifibrantCoconeNerve_colimits
    {I : Type u} [SmallCategory I]
    {A : Type (u + 1)} [Category.{u} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]
    (hA : IsSimplicialModelCategory.{u} A)
    {F : I ⥤ BifibrantObject A} {c d : Cocone F} (a : c ⟶ d)
    (hc : IsColimitDiagram (bifibrantCoconeNerve c))
    (hd : IsColimitDiagram (bifibrantCoconeNerve d)) :
    WeakEquivalence a.hom.hom := by
  let : (modelBifibrantNerve.{u, u + 1, u} A).Quasicategory :=
    bifibrantNerve_quasicategory.{u, u + 1, u, 0} A hA
  let D := WeakExponentialLimit.BifibrantOrdinary A
  let L := liftedBifibrantOrdinary A
  let F' : AsSmall.{u + 1} I ⥤ D := AsSmall.down ⋙ F ⋙ L
  let c' : Cocone F' := (L.mapCocone c).whisker AsSmall.down
  let d' : Cocone F' := (L.mapCocone d).whisker AsSmall.down
  let a' : c' ⟶ d' :=
    { hom := L.map a.hom
      w := fun j ↦ (L.map_comp _ _).symm.trans (congrArg L.map (a.w (AsSmall.down.obj j))) }
  let r : nerve D ⟶ modelBifibrantNerve.{u, u + 1, u} A := ordinaryToSimplicialNerve D
  let e : (simplicialUndercategory (nerveMap F')) _⦋1⦌ :=
    (nerveCoconeComparison F').app (op ⦋1⦌) (ComposableArrows.mk₁ a')
  let q : simplicialJoin (nerve (AsSmall.{u + 1} I)) Δ[1] ⟶ nerve D :=
    (simplicialUndercategoryHomEquiv (nerveMap F') Δ[1] (SSet.yonedaEquiv.symm e)).val
  have hend : ∀ i : Fin 2, IsColimitDiagram
      (simplicialJoinBifunctor.map (𝟙 (nerve (AsSmall.{u + 1} I)) ×ₘ stdSimplex.δ i) ≫ q ≫ r) := by
    intro i
    rw [← Category.assoc]
    have hstep : simplicialJoinBifunctor.map (𝟙 (nerve (AsSmall.{u + 1} I)) ×ₘ stdSimplex.δ i) ≫ q =
        (simplicialUndercategoryHomEquiv (nerveMap F') Δ[0]
          (SSet.yonedaEquiv.symm ((simplicialUndercategory (nerveMap F')).δ i e))).val := by
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, simplicialUndercategoryHomEquiv_naturality]
    have hδ : (simplicialUndercategory (nerveMap F')).δ i e =
        (nerveCoconeComparison F').app (op ⦋0⦌) ((nerve (Cocone F')).δ i (ComposableArrows.mk₁ a')) :=
      (ConcreteCategory.congr_hom ((nerveCoconeComparison F').naturality (SimplexCategory.δ i).op)
        (ComposableArrows.mk₁ a')).symm
    rw [hstep, hδ]
    fin_cases i
    · have h0 : (nerve (Cocone F')).δ (0 : Fin 2) (ComposableArrows.mk₁ a') = nerveEquiv.symm d' :=
        ComposableArrows.ext₀ rfl
      have h0' : (simplicialUndercategoryHomEquiv (nerveMap F') Δ[0]
          (SSet.yonedaEquiv.symm ((nerveCoconeComparison F').app (op ⦋0⦌)
            ((nerve (Cocone F')).δ (0 : Fin 2) (ComposableArrows.mk₁ a'))))).val =
          nerveCoconeDiagram d' := by
        rw [h0, ← nerveCoconeDiagram_homEquiv d']
      change IsColimitDiagram ((simplicialUndercategoryHomEquiv (nerveMap F') Δ[0]
        (SSet.yonedaEquiv.symm ((nerveCoconeComparison F').app (op ⦋0⦌)
          ((nerve (Cocone F')).δ (0 : Fin 2) (ComposableArrows.mk₁ a'))))).val ≫ r)
      rw [h0', bifibrantCoconeNerve_eq_asSmall d]
      exact (isColimitDiagram_iff_of_iso (nerveAsSmallIso.{u, u, u + 1} I).symm _).1 hd
    · have h1 : (nerve (Cocone F')).δ (1 : Fin 2) (ComposableArrows.mk₁ a') = nerveEquiv.symm c' :=
        ComposableArrows.ext₀ rfl
      have h1' : (simplicialUndercategoryHomEquiv (nerveMap F') Δ[0]
          (SSet.yonedaEquiv.symm ((nerveCoconeComparison F').app (op ⦋0⦌)
            ((nerve (Cocone F')).δ (1 : Fin 2) (ComposableArrows.mk₁ a'))))).val =
          nerveCoconeDiagram c' := by
        rw [h1, ← nerveCoconeDiagram_homEquiv c']
      change IsColimitDiagram ((simplicialUndercategoryHomEquiv (nerveMap F') Δ[0]
        (SSet.yonedaEquiv.symm ((nerveCoconeComparison F').app (op ⦋0⦌)
          ((nerve (Cocone F')).δ (1 : Fin 2) (ComposableArrows.mk₁ a'))))).val ≫ r)
      rw [h1', bifibrantCoconeNerve_eq_asSmall c]
      exact (isColimitDiagram_iff_of_iso (nerveAsSmallIso.{u, u, u + 1} I).symm _).1 hc
  have hiso := isIso_colimit_apex_edge (q ≫ r) hend
  have hapex : SSet.yonedaEquiv (simplicialJoinInr (nerve (AsSmall.{u + 1} I)) Δ[1] ≫ q ≫ r) =
      WeakExponentialLimit.bifibrantEdge a.hom := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    have hproj : simplicialJoinInr (nerve (AsSmall.{u + 1} I)) Δ[1] ≫ q =
        SSet.yonedaEquiv.symm e ≫ simplicialUndercategoryProjection (nerveMap F') :=
      (simplicialUndercategoryProjection_homEquiv (nerveMap F') (SSet.yonedaEquiv.symm e)).symm
    rw [hproj, ← SSet.yonedaEquiv_symm_comp (X := nerve (Cocone F')) (n := ⦋1⦌)
        (ComposableArrows.mk₁ a') (nerveCoconeComparison F'),
      Category.assoc, nerveCoconeComparison_projection, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, nerveMap_app_mk₁]
    rfl
  rw [hapex] at hiso
  exact WeakExponentialLimit.weakEquivalence_of_isIso_bifibrantEdge hA a.hom hiso

end BifibrantCoconeReflection

section AbsoluteMarkedColimitComparison

set_option backward.isDefEq.respectTransparency false

open MarkedSSet CatInfinityMarkedModel

/-- Canonical choice of the absolute marked model structure on `MarkedSSet.{u}`
from `exists_absoluteMarkedModelCategory`. -/
@[instance_reducible] def canonicalAbsoluteMarkedModel : ModelCategory MarkedSSet.{u} :=
  (exists_absoluteMarkedModelCategory.{u}).choose

theorem canonicalAbsoluteMarkedModel_cof :
    letI : ModelCategory MarkedSSet.{u} := canonicalAbsoluteMarkedModel.{u}
    HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations :=
  (exists_absoluteMarkedModelCategory.{u}).choose_spec.1

theorem canonicalAbsoluteMarkedModel_weq :
    letI : ModelCategory MarkedSSet.{u} := canonicalAbsoluteMarkedModel.{u}
    HomotopicalAlgebra.weakEquivalences MarkedSSet.{u} =
      MarkedSSet.absoluteCartesianEquivalences :=
  (exists_absoluteMarkedModelCategory.{u}).choose_spec.2.1

theorem canonicalAbsoluteMarkedModel_fib :
    letI : ModelCategory MarkedSSet.{u} := canonicalAbsoluteMarkedModel.{u}
    ∀ X : MarkedSSet.{u},
      HomotopicalAlgebra.IsFibrant X ↔
        X.obj.Quasicategory ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
          e ∈ X.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct :=
  (exists_absoluteMarkedModelCategory.{u}).choose_spec.2.2.2.1

/-- **HTT Theorem 4.2.4.1 (full equivalence)** for `MarkedSSet.{u}` with the
absolute marked model structure and sharp enrichment on any small category `I`. -/
theorem isColimitDiagram_bifibrantCoconeNerve_iff_weakEquivalence_colimitDesc
    [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)
    {I : Type u} [SmallCategory I]
    (Q : I ⥤ MarkedSSet.{u})
    (hProj : projectiveCofibrations I MarkedSSet.{u}
      ((Functor.isInitialConst I initialIsInitial).to Q))
    (hQ : ∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j))
    (c : Cocone Q) (hc : IsCofibrant c.pt ∧ IsFibrant c.pt) :
    letI : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
    letI : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} := sharpEnrichedOrdinaryCategory
    IsColimitDiagram (bifibrantCoconeNerve (A := SharpEnrichment.{u})
      (pointwiseBifibrantCocone (A := SharpEnrichment.{u}) (F := Q) hQ c hc)) ↔
      MarkedSSet.absoluteCartesianEquivalences (colimit.desc Q c) := by
  let : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
  let : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} := sharpEnrichedOrdinaryCategory
  let : HasColimitsOfShape I SharpEnrichment.{u} := inferInstanceAs (HasColimitsOfShape I MarkedSSet.{u})
  have hSimp : IsSimplicialModelCategory.{u} SharpEnrichment.{u} :=
    absoluteMarked_isSimplicialModelCategory hC hW
  have hTest := OriginalModelSmallColimits.projectiveColimitNerveTest_sharp hC hW
  constructor
  · intro hcolim
    let fac := factorizationData (trivialCofibrations MarkedSSet.{u})
      (fibrations MarkedSSet.{u}) (terminal.from (colimit Q))
    let R : MarkedSSet.{u} := fac.Z
    let r : colimit Q ⟶ R := fac.i
    have hrTriv : trivialCofibrations MarkedSSet.{u} r := fac.hi
    have hrWeq : WeakEquivalence r := (weakEquivalence_iff r).2 hrTriv.2
    have hRFib : IsFibrant R :=
      (isFibrant_iff_of_isTerminal fac.p terminalIsTerminal).2 ((fibration_iff _).2 fac.hp)
    have hR : IsCofibrant R ∧ IsFibrant R := ⟨allCofibrant hC R, hRFib⟩
    let c₀ : Cocone Q :=
      { pt := R
        ι :=
          { app := fun j ↦ colimit.ι Q j ≫ r
            naturality := fun {i j} f ↦ by
              change Q.map f ≫ colimit.ι Q j ≫ r = (colimit.ι Q i ≫ r) ≫ 𝟙 R
              rw [Category.comp_id, colimit.w_assoc] } }
    have hdesc₀ : colimit.desc Q c₀ = r := by
      apply colimit.hom_ext; intro j
      exact colimit.ι_desc c₀ j
    have hc₀Weq : WeakEquivalence (colimit.desc Q c₀) := hdesc₀.symm ▸ hrWeq
    have hc₀Colim : IsColimitDiagram (bifibrantCoconeNerve (A := SharpEnrichment.{u})
        (pointwiseBifibrantCocone (A := SharpEnrichment.{u}) (F := Q) hQ c₀ hR)) :=
      hTest I Q hProj hQ c₀ hR hc₀Weq
    have : IsFibrant c.pt := hc.2
    have hsq : CommSq (colimit.desc Q c) r (terminal.from c.pt) (terminal.from R) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    have hllp : HasLiftingProperty r (terminal.from c.pt) :=
      hasLiftingProperty_of_wfs r (terminal.from c.pt) hrTriv (mem_fibrations _)
    let : hsq.HasLift := hllp.sq_hasLift hsq
    let f : R ⟶ c.pt := hsq.lift
    have hrf : r ≫ f = colimit.desc Q c := hsq.fac_left
    let a : pointwiseBifibrantCocone (A := SharpEnrichment.{u}) (F := Q) hQ c₀ hR ⟶
        pointwiseBifibrantCocone (A := SharpEnrichment.{u}) (F := Q) hQ c hc :=
      { hom := ObjectProperty.homMk f
        w := fun j ↦ by
          apply ObjectProperty.hom_ext
          change (colimit.ι Q j ≫ r) ≫ f = c.ι.app j
          rw [Category.assoc, hrf, colimit.ι_desc] }
    have hfWeq : WeakEquivalence f :=
      weakEquivalence_of_bifibrantCoconeNerve_colimits hSimp a hc₀Colim hcolim
    rw [← hW, ← hrf]
    exact (weakEquivalences MarkedSSet.{u}).comp_mem r f
      ((weakEquivalence_iff r).1 hrWeq) ((weakEquivalence_iff f).1 hfWeq)
  · intro hw
    have : WeakEquivalence (colimit.desc Q c) := (weakEquivalence_iff _).2 (hW.symm ▸ hw)
    exact hTest I Q hProj hQ c hc this

/-- Canonical classifying nerve `(N(I)◁)↑ ⟶ ambientOppositeCatInfinity.{u}`
associated to a pointwise-fibrant diagram `F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u}`. -/
def leftConeAmbientNerve {I : Type u} [SmallCategory I]
    (F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u})
    (hF : ∀ z : (LeftConeCat I)ᵒᵖ, (F.obj z).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ (F.obj z).obj,
        e ∈ (F.obj z).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone (nerve I)) ⟶
      ambientOppositeCatInfinity.{u} :=
  letI : ModelCategory MarkedSSet.{u} := canonicalAbsoluteMarkedModel.{u}
  letI : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
  letI : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} := sharpEnrichedOrdinaryCategory
  let hC := canonicalAbsoluteMarkedModel_cof.{u}
  let hFib := canonicalAbsoluteMarkedModel_fib.{u}
  let hObj : ∀ x : Iᵒᵖ, IsCofibrant (((leftConeIncl I).op ⋙ F).obj x) ∧
      IsFibrant (((leftConeIncl I).op ⋙ F).obj x) :=
    fun _ ↦ ⟨allCofibrant hC _, (hFib _).2 (hF _)⟩
  let hApex : IsCofibrant (leftConeCocone F).pt ∧ IsFibrant (leftConeCocone F).pt :=
    ⟨allCofibrant hC _, (hFib _).2 (hF _)⟩
  let cNerve : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Iᵒᵖ)) ⟶
      catInfinity.{u} :=
    bifibrantCoconeNerve (A := SharpEnrichment.{u})
      (pointwiseBifibrantCocone (A := SharpEnrichment.{u}) hObj (leftConeCocone F) hApex) ≫
      (CatInfinityMarkedModel.nerveIso hC hFib).inv
  let baseOpIso : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)).op ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve Iᵒᵖ) :=
    uliftOpIso.{u, u + 1} (nerve I) ≪≫
      (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso I).symm
  let cNerve' : simplicialRightCone (((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)).op) ⟶
      catInfinity.{u} :=
    simplicialRightConeFunctor.map baseOpIso.hom ≫ cNerve
  (uliftLeftConeIso.{u, u + 1} (nerve I)).hom ≫
    opFunctorCompOpFunctorIso.inv.app (simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I))) ≫
      opFunctor.map (simplicialLeftConeOpIso ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I))).hom ≫
        opFunctor.map cNerve' ≫ catInfinity.oppositeIso.hom

/-- `leftConeAmbientNerve F hF` satisfies condition `(1)` (`ClassifierLeftConeIsLimit`)
if and only if the bifibrant cocone nerve of `leftConeCocone F` is a colimit
diagram in the bifibrant nerve of `MarkedSSet.{u}`. -/
theorem classifierLeftConeIsLimit_leftConeAmbientNerve_iff_isColimitDiagram
    {I : Type u} [SmallCategory I]
    (F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u})
    (hF : ∀ z : (LeftConeCat I)ᵒᵖ, (F.obj z).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ (F.obj z).obj,
        e ∈ (F.obj z).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    letI : ModelCategory MarkedSSet.{u} := canonicalAbsoluteMarkedModel.{u}
    letI : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
    letI : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} := sharpEnrichedOrdinaryCategory
    ClassifierLeftConeIsLimit (leftConeAmbientNerve F hF) ↔
      IsColimitDiagram (bifibrantCoconeNerve (A := SharpEnrichment.{u})
        (pointwiseBifibrantCocone (A := SharpEnrichment.{u})
          (fun _ : Iᵒᵖ ↦ ⟨allCofibrant canonicalAbsoluteMarkedModel_cof _,
            (canonicalAbsoluteMarkedModel_fib _).2 (hF _)⟩)
          (leftConeCocone F)
          ⟨allCofibrant canonicalAbsoluteMarkedModel_cof _,
            (canonicalAbsoluteMarkedModel_fib _).2 (hF _)⟩)) := by
  let : ModelCategory MarkedSSet.{u} := canonicalAbsoluteMarkedModel.{u}
  let : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
  let : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} := sharpEnrichedOrdinaryCategory
  let hC := canonicalAbsoluteMarkedModel_cof.{u}
  let hW := canonicalAbsoluteMarkedModel_weq.{u}
  let hFib := canonicalAbsoluteMarkedModel_fib.{u}
  let hObj : ∀ x : Iᵒᵖ, IsCofibrant (((leftConeIncl I).op ⋙ F).obj x) ∧
      IsFibrant (((leftConeIncl I).op ⋙ F).obj x) :=
    fun _ ↦ ⟨allCofibrant hC _, (hFib _).2 (hF _)⟩
  let hApex : IsCofibrant (leftConeCocone F).pt ∧ IsFibrant (leftConeCocone F).pt :=
    ⟨allCofibrant hC _, (hFib _).2 (hF _)⟩
  let bNerve := bifibrantCoconeNerve (A := SharpEnrichment.{u})
    (pointwiseBifibrantCocone (A := SharpEnrichment.{u}) hObj (leftConeCocone F) hApex)
  let cNerve : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Iᵒᵖ)) ⟶
      catInfinity.{u} :=
    bNerve ≫ (CatInfinityMarkedModel.nerveIso hC hFib).inv
  let baseOpIso : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)).op ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve Iᵒᵖ) :=
    uliftOpIso.{u, u + 1} (nerve I) ≪≫
      (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso I).symm
  let cNerve' : simplicialRightCone (((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)).op) ⟶
      catInfinity.{u} :=
    simplicialRightConeFunctor.map baseOpIso.hom ≫ cNerve
  let L := simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I))
  let sIso := simplicialLeftConeOpIso ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I))
  let q : L ⟶ ambientOppositeCatInfinity.{u} :=
    opFunctorCompOpFunctorIso.inv.app L ≫
      opFunctor.map sIso.hom ≫ opFunctor.map cNerve' ≫ catInfinity.oppositeIso.hom
  have hq : (uliftLeftConeIso.{u, u + 1} (nerve I)).inv ≫ leftConeAmbientNerve F hF = q := by
    unfold leftConeAmbientNerve
    simp only [Iso.inv_hom_id_assoc]
    rfl
  change IsLimitDiagram ((uliftLeftConeIso.{u, u + 1} (nerve I)).inv ≫ leftConeAmbientNerve F hF) ↔
    IsColimitDiagram bNerve
  rw [hq, isLimitDiagram_iff_isColimitDiagram_opposite]
  have hop : oppositeLimitConeDiagram q =
      cNerve' ≫ (opFunctorCompOpFunctorIso.inv.app catInfinity.{u} ≫
        opFunctor.map catInfinity.oppositeIso.hom) := by
    unfold oppositeLimitConeDiagram
    dsimp only [q]
    simp only [Functor.map_comp]
    let R := simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)).op
    have hnat : opFunctor.map (opFunctor.map cNerve') =
        opFunctorCompOpFunctorIso.hom.app R ≫ cNerve' ≫
          opFunctorCompOpFunctorIso.inv.app catInfinity.{u} := by
      have hn : opFunctor.map (opFunctor.map cNerve') ≫
          opFunctorCompOpFunctorIso.hom.app catInfinity.{u} =
          opFunctorCompOpFunctorIso.hom.app R ≫ cNerve' :=
        opFunctorCompOpFunctorIso.hom.naturality cNerve'
      calc
        opFunctor.map (opFunctor.map cNerve')
            = opFunctor.map (opFunctor.map cNerve') ≫
                (opFunctorCompOpFunctorIso.hom.app catInfinity.{u} ≫
                  opFunctorCompOpFunctorIso.inv.app catInfinity.{u}) := by
              rw [Iso.hom_inv_id_app]
              exact (Category.comp_id _).symm
        _ = (opFunctor.map (opFunctor.map cNerve') ≫
              opFunctorCompOpFunctorIso.hom.app catInfinity.{u}) ≫
              opFunctorCompOpFunctorIso.inv.app catInfinity.{u} := by
              rw [Category.assoc]
        _ = (opFunctorCompOpFunctorIso.hom.app R ≫ cNerve') ≫
              opFunctorCompOpFunctorIso.inv.app catInfinity.{u} := by rw [hn]
        _ = opFunctorCompOpFunctorIso.hom.app R ≫ cNerve' ≫
              opFunctorCompOpFunctorIso.inv.app catInfinity.{u} := by rw [Category.assoc]
    have hnatS : opFunctor.map (opFunctor.map sIso.hom) =
        opFunctorCompOpFunctorIso.hom.app L.op ≫ sIso.hom ≫
          opFunctorCompOpFunctorIso.inv.app R := by
      have hn : opFunctor.map (opFunctor.map sIso.hom) ≫
          opFunctorCompOpFunctorIso.hom.app R =
          opFunctorCompOpFunctorIso.hom.app L.op ≫ sIso.hom :=
        opFunctorCompOpFunctorIso.hom.naturality sIso.hom
      calc
        opFunctor.map (opFunctor.map sIso.hom)
            = opFunctor.map (opFunctor.map sIso.hom) ≫
                (opFunctorCompOpFunctorIso.hom.app R ≫
                  opFunctorCompOpFunctorIso.inv.app R) := by
              rw [Iso.hom_inv_id_app]
              exact (Category.comp_id _).symm
        _ = (opFunctor.map (opFunctor.map sIso.hom) ≫
              opFunctorCompOpFunctorIso.hom.app R) ≫
              opFunctorCompOpFunctorIso.inv.app R := by
              rw [Category.assoc]
        _ = (opFunctorCompOpFunctorIso.hom.app L.op ≫ sIso.hom) ≫
              opFunctorCompOpFunctorIso.inv.app R := by rw [hn]
        _ = opFunctorCompOpFunctorIso.hom.app L.op ≫ sIso.hom ≫
              opFunctorCompOpFunctorIso.inv.app R := by rw [Category.assoc]
    have hcancel : opFunctor.map (opFunctorCompOpFunctorIso.inv.app L) ≫
        opFunctorCompOpFunctorIso.hom.app L.op = 𝟙 L.op := by
      ext d x
      rfl
    have hcancelR : opFunctorCompOpFunctorIso.inv.app R ≫
        opFunctorCompOpFunctorIso.hom.app R = 𝟙 R :=
      Iso.inv_hom_id_app opFunctorCompOpFunctorIso R
    calc
      sIso.inv ≫ opFunctor.map (opFunctorCompOpFunctorIso.inv.app L) ≫
          opFunctor.map (opFunctor.map sIso.hom) ≫
          opFunctor.map (opFunctor.map cNerve') ≫ opFunctor.map catInfinity.oppositeIso.hom
          = sIso.inv ≫ (opFunctor.map (opFunctorCompOpFunctorIso.inv.app L) ≫
              opFunctorCompOpFunctorIso.hom.app L.op) ≫ sIso.hom ≫
              (opFunctorCompOpFunctorIso.inv.app R ≫ opFunctorCompOpFunctorIso.hom.app R) ≫
              cNerve' ≫ (opFunctorCompOpFunctorIso.inv.app catInfinity.{u} ≫
                opFunctor.map catInfinity.oppositeIso.hom) := by
            rw [hnat, hnatS]; simp only [Category.assoc]
      _ = sIso.inv ≫ sIso.hom ≫ cNerve' ≫ (opFunctorCompOpFunctorIso.inv.app catInfinity.{u} ≫
            opFunctor.map catInfinity.oppositeIso.hom) := by
            rw [hcancel, hcancelR, Category.id_comp, Category.id_comp]
      _ = cNerve' ≫ (opFunctorCompOpFunctorIso.inv.app catInfinity.{u} ≫
            opFunctor.map catInfinity.oppositeIso.hom) := by
            rw [Iso.inv_hom_id_assoc]
  rw [hop]
  have : (modelBifibrantNerve.{u, u + 1, u} SharpEnrichment.{u}).Quasicategory :=
    bifibrantNerve_quasicategory.{u, u + 1, u, 0} SharpEnrichment.{u}
      (absoluteMarked_isSimplicialModelCategory hC hW)
  have : ambientOppositeCatInfinity.{u}.op.Quasicategory := quasicategory_op
  rw [isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _)]
  have h1 : IsColimitDiagram cNerve' ↔ IsColimitDiagram cNerve :=
    (isColimitDiagram_iff_of_iso baseOpIso cNerve).symm
  rw [h1]
  exact isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso _) bNerve

end AbsoluteMarkedColimitComparison

/-! ### Section 4: Main Part (b) comparison theorems for HTT Proposition 3.3.4.2 -/

section MainComparison

set_option backward.isDefEq.respectTransparency false

open MarkedSSet CatInfinityMarkedModel

/-- **HTT Proposition 3.3.4.2, Part (b) (strict diagram form).**
For any small category `I` and any pointwise-fibrant contravariant marked
diagram `F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet`, the canonical classifying nerve
`leftConeAmbientNerve F hF : (N(I)◁)↑ ⟶ Cat∞ᵒᵖ` satisfies condition `(1)`
(`ClassifierLeftConeIsLimit`) if and only if the unstraightened Cartesian
fibration `Un⁺(F) ⟶ N(I)◁` satisfies condition `(2)`
(`MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion ...)`). -/
theorem classifierLeftConeIsLimit_leftConeAmbientNerve_iff_isCartesianEquivalence_leftConeRestrictionInclusion
    {I : Type u} [SmallCategory I]
    (F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u})
    (hF : ∀ z : (LeftConeCat I)ᵒᵖ, (F.obj z).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ (F.obj z).obj,
        e ∈ (F.obj z).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    ClassifierLeftConeIsLimit (leftConeAmbientNerve F hF) ↔
      MarkedSSet.IsCartesianEquivalence
        (MarkedSSet.leftConeRestrictionInclusion
          (leftConeUnstraighteningProjection F)
          (isCartesianFibration_leftConeUnstraighteningProjection F hF)) := by
  let : ModelCategory MarkedSSet.{u} := canonicalAbsoluteMarkedModel.{u}
  let : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
  let : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} := sharpEnrichedOrdinaryCategory
  let : IsLocallyPresentable.{u} MarkedSSet.{u} := MarkedSSet.isLocallyPresentable
  have hC := canonicalAbsoluteMarkedModel_cof.{u}
  have hW := canonicalAbsoluteMarkedModel_weq.{u}
  have hFib := canonicalAbsoluteMarkedModel_fib.{u}
  have hSimp : IsSimplicialModelCategory.{u} SharpEnrichment.{u} :=
    absoluteMarked_isSimplicialModelCategory hC hW
  obtain ⟨I₀, J₀, _, _, hI₀, hJ₀⟩ :=
    OriginalModelSmallColimits.exists_absoluteModel_generators hC hW
  let P := projectiveDiagramModelCategory (J := Iᵒᵖ) (A := MarkedSSet.{u}) I₀ J₀ hI₀ hJ₀
  let : ModelCategory (Iᵒᵖ ⥤ MarkedSSet.{u}) := P
  obtain ⟨hPF, hPW, hPC⟩ := projectiveDiagramModelCategory_classes (J := Iᵒᵖ) I₀ J₀ hI₀ hJ₀
  let Fbase : Iᵒᵖ ⥤ MarkedSSet.{u} := (leftConeIncl I).op ⋙ F
  let fac := factorizationData (cofibrations (Iᵒᵖ ⥤ MarkedSSet.{u}))
    (trivialFibrations (Iᵒᵖ ⥤ MarkedSSet.{u})) (initial.to Fbase)
  let Q : Iᵒᵖ ⥤ MarkedSSet.{u} := fac.Z
  let q : Q ⟶ Fbase := fac.p
  have hQCof : IsCofibrant Q :=
    (isCofibrant_iff _).2 ((cofibration_iff _).2 (by
      rw [initialIsInitial.hom_ext (initial.to Q) fac.i]
      exact fac.hi))
  have hQProj : projectiveCofibrations Iᵒᵖ MarkedSSet.{u}
      ((Functor.isInitialConst Iᵒᵖ initialIsInitial).to Q) :=
    OriginalModelSmallColimits.projectiveCofibrations_of_isCofibrant hPF hPW Q
  have hQLLP : ∀ {I₁ : Iᵒᵖ ⥤ MarkedSSet.{u}} (hI₁ : IsInitial I₁),
      ((MarkedSSet.cofibrations.rlp).functorCategory Iᵒᵖ).llp (hI₁.to Q) := by
    intro I₁ hI₁
    have htriv : trivialFibrations MarkedSSet.{u} = MarkedSSet.cofibrations.rlp := by
      rw [← hC, cofibrations_rlp]
    have h1 : (cofibrations (Iᵒᵖ ⥤ MarkedSSet.{u})) (hI₁.to Q) :=
      (cofibration_iff _).1 ((isCofibrant_iff_of_isInitial (hI₁.to Q) hI₁).1 hQCof)
    rw [hPC] at h1
    have hpf : projectiveFibrations Iᵒᵖ MarkedSSet.{u} ⊓ diagramWeakEquivalences Iᵒᵖ MarkedSSet.{u} =
        (MarkedSSet.cofibrations.rlp).functorCategory Iᵒᵖ := by
      ext X Y f
      change (∀ j, fibrations MarkedSSet.{u} (f.app j)) ∧
          (∀ j, weakEquivalences MarkedSSet.{u} (f.app j)) ↔
        (∀ j, MarkedSSet.cofibrations.rlp (f.app j))
      simp only [← htriv, trivialFibrations, ← forall_and]
      rfl
    rwa [projectiveCofibrations, hpf] at h1
  have hqTrivFib : ∀ x : Iᵒᵖ, trivialFibrations MarkedSSet.{u} (q.app x) := by
    intro x
    have h := fac.hp
    have h1 : fibrations (Iᵒᵖ ⥤ MarkedSSet.{u}) q := h.1
    have h2 : weakEquivalences (Iᵒᵖ ⥤ MarkedSSet.{u}) q := h.2
    rw [hPF] at h1
    rw [hPW] at h2
    exact ⟨h1 x, h2 x⟩
  have hqWeq : ∀ x : Iᵒᵖ, MarkedSSet.absoluteCartesianEquivalences (q.app x) := by
    intro x
    rw [← hW]
    exact (hqTrivFib x).2
  have hQFib : ∀ x : Iᵒᵖ, IsFibrant (Q.obj x) := by
    intro x
    have hFx : IsFibrant (Fbase.obj x) := (hFib _).2 (hF _)
    have hcomp : fibrations MarkedSSet.{u} (q.app x ≫ terminal.from (Fbase.obj x)) :=
      (fibrations MarkedSSet.{u}).comp_mem _ _ (hqTrivFib x).1 (mem_fibrations _)
    rw [show q.app x ≫ terminal.from (Fbase.obj x) = terminal.from (Q.obj x) from
      terminalIsTerminal.hom_ext _ _] at hcomp
    exact (isFibrant_iff _).2 ((fibration_iff _).2 hcomp)
  let hObjF : ∀ x : Iᵒᵖ, IsCofibrant (Fbase.obj x) ∧ IsFibrant (Fbase.obj x) :=
    fun x ↦ ⟨allCofibrant hC _, (hFib _).2 (hF _)⟩
  let hObjQ : ∀ x : Iᵒᵖ, IsCofibrant (Q.obj x) ∧ IsFibrant (Q.obj x) :=
    fun x ↦ ⟨allCofibrant hC _, hQFib x⟩
  let hApex : IsCofibrant (leftConeCocone F).pt ∧ IsFibrant (leftConeCocone F).pt :=
    ⟨allCofibrant hC _, (hFib _).2 (hF _)⟩
  let cF := leftConeCocone F
  let cQ := (Cocone.precompose q).obj cF
  let qBif : pointwiseBifibrantDiagram (A := SharpEnrichment.{u}) Q hObjQ ⟶
      pointwiseBifibrantDiagram (A := SharpEnrichment.{u}) Fbase hObjF :=
    { app := fun x ↦ ObjectProperty.homMk (q.app x)
      naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (q.naturality f) }
  have hStep1 := classifierLeftConeIsLimit_leftConeAmbientNerve_iff_isColimitDiagram F hF
  have hStep2 : IsColimitDiagram (bifibrantCoconeNerve (A := SharpEnrichment.{u})
        (pointwiseBifibrantCocone (A := SharpEnrichment.{u}) hObjQ cQ hApex)) ↔
      IsColimitDiagram (bifibrantCoconeNerve (A := SharpEnrichment.{u})
        (pointwiseBifibrantCocone (A := SharpEnrichment.{u}) hObjF cF hApex)) :=
    isColimitDiagram_bifibrantCoconeNerve_iff_of_weakEquivalences hSimp qBif (𝟙 _)
      (fun j ↦ ObjectProperty.hom_ext _ (Category.comp_id _))
      (fun j ↦ (weakEquivalence_iff _).2 (hqTrivFib j).2)
      inferInstance
  have hStep3 := isColimitDiagram_bifibrantCoconeNerve_iff_weakEquivalence_colimitDesc
    hC hW Q hQProj hObjQ cQ hApex
  have hStep4 := absoluteCartesianEquivalences_colimitDesc_iff_isCartesianEquivalence_leftConeRestrictionInclusion
    F hF Q (fun hI₁ ↦ hQLLP hI₁) q hqWeq
  exact hStep1.trans (hStep2.symm.trans (hStep3.trans hStep4))

/-- Cartesian equivalences between fibrant objects over `K◁` preserve and reflect
condition `(2)` (`IsCartesianEquivalence` of the base-change counit). -/
theorem isCartesianEquivalence_leftConeRestrictionInclusion_iff_of_cartesianEquivalence
    {K : SSet.{u}} {Xb Yb : SSet.{u}}
    {p : Xb ⟶ simplicialLeftCone K} (hp : IsCartesianFibration p)
    {q : Yb ⟶ simplicialLeftCone K} (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q)
    (hf : IsCartesianEquivalence f) :
    IsCartesianEquivalence (leftConeRestrictionInclusion p hp) ↔
      IsCartesianEquivalence (leftConeRestrictionInclusion q hq) := by
  let S := simplicialLeftCone K
  let ι := simplicialLeftConeDiagram.app K
  let X := MarkedSSetOver.mk (natural p hp) p
  let Y := MarkedSSetOver.mk (natural q hq) q
  have hX : markedAnodyne.rlp X.hom := (rlp_markedAnodyne_toSharp_iff_eq_natural _ _).2 ⟨hp, rfl⟩
  have hY : markedAnodyne.rlp Y.hom := (rlp_markedAnodyne_toSharp_iff_eq_natural _ _).2 ⟨hq, rfl⟩
  have hEquivX := isCartesianEquivalence_counit_leftCone_iff_leftConeRestrictionInclusion X hX hp
  have hEquivY := isCartesianEquivalence_counit_leftCone_iff_leftConeRestrictionInclusion Y hY hq
  obtain ⟨cartesian, _, _, hC, hW, hFib, _, _, _, _, _⟩ :=
    exists_originalMarkedStraighteningQuillenEquivalence.{u}
  let : ModelCategory (MarkedSSetOver K) := cartesian K
  let : ModelCategory (MarkedSSetOver S) := cartesian S
  let adj := Over.mapPullbackAdj (MarkedSSet.sharp.map ι)
  have hQ : IsQuillenAdjunction adj :=
    markedCartesianBaseChange_isQuillenAdjunction ι (hC K) (hC S) (hW K) (hW S)
  have hFX : IsFibrant X :=
    (CartesianModelFibrationDistinction.isFibrant_iff_exists_iso_natural_cartesianModel (hFib S) X).2
      ⟨Xb, p, hp, ⟨Iso.refl _⟩⟩
  have hFY : IsFibrant Y :=
    (CartesianModelFibrationDistinction.isFibrant_iff_exists_iso_natural_cartesianModel (hFib S) Y).2
      ⟨Yb, q, hq, ⟨Iso.refl _⟩⟩
  have hfW : WeakEquivalence f := (weakEquivalence_iff f).2 (by rw [hW S]; exact hf)
  have hRfW : WeakEquivalence ((Over.pullback (MarkedSSet.sharp.map ι)).map f) :=
    hQ.map_fibrant_weakEquivalence f
  have hCX : IsCofibrant ((Over.pullback (MarkedSSet.sharp.map ι)).obj X) :=
    isCofibrant_markedSlice (hC K) _
  have hCY : IsCofibrant ((Over.pullback (MarkedSSet.sharp.map ι)).obj Y) :=
    isCofibrant_markedSlice (hC K) _
  have hLRfW : WeakEquivalence ((Over.map (MarkedSSet.sharp.map ι)).map
      ((Over.pullback (MarkedSSet.sharp.map ι)).map f)) :=
    hQ.map_cofibrant_weakEquivalence _
  have hLRf : IsCartesianEquivalence ((Over.map (MarkedSSet.sharp.map ι)).map
      ((Over.pullback (MarkedSSet.sharp.map ι)).map f)) := by
    have hw := (weakEquivalence_iff _).1 hLRfW
    rwa [hW S] at hw
  have hnat : (Over.map (MarkedSSet.sharp.map ι)).map
        ((Over.pullback (MarkedSSet.sharp.map ι)).map f) ≫ adj.counit.app Y =
      adj.counit.app X ≫ f := by
    simpa only [Functor.comp_map, Functor.id_map] using adj.counit.naturality f
  have hMid : IsCartesianEquivalence (adj.counit.app X) ↔ IsCartesianEquivalence (adj.counit.app Y) := by
    constructor
    · intro h
      exact (cartesianEquivalences S).of_precomp _ _ hLRf
        (hnat.symm ▸ (cartesianEquivalences S).comp_mem _ _ h hf)
    · intro h
      exact (cartesianEquivalences S).of_postcomp _ _ hf
        (hnat ▸ (cartesianEquivalences S).comp_mem _ _ hLRf h)
  exact hEquivX.symm.trans (hMid.trans hEquivY)

private def isoNaturalOfRlp {S : SSet.{u}} (X : MarkedSSetOver S)
    (hX : markedAnodyne.rlp X.hom) (hp : IsCartesianFibration X.hom.hom) :
    X ≅ MarkedSSetOver.mk (natural X.hom.hom hp) X.hom.hom :=
  have hm : X.left = natural X.hom.hom hp :=
    ((rlp_markedAnodyne_toSharp_iff_eq_natural X.left X.hom.hom).1 hX).2
  Over.isoMk (eqToIso hm) (by
    apply MarkedSSet.hom_ext
    have hid : (eqToHom hm).hom = 𝟙 X.left.obj := by
      change MarkedSSet.forget.map (eqToHom hm) = _
      rw [eqToHom_map]
      rfl
    exact (congrArg (· ≫ X.hom.hom) hid).trans (Category.id_comp _))

/-- **HTT Proposition 3.3.4.2, Part (b) (integration form for Part (a)).**
Given a Cartesian fibration `p : Xb ⟶ N(I)◁`, a classifying diagram
`χ : (N(I)◁)↑ ⟶ Cat∞ᵒᵖ`, and a pointwise-fibrant strict model
`F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet` whose classifying nerve `leftConeAmbientNerve F hF`
is homotopic to `χ` and whose unstraightening `leftConeUnstraightening F` is
connected to `X̄♮` by a Cartesian equivalence over `N(I)◁` (in either direction),
condition `(1)` for `χ` holds if and only if condition `(2)` holds for `p`. -/
theorem classifierLeftConeIsLimit_iff_isCartesianEquivalence_leftConeRestrictionInclusion_of_strictModel
    {I : Type u} [SmallCategory I] {Xb : SSet.{u}}
    (p : Xb ⟶ simplicialLeftCone (nerve I)) (hp : IsCartesianFibration p)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone (nerve I)) ⟶
      ambientOppositeCatInfinity.{u})
    (F : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u})
    (hF : ∀ z : (LeftConeCat I)ᵒᵖ, (F.obj z).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ (F.obj z).obj,
        e ∈ (F.obj z).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct)
    (hχ : AreHomotopic χ (leftConeAmbientNerve F hF))
    (hpF : (∃ f : MarkedSSetOver.mk (natural p hp) p ⟶ leftConeUnstraightening F,
        IsCartesianEquivalence f) ∨
      (∃ f : leftConeUnstraightening F ⟶ MarkedSSetOver.mk (natural p hp) p,
        IsCartesianEquivalence f)) :
    ClassifierLeftConeIsLimit χ ↔
      MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion p hp) := by
  have h1 : ClassifierLeftConeIsLimit χ ↔ ClassifierLeftConeIsLimit (leftConeAmbientNerve F hF) :=
    isLimitDiagram_iff_of_areHomotopic (hχ.comp_left (uliftLeftConeIso.{u, u + 1} (nerve I)).inv)
  let eUn := isoNaturalOfRlp (leftConeUnstraightening F)
    (rlp_markedAnodyne_leftConeUnstraightening F hF)
    (isCartesianFibration_leftConeUnstraighteningProjection F hF)
  have h2 : MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion p hp) ↔
      MarkedSSet.IsCartesianEquivalence
        (MarkedSSet.leftConeRestrictionInclusion
          (leftConeUnstraighteningProjection F)
          (isCartesianFibration_leftConeUnstraighteningProjection F hF)) := by
    rcases hpF with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact isCartesianEquivalence_leftConeRestrictionInclusion_iff_of_cartesianEquivalence
        hp (isCartesianFibration_leftConeUnstraighteningProjection F hF) (f ≫ eUn.hom)
        ((cartesianEquivalences _).comp_mem _ _ hf (isCartesianEquivalence_of_isIso _))
    · exact (isCartesianEquivalence_leftConeRestrictionInclusion_iff_of_cartesianEquivalence
        (isCartesianFibration_leftConeUnstraighteningProjection F hF) hp (eUn.inv ≫ f)
        ((cartesianEquivalences _).comp_mem _ _ (isCartesianEquivalence_of_isIso _) hf)).symm
  exact h1.trans ((classifierLeftConeIsLimit_leftConeAmbientNerve_iff_isCartesianEquivalence_leftConeRestrictionInclusion F hF).trans h2.symm)

/-- **HTT Proposition 3.3.4.2, Part (b) (marked simplicial presheaf form).**
For any projectively fibrant `D : MarkedSimplicialPresheafDiagram (discreteCat (LeftConeCat I))`,
condition `(1)` for `leftConeAmbientNerve (ordinaryOfDiscreteMarkedPresheaf D)` holds
if and only if condition `(2)` holds for the unstraightening `Un⁺(D) ⟶ N(I)◁`. -/
theorem classifierLeftConeIsLimit_discretePresheaf_iff_isCartesianEquivalence_leftConeRestrictionInclusion
    {I : Type u} [SmallCategory I]
    (D : MarkedSimplicialPresheafDiagram (discreteCat (LeftConeCat I)))
    (hD : ∀ d : discreteCat (LeftConeCat I), (D.value d).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ (D.value d).obj,
        e ∈ (D.value d).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    let F := ordinaryOfDiscreteMarkedPresheaf D
    let hF : ∀ z : (LeftConeCat I)ᵒᵖ, (F.obj z).obj.Quasicategory ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ (F.obj z).obj,
          e ∈ (F.obj z).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct :=
      fun z ↦ hD z.unop
    let pD := ((coherentMarkedUnstraighteningFunctor (leftConeDiscreteLabel I)).obj D).hom.hom
    have hpD : IsCartesianFibration pD := by
      have hiso := (coherentMarkedUnstraighteningFunctor (leftConeDiscreteLabel I)).mapIso
        (discreteOrdinaryIso D)
      have hrlp : markedAnodyne.rlp
          ((coherentMarkedUnstraighteningFunctor (leftConeDiscreteLabel I)).obj D).hom := by
        have hcomp : hiso.hom.left ≫ ((coherentMarkedUnstraighteningFunctor
            (leftConeDiscreteLabel I)).obj D).hom = (leftConeUnstraightening F).hom :=
          Over.w hiso.hom
        have h1 := rlp_markedAnodyne_leftConeUnstraightening F hF
        rw [← hcomp] at h1
        exact (markedAnodyne.rlp.cancel_left_of_respectsIso hiso.hom.left _).1 h1
      exact ((rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1 hrlp).1
    ClassifierLeftConeIsLimit (leftConeAmbientNerve F hF) ↔
      MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion pD hpD) := by
  intro F hF pD hpD
  have hiso := (coherentMarkedUnstraighteningFunctor (leftConeDiscreteLabel I)).mapIso
    (discreteOrdinaryIso D)
  have hrlp : markedAnodyne.rlp
      ((coherentMarkedUnstraighteningFunctor (leftConeDiscreteLabel I)).obj D).hom := by
    have hcomp : hiso.hom.left ≫ ((coherentMarkedUnstraighteningFunctor
        (leftConeDiscreteLabel I)).obj D).hom = (leftConeUnstraightening F).hom :=
      Over.w hiso.hom
    have h1 := rlp_markedAnodyne_leftConeUnstraightening F hF
    rw [← hcomp] at h1
    exact (markedAnodyne.rlp.cancel_left_of_respectsIso hiso.hom.left _).1 h1
  let eD := isoNaturalOfRlp ((coherentMarkedUnstraighteningFunctor (leftConeDiscreteLabel I)).obj D)
    hrlp hpD
  exact classifierLeftConeIsLimit_iff_isCartesianEquivalence_leftConeRestrictionInclusion_of_strictModel
    pD hpD (leftConeAmbientNerve F hF) F hF (AreHomotopic.refl _)
    (Or.inr ⟨hiso.hom ≫ eD.hom,
      (cartesianEquivalences _).comp_mem _ _ (isCartesianEquivalence_of_isIso _)
        (isCartesianEquivalence_of_isIso _)⟩)

end MainComparison

end

end HigherToposTheory
