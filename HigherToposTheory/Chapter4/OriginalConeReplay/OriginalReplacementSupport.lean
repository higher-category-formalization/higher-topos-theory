module

import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalRepresentableDiagram
import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalDiagramModels
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeProjectiveEvaluation
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativePresheafEvaluation
import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralDiagramEvaluation
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramModel
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeRepresentableYoneda
import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralPairTransfer

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.NativeCoherentOpposite (O)
open scoped Simplicial

namespace HigherToposTheory.StrictEnrichedCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

local instance (priority := 2000) coneSquareKanOrdinaryEnrichment :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) coneSquareKanEnrichment :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance coneComparisonKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}
  (c : StrictEnrichedCocone F)

local notation "B" => EnrichedCat.of SSet C
local notation "Idx" => EnrichedCat.of SSet I
local notation "Psh" => StrictEnrichedCocone.Presheaves (NativeCoherentOpposite.O B)
local notation "D" => EnrichedFunctorCategory SSet (NativeCoherentOpposite.O Idx) Psh

private abbrev nativeProjective := nativeProjectiveDiagrams (NativeCoherentOpposite.O B) (NativeCoherentOpposite.O Idx)
private abbrev nativeInjective := nativeInjectiveDiagrams (NativeCoherentOpposite.O B) (NativeCoherentOpposite.O Idx)
local instance coneComparisonCoefficientModel : ModelCategory Psh := (coefficientProjectiveModel (NativeCoherentOpposite.O B)).model
local instance coneComparisonProjectiveModel : ModelCategory D := (nativeProjective (I := I) (C := C)).model

private abbrev coefficientSupport := StrictSimplicialDiagrams.bifibrantObjects (representableSupport B)

private abbrev literalSupport :=
  diagramsIn (NativeCoherentOpposite.O Idx) (coefficientSupport (C := C))

private theorem coefficientCofibrations_eq :
    cofibrations Psh = EnrichedFunctorCategory.projectiveCofibrations (V := SSet.{u}) (C := (NativeCoherentOpposite.O B)ᵒᵖ)
      (A := SSet.{u}) := by
  rw [← trivialFibrations_llp]
  have hf : fibrations Psh = EnrichedFunctorCategory.projectiveFibrations (V := SSet.{u})
      (C := (NativeCoherentOpposite.O B)ᵒᵖ) (A := SSet.{u}) :=
    (coefficientProjectiveModel (NativeCoherentOpposite.O B)).fibrations_eq
  have hw : weakEquivalences Psh = EnrichedFunctorCategory.diagramWeakEquivalences (V := SSet.{u})
      (C := (NativeCoherentOpposite.O B)ᵒᵖ) (A := SSet.{u}) :=
    (coefficientProjectiveModel (NativeCoherentOpposite.O B)).weakEquivalences_eq
  exact congrArg (fun p : MorphismProperty Psh ↦ p.llp) (congrArg₂ (· ⊓ ·) hf hw)

private theorem covariantRepresentableProperty
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) (x : C) :
    coefficientSupport (C := C) (covariantRepresentableObject (C := B) x) := by
  refine ⟨⟨x, ⟨Iso.refl _⟩⟩, ?_, ?_⟩
  · exact SimplicialPresheaf.nativeYoneda_projectiveCofibrant coefficientCofibrations_eq (op x)
  · exact SimplicialPresheaf.nativeYoneda_projectiveFibrant (coefficientProjectiveModel (NativeCoherentOpposite.O B)).fibrations_eq
      (op x) (fun y ↦ hC x y.unop)

private def diagonalRepresentableObject
    (hK : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) (x : C) :
    (literalSupport (I := I) (C := C)).FullSubcategory :=
  ⟨presheafDiagonal (I := I) (covariantRepresentableObject (C := B) x),
    fun _ ↦ covariantRepresentableProperty hK x⟩

private def originalFibrantReplacementObject
    (hK : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)
    {R : D} (r : covariantRepresentableDiagram (F := F) ⟶ R)
    (hr : letI := (nativeInjective (I := I) (C := C)).model; trivialCofibrations D r)
    (hR : letI := (nativeInjective (I := I) (C := C)).model; IsFibrant R) :
    (literalSupport (I := I) (C := C)).FullSubcategory := by
  refine ⟨R, fun i ↦ ?_⟩
  have hvalue : coefficientSupport (C := C) ((covariantRepresentableDiagram (F := F)).toEnrichedFunctor.obj i) :=
    covariantRepresentableProperty hK (F.obj i.unop)
  have hcof : EnrichedFunctorCategory.injectiveCofibrations (V := SSet.{u})
      (C := NativeCoherentOpposite.O Idx) (A := Psh) r := by
    let := (nativeInjective (I := I) (C := C)).model
    rw [← (nativeInjective (I := I) (C := C)).cofibrations_eq]
    exact hr.1
  have hw : EnrichedFunctorCategory.diagramWeakEquivalences (V := SSet.{u})
      (C := NativeCoherentOpposite.O Idx) (A := Psh) r := by
    let := (nativeInjective (I := I) (C := C)).model
    rw [← (nativeInjective (I := I) (C := C)).weakEquivalences_eq]
    exact hr.2
  let E : D ⥤ Psh := EnrichedFunctorCategory.evaluation (V := SSet.{u})
    (C := NativeCoherentOpposite.O Idx) (A := Psh) i
  let m := E.map r
  let : WeakEquivalence m := (weakEquivalence_iff _).2 (hw i)
  let : Cofibration m := (cofibration_iff _).2 (hcof i)
  let := hvalue.2.1
  let q := (weakEquivalences Psh).Q
  let : IsIso (q.map m) := Localization.inverts q _ _ (hw i)
  refine ⟨representableSupport_replete B _ _ hvalue.1 ⟨asIso (q.map m)⟩, isCofibrant_of_cofibration m, ?_⟩
  exact nativeModel_projectiveFibrant_components (NativeCoherentOpposite.O B) (NativeCoherentOpposite.O Idx)
    (Y := R) (nativeModel_projectiveFibrant_of_injective (NativeCoherentOpposite.O B) (NativeCoherentOpposite.O Idx) hR) i

end

end HigherToposTheory.StrictEnrichedCocone
