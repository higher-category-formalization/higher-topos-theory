module

import all HigherToposTheory.Chapter4.OriginalConeReplay.NativePresheafEvaluation
import all HigherToposTheory.Chapter4.OriginalConeReplay.ReplacementHomData
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeModelHom
import all HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.NativeCoherentOpposite (O)

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

local instance (priority := 2000) originalDiagramsKanOrdinaryEnrichment :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) originalDiagramsKanEnrichment :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance originalDiagramsKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

variable (B I : SmallSimplicialCategory.{u})

local notation "Psh" => StrictEnrichedCocone.Presheaves
local notation "D" => EnrichedFunctorCategory SSet I (Psh B)

local instance originalCoefficientModel : ModelCategory (Psh B) := (coefficientProjectiveModel B).model
local instance originalCoefficientPresentable : IsLocallyPresentable.{u} (Psh B) := presentableNativePresheaves B

/-- The native injective model uses the actual diagram tensor, cotensor,
and pointwise left classes. -/
structure NativeInjectiveDiagramModel where
  model : ModelCategory D
  cofibrations_eq : letI := model; cofibrations D = EnrichedFunctorCategory.injectiveCofibrations (V := SSet.{u}) (C := I) (A := Psh B)
  weakEquivalences_eq : letI := model; weakEquivalences D = EnrichedFunctorCategory.diagramWeakEquivalences (V := SSet.{u}) (C := I) (A := Psh B)
  fibrations_eq : letI := model; fibrations D = EnrichedFunctorCategory.injectiveFibrations (V := SSet.{u}) (C := I) (A := Psh B)
  compatible : letI := model; (diagramTensors (C := I) (nativePresheafTensors B)).IsModelCompatible

/-- Assemble the actual injective model at the original shape. -/
def nativeInjectiveDiagrams : NativeInjectiveDiagramModel B I := Classical.choice (by
  have hV (K : SSet.{u}) : IsCofibrant K :=
    (modelCategoryQuillen.cofibration_iff _).2 (by infer_instance)
  let : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  let T := nativePresheafTensors B
  let R := nativePresheafCotensors B
  obtain ⟨M, _, _, _, _, _, hc, hw, hf, _, _⟩ :=
    exists_injectiveEnrichedDiagramModel (C := I) T R hV (coefficientProjectiveModel B).compatible
      (coefficientI B) (coefficientJ B) (coefficientI_rlp B) (coefficientJ_rlp B)
  let := M
  exact ⟨⟨M, hc, hw, hf,
    diagramTensors_isModelCompatible_injective T R (coefficientProjectiveModel B).compatible hc hw⟩⟩)

private theorem nativeModel_cofibration_le :
    (letI := (nativeProjectiveDiagrams B I).model; cofibrations D) ≤
      (letI := (nativeInjectiveDiagrams B I).model; cofibrations D) :=
  (nativeInjectiveDiagrams B I).cofibrations_eq ▸ (nativeProjectiveDiagrams B I).cofibrations_le

private theorem nativeModel_weakEquivalences_eq :
    (letI := (nativeProjectiveDiagrams B I).model; weakEquivalences D) =
      (letI := (nativeInjectiveDiagrams B I).model; weakEquivalences D) :=
  (nativeProjectiveDiagrams B I).weakEquivalences_eq.trans (nativeInjectiveDiagrams B I).weakEquivalences_eq.symm

private theorem nativeModel_fibration_le :
    (letI := (nativeInjectiveDiagrams B I).model; fibrations D) ≤
      (letI := (nativeProjectiveDiagrams B I).model; fibrations D) := by
  have hR (M : ModelCategory D) : (letI := M; fibrations D) = (letI := M; trivialCofibrations D).rlp := by
    let := M
    exact (trivialCofibrations_rlp (C := D)).symm
  rw [hR (nativeInjectiveDiagrams B I).model, hR (nativeProjectiveDiagrams B I).model]
  exact antitone_rlp (inf_le_inf (nativeModel_cofibration_le B I) (nativeModel_weakEquivalences_eq B I).le)

private theorem nativeModel_projectiveFibrant_of_injective {Y : D}
    (h : letI := (nativeInjectiveDiagrams B I).model; IsFibrant Y) :
    letI := (nativeProjectiveDiagrams B I).model; IsFibrant Y := by
  let := (nativeProjectiveDiagrams B I).model
  rw [isFibrant_iff_of_isTerminal (terminal.from Y) terminalIsTerminal, fibration_iff]
  apply nativeModel_fibration_le B I
  let := (nativeInjectiveDiagrams B I).model
  let := h
  exact mem_fibrations _

private theorem nativeModel_injectiveCofibrant {X : D}
    (h : ∀ i : I, IsCofibrant (X.toEnrichedFunctor.obj i)) :
    letI := (nativeInjectiveDiagrams B I).model; IsCofibrant X := by
  let := (nativeInjectiveDiagrams B I).model
  rw [isCofibrant_iff_of_isInitial (initial.to X) initialIsInitial, cofibration_iff,
    (nativeInjectiveDiagrams B I).cofibrations_eq]
  intro i
  let R := nativePresheafCotensors B
  let (Z : Psh B) : ((eHomFunctor SSet.{u} (Psh B)).flip.obj Z).IsRightAdjoint :=
    (R.cotensorParameterAdjunction Z).isRightAdjoint
  let := evaluation_preservesColimitsOfShape (V := SSet.{u}) (A := Psh B) (J := Discrete PEmpty.{1}) i
  let hi := IsInitial.isInitialObj (evaluation (V := SSet.{u}) (A := Psh B) i) _ initialIsInitial
  exact (cofibration_iff _).1 ((isCofibrant_iff_of_isInitial _ hi).1 (h i))

private theorem nativeModel_projectiveFibrant {X : D}
    (h : ∀ i : I, IsFibrant (X.toEnrichedFunctor.obj i)) :
    letI := (nativeProjectiveDiagrams B I).model; IsFibrant X := by
  let := (nativeProjectiveDiagrams B I).model
  rw [isFibrant_iff_of_isTerminal (terminal.from X) terminalIsTerminal, fibration_iff,
    (nativeProjectiveDiagrams B I).fibrations_eq]
  intro i
  let T := nativePresheafTensors B
  let (Z : Psh B) : (eCoyoneda SSet.{u} Z).IsRightAdjoint := (T.tensorParameterAdjunction Z).isRightAdjoint
  let : Enriched.HasConicalLimitsOfShape (Discrete PEmpty.{1}) SSet.{u} (Psh B) := ⟨fun _ ↦ {}⟩
  let := evaluation_preservesLimitsOfShape (V := SSet.{u}) (A := Psh B) (J := Discrete PEmpty.{1}) i
  let hi := IsTerminal.isTerminalObj (evaluation (V := SSet.{u}) (A := Psh B) i) _ terminalIsTerminal
  exact (fibration_iff _).1 ((isFibrant_iff_of_isTerminal _ hi).1 (h i))

/-- The actual native Hom comparison data for a pointwise bifibrant source and
the supplied injectively fibrant target. -/
def originalDiagramReplacementHomData {X Y : D}
    (hx : ∀ i : I, IsCofibrant (X.toEnrichedFunctor.obj i) ∧ IsFibrant (X.toEnrichedFunctor.obj i))
    (hy : letI := (nativeInjectiveDiagrams B I).model; IsFibrant Y) :
    EnrichedTensors.ReplacementHomData (nativeProjectiveDiagrams B I).model X Y :=
  EnrichedTensors.replacementHomData (diagramTensors (C := I) (nativePresheafTensors B))
    (diagramCotensors (C := I) (nativePresheafCotensors B))
    (nativeProjectiveDiagrams B I).model (nativeInjectiveDiagrams B I).model
    (nativeProjectiveDiagrams B I).compatible (nativeInjectiveDiagrams B I).compatible
    (nativeModel_cofibration_le B I) (nativeModel_weakEquivalences_eq B I)
    (nativeModel_projectiveFibrant B I (fun i ↦ (hx i).2))
    (nativeModel_projectiveFibrant_of_injective B I hy)
    (nativeModel_injectiveCofibrant B I (fun i ↦ (hx i).1)) hy

end

end HigherToposTheory.StrictSimplicialDiagrams
