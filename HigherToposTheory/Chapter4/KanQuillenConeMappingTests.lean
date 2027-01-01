module

public import HigherToposTheory.Chapter4.DerivedConeMappingTests
public import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
public import HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility
import HigherToposTheory.Chapter1.DiagramModelStructures
import all HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels

/-!
# Kan–Quillen mapping tests for ordinary derived cones

Use the Cartesian tensors and internal Hom cotensors of the native Kan
model. The parametrized adjunctions must induce the given enriched universal
maps, not just some isomorphisms between the mapping spaces.

For the ordinary-index step of HTT Corollary 4.2.4.8, apply the derived
cone tests in the projective and injective models built from the given
generators. The conclusions are homotopy limits of the actual Hom cones
(Remark A.3.3.13), not yet claims about their coherent nerves.
-/

public section

open CategoryTheory Category EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory MorphismProperty Opposite SSet
open MonoidalClosed (curry curry_natural_left)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory

noncomputable section

universe u v w

set_option backward.isDefEq.respectTransparency false

attribute [local instance] nativeKanModel

section TensorCompatibility

variable {A : Type v} [Category.{w} A] [EnrichedOrdinaryCategory SSet.{u} A]
  (T : EnrichedTensors SSet.{u} A) (S : EnrichedCotensors SSet.{u} A)

private def simplicialTensorData : SimplicialTensorCotensor (C := A) :=
  SimplicialTensorCotensor.ofEnriched T S

/-- Enriched tensors satisfying the model pushout-product axiom and the
corresponding enriched cotensors provide the SM7 input of the cone tests. -/
theorem isSimplicialModelCategory_of_enrichedTensors [ModelCategory A]
    (h : T.IsModelCompatible) (S : EnrichedCotensors SSet.{u} A) :
    IsSimplicialModelCategory.{u} A := by
  refine ⟨simplicialTensorData T S,
    (SimplicialTensorCotensor.isModelCompatible_iff_pushoutProductModelAxiom _).2 ?_⟩
  change PushoutProductModelAxiom T.tensorBifunctor
  exact (T.isModelCompatible_iff).1 h

end TensorCompatibility

section OrdinaryModels

variable {A : Type v} [Category.{w} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A] [IsLocallyPresentable.{u} A]
  (hA : IsSimplicialModelCategory.{u} A)
  (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
  (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A)
  {I : Type u} [SmallCategory I] {F : I ⥤ A}

include hA hI₀ hJ₀

/-- The intrinsic projective test gives the Hom cone on the original opposite
index. No model structure on the functor category is required as input. -/
theorem isHomotopyLimit_contravariantHom_of_projectiveClasses [HasColimitsOfShape I A]
    (hF : projectiveCofibrations I A ((Functor.isInitialConst I initialIsInitial).to F))
    (c : Cocone F) [IsCofibrant c.pt] (hc : WeakEquivalence (colimit.desc F c))
    (W : A) [IsFibrant W] :
    IsHomotopyLimit (((eHomFunctor SSet.{u} A).flip.obj W).mapCone c.op) := by
  let : ModelCategory (I ⥤ A) := projectiveDiagramModelCategory I A I₀ J₀ hI₀ hJ₀
  obtain ⟨hf, hw, hi⟩ := projectiveDiagramModelCategory_classes I₀ J₀ hI₀ hJ₀ (J := I)
  let : IsCofibrant F := by
    rw [isCofibrant_iff_of_isInitial _ (Functor.isInitialConst I initialIsInitial),
      cofibration_iff, hi]
    exact hF
  exact isHomotopyLimit_contravariantHom_of_projectiveColimit hA hf hw c W

/-- The intrinsic injective test gives the Hom cone with the original legs,
using the injective model constructed from the two generating classes. -/
theorem isHomotopyLimit_covariantHom_of_injectiveClasses [HasLimitsOfShape I A]
    (hF : IsInjectivelyFibrant F) (c : Cone F) [IsFibrant c.pt] (hc : IsHomotopyLimit c)
    (W : A) [IsCofibrant W] :
    IsHomotopyLimit ((enrichedHomFunctor SSet.{u} A W).mapCone c) := by
  obtain ⟨M, _, _, _, _, hi, hw, hf, _, _, _⟩ :=
    exists_injectiveDiagramModelCategory I A I₀ J₀ hI₀ hJ₀
  let : ModelCategory (I ⥤ A) := M
  let : IsFibrant F := by
    rw [isFibrant_iff_of_isTerminal _ (Functor.isTerminalConst I terminalIsTerminal),
      fibration_iff, hf]
    exact hF
  exact isHomotopyLimit_covariantHom_of_injectiveHomotopyLimit hA hi hw hf c hc W

end OrdinaryModels

attribute [local instance] nativeKanOrdinaryEnrichment

/-- SM7 for the actual Cartesian self-enrichment of the Kan–Quillen model. -/
theorem isSimplicialModelCategory_kanQuillen : IsSimplicialModelCategory.{u} SSet.{u} :=
  isSimplicialModelCategory_of_enrichedTensors kanEnrichedTensors
    kanEnrichedTensors_isModelCompatible kanEnrichedCotensors

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

private theorem kanLocallyPresentable : IsLocallyPresentable.{u} SSet.{u} := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

/-- The actual Kan–Quillen colimit test, evaluated by precomposition into `W`. -/
theorem isHomotopyLimit_kanQuillen_contravariantHom
    (hF : projectiveCofibrations I SSet.{u} ((Functor.isInitialConst I initialIsInitial).to F))
    (c : Cocone F) (hc : WeakEquivalence (colimit.desc F c)) (W : SSet.{u}) [IsFibrant W] :
    IsHomotopyLimit (((eHomFunctor SSet.{u} SSet.{u}).flip.obj W).mapCone c.op) := by
  let := kanLocallyPresentable.{u}
  let : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  let := kanIsCofibrant c.pt
  exact isHomotopyLimit_contravariantHom_of_projectiveClasses isSimplicialModelCategory_kanQuillen
    _ _ kanBoundary_rlp modelCategoryQuillen.fibrations_eq.symm hF c hc W

/-- The actual Kan–Quillen limit test, evaluated by postcomposition out of `W`. -/
theorem isHomotopyLimit_kanQuillen_covariantHom
    (hF : IsInjectivelyFibrant F) (c : Cone F) [IsFibrant c.pt] (hc : IsHomotopyLimit c)
    (W : SSet.{u}) :
    IsHomotopyLimit ((enrichedHomFunctor SSet.{u} SSet.{u} W).mapCone c) := by
  let := kanLocallyPresentable.{u}
  let : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  let := kanIsCofibrant W
  exact isHomotopyLimit_covariantHom_of_injectiveClasses isSimplicialModelCategory_kanQuillen
    _ _ kanBoundary_rlp modelCategoryQuillen.fibrations_eq.symm hF c hc W

end

end HigherToposTheory
