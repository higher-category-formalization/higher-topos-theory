module

public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse

/-!
# Simplicial model inputs for the split-universe derived adjunction

The tensor, cotensor, and pushout-product inputs are taken in the original
enrichment universe.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor EnrichedCategory HigherToposTheory
open HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

universe u v w

namespace HigherToposTheory.SplitUniverseQuillen

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment V

variable {C : Type (max u v)} [EnrichedCategory V C] [ModelCategory (U C)]

-- Mathlib's parametrized pullback uses the same cone and both original legs.
omit [ModelCategory (U C)] in
private theorem mappingComparison_eq {A B X Y : U C} (i : A ⟶ B) (p : X ⟶ Y) :
    SimplicialTensorCotensor.mappingComparison i p = homGap C i p := rfl

private theorem transposePushoutProduct (T : SimplicialTensorCotensor (C := U C))
    {A B X Y : U C} {K L : V} (i : A ⟶ B) (j : K ⟶ L) (p : X ⟶ Y) :
    HasLiftingProperty (T.pushoutProduct i j) p ↔
      HasLiftingProperty j (homGap C i p) := by
  rw [← mappingComparison_eq]
  exact T.hasLiftingProperty_mappingComparison i j p

section OriginalModelAxioms

variable {B : Type w} [EnrichedCategory V B] [ModelCategory (U B)]

/-- The original tensor makes the enriched Hom into a terminal object terminal. -/
def terminalHomOfTensor (T : SimplicialTensorCotensor (C := U B)) (a : U B) :
    IsTerminal (a ⟶[V] (⊤_ (U B))) := by
  let := (T.tensorHom.adj a).isRightAdjoint
  exact IsTerminal.isTerminalObj ((eHomFunctor V (U B)).obj (op a)) _ terminalIsTerminal

/-- The original tensor and cotensor make the enriched Hom out of an initial object terminal. -/
def initialHomOfCotensor (T : SimplicialTensorCotensor (C := U B)) (b : U B) :
    IsTerminal ((⊥_ (U B)) ⟶[V] b) := by
  let e (K : V) : (K ⟶ ((⊥_ (U B)) ⟶[V] b)) ≃
      ((⊥_ (U B)) ⟶ (T.cotensor.obj (op K)).obj b) :=
    (T.tensorHom.adj _).homEquiv K b |>.symm.trans ((T.tensorCotensor.adj K).homEquiv _ b)
  refine IsTerminal.ofUniqueHom (fun K ↦ (e K).symm (initial.to _)) ?_
  intro K f
  apply (e K).injective
  rw [Equiv.apply_symm_apply]
  exact initialIsInitial.hom_ext _ _

/-- The original pushout-product axiom implies the mapping comparison axiom. -/
theorem mappingComparisonOfModelCompatible (T : SimplicialTensorCotensor (C := U B))
    (h : T.IsModelCompatible) {A B' X Y : U B} (i : A ⟶ B') (p : X ⟶ Y)
    [Cofibration i] [Fibration p] :
    Fibration (SimplicialTensorCotensor.mappingComparison.{u} i p) ∧
      ((WeakEquivalence i ∨ WeakEquivalence p) →
        (monomorphisms V).rlp (SimplicialTensorCotensor.mappingComparison.{u} i p)) := by
  refine ⟨(SSet.modelCategoryQuillen.fibration_iff _).2 ?_, ?_⟩
  · intro K L j hj
    have ho : anodyneExtensions j := by
      rw [anodyneExtensions_eq_llp_rlp]
      exact le_llp_rlp _ _ hj
    have hm : Mono j :=
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 ho).1
    have hq := h.2 i j inferInstance hm (Or.inr ho)
    let : Cofibration (T.pushoutProduct i j) := (HomotopicalAlgebra.cofibration_iff _).2 hq.1
    let : WeakEquivalence (T.pushoutProduct i j) := (weakEquivalence_iff _).2 hq.2
    exact (T.hasLiftingProperty_mappingComparison i j p).1 inferInstance
  · intro htriv K L j hj
    let : Mono j := hj
    apply (T.hasLiftingProperty_mappingComparison i j p).1
    rcases htriv with hi | hp
    · have hq := h.2 i j inferInstance inferInstance (Or.inl hi)
      let : Cofibration (T.pushoutProduct i j) := (HomotopicalAlgebra.cofibration_iff _).2 hq.1
      let : WeakEquivalence (T.pushoutProduct i j) := (weakEquivalence_iff _).2 hq.2
      infer_instance
    · let := h.1 i j inferInstance inferInstance
      let := hp
      infer_instance

end OriginalModelAxioms

/-- Apply the printed model compatibility axiom in the original
simplicial Hom universe, using the original tensors and cotensors. -/
def HomAxioms.ofModelCompatible (T : SimplicialTensorCotensor (C := U C))
    (h : T.IsModelCompatible) : HomAxioms C where
  homTerminal := terminalHomOfTensor T
  initialHom := initialHomOfCotensor T
  gap i p := mappingComparisonOfModelCompatible T h i p

theorem modelCompatibleOfHomAxioms (T : SimplicialTensorCotensor (C := U C))
    (h : HomAxioms C) : T.IsModelCompatible := by
  constructor
  · intro A B K L i j hi hj
    let := hi
    apply (HomotopicalAlgebra.cofibration_iff _).2
    rw [← llp_eq_of_wfs (cofibrations (U C)) (trivialFibrations (U C))]
    intro X Y p hp
    let : Fibration p := (HomotopicalAlgebra.fibration_iff _).2 hp.1
    exact (transposePushoutProduct T i j p).2 ((h.gap i p).2 (.inr ((weakEquivalence_iff _).2 hp.2)) _ hj)
  · intro A B K L i j hi hj htriv
    let := hi
    rw [← llp_eq_of_wfs (trivialCofibrations (U C)) (fibrations (U C))]
    intro X Y p hp
    let : Fibration p := (HomotopicalAlgebra.fibration_iff _).2 hp
    apply (transposePushoutProduct T i j p).2
    rcases htriv with hi' | hj'
    · exact (h.gap i p).2 (.inl hi') _ hj
    · let := (h.gap i p).1
      exact hj' _ (by rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)

/-- The original relative adjunction from simplicial model structures in
the original enrichment universe. -/
def originalAdjunctionOfSimplicialModels
    {D : Type (max u v)} [EnrichedCategory V D] [ModelCategory (U D)]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj) (A : EnrichedAdjunction F G)
    (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D)) :
    QuasicategoryAdjunction
      (originalNerve.{u, v} (BifibrantCategory C)) (originalNerve.{u, v} (BifibrantCategory D)) :=
  originalAdjunction q
    (HomAxioms.ofModelCompatible (Classical.choose hC) (Classical.choose_spec hC))
    (HomAxioms.ofModelCompatible (Classical.choose hD) (Classical.choose_spec hD)) A

/-- The printed source hypotheses imply the split-universe result. -/
theorem originalAdjunction_of_simplicialModels
    {D : Type (max u v)} [EnrichedCategory V D] [ModelCategory (U D)]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj) (A : EnrichedAdjunction F G)
    (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D)) :
    Nonempty (QuasicategoryAdjunction
      (originalNerve.{u, v} (BifibrantCategory C)) (originalNerve.{u, v} (BifibrantCategory D))) :=
  ⟨originalAdjunctionOfSimplicialModels q A hC hD⟩

end HigherToposTheory.SplitUniverseQuillen
