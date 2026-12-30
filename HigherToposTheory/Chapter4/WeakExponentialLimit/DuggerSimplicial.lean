module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerSaturation

/-!
# Simplicial compatibility of the localized presentation (HTT A.3.6.15)

The original model `M` need not be enriched. We keep the tensors and
cotensors on the source `N` unchanged. For a new trivial cofibration
with arbitrary source we test against cotensor comparisons, so that the
cofibrant-source argument applies without replacing pushout-products.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet

universe u s v w v' w'

namespace HigherToposTheory.WeakExponentialLimit

section

variable {M : Type v} [Category.{w} M] [ModelCategory M]
  {N : Type v'} [Category.{w'} N] [old : ModelCategory N] [EnrichedOrdinaryCategory SSet.{s} N]
  {L : N ⥤ M} {G : M ⥤ N} {adj : L ⊣ G} (q : IsQuillenAdjunction adj)
  [IsLocallyPresentable.{u} N] {I : MorphismProperty N} [IsSmall.{u} I]
  (hI : I.rlp = trivialFibrations N)
  (T : SimplicialTensorCotensor (C := N)) (hT : T.IsModelCompatible)

include q hT in
/-- The cotensor comparison of a new fibration with any simplicial
monomorphism is again a new fibration. -/
theorem presentationEquivalences_cotensorComparison (hP : IsLeftProper N)
    {K H : SSet.{s}} (j : K ⟶ H) [Mono j] {U V : N} (p : U ⟶ V)
    (hp : (cofibrations N ⊓ presentationEquivalences hI L).rlp p) :
    (cofibrations N ⊓ presentationEquivalences hI L).rlp (T.cotensorComparison j p) := by
  intro X Y i hi
  refine lift_of_presentationEquivalences q hI hP _ ?_ ?_ i hi.1 hi.2
  · intro A B f hf
    obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff _).1 hf
    have h := hT.2 f j hc inferInstance (Or.inl hw)
    exact (T.hasLiftingProperty_cotensorComparison f j p).1
      (hp _ ⟨h.1, le_presentationEquivalences q hI _ h.2⟩)
  intro A B _ f _ hw
  apply (T.hasLiftingProperty_cotensorComparison f j p).1
  let P := Functor.PushoutObjObj.ofHasPushout T.tensor f j
  let := T.cofibration_tensorParameter hT.1 A (initial.to H)
  let : IsCofibrant ((T.tensor.obj A).obj H) :=
    (isCofibrant_iff_of_isInitial _ (initialIsInitial.isInitialObj (T.tensor.obj A) _)).2 this
  let : Cofibration P.inr := (cofibration_iff _).2
    ((cofibrations N).of_isPushout P.isPushout.flip
      ((cofibration_iff _).1 (T.cofibration_tensorObject hT.1 K f)))
  let := isCofibrant_of_cofibration P.inr
  let : Cofibration P.ι := hT.1 f j inferInstance inferInstance
  let := isCofibrant_of_cofibration P.ι
  exact hp P.ι ⟨mem_cofibrations _, (presentationEquivalences_iff_of_cofibrant q hI P.ι).2
    ((mem_trivialCofibrations_iff _).1 (map_pushoutProduct_of_cofibrant q T hT f j)).2⟩

include q hT in
/-- Pushout-product closure for localized trivial cofibrations, without
any assumption on their sources. -/
theorem presentationEquivalences_pushoutProduct (hP : IsLeftProper N)
    {A B : N} (i : A ⟶ B) (hi : (cofibrations N ⊓ presentationEquivalences hI L) i)
    {K H : SSet.{s}} (j : K ⟶ H) [Mono j] :
    (cofibrations N ⊓ presentationEquivalences hI L) (T.pushoutProduct i j) := by
  rw [presentationEquivalences_llp_rlp q T hT hI hP]
  intro X Y p hp
  exact (T.hasLiftingProperty_cotensorComparison i j p).2
    (presentationEquivalences_cotensorComparison q hI T hT hP j p hp i hi)

include q hT in
/-- The very same tensors and cotensors witness simplicial compatibility
for any model with the specified cofibrations and derived equivalences. -/
theorem isModelCompatible_of_presentationEquivalences (hP : IsLeftProper N) :
    let C := cofibrations N
    let W := presentationEquivalences hI L
    ∀ m : ModelCategory N, letI := m
      cofibrations N = C → weakEquivalences N = W → T.IsModelCompatible := by
  intro C W m hC hW
  let := old
  simp only [SimplicialTensorCotensor.IsModelCompatible,
    SimplicialTensorCotensor.PushoutProductCofibration, cofibration_iff, weakEquivalence_iff,
    trivialCofibrations, hC, hW]
  constructor
  · intro A B K H i j hi hj
    exact (cofibration_iff _).1 (hT.1 i j ((cofibration_iff _).2 hi) hj)
  intro A B K H i j hi hj h
  rcases h with hw | ha
  · exact presentationEquivalences_pushoutProduct q hI T hT hP i ⟨hi, hw⟩ j
  have ht := hT.2 i j ((cofibration_iff _).2 hi) hj (Or.inr ha)
  exact ⟨ht.1, le_presentationEquivalences q hI _ ht.2⟩

end

section

variable {M : Type v} [Category.{u} M] [ModelCategory M] [IsLocallyPresentable.{u} M]
  {N : Type w} [Category.{u} N] [old : ModelCategory N] [IsLocallyPresentable.{u} N]
  [EnrichedOrdinaryCategory SSet.{s} N]
  {L : N ⥤ M} {G : M ⥤ N} {adj : L ⊣ G} (q : IsQuillenAdjunction adj)
  {I : MorphismProperty N} [IsSmall.{u} I] (hI : I.rlp = trivialFibrations N)
  {D J : MorphismProperty M} [IsSmall.{u} D] [IsSmall.{u} J]
  (hD : D.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)
  (T : SimplicialTensorCotensor (C := N)) (hT : T.IsModelCompatible)

include q hD hJ hT in
/-- Localize a homotopically surjective Quillen adjunction from a left
proper simplicial source. The localized model is still simplicial. -/
theorem exists_simplicialLocalizedQuillenEquivalence (hP : IsLeftProper N)
    (hs : HomotopicallySurjective hI adj) :
    let C := cofibrations N
    let W := presentationEquivalences hI L
    ∃ m : ModelCategory N, letI := m
      IsLeftProper N ∧ T.IsModelCompatible ∧ cofibrations N = C ∧ weakEquivalences N = W ∧
      I.rlp = trivialFibrations N ∧ (∃ R : MorphismProperty N, IsSmall.{u} R ∧ R.rlp = fibrations N) ∧
      ∃ q' : IsQuillenAdjunction adj, q'.WeakEquivalenceCriterion := by
  obtain ⟨m, hp, hc, hw, h⟩ := exists_localizedQuillenEquivalence_of_simplicial
    q hI hD hJ T hT hP hs
  let := old
  exact ⟨m, hp, isModelCompatible_of_presentationEquivalences q hI T hT hP m hc hw, hc, hw, h⟩

end

end HigherToposTheory.WeakExponentialLimit
