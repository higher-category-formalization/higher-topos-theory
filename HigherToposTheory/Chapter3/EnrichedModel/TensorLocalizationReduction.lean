module

public import HigherToposTheory.Chapter3.EnrichedModel.TensorLocalization
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedLocalizationUniversal
public import HigherToposTheory.Chapter3.EnrichedModel.LocalizationReflection

/-!
# Reduction of HTT Lemma A.3.5.14 to a statement about `hCat_S`

[HTT Lemma A.3.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=914), April 2017,
printed p. 896.

The proof of HTT Lemma A.3.5.14 begins: *it will suffice to show that for every `S`-enriched
category `A`, the induced map `Hom_{hCat_S}(C[W⁻¹] ⊗ D, A) → Hom_{hCat_S}((C ⊗ D)[W'⁻¹], A)`
is bijective.* Combined with Proposition A.3.5.5, the target is the set of morphisms
`C ⊗ D → A` of `hCat_S` whose induced functor `h(C ⊗ D) ⥤ hA` inverts `W'`.

This file proves this first step.

* `weakEquivalence_tensorLocalizationMap_iff`: the canonical map
  `(C ⊗ D)[W'⁻¹] ⟶ C[W⁻¹] ⊗ D` is a weak equivalence if and only if, for every `A`,
  composition with `C ⊗ D ⟶ C[W⁻¹] ⊗ D` is an injection
  `Hom_{hCat_S}(C[W⁻¹] ⊗ D, A) → Hom_{hCat_S}(C ⊗ D, A)` whose image is the set of maps inverting
  `W'` (`TensorLocalizationTest`).
* `tensorLocalizationTest_iff_of_weakEquivalence`: this condition only depends on `A` up to weak
  equivalence.
* `weakEquivalence_tensorLocalizationMap_iff_fibrant`: it suffices to test fibrant `A`.
* `tensorLocalizationLemma_iff`: HTT Lemma A.3.5.14 (`TensorLocalizationLemma`) for the attachment
  `i` is equivalent to `TensorLocalizationTest` for all fibrant `A`, under the hypotheses of
  Proposition A.3.5.5 (left properness, the invertibility hypothesis and a cofibrant walking
  arrow) and with no excellence assumption on the base.

The rest of the printed proof (the reduction to `A = 𝒜°` and the chain of bijections from
Propositions A.3.4.13 and A.3.5.5) is in `Chapter3/EnrichedModel/TensorLocalizationProof`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory BraidedCategory HomotopicalAlgebra

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

section Reduction

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V] [ModelCategory V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [(weakEquivalences V).IsMonoidal]
  [ModelCategory (EnrichedCat.{w,u,w} V)]
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
  {E C : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C)) (D : EnrichedCat.{w,u,w} V)

/-- The condition of the first step of the proof of HTT Lemma A.3.5.14 for one target `A`:
composition with `C ⊗ D ⟶ C[W⁻¹] ⊗ D` is an injection
`Hom_{hCat_S}(C[W⁻¹] ⊗ D, A) → Hom_{hCat_S}(C ⊗ D, A)` whose image consists of the maps whose
induced functor `h(C ⊗ D) ⥤ hA` carries each `w ⊗ id_d` to an isomorphism. -/
def TensorLocalizationTest (A : EnrichedCat.{w,u,w} V) : Prop :=
  Function.Injective (fun φ : (toHoEnrichedCat V).obj (tensorObj (enrichedLocalization i ψ) D) ⟶
      (toHoEnrichedCat V).obj A ↦
    (toHoEnrichedCat V).map (tensorMap (toEnrichedLocalization i ψ) (𝟙 D)) ≫ φ) ∧
  Set.range (fun φ : (toHoEnrichedCat V).obj (tensorObj (enrichedLocalization i ψ) D) ⟶
      (toHoEnrichedCat V).obj A ↦
    (toHoEnrichedCat V).map (tensorMap (toEnrichedLocalization i ψ) (𝟙 D)) ≫ φ) =
    {φ | ∀ q, IsIso ((inducedHoFunctor hW φ).map (localizedClassifiedEdge (tensorFamily ψ D q)))}

omit [BraidedCategory V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
/-- Postcomposition with the class of a weak equivalence does not change whether the induced
functor carries a morphism to an isomorphism. -/
theorem isIso_inducedHoFunctor_comp_map_iff {X A A' : EnrichedCat.{w,u,w} V}
    (φ : (toHoEnrichedCat V).obj X ⟶ (toHoEnrichedCat V).obj A) (f : A ⟶ A')
    [WeakEquivalence f] {x y : enrichedHo X} (m : x ⟶ y) :
    IsIso ((inducedHoFunctor hW (φ ≫ (toHoEnrichedCat V).map f)).map m) ↔
      IsIso ((inducedHoFunctor hW φ).map m) := by
  obtain ⟨a⟩ := inducedHoFunctor_comp hW φ ((toHoEnrichedCat V).map f)
  obtain ⟨b⟩ := inducedHoFunctor_map hW f
  have : (forgetHo f).IsEquivalence :=
    isEquivalence_forgetHo f (hW ▸ (weakEquivalence_iff f).1 inferInstance)
  rw [NatIso.isIso_map_iff (a ≪≫ Functor.isoWhiskerLeft _ b) m, Functor.comp_map]
  exact ⟨fun _ ↦ isIso_of_reflects_iso _ (forgetHo f), fun _ ↦ inferInstance⟩

/-- `TensorLocalizationTest` only depends on the class of `A` up to weak equivalence. -/
theorem tensorLocalizationTest_iff_of_weakEquivalence {A A' : EnrichedCat.{w,u,w} V}
    (f : A ⟶ A') [WeakEquivalence f] :
    TensorLocalizationTest hW i ψ D A ↔ TensorLocalizationTest hW i ψ D A' := by
  let L := toHoEnrichedCat V
  have : IsIso (L.map f) := Localization.inverts L _ f ((weakEquivalence_iff f).1 inferInstance)
  let g := L.map (tensorMap (toEnrichedLocalization i ψ) (𝟙 D))
  -- membership in the target set is invariant under postcomposition with `L.map f`
  have hset (φ : L.obj (tensorObj C D) ⟶ L.obj A) :
      (∀ q, IsIso ((inducedHoFunctor hW (φ ≫ L.map f)).map
        (localizedClassifiedEdge (tensorFamily ψ D q)))) ↔
      ∀ q, IsIso ((inducedHoFunctor hW φ).map (localizedClassifiedEdge (tensorFamily ψ D q))) :=
    forall_congr' fun q ↦ isIso_inducedHoFunctor_comp_map_iff hW φ f _
  have hset' (χ : L.obj (tensorObj C D) ⟶ L.obj A') :
      (∀ q, IsIso ((inducedHoFunctor hW χ).map
        (localizedClassifiedEdge (tensorFamily ψ D q)))) ↔
      ∀ q, IsIso ((inducedHoFunctor hW (χ ≫ inv (L.map f))).map
        (localizedClassifiedEdge (tensorFamily ψ D q))) := by
    rw [← hset, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun φ₁ φ₂ hφ ↦ ?_, ?_⟩
    · have hφ' : g ≫ φ₁ = g ≫ φ₂ := hφ
      have := @h₁ (φ₁ ≫ inv (L.map f)) (φ₂ ≫ inv (L.map f))
        (by dsimp only; rw [reassoc_of% hφ'])
      simpa using congrArg (· ≫ L.map f) this
    · ext χ
      constructor
      · rintro ⟨φ, rfl⟩
        have hm : g ≫ φ ≫ inv (L.map f) ∈ Set.range (fun φ ↦ g ≫ φ) := ⟨_, rfl⟩
        rw [h₂] at hm
        change ∀ q, _
        rw [hset']
        rw [Category.assoc]
        exact hm
      · intro hχ
        have hm : χ ≫ inv (L.map f) ∈ {φ : L.obj (tensorObj C D) ⟶ L.obj A | ∀ q, IsIso
            ((inducedHoFunctor hW φ).map (localizedClassifiedEdge (tensorFamily ψ D q)))} :=
          (hset' χ).1 hχ
        rw [← h₂] at hm
        obtain ⟨φ, hφ⟩ := hm
        refine ⟨φ ≫ L.map f, ?_⟩
        have hφ' : g ≫ φ = χ ≫ inv (L.map f) := hφ
        dsimp only
        rw [reassoc_of% hφ', IsIso.inv_hom_id, Category.comp_id]
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun φ₁ φ₂ hφ ↦ ?_, ?_⟩
    · have hφ' : g ≫ φ₁ = g ≫ φ₂ := hφ
      have := @h₁ (φ₁ ≫ L.map f) (φ₂ ≫ L.map f) (by dsimp only; rw [reassoc_of% hφ'])
      simpa using congrArg (· ≫ inv (L.map f)) this
    · ext χ
      constructor
      · rintro ⟨φ, rfl⟩
        have hm : g ≫ φ ≫ L.map f ∈ Set.range (fun φ ↦ g ≫ φ) := ⟨_, rfl⟩
        rw [h₂] at hm
        change ∀ q, _
        rw [← hset]
        rw [Category.assoc]
        exact hm
      · intro hχ
        have hm : χ ≫ L.map f ∈ {φ : L.obj (tensorObj C D) ⟶ L.obj A' | ∀ q, IsIso
            ((inducedHoFunctor hW φ).map (localizedClassifiedEdge (tensorFamily ψ D q)))} :=
          (hset χ).2 hχ
        rw [← h₂] at hm
        obtain ⟨φ, hφ⟩ := hm
        refine ⟨φ ≫ inv (L.map f), ?_⟩
        have hφ' : g ≫ φ = χ ≫ L.map f := hφ
        dsimp only
        rw [reassoc_of% hφ', IsIso.hom_inv_id, Category.comp_id]

variable (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInvert : EnrichedInvertibility (V := V))
  (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
  [Cofibration i] [WeakEquivalence e] [IsCofibrant (walkingArrow.{w} (𝟙_ V))]

include hProper hInvert he in
/-- The first step of the proof of HTT Lemma A.3.5.14, with Proposition A.3.5.5: the canonical
map `(C ⊗ D)[W'⁻¹] ⟶ C[W⁻¹] ⊗ D` is a weak equivalence if and only if for every enriched
category `A`, composition with `C ⊗ D ⟶ C[W⁻¹] ⊗ D` is an injection
`Hom_{hCat_S}(C[W⁻¹] ⊗ D, A) → Hom_{hCat_S}(C ⊗ D, A)` onto the maps inverting `W'`. -/
theorem weakEquivalence_tensorLocalizationMap_iff :
    WeakEquivalence (tensorLocalizationMap i ψ D) ↔
      ∀ A : EnrichedCat.{w,u,w} V, TensorLocalizationTest hW i ψ D A := by
  let L := toHoEnrichedCat V
  let j := toEnrichedLocalization i (tensorFamily ψ D)
  let h := tensorLocalizationMap i ψ D
  let g := tensorMap (toEnrichedLocalization i ψ) (𝟙 D)
  have hg : L.map g = L.map j ≫ L.map h := by
    rw [← L.map_comp, toEnrichedLocalization_tensorLocalizationMap]
  have inj (A : EnrichedCat.{w,u,w} V) :=
    enrichedLocalization_precomp_injective hW hProper hInvert i e he (tensorFamily ψ D) A
  have rng (A : EnrichedCat.{w,u,w} V) :=
    enrichedLocalization_precomp_range hW hProper hInvert i e he (tensorFamily ψ D) A
  constructor
  · intro hh A
    have : IsIso (L.map h) := Localization.inverts L _ h ((weakEquivalence_iff h).1 hh)
    refine ⟨fun φ₁ φ₂ hφ ↦ ?_, ?_⟩
    · have hφ' : L.map g ≫ φ₁ = L.map g ≫ φ₂ := hφ
      rw [hg, Category.assoc, Category.assoc] at hφ'
      exact (cancel_epi (L.map h)).1 (inj A hφ')
    · rw [← rng A]
      ext χ
      constructor
      · rintro ⟨φ, rfl⟩
        exact ⟨L.map h ≫ φ, by dsimp only; rw [hg, Category.assoc]⟩
      · rintro ⟨χ', rfl⟩
        refine ⟨inv (L.map h) ≫ χ', ?_⟩
        dsimp only
        rw [hg, Category.assoc, IsIso.hom_inv_id_assoc]
  · intro H
    have bij (A : EnrichedCat.{w,u,w} V) : Function.Bijective
        (fun φ : L.obj (tensorObj (enrichedLocalization i ψ) D) ⟶ L.obj A ↦ L.map h ≫ φ) := by
      obtain ⟨H₁, H₂⟩ := H A
      refine ⟨fun φ₁ φ₂ hφ ↦ H₁ ?_, fun χ ↦ ?_⟩
      · have hφ' : L.map h ≫ φ₁ = L.map h ≫ φ₂ := hφ
        dsimp only
        rw [hg, Category.assoc, Category.assoc, hφ']
      · have hχ : L.map j ≫ χ ∈ Set.range
            (fun χ : L.obj (enrichedLocalization i (tensorFamily ψ D)) ⟶ L.obj A ↦
              L.map j ≫ χ) := ⟨χ, rfl⟩
        rw [rng A, ← H₂] at hχ
        obtain ⟨φ, hφ⟩ := hχ
        refine ⟨φ, inj A ?_⟩
        have hφ' : L.map g ≫ φ = L.map j ≫ χ := hφ
        rw [hg, Category.assoc] at hφ'
        exact hφ'
    obtain ⟨r, hr⟩ := (bij _).2 (𝟙 _)
    have hr₀ : L.map h ≫ r = 𝟙 _ := hr
    have hr' : r ≫ L.map h = 𝟙 _ :=
      (bij _).1 (show L.map h ≫ r ≫ L.map h = L.map h ≫ 𝟙 _ by
        rw [reassoc_of% hr₀, Category.comp_id])
    have : IsIso (L.map h) := ⟨r, hr₀, hr'⟩
    exact weakEquivalence_of_isIso_modelLocalizationMap L h

include hProper hInvert he in
/-- In `weakEquivalence_tensorLocalizationMap_iff` it suffices to test fibrant targets `A`. -/
theorem weakEquivalence_tensorLocalizationMap_iff_fibrant :
    WeakEquivalence (tensorLocalizationMap i ψ D) ↔
      ∀ A : EnrichedCat.{w,u,w} V, IsFibrant A → TensorLocalizationTest hW i ψ D A := by
  rw [weakEquivalence_tensorLocalizationMap_iff hW i ψ D hProper hInvert e he]
  refine ⟨fun H A _ ↦ H A, fun H A ↦ ?_⟩
  let R := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _)
    (terminal.from A)
  have : Fibration R.p := (fibration_iff _).2 R.hp
  have : WeakEquivalence R.i := (weakEquivalence_iff _).2 R.hi.2
  have : IsFibrant R.Z := (isFibrant_iff_of_isTerminal R.p terminalIsTerminal).2 inferInstance
  exact (tensorLocalizationTest_iff_of_weakEquivalence hW i ψ D R.i).2 (H _ this)

include hProper hInvert he in
/-- HTT Lemma A.3.5.14 (`TensorLocalizationLemma`) for the attachment `i` is equivalent to
`TensorLocalizationTest` for all `C`, `D`, `W` and all fibrant targets `A`. -/
theorem tensorLocalizationLemma_iff :
    TensorLocalizationLemma V i ↔
      ∀ (C D : EnrichedCat.{w,u,w} V) (W : Type w) (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))
        (A : EnrichedCat.{w,u,w} V), IsFibrant A → TensorLocalizationTest hW i ψ D A := by
  refine ⟨fun H C D W ψ ↦ ?_, fun H _ e' _ he' C D W ψ ↦ ?_⟩
  · exact (weakEquivalence_tensorLocalizationMap_iff_fibrant hW i ψ D hProper hInvert e he).1
      (H inferInstance e inferInstance he C D W ψ)
  · exact (weakEquivalence_tensorLocalizationMap_iff_fibrant hW i ψ D hProper hInvert e' he').2
      (H C D W ψ)

end Reduction

end

end HigherToposTheory.EnrichedModel
