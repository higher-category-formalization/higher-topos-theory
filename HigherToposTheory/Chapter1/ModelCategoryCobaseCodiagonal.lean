module

public import HigherToposTheory.Chapter1.ModelCategoryHomotopyExtension
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# Weak equivalences from lifting, and epimorphisms in the homotopy category

Two general facts about a model category, used for the localization of enriched
categories in [HTT Proposition A.3.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=911),
April 2017, printed p. 893.

* A morphism with the left lifting property against the fibrations between fibrant
  objects is a weak equivalence.
* Let `j : A ⟶ B` be a cofibration with `A` cofibrant. If `B ⟶ B ⨿_A B` is a weak
  equivalence, then `j` becomes an epimorphism in the homotopy category. The object
  `B ⨿_A B` is then a cylinder object for `B` in the category of objects under `A`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory

variable {C : Type*} [Category* C] [ModelCategory C]

/-- A morphism with the left lifting property against all fibrations between fibrant
objects is a weak equivalence. -/
theorem weakEquivalence_of_lifting_fibrantFibrations {A B : C} (j : A ⟶ B)
    (h : ∀ ⦃P Q : C⦄ (p : P ⟶ Q) [Fibration p] [IsFibrant P] [IsFibrant Q],
      HasLiftingProperty j p) : WeakEquivalence j := by
  let R := factorizationData (trivialCofibrations C) (fibrations C) (terminal.from B)
  have : Fibration R.p := (fibration_iff _).2 R.hp
  have hr : WeakEquivalence R.i := (weakEquivalence_iff _).2 R.hi.2
  have : IsFibrant R.Z := (isFibrant_iff_of_isTerminal R.p terminalIsTerminal).2 inferInstance
  let d := factorizationData (trivialCofibrations C) (fibrations C) (j ≫ R.i)
  have : Fibration d.p := (fibration_iff _).2 d.hp
  have hd : WeakEquivalence d.i := (weakEquivalence_iff _).2 d.hi.2
  have : IsFibrant d.Z := isFibrant_of_fibration d.p
  have := h d.p
  let sq : CommSq d.i j d.p R.i := ⟨d.fac⟩
  let Q := (weakEquivalences C).Q
  have h₁ : IsIso (Q.map j ≫ Q.map sq.lift) := by
    rw [← Q.map_comp, sq.fac_left]
    exact (weakEquivalence_iff_localization_isIso _).1 hd
  have h₂ : IsIso (Q.map sq.lift ≫ Q.map d.p) := by
    rw [← Q.map_comp, sq.fac_right]
    exact (weakEquivalence_iff_localization_isIso _).1 hr
  have : IsSplitMono (Q.map sq.lift) :=
    .mk' ⟨Q.map d.p ≫ inv (Q.map sq.lift ≫ Q.map d.p), by simp [← Category.assoc]⟩
  have : IsSplitEpi (Q.map sq.lift) :=
    .mk' ⟨inv (Q.map j ≫ Q.map sq.lift) ≫ Q.map j, by simp⟩
  have : IsIso (Q.map sq.lift) := isIso_of_mono_of_isSplitEpi _
  have : IsIso (Q.map j) := IsIso.of_isIso_comp_right _ (Q.map sq.lift)
  exact (weakEquivalence_iff_localization_isIso _).2 this

/-- If the inclusion `B ⟶ B ⨿_A B` is a weak equivalence for a cofibration `j : A ⟶ B`
with cofibrant source, then `j` is an epimorphism in the homotopy category. -/
theorem localization_map_epi_of_weakEquivalence_pushout {H : Type*} [Category* H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)] {A B : C} [IsCofibrant A]
    (j : A ⟶ B) [Cofibration j] [WeakEquivalence (pushout.inl j j)] : Epi (L.map j) := by
  have : IsCofibrant B := isCofibrant_of_cofibration j
  refine ⟨fun {Z} a b hab ↦ ?_⟩
  obtain ⟨D, ⟨e⟩⟩ : ∃ D : C, Nonempty (L.obj D ≅ Z) :=
    have := Localization.essSurj L (weakEquivalences C)
    ⟨_, ⟨L.objObjPreimageIso Z⟩⟩
  let R := factorizationData (trivialCofibrations C) (fibrations C) (terminal.from D)
  have : Fibration R.p := (fibration_iff _).2 R.hp
  have : IsFibrant R.Z := (isFibrant_iff_of_isTerminal R.p terminalIsTerminal).2 inferInstance
  have : IsIso (L.map R.i) := Localization.inverts L (weakEquivalences C) _ R.hi.2
  let r : Z ⟶ L.obj R.Z := e.inv ≫ L.map R.i
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization L B R.Z (a ≫ r)
  obtain ⟨g, hg, hg'⟩ := exists_strict_extension_of_localization L j (j ≫ f) (b ≫ r)
    (by rw [L.map_comp, hf, reassoc_of% hab])
  have hw : IsIso (L.map (pushout.inl j j)) :=
    Localization.inverts L (weakEquivalences C) _ ((weakEquivalence_iff _).1 inferInstance)
  let c : pushout j j ⟶ B := pushout.desc (𝟙 B) (𝟙 B) rfl
  have h₁ : L.map (pushout.inl j j) ≫ L.map c = 𝟙 _ := by
    rw [← L.map_comp, pushout.inl_desc, L.map_id]
  have h₂ : L.map (pushout.inr j j) ≫ L.map c = 𝟙 _ := by
    rw [← L.map_comp, pushout.inr_desc, L.map_id]
  have : IsIso (L.map c) := IsIso.of_isIso_fac_left h₁
  have h₃ : L.map (pushout.inl j j) = L.map (pushout.inr j j) :=
    (cancel_mono (L.map c)).1 (h₁.trans h₂.symm)
  have h₄ : L.map f = L.map g := by
    rw [← pushout.inl_desc f g hg.symm, L.map_comp, h₃, ← L.map_comp, pushout.inr_desc]
  exact (cancel_mono r).1 (hf.symm.trans (h₄.trans hg'))

end HigherToposTheory
