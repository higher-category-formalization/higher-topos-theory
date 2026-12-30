module

public import HigherToposTheory.Chapter6.OrdinaryToposCharacterization
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs
import HigherToposTheory.Chapter1.PerfectModelRecognition
import Mathlib.CategoryTheory.Topos.Sheaf

/-!
# Ordinary topoi and subobject classifiers

This module proves the last sentence of
[HTT Remark 6.4.1.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=660) (April 9, 2017,
printed p. 642): an ordinary category is a topos if and only if it is presentable, colimits in it
are universal, and it has a subobject classifier.

The remark calls this a classical description of ordinary topoi, so "category" means an ordinary
category and "topos" means `IsOrdinaryTopos` (Definition 6.1.0.2: a category of sheaves of sets on a
small site). The other notions are

- `IsLocallyPresentable.{w}` of Mathlib for presentability;
- `HasUniversalOrdinarySmallColimits.{w}`, the second of Giraud's axioms, for universal colimits;
- `HasSubobjectClassifier` of Mathlib.

## Main results

- `isOrdinaryTopos_iff_hasSubobjectClassifier`: the characterization.
- `hasDisjointBinaryCoproducts_of_hasSubobjectClassifier`: with a subobject classifier and strict
  initial objects, binary coproducts are disjoint.
- `hasEffectiveEquivalenceRelations_of_hasSubobjectClassifier`: with a subobject classifier and
  universal small colimits, equivalence relations are effective.

## Proof

The source deduces the characterization from condition (5) of Theorem 6.4.1.5. The proof here does
not use that theorem. A topos has a subobject classifier, the sheaf of closed sieves
(`CategoryTheory.Sheaf.classifier` in Mathlib). For the converse, two of Giraud's axioms are to be
shown. Let `t : 1 ⟶ Ω` be the classifier.

*Coproducts.* Let `φ : X ⨿ Y ⟶ Ω` be `t` on `X` and the classifying map of `∅ ⟶ Y` on `Y`. If
`a : T ⟶ X` and `b : T ⟶ Y` agree in `X ⨿ Y`, then `φ` shows that `b` factors through `∅`. So `T` is
initial.

*Equivalence relations.* Let `R ⟶ X ⨯ X` be an equivalence relation with classifying map `χ`, and
let `π : X ⟶ Q` be the coequalizer of `R ⇉ X`. Since colimits are universal, `π ⨯ X` is the
coequalizer of `R ⨯ X ⇉ X ⨯ X`. By symmetry and transitivity `χ` coequalizes the two maps. Hence
`χ = (π ⨯ X) ≫ k` for some `k : Q ⨯ X ⟶ Ω`. If `a ≫ π = b ≫ π`, then `(a, b) ≫ χ = (b, b) ≫ χ`,
which is true by reflexivity. So `(a, b)` factors through `R`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C]

/-! ### Products preserve small colimits if small colimits are universal -/

section Products

variable [HasFiniteLimits C]

/-- `A ↦ (A ⟶ ⊤)` as a functor to the slice over the terminal object. -/
private noncomputable def overTerminal : C ⥤ Over (⊤_ C) where
  obj A := Over.mk (terminal.from A)
  map f := Over.homMk f (Subsingleton.elim _ _)

/-- The product of `A` and `Y` as a pullback over the terminal object. -/
private noncomputable def pullbackTerminalIso (A Y : C) :
    pullback (terminal.from A) (terminal.from Y) ≅ A ⨯ Y where
  hom := prod.lift (pullback.fst _ _) (pullback.snd _ _)
  inv := pullback.lift prod.fst prod.snd (Subsingleton.elim _ _)

/-- The functor `A ↦ A ⨯ Y` is the base change along `Y ⟶ ⊤`. -/
private noncomputable def prodRightIso (Y : C) :
    overTerminal ⋙ Over.pullback (terminal.from Y) ⋙ Over.forget Y ≅ prod.functor.flip.obj Y :=
  NatIso.ofComponents (fun A ↦ pullbackTerminalIso A Y) (fun {A B} f ↦ by
    apply prod.hom_ext <;> simp [overTerminal, pullbackTerminalIso])

private theorem preservesColimitsOfSize_prodRight
    (hU : HasUniversalOrdinarySmallColimits.{w} C) (Y : C) :
    PreservesColimitsOfSize.{w, w} (prod.functor.flip.obj Y) := by
  have : PreservesColimitsOfSize.{w, w} (overTerminal (C := C) ⋙ Over.forget _) :=
    inferInstanceAs (PreservesColimitsOfSize.{w, w} (𝟭 C))
  have : PreservesColimitsOfSize.{w, w} (overTerminal (C := C)) :=
    preservesColimits_of_reflects_of_preserves _ (Over.forget _)
  have := preservesColimitsOfSize_overPullback hU (terminal.from Y)
  exact preservesColimits_of_natIso (prodRightIso Y)

/-- If small colimits in `C` are universal and `π` is a coequalizer of `q₁` and `q₂`, then
`π ⨯ Y` is a coequalizer of `q₁ ⨯ Y` and `q₂ ⨯ Y`. -/
private theorem exists_desc_prodMap (hU : HasUniversalOrdinarySmallColimits.{w} C)
    {R X Q : C} {q₁ q₂ : R ⟶ X} {π : X ⟶ Q} {w : q₁ ≫ π = q₂ ≫ π}
    (hc : IsColimit (Cofork.ofπ π w)) {Y Z : C} (h : X ⨯ Y ⟶ Z)
    (hh : prod.map q₁ (𝟙 Y) ≫ h = prod.map q₂ (𝟙 Y) ≫ h) :
    ∃ k : Q ⨯ Y ⟶ Z, prod.map π (𝟙 Y) ≫ k = h := by
  have := preservesColimitsOfSize_prodRight hU Y
  have := preservesColimitsOfSize_zero_of_size (prod.functor.flip.obj Y)
  have hc' := (isColimitMapCoconeCoforkEquiv (prod.functor.flip.obj Y) w).1
    (isColimitOfPreserves (prod.functor.flip.obj Y) hc)
  exact ⟨Cofork.IsColimit.desc hc' h hh, Cofork.IsColimit.π_desc' hc' h hh⟩

end Products

/-! ### Disjoint coproducts and effective equivalence relations -/

/-- If initial objects of `C` are strict and `C` has a subobject classifier, then binary
coproducts in `C` are disjoint. -/
theorem hasDisjointBinaryCoproducts_of_hasSubobjectClassifier [HasStrictInitialObjects C]
    [HasSubobjectClassifier C] : HasDisjointBinaryCoproducts C := by
  intro I X Y Z hI f g inl inr h
  obtain ⟨c⟩ := HasSubobjectClassifier.exists_classifier (C := C)
  have : Mono g := hI.mono_from g
  have hg := c.isPullback g
  let φ : Z ⟶ c.Ω := h.desc (c.χ₀ X ≫ c.truth) (c.χ g) (hI.hom_ext _ _)
  have key {T : C} (a : T ⟶ X) (b : T ⟶ Y) (hab : a ≫ inl = b ≫ inr) :
      ∃ l : T ⟶ I, l ≫ f = a ∧ l ≫ g = b := by
    have hb : b ≫ c.χ g = (a ≫ c.χ₀ X) ≫ c.truth := by
      have := congrArg (· ≫ φ) hab
      simpa [φ] using this.symm
    let l : T ⟶ I := hg.lift b (a ≫ c.χ₀ X) hb
    have : IsIso l := hI.isIso_to l
    exact ⟨l, (hI.ofIso (asIso l).symm).hom_ext _ _, hg.lift_fst _ _ _⟩
  exact ⟨h.toCommSq, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ (key s.fst s.snd s.condition).choose)
    (fun s ↦ (key s.fst s.snd s.condition).choose_spec.1)
    (fun s ↦ (key s.fst s.snd s.condition).choose_spec.2)
    (fun s m _ hm ↦ (cancel_mono g).1
      (hm.trans (key s.fst s.snd s.condition).choose_spec.2.symm))⟩⟩

/-- If small colimits in `C` are universal and `C` has a subobject classifier, then every
equivalence relation in `C` is the kernel pair of its coequalizer. -/
theorem hasEffectiveEquivalenceRelations_of_hasSubobjectClassifier [HasFiniteLimits C]
    [HasColimitsOfSize.{w, w} C] [HasSubobjectClassifier C]
    (hU : HasUniversalOrdinarySmallColimits.{w} C) : HasEffectiveEquivalenceRelations C := by
  intro R X q₁ q₂ ⟨hm, hE⟩
  have := hasColimitsOfSizeShrink.{0, 0, w, w} C
  obtain ⟨c⟩ := HasSubobjectClassifier.exists_classifier (C := C)
  have : Mono (prod.lift q₁ q₂) := ⟨fun a b hab ↦ hm.1 _ _
    (by simpa using congrArg (· ≫ prod.fst) hab) (by simpa using congrArg (· ≫ prod.snd) hab)⟩
  have hR := c.isPullback (prod.lift q₁ q₂)
  -- The relation `a ~ b` in terms of the classifying map `χ : X ⨯ X ⟶ Ω`.
  have hχ {T : C} (a b : T ⟶ X) : (∃ s : T ⟶ R, s ≫ q₁ = a ∧ s ≫ q₂ = b) ↔
      prod.lift a b ≫ c.χ (prod.lift q₁ q₂) = c.χ₀ T ≫ c.truth := by
    constructor
    · rintro ⟨s, rfl, rfl⟩
      rw [← prod.comp_lift, Category.assoc, hR.w, ← Category.assoc,
        Subsingleton.elim (s ≫ c.χ₀ R) (c.χ₀ T)]
    · intro h
      refine ⟨hR.lift _ _ h, ?_, ?_⟩
      · simpa using congrArg (· ≫ prod.fst) (hR.lift_fst _ _ h)
      · simpa using congrArg (· ≫ prod.snd) (hR.lift_fst _ _ h)
  -- A map to `Ω` is determined by the generalized elements which it sends to `truth`.
  have hΩ {T : C} (α β : T ⟶ c.Ω) (h : ∀ {S : C} (t : S ⟶ T),
      t ≫ α = c.χ₀ S ≫ c.truth ↔ t ≫ β = c.χ₀ S ≫ c.truth) : α = β := by
    have hα := IsPullback.of_hasPullback α c.truth
    have hβ : IsPullback (pullback.fst α c.truth) (pullback.snd α c.truth) β c.truth := by
      refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ hα.lift s.fst s.snd ?_) ?_ ?_ ?_⟩⟩
      · rw [Subsingleton.elim (pullback.snd α c.truth) (c.χ₀ _), ← h, hα.w]
        congr 1
        exact Subsingleton.elim _ _
      · have := s.condition
        rw [Subsingleton.elim s.snd (c.χ₀ _)] at this ⊢
        exact (h _).2 this
      · exact fun s ↦ hα.lift_fst _ _ _
      · exact fun s ↦ hα.lift_snd _ _ _
      · exact fun s m h₁ h₂ ↦ hα.hom_ext (h₁.trans (hα.lift_fst _ _ _).symm)
          (h₂.trans (hα.lift_snd _ _ _).symm)
    exact (c.uniq _ hα).trans (c.uniq _ hβ).symm
  let π : X ⟶ coequalizer q₁ q₂ := coequalizer.π q₁ q₂
  have hw : q₁ ≫ π = q₂ ≫ π := coequalizer.condition q₁ q₂
  have hc : IsColimit (Cofork.ofπ π hw) := coequalizerIsCoequalizer q₁ q₂
  obtain ⟨k, hk⟩ := exists_desc_prodMap hU hc (Y := X) (c.χ (prod.lift q₁ q₂)) (by
    refine hΩ _ _ fun {S} t ↦ ?_
    have e (q : R ⟶ X) : t ≫ prod.map q (𝟙 X) = prod.lift (t ≫ prod.fst ≫ q) (t ≫ prod.snd) := by
      apply prod.hom_ext <;> simp
    rw [← Category.assoc, ← Category.assoc, e, e, ← hχ, ← hχ]
    have h₁₂ : ∃ s : S ⟶ R, s ≫ q₁ = t ≫ prod.fst ≫ q₁ ∧ s ≫ q₂ = t ≫ prod.fst ≫ q₂ :=
      ⟨t ≫ prod.fst, by simp, by simp⟩
    exact ⟨(hE S).trans ((hE S).symm h₁₂), (hE S).trans h₁₂⟩)
  refine ⟨_, π, hw, ?_, ⟨hc⟩⟩
  have key {T : C} (a b : T ⟶ X) (hab : a ≫ π = b ≫ π) : ∃ s : T ⟶ R, s ≫ q₁ = a ∧ s ≫ q₂ = b := by
    have e (a : T ⟶ X) : prod.lift a b ≫ prod.map π (𝟙 X) = prod.lift (a ≫ π) b := by simp
    rw [hχ, ← hk, ← Category.assoc, e, hab, ← e, Category.assoc, hk, ← hχ]
    exact (hE T).refl b
  exact ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ (key s.fst s.snd s.condition).choose)
    (fun s ↦ (key s.fst s.snd s.condition).choose_spec.1)
    (fun s ↦ (key s.fst s.snd s.condition).choose_spec.2)
    (fun s m h₁ h₂ ↦ hm.1 _ _
      (h₁.trans (key s.fst s.snd s.condition).choose_spec.1.symm)
      (h₂.trans (key s.fst s.snd s.condition).choose_spec.2.symm))⟩⟩

/-! ### The characterization -/

/-- Every ordinary topos has a subobject classifier: in the category of sheaves on a small site,
the sheaf of closed sieves. -/
theorem IsOrdinaryTopos.hasSubobjectClassifier (h : IsOrdinaryTopos.{w} C) :
    HasSubobjectClassifier C := by
  obtain ⟨C₀, _, J, ⟨e⟩⟩ := h
  obtain ⟨c⟩ := HasSubobjectClassifier.exists_classifier (C := Sheaf J (Type w))
  exact ⟨⟨c.ofEquivalence e.symm⟩⟩

/-- **HTT Remark 6.4.1.8, last sentence.** An ordinary category is a topos if and only if it is
presentable, small colimits in it are universal, and it has a subobject classifier. -/
theorem isOrdinaryTopos_iff_hasSubobjectClassifier :
    IsOrdinaryTopos.{w} C ↔ IsLocallyPresentable.{w} C ∧
      HasUniversalOrdinarySmallColimits.{w} C ∧ HasSubobjectClassifier C := by
  constructor
  · intro h
    have hG := isOrdinaryTopos_iff_satisfiesGiraudAxioms.1 h
    exact ⟨hG.presentable, hG.universalColimits, h.hasSubobjectClassifier⟩
  · rintro ⟨hP, hU, hΩ⟩
    have : HasLimitsOfSize.{w, w} C := hasLimitsOfSize_of_isLocallyPresentable
    have := hasLimitsOfSizeShrink.{0, 0, w, w} C
    have := hasStrictInitialObjects_of_universalColimits hU
    exact isOrdinaryTopos_iff_satisfiesGiraudAxioms.2 ⟨hP, hU,
      hasDisjointBinaryCoproducts_of_hasSubobjectClassifier,
      hasEffectiveEquivalenceRelations_of_hasSubobjectClassifier hU⟩

end HigherToposTheory
