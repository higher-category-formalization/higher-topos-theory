module

import HigherToposTheory.Chapter6.LocalizationIntersectionTopos
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.ToposFilteredColimits

/-!
Examples for [HTT Lemma 6.3.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=623).

* A non-constant family: for an ∞-topos `X` in which filtered colimits are left exact and an
  accessible left exact localization `L₀`, the family `Bool → (X ⟶ X)` sending `true` to `L₀` and
  `false` to the identity has intersection `L₀ X`. The lemma gives an accessible left exact
  localization with this essential image, and `L₀ X` is an ∞-topos.
* The ∞-category of spaces: here Example 7.3.4.7 is available
  (`hasLeftExactFilteredColimits_spaces`, HTT Example 7.3.4.4), so the lemma applies without
  hypotheses. For the family of identities indexed by any small type, the intersection is all of
  `𝒮`, which is an ∞-topos.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.FunctorFilteredColimits

universe u v w

noncomputable section

/-- The two-element family `{L₀, id}`. -/
private def pairFamily {X : SSet.{w}} (L₀ : X ⟶ X) : Bool → (X ⟶ X)
  | true => L₀
  | false => 𝟙 X

/-- The intersection of `L₀ X` with the essential image of the identity is `L₀ X`. -/
private theorem localizationIntersection_pairFamily {X : SSet.{w}} (L₀ : X ⟶ X) :
    localizationIntersection (pairFamily L₀) = essentialImageProperty L₀ := by
  funext y
  apply propext
  refine ⟨fun h ↦ h true, fun h b ↦ ?_⟩
  cases b
  · exact essentialImageProperty_id y
  · exact h

/-- **HTT Lemma 6.3.3.4 on the family `{L₀, id}`.** The essential image of an accessible left
exact localization of an ∞-topos is an accessible left exact localization with an ∞-topos as
essential image. -/
theorem exists_isAccessibleLeftExactLocalizationEndofunctor_pair {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) (hlex : HasLeftExactFilteredColimits.{max (u + 1) v, u} X)
    (L₀ : X ⟶ X) (hL₀ : IsAccessibleLeftExactLocalizationEndofunctor.{u} L₀) :
    ∃ F : X ⟶ X, IsAccessibleLeftExactLocalizationEndofunctor.{u} F ∧
      essentialImageProperty F = essentialImageProperty L₀ ∧
      IsInfinityTopos.{u, v} (fullSubcategory X (essentialImageProperty L₀) : SSet) := by
  let : X.Quasicategory := hX.quasicategory_ambient
  have hfam : ∀ b, IsAccessibleLeftExactLocalizationEndofunctor.{u} (pairFamily L₀ b) := by
    rintro (_ | _)
    · exact isAccessibleLeftExactLocalizationEndofunctor_id hX.admitsSmallColimits
    · exact hL₀
  obtain ⟨F, hF, hFe, hT⟩ :=
    exists_isAccessibleLeftExactLocalizationEndofunctor_localizationIntersection hX hlex
      (A := ULift.{u} Bool) (fun b ↦ pairFamily L₀ b.down) fun b ↦ hfam b.down
  have e : localizationIntersection (fun b : ULift.{u} Bool ↦ pairFamily L₀ b.down) =
      essentialImageProperty L₀ := by
    rw [← localizationIntersection_pairFamily L₀]
    funext y
    exact propext ⟨fun h b ↦ h ⟨b⟩, fun h b ↦ h b.down⟩
  exact ⟨F, hF, hFe.trans e, e ▸ hT⟩

/-- **HTT Lemma 6.3.3.4 for spaces.** For every small family of identities of `𝒮` the
intersection is an accessible left exact localization, unconditionally. -/
theorem exists_isAccessibleLeftExactLocalizationEndofunctor_spaces (A : Type u) :
    ∃ F : spaces.{u} ⟶ spaces.{u}, IsAccessibleLeftExactLocalizationEndofunctor.{u} F ∧
      essentialImageProperty F = localizationIntersection (fun _ : A ↦ 𝟙 spaces.{u}) ∧
      IsInfinityTopos.{u, u + 1}
        (fullSubcategory spaces.{u} (localizationIntersection fun _ : A ↦ 𝟙 spaces.{u}) : SSet) :=
  let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.quasicategory_ambient
  exists_isAccessibleLeftExactLocalizationEndofunctor_localizationIntersection
    isInfinityTopos_spaces hasLeftExactFilteredColimits_spaces _ fun _ ↦
      isAccessibleLeftExactLocalizationEndofunctor_id isInfinityTopos_spaces.admitsSmallColimits

/-- The intersection of identities is everything. -/
example (A : Type u) (y : spaces.{u}.HomotopyCategory) :
    localizationIntersection (fun _ : A ↦ 𝟙 spaces.{u}) y :=
  fun _ ↦ essentialImageProperty_id y

/-- **HTT Lemma 6.3.3.4 on the family `{L₀, id}`, unconditionally.** For an ∞-topos in any
ambient universe, the left exactness of filtered colimits is HTT Example 7.3.4.7. -/
theorem exists_isAccessibleLeftExactLocalizationEndofunctor_pair_of_isInfinityTopos
    {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) (L₀ : X ⟶ X)
    (hL₀ : IsAccessibleLeftExactLocalizationEndofunctor.{u} L₀) :
    ∃ F : X ⟶ X, IsAccessibleLeftExactLocalizationEndofunctor.{u} F ∧
      essentialImageProperty F = essentialImageProperty L₀ ∧
      IsInfinityTopos.{u, v} (fullSubcategory X (essentialImageProperty L₀) : SSet) :=
  exists_isAccessibleLeftExactLocalizationEndofunctor_pair hX
    (IsInfinityTopos.hasLeftExactFilteredColimits hX) L₀ hL₀

/-- **HTT Lemma 6.3.3.4 for spaces, in the form of HTT Definition 6.5.2.17.** The intersection
of a small family of identities of `𝒮` is an accessible left exact localization of `𝒮` given by
a reflector onto the full subcategory. -/
example (A : Type u) :
    ∃ R : spaces.{u} ⟶
        (fullSubcategory spaces.{u} (localizationIntersection fun _ : A ↦ 𝟙 spaces.{u}) : SSet),
      IsAccessibleLeftExactLocalization (localizationIntersection fun _ : A ↦ 𝟙 spaces.{u}) R ∧
      IsInfinityTopos.{u, u + 1}
        (fullSubcategory spaces.{u} (localizationIntersection fun _ : A ↦ 𝟙 spaces.{u}) : SSet) :=
  let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.quasicategory_ambient
  exists_isAccessibleLeftExactLocalization_localizationIntersection_of_isInfinityTopos
    isInfinityTopos_spaces _ fun _ ↦
      isAccessibleLeftExactLocalizationEndofunctor_id isInfinityTopos_spaces.admitsSmallColimits
