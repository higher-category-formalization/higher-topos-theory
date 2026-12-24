module

public import Examples.FiniteLimitsNotIdempotentComplete
public import HigherToposTheory.Chapter5.KappaClosedIdempotentComplete
import LeanFormalizations.Quasicategories.CardinalSmallness

/-!
# Finite colimits do not imply idempotent completeness

HTT Remark 5.5.7.9 says that an ∞-category with `κ`-small colimits is idempotent complete if
`κ > ω`. The hypothesis on `κ` is needed. The full subcategory of `spaces` on the spaces whose
total mod 2 cohomology has finite even dimension has finite colimits, and it is not idempotent
complete. By the remark, it does not have all countable colimits.

The objects are the spaces of a universe `u`, so this ∞-category is small for the next universe.
Hence it also shows that for `κ = ω` idempotent completeness cannot be dropped from the
description of the essential image in HTT Proposition 5.5.7.8 (2), read in the universe `u + 1`.
-/

public section

open CategoryTheory SSet HigherToposTheory
open scoped Cardinal

universe u v

namespace FiniteColimitsNotIdempotentCompleteExample

/-- The ∞-category of the spaces whose total mod 2 cohomology has finite even dimension. -/
abbrev EvenSpaces : SSet.{u + 1} := fullSubcategory spaces.{u} ModTwoParity.evenSpaces

/-- The ∞-category `EvenSpaces` has finite colimits. -/
theorem isKappaClosed_aleph0_evenSpaces : IsKappaClosed EvenSpaces.{u} ℵ₀ := by
  refine ⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} hK p ↦ ?_⟩
  have := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
  obtain ⟨q, hq, hcol⟩ := ModTwoParity.admitsFiniteColimits_evenSpaces K p
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]

/-- **HTT Remark 5.5.7.9 fails for `κ = ω`.** There is a small ∞-category with finite colimits
which is not idempotent complete. -/
theorem exists_isKappaClosed_aleph0_not_isIdempotentComplete :
    ∃ C : SSet.{u + 1}, IsEssentiallySmallQuasicategory.{u + 1} C ∧
      IsKappaClosed C Cardinal.aleph0.{v} ∧ ¬ IsIdempotentComplete C :=
  ⟨EvenSpaces.{u}, ⟨_, fun _ ↦ inferInstance, inferInstance, 𝟙 _,
    MorphismProperty.id_mem categoricalEquivalences _⟩,
    isKappaClosed_aleph0_evenSpaces, ModTwoParity.not_isIdempotentComplete_evenSpaces⟩

/-- For regular `κ > ω`, some `κ`-small diagram of spaces of finite even total mod 2 cohomology has
no colimit among such spaces. -/
theorem not_isKappaClosed_evenSpaces {κ : Cardinal.{v}} (hκ : ℵ₀ < κ) :
    ¬ IsKappaClosed EvenSpaces.{u} κ :=
  fun h ↦ ModTwoParity.not_isIdempotentComplete_evenSpaces (h.isIdempotentComplete hκ)

end FiniteColimitsNotIdempotentCompleteExample
