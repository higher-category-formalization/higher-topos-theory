module

public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

/-!
# Effective epimorphisms in ordinary categories

[HTT Remark 6.1.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=552), April 2017,
printed p. 534. Fix a map `f : X ⟶ Y` in an ordinary category together with a kernel pair
`p₁, p₂ : R ⟶ X`, so that `R` is the fiber product `X ×_Y X`. Just before the remark, HTT
calls a pair `S ⇉ X` an equivalence relation on `X` when, for every object `T`, the maps
`T ⟶ S` correspond injectively to pairs of maps `T ⟶ X` and the resulting relation on the maps
`T ⟶ X` is an equivalence relation. No limits are needed for this. It calls `f` an effective
epimorphism when it is the quotient map `X ⟶ X/R` of an effective equivalence relation `R` on
`X`: the object `X/R` is a coequalizer of the two projections `R ⇉ X`, and `R` is recovered as
`X ×_{X/R} X`. The remark recasts this through the maps `Y ⟶ Z`. Composition with `f` sends
them injectively into the maps `X ⟶ Z` (this is what it means for `f` to be an epimorphism),
and `f` is an effective epimorphism exactly when the image consists of the maps `g` with
`p₁ ≫ g = p₂ ≫ g`. That every map in the image has this property is clear, since `f` itself
coequalizes `p₁` and `p₂`.

* `range_precomp_subset` is the inclusion of the image in the maps that coequalize the pair.
* `nonempty_isColimit_cofork_iff_precomp` is the criterion for any coequalizing pair: `f`
  exhibits `Y` as a coequalizer of `p₁` and `p₂` exactly when, for each `Z`, composition with
  `f` is injective and its image is the set of maps that coequalize `p₁` and `p₂`.
* `IsHomEquivalenceRelation q₁ q₂` is HTT's notion of an equivalence relation, stated for a pair
  of maps instead of a map to `X ⨯ X`, so that no product is needed. Every kernel pair is one
  (`isHomEquivalenceRelation_of_isKernelPair`).
* `exists_homEffectiveEquivalenceRelation_iff_precomp` is the remark for HTT's definition, with
  no hypothesis beyond the kernel pair. Its left side asks for an equivalence relation in this
  sense which is a kernel pair of `f` and has `f` as a coequalizer.
* `exists_homEffectiveEquivalenceRelation_iff_effectiveEpi` identifies HTT's notion with
  Mathlib's `EffectiveEpi`, the notion that the Book uses for HTT Fact 6.1.1.6.
  `effectiveEpi_iff_precomp` is the remark for `EffectiveEpi`, and
  `effectiveEpi_iff_epi_and_range_precomp` phrases the injectivity through Mathlib's `Epi`.
  Relative to a kernel pair, `EffectiveEpi f` holds exactly when `f` is a coequalizer of the
  kernel pair (`effectiveEpi_iff_nonempty_isColimit_cofork`).
* `exists_effectiveEquivalenceRelation_iff_precomp` restates the remark with Mathlib's
  `IsEquivalenceRelation`, `IsKernelPair` and `IsPushout`, the fields of Mathlib's
  `EffectiveEquivalenceRelation`. Mathlib's equivalence relations record a pullback `R ×_X R`
  for transitivity, which need not exist, so this form assumes that pullback.

The objects and morphisms of the category may lie in arbitrary universes.
-/

public section

open CategoryTheory Limits

universe v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C] {R X Y : C} {f : X ⟶ Y} {p₁ p₂ : R ⟶ X}

/-- If `f` coequalizes `p₁` and `p₂`, then every map `X ⟶ Z` that factors through `f`
coequalizes them as well. -/
theorem range_precomp_subset (w : p₁ ≫ f = p₂ ≫ f) (Z : C) :
    Set.range (fun g : Y ⟶ Z ↦ f ≫ g) ⊆ {g : X ⟶ Z | p₁ ≫ g = p₂ ≫ g} := by
  rintro _ ⟨g, rfl⟩
  exact (reassoc_of% w) g

/-- A map `f` that coequalizes `p₁` and `p₂` is a coequalizer of them exactly when, for every
object `Z`, composition with `f` maps `Y ⟶ Z` injectively onto the maps `X ⟶ Z` that coequalize
`p₁` and `p₂`. -/
theorem nonempty_isColimit_cofork_iff_precomp (w : p₁ ≫ f = p₂ ≫ f) :
    Nonempty (IsColimit (Cofork.ofπ f w)) ↔
      ∀ Z : C, Function.Injective (fun g : Y ⟶ Z ↦ f ≫ g) ∧
        Set.range (fun g : Y ⟶ Z ↦ f ≫ g) = {g : X ⟶ Z | p₁ ≫ g = p₂ ≫ g} := by
  constructor
  · rintro ⟨hc⟩ Z
    refine ⟨fun g g' hg ↦ Cofork.IsColimit.hom_ext hc hg,
      subset_antisymm (range_precomp_subset w Z) fun g hg ↦ ?_⟩
    exact ⟨Cofork.IsColimit.desc hc g hg, Cofork.IsColimit.π_desc' hc g hg⟩
  · intro H
    have hex (s : Cofork p₁ p₂) : ∃ l : Y ⟶ s.pt, f ≫ l = s.π := by
      have hs : s.π ∈ Set.range (fun g : Y ⟶ s.pt ↦ f ≫ g) := by
        rw [(H s.pt).2]
        exact s.condition
      exact hs
    choose l hl using hex
    exact ⟨Cofork.IsColimit.mk' _ fun s ↦
      ⟨l s, hl s, fun {m} hm ↦ (H s.pt).1 (hm.trans (hl s).symm)⟩⟩

/-- If `f` is a coequalizer of one kernel pair `q₁, q₂`, then it is a coequalizer of any other
kernel pair `p₁, p₂`. -/
private noncomputable def isColimitCofork_of_isKernelPair (h : IsKernelPair f p₁ p₂) {S : C}
    {q₁ q₂ : S ⟶ X} (hq : IsKernelPair f q₁ q₂) (w : q₁ ≫ f = q₂ ≫ f)
    (hc : IsColimit (Cofork.ofπ f w)) : IsColimit (Cofork.ofπ f h.w) :=
  h.toCoequalizer { W := S, left := q₁, right := q₂, w := hq.w, isColimit := hc }

/-! ### HTT's definition of equivalence relations -/

/-- HTT's notion of an equivalence relation on `X`, for a pair of maps `q₁, q₂ : S ⟶ X`. For
every object `T`, a map `T ⟶ S` is determined by its two composites with `q₁` and `q₂`, and the
pairs of maps `T ⟶ X` that arise in this way form an equivalence relation. -/
@[expose]
def IsHomEquivalenceRelation {S : C} (q₁ q₂ : S ⟶ X) : Prop :=
  JointlyMono₂ q₁ q₂ ∧
    ∀ T : C, Equivalence fun a b : T ⟶ X ↦ ∃ s : T ⟶ S, s ≫ q₁ = a ∧ s ≫ q₂ = b

/-- Every kernel pair is an equivalence relation in HTT's sense: two maps `T ⟶ X` are related
exactly when their composites with `f` agree. -/
theorem isHomEquivalenceRelation_of_isKernelPair (h : IsKernelPair f p₁ p₂) :
    IsHomEquivalenceRelation p₁ p₂ := by
  refine ⟨⟨fun _ _ _ h₁ h₂ ↦ h.hom_ext h₁ h₂⟩, fun T ↦ ?_⟩
  have key (a b : T ⟶ X) : (∃ s : T ⟶ R, s ≫ p₁ = a ∧ s ≫ p₂ = b) ↔ a ≫ f = b ≫ f :=
    ⟨fun ⟨s, h₁, h₂⟩ ↦ by rw [← h₁, ← h₂, Category.assoc, Category.assoc, h.w],
      fun w ↦ ⟨h.lift a b w, h.lift_fst a b w, h.lift_snd a b w⟩⟩
  exact ⟨fun a ↦ (key a a).2 rfl, fun hab ↦ (key _ _).2 ((key _ _).1 hab).symm,
    fun hab hbc ↦ (key _ _).2 (((key _ _).1 hab).trans ((key _ _).1 hbc))⟩

/-- HTT Remark 6.1.1.5 for HTT's definition of an effective epimorphism, with no hypothesis
beyond the kernel pair `p₁, p₂` of `f`. The map `f` is the quotient map of an effective
equivalence relation on `X`, meaning that some equivalence relation `q₁, q₂` on `X` in HTT's
sense is a kernel pair of `f` and has `f` as a coequalizer, exactly when, for every `Z`,
composition with `f` maps `Y ⟶ Z` injectively onto the maps `X ⟶ Z` that coequalize `p₁` and
`p₂`. -/
theorem exists_homEffectiveEquivalenceRelation_iff_precomp (h : IsKernelPair f p₁ p₂) :
    (∃ (S : C) (q₁ q₂ : S ⟶ X) (w : q₁ ≫ f = q₂ ≫ f), IsHomEquivalenceRelation q₁ q₂ ∧
        IsKernelPair f q₁ q₂ ∧ Nonempty (IsColimit (Cofork.ofπ f w))) ↔
      ∀ Z : C, Function.Injective (fun g : Y ⟶ Z ↦ f ≫ g) ∧
        Set.range (fun g : Y ⟶ Z ↦ f ≫ g) = {g : X ⟶ Z | p₁ ≫ g = p₂ ≫ g} := by
  rw [← nonempty_isColimit_cofork_iff_precomp h.w]
  constructor
  · rintro ⟨S, q₁, q₂, w, -, hq, ⟨hc⟩⟩
    exact ⟨isColimitCofork_of_isKernelPair h hq w hc⟩
  · rintro ⟨hc⟩
    exact ⟨R, p₁, p₂, h.w, isHomEquivalenceRelation_of_isKernelPair h, h, ⟨hc⟩⟩

/-! ### Mathlib's effective epimorphisms -/

/-- Relative to a kernel pair `p₁, p₂` of `f`, Mathlib's `EffectiveEpi f` holds exactly when `f`
is a coequalizer of `p₁` and `p₂`. -/
theorem effectiveEpi_iff_nonempty_isColimit_cofork (h : IsKernelPair f p₁ p₂) :
    EffectiveEpi f ↔ Nonempty (IsColimit (Cofork.ofπ f h.w)) := by
  constructor
  · intro
    exact ⟨isColimitCoforkOfEffectiveEpi f _ h.isLimit⟩
  · rintro ⟨hc⟩
    exact RegularEpi.effectiveEpi
      { W := R
        left := p₁
        right := p₂
        w := h.w
        isColimit := hc }

/-- HTT Remark 6.1.1.5 for Mathlib's `EffectiveEpi`. Let `p₁, p₂` be a kernel pair of `f`. Then
`f` is an effective epimorphism exactly when, for every `Z`, composition with `f` maps `Y ⟶ Z`
injectively onto the maps `X ⟶ Z` that coequalize `p₁` and `p₂`. -/
theorem effectiveEpi_iff_precomp (h : IsKernelPair f p₁ p₂) :
    EffectiveEpi f ↔ ∀ Z : C, Function.Injective (fun g : Y ⟶ Z ↦ f ≫ g) ∧
      Set.range (fun g : Y ⟶ Z ↦ f ≫ g) = {g : X ⟶ Z | p₁ ≫ g = p₂ ≫ g} :=
  (effectiveEpi_iff_nonempty_isColimit_cofork h).trans (nonempty_isColimit_cofork_iff_precomp h.w)

/-- For a map with a kernel pair, HTT's effective epimorphisms are Mathlib's: `f` is the quotient
map of an effective equivalence relation in HTT's sense exactly when `EffectiveEpi f` holds. -/
theorem exists_homEffectiveEquivalenceRelation_iff_effectiveEpi (h : IsKernelPair f p₁ p₂) :
    (∃ (S : C) (q₁ q₂ : S ⟶ X) (w : q₁ ≫ f = q₂ ≫ f), IsHomEquivalenceRelation q₁ q₂ ∧
        IsKernelPair f q₁ q₂ ∧ Nonempty (IsColimit (Cofork.ofπ f w))) ↔ EffectiveEpi f :=
  (exists_homEffectiveEquivalenceRelation_iff_precomp h).trans (effectiveEpi_iff_precomp h).symm

/-- HTT Remark 6.1.1.5 with the injectivity stated as Mathlib's `Epi`. Let `p₁, p₂` be a kernel
pair of `f`. Then `f` is an effective epimorphism exactly when it is an epimorphism and, for
every `Z`, the maps `X ⟶ Z` that factor through `f` are those that coequalize `p₁` and `p₂`. -/
theorem effectiveEpi_iff_epi_and_range_precomp (h : IsKernelPair f p₁ p₂) :
    EffectiveEpi f ↔ Epi f ∧ ∀ Z : C,
      Set.range (fun g : Y ⟶ Z ↦ f ≫ g) = {g : X ⟶ Z | p₁ ≫ g = p₂ ≫ g} := by
  rw [effectiveEpi_iff_precomp h, epi_iff_forall_injective, ← forall_and]

/-! ### Mathlib's effective equivalence relations -/

/-- Every pushout cocone on a pair `p₁, p₂` with a common section has equal legs. -/
theorem pushoutCocone_inl_eq_inr_of_section {r : X ⟶ R} (r₁ : r ≫ p₁ = 𝟙 X)
    (r₂ : r ≫ p₂ = 𝟙 X) (c : PushoutCocone p₁ p₂) : c.inl = c.inr := by
  calc
    c.inl = r ≫ p₁ ≫ c.inl := by rw [reassoc_of% r₁]
    _ = r ≫ p₂ ≫ c.inr := by rw [c.condition]
    _ = c.inr := by rw [reassoc_of% r₂]

/-- A coequalizer of a pair with a common section is also a pushout of the pair along itself. -/
private theorem isPushout_of_isColimit_cofork {r : X ⟶ R} (r₁ : r ≫ p₁ = 𝟙 X)
    (r₂ : r ≫ p₂ = 𝟙 X) (w : p₁ ≫ f = p₂ ≫ f) (hc : IsColimit (Cofork.ofπ f w)) :
    IsPushout p₁ p₂ f f := by
  have hcond (c : PushoutCocone p₁ p₂) : p₁ ≫ c.inl = p₂ ≫ c.inl := by
    rw [c.condition, pushoutCocone_inl_eq_inr_of_section r₁ r₂]
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w
    (fun c ↦ Cofork.IsColimit.desc hc c.inl (hcond c))
    (fun c ↦ Cofork.IsColimit.π_desc' hc c.inl (hcond c))
    (fun c ↦ (Cofork.IsColimit.π_desc' hc c.inl (hcond c)).trans
      (pushoutCocone_inl_eq_inr_of_section r₁ r₂ c))
    fun c m hm _ ↦ Cofork.IsColimit.hom_ext hc
      (hm.trans (Cofork.IsColimit.π_desc' hc c.inl (hcond c)).symm))

/-- HTT Remark 6.1.1.5 in terms of Mathlib's effective equivalence relations. Let `p₁, p₂` be a
kernel pair of `f`, and assume a pullback of `p₂` and `p₁`. Then some equivalence relation
`q₁, q₂` on `X` in Mathlib's sense is a kernel pair of `f` such that the square of `q₁`, `q₂` and
two copies of `f` is a pushout, exactly when, for every `Z`, composition with `f` maps `Y ⟶ Z`
injectively onto the maps `X ⟶ Z` that coequalize `p₁` and `p₂`. Mathlib's equivalence relations
record this pullback for transitivity; HTT's notion needs no pullback
(`exists_homEffectiveEquivalenceRelation_iff_precomp`). -/
theorem exists_effectiveEquivalenceRelation_iff_precomp (h : IsKernelPair f p₁ p₂)
    [HasPullback p₂ p₁] :
    (∃ (S : C) (q₁ q₂ : S ⟶ X), IsEquivalenceRelation q₁ q₂ ∧ IsKernelPair f q₁ q₂ ∧
        IsPushout q₁ q₂ f f) ↔
      ∀ Z : C, Function.Injective (fun g : Y ⟶ Z ↦ f ≫ g) ∧
        Set.range (fun g : Y ⟶ Z ↦ f ≫ g) = {g : X ⟶ Z | p₁ ≫ g = p₂ ≫ g} := by
  rw [← nonempty_isColimit_cofork_iff_precomp h.w]
  constructor
  · rintro ⟨S, q₁, q₂, -, hq, hp⟩
    exact ⟨isColimitCofork_of_isKernelPair h hq hp.w hp.isLimitFork⟩
  · rintro ⟨hc⟩
    let eq := IsKernelPair.equivalenceRelation f p₁ p₂ (pullbackIsPullback p₂ p₁) h
    exact ⟨R, p₁, p₂, eq.isEquivalenceRelation, h,
      isPushout_of_isColimit_cofork eq.reflexivity₁ eq.reflexivity₂ h.w hc⟩

end HigherToposTheory
