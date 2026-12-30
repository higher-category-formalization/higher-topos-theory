module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
import Mathlib.CategoryTheory.Generator.Preadditive
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Grothendieck abelian categories are locally presentable

Let `C` be an abelian category. We prove that `C` is a Grothendieck abelian category, i.e. it is
locally small and has exact filtered colimits and a separator, if and only if it is locally
presentable and filtered colimits in it are exact. This is the ordinary part of
[HTT Example 7.3.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787) (April 9, 2017,
printed p. 769).

## Main statements

* `exists_isCardinalPresentable_of_isGrothendieckAbelian`: every object of a Grothendieck abelian
  category is `κ`-presentable for some regular cardinal `κ`.
* `isLocallyPresentable_of_isGrothendieckAbelian`: such a category is locally presentable.
* `hasSeparator_of_isLocallyPresentable`: a locally presentable abelian category has a separator.
* `isGrothendieckAbelian_iff_isLocallyPresentable`: the equivalence.

## The argument

Let `G` be a separator, `X` an object and `Q` the coproduct of copies of `G` indexed by the
subobjects of `X`. If `p : P ⟶ X` is an epimorphism, then there is a morphism `q : Q ⟶ P` such that
`q ≫ p` is an epimorphism: for each subobject of `X` which is the image of some `G ⟶ P ⟶ X`, choose
one such morphism `G ⟶ P`.

Let `κ` be a regular cardinal which is larger than the number of subobjects of `X` and of `Q`, and
let `z : X ⟶ colim Y` be a morphism to a `κ`-filtered colimit. The images of the fibre products
`Y j ×_{colim Y} X` in `X` are a `κ`-directed family of fewer than `κ` subobjects, and their union
is `X`, so one of them is `X`. Apply the first remark to this fibre product: there are an
epimorphism `e : Q ⟶ X` and a morphism `u : Q ⟶ Y j` over `colim Y`. The kernel of `e` is a
subobject of `Q` which vanishes in `colim Y`. By the injectivity theorem of Mathlib, which holds for
all diagrams, it vanishes in some `Y k`. Hence `u` induces a morphism `X ⟶ Y k` which lifts `z`.

Mathlib proves the surjectivity only for diagrams of monomorphisms, in the file
`Mathlib/CategoryTheory/Abelian/GrothendieckCategory/ColimCoyoneda.lean`.
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

section Grothendieck

variable [IsGrothendieckAbelian.{w} C]

variable (C) in
/-- The coproduct of copies of the separator, indexed by the subobjects of `X`. -/
private noncomputable abbrev separatorCopower (X : C) : C :=
  ∐ fun _ : Shrink.{w} (Subobject X) ↦ separator C

/-- If `P ⟶ X` is an epimorphism, then some morphism to `P` from the coproduct of copies of the
separator indexed by the subobjects of `X` gives an epimorphism to `X`. -/
private theorem exists_epi_separatorCopower_comp {P X : C} (p : P ⟶ X) [Epi p] :
    ∃ q : separatorCopower.{w} C X ⟶ P, Epi (q ≫ p) := by
  classical
  let im (g : separator C ⟶ P) : Subobject X := Subobject.mk (image.ι (g ≫ p))
  let f (S : Subobject X) : separator C ⟶ P :=
    if h : ∃ g, im g = S then h.choose else 0
  have hf (g : separator C ⟶ P) : im (f (im g)) = im g := by
    have h : ∃ g', im g' = im g := ⟨g, rfl⟩
    simp only [f, dite_eq_left h, h.choose_spec]
  refine ⟨Sigma.desc fun s ↦ f ((equivShrink _).symm s),
    Preadditive.epi_of_cancel_zero _ fun {Z} h hh ↦ ?_⟩
  rw [← cancel_epi p, comp_zero]
  refine (Preadditive.isSeparator_iff _).1 (isSeparator_separator C) _ fun g ↦ ?_
  have h₁ : f (im g) ≫ p ≫ h = 0 := by
    have := congr(Sigma.ι (fun _ : Shrink.{w} (Subobject X) ↦ separator C)
      (equivShrink _ (im g)) ≫ $hh)
    simpa only [Category.assoc, Sigma.ι_comp_desc_assoc, Equiv.symm_apply_apply, comp_zero]
      using this
  have h₂ : image.ι (f (im g) ≫ p) ≫ h = 0 := by
    rw [← cancel_epi (factorThruImage (f (im g) ≫ p)), image.fac_assoc, Category.assoc, h₁,
      comp_zero]
  have h₃ : image.ι (g ≫ p) ≫ h = 0 := by
    rw [← Subobject.ofMkLEMk_comp (hf g).ge, Category.assoc, h₂, comp_zero]
  rw [← Category.assoc, ← image.fac (g ≫ p), Category.assoc, h₃, comp_zero]

section

variable {X : C} {J : Type w} [SmallCategory J] {Y : J ⥤ C} {c : Cocone Y} {κ : Cardinal.{w}}
  [Fact κ.IsRegular] [IsCardinalFiltered J κ]

open IsGrothendieckAbelian.IsPresentable

/-- Let `z : X ⟶ colim Y` be a morphism to a `κ`-filtered colimit, where `X` has fewer than `κ`
subobjects. Then `Y j ×_{colim Y} X ⟶ X` is an epimorphism for some `j`. -/
private theorem exists_epi_pullback_snd (hc : IsColimit c) (hX : HasCardinalLT (Subobject X) κ)
    (z : X ⟶ c.pt) : ∃ j, Epi (pullback.snd (c.ι.app j) z) := by
  have := isFiltered_of_isCardinalFiltered J κ
  let s (j : J) : Subobject X := Subobject.mk (image.ι (pullback.snd (c.ι.app j) z))
  have hs {i j : J} (φ : i ⟶ j) : s i ≤ s j := by
    let t : pullback (c.ι.app i) z ⟶ pullback (c.ι.app j) z :=
      pullback.lift (pullback.fst _ _ ≫ Y.map φ) (pullback.snd _ _)
        (by simpa using pullback.condition)
    have ht : t ≫ pullback.snd (c.ι.app j) z = pullback.snd (c.ι.app i) z := pullback.lift_snd _ _ _
    exact Subobject.mk_le_mk_of_comm (image.lift
      { I := image (pullback.snd (c.ι.app j) z)
        m := image.ι _
        e := t ≫ factorThruImage _
        fac := by rw [Category.assoc, image.fac, ht] }) (image.lift_fac _)
  have hr : HasCardinalLT (Set.range s) κ := hX.of_injective _ Subtype.val_injective
  let i (x : Set.range s) : J := x.2.choose
  have hi (x : Set.range s) : s (i x) = x.1 := x.2.choose_spec
  let j₀ := IsCardinalFiltered.max i hr
  have hj (j : J) : s j ≤ s j₀ :=
    (hi ⟨s j, j, rfl⟩).ge.trans (hs (IsCardinalFiltered.toMax i hr ⟨s j, j, rfl⟩))
  refine ⟨j₀, Preadditive.epi_of_cancel_zero _ fun {Z} h hh ↦ ?_⟩
  have h₀ : image.ι (pullback.snd (c.ι.app j₀) z) ≫ h = 0 := by
    rw [← cancel_epi (factorThruImage _), image.fac_assoc, hh, comp_zero]
  have h₁ (j : J) : pullback.snd (c.ι.app j) z ≫ h = 0 := by
    rw [← image.fac (pullback.snd (c.ι.app j) z), ← Subobject.ofMkLEMk_comp (hj j)]
    simp only [Category.assoc, h₀, comp_zero]
  have := surjectivity.epi_f hc z
  rw [← cancel_epi (surjectivity.f z), comp_zero]
  refine colimit.hom_ext fun j ↦ ?_
  rw [← Category.assoc, surjectivity.hf, comp_zero]
  let P := pullback c.ι ((Functor.const J).map z)
  let t : P.obj j ⟶ pullback (c.ι.app j) z :=
    pullback.lift ((pullback.fst c.ι ((Functor.const J).map z)).app j)
      ((pullback.snd c.ι ((Functor.const J).map z)).app j)
      (congr_app (pullback.condition (f := c.ι) (g := (Functor.const J).map z)) j)
  have ht : t ≫ pullback.snd (c.ι.app j) z =
      (pullback.snd c.ι ((Functor.const J).map z)).app j := pullback.lift_snd _ _ _
  rw [← ht, Category.assoc, h₁, comp_zero]

/-- A morphism `X ⟶ colim Y` to a `κ`-filtered colimit factors through some `Y j`, if `κ` is larger
than the number of subobjects of `X` and of the coproduct of copies of the separator indexed by the
subobjects of `X`. -/
private theorem exists_hom_comp_eq (hc : IsColimit c) (hX : HasCardinalLT (Subobject X) κ)
    (hQ : HasCardinalLT (Subobject (separatorCopower.{w} C X)) κ) (z : X ⟶ c.pt) :
    ∃ (j : J) (y : X ⟶ Y.obj j), z = y ≫ c.ι.app j := by
  obtain ⟨i, _⟩ := exists_epi_pullback_snd hc hX z
  obtain ⟨q, _⟩ := exists_epi_separatorCopower_comp.{w} (pullback.snd (c.ι.app i) z)
  let e := q ≫ pullback.snd (c.ι.app i) z
  have he : Epi e := ‹_›
  let u := q ≫ pullback.fst (c.ι.app i) z
  have hu : u ≫ c.ι.app i = e ≫ z := by simp only [u, e, Category.assoc, pullback.condition]
  have hK : HasCardinalLT (Subobject (kernel e)) κ :=
    hQ.of_injective _ (Subobject.map_obj_injective (kernel.ι e))
  obtain ⟨j, φ, hφ⟩ := injectivity₀ hc hK (kernel.ι e ≫ u) (by
    rw [Category.assoc, hu, kernel.condition_assoc, zero_comp])
  rw [Category.assoc] at hφ
  refine ⟨j, Abelian.epiDesc e (u ≫ Y.map φ) hφ, ?_⟩
  have hu' : (u ≫ Y.map φ) ≫ c.ι.app j = u ≫ c.ι.app i := by rw [Category.assoc, c.w]
  rw [← cancel_epi e, Abelian.comp_epiDesc_assoc, hu', hu]

end

/-- **Objects of a Grothendieck abelian category are presentable.** For every object `X` there is a
regular cardinal `κ` such that `Hom(X, -)` preserves `κ`-filtered colimits. -/
theorem exists_isCardinalPresentable_of_isGrothendieckAbelian (X : C) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), IsCardinalPresentable X κ := by
  obtain ⟨κ, hκ, h⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w}
    (fun b : Bool ↦ Subobject (bif b then X else separatorCopower.{w} C X))
  have : Fact κ.IsRegular := ⟨hκ⟩
  refine ⟨κ, this, ⟨fun J _ _ ↦ ⟨fun {Y} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩⟩
  have := isFiltered_of_isCardinalFiltered J κ
  exact Types.FilteredColimit.isColimitOf' _ _ (exists_hom_comp_eq hc (h true) (h false))
    (IsGrothendieckAbelian.IsPresentable.injectivity hc (h true))

variable (C) in
/-- **A Grothendieck abelian category is locally presentable.** -/
theorem isLocallyPresentable_of_isGrothendieckAbelian : IsLocallyPresentable.{w} C := by
  obtain ⟨κ, hκ, h⟩ := exists_isCardinalPresentable_of_isGrothendieckAbelian.{w} (separator C)
  have hG := isSeparator_separator C
  refine ⟨κ, hκ, (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C κ).2
    ⟨.singleton (separator C), inferInstance, ?_, ?_⟩⟩
  · refine ObjectProperty.isStrongGenerator_iff.2 ⟨hG, fun X Y i _ hi ↦ ?_⟩
    have : Epi i := Preadditive.epi_of_cancel_zero _ fun {Z} h hh ↦
      (Preadditive.isSeparator_iff _).1 hG _ fun g ↦ by
        obtain ⟨g, rfl⟩ := hi _ (by simp) g
        simp only [Category.assoc, hh, comp_zero]
    exact isIso_of_mono_of_epi i
  · simpa using h

end Grothendieck

variable (C) in
/-- A locally presentable abelian category has a separator. -/
theorem hasSeparator_of_isLocallyPresentable [IsLocallyPresentable.{w} C] : HasSeparator C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator C κ
  have h : ObjectProperty.IsSeparating (.ofObj fun x : Shrink.{w} (Subtype P) ↦
      ((equivShrink _).symm x).1) := hP.isStrongGenerator.isSeparating.of_le fun X hX ↦ by
    simpa using ObjectProperty.ofObj_apply (fun x : Shrink.{w} (Subtype P) ↦
      ((equivShrink _).symm x).1) (equivShrink _ ⟨X, hX⟩)
  exact ⟨_, h.isSeparator_coproduct⟩

variable (C) in
/-- An abelian category is a Grothendieck abelian category if and only if it is locally presentable
and filtered colimits in it are exact. A locally presentable category has all small colimits, so the
assumption that the colimits of shape `J` exist does not restrict `J`. -/
theorem isGrothendieckAbelian_iff_isLocallyPresentable :
    IsGrothendieckAbelian.{w} C ↔ IsLocallyPresentable.{w} C ∧
      ∀ (J : Type w) [SmallCategory J] [CategoryTheory.IsFiltered J] [HasColimitsOfShape J C],
        PreservesFiniteLimits (colim : (J ⥤ C) ⥤ C) := by
  constructor
  · intro _
    refine ⟨isLocallyPresentable_of_isGrothendieckAbelian C, fun J _ _ _ ↦ ?_⟩
    exact HasExactColimitsOfShape.preservesFiniteLimits
  · rintro ⟨_, h⟩
    have := hasSeparator_of_isLocallyPresentable.{w} C
    have : HasFilteredColimitsOfSize.{w, w} C := ⟨fun J _ _ ↦ inferInstance⟩
    exact { ab5OfSize := ⟨fun J _ _ ↦ ⟨h J⟩⟩ }

end HigherToposTheory
