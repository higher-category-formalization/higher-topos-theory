module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Algebra.Ring.Equiv

/-!
# Field-valued lifting and completely decomposed families

A family of maps is completely decomposed if each point of the target has
a preimage under some member of the family with bijective residue-field map.
For field-valued points described by a point and a map from its residue
field to the test field, this is equivalent to lifting every field-valued
point. It is enough to test each point with the identity map on its own
residue field.

These field-level results supply a prerequisite for the Nisnevich topology
in [HTT Remark 7.2.4.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=767),
April 9, 2017, printed p. 749; see also
[Hoyois, Nisnevich topology, §1](https://hoyois.app.uni-regensburg.de/papers/nisnevich.pdf#page=3).

Adapted from @Yonoha's
[verified field-level handoff on Hub #3746](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3746#issuecomment-7975653653).
The dependent transport lemma keeps the original pushforward equation
explicit, allowing its subsequent application to actual scheme morphisms.
-/

@[expose] public section

universe u v w a

namespace HigherToposTheory.NisnevichFieldTests

private theorem fieldMap_injective {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    Function.Injective f :=
  (injective_iff_map_eq_zero' f).mpr fun _ ↦ map_eq_zero f

/-- A retraction through a field map is already its two-sided inverse. -/
private theorem fieldMap_bijective_of_retraction {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (r : L →+* K) (h : r.comp f = RingHom.id K) : Function.Bijective f := by
  have hr : Function.LeftInverse (⇑r) (⇑f) := fun z ↦ DFunLike.congr_fun h z
  exact ⟨hr.injective, (hr.rightInverse_of_injective (fieldMap_injective r)).surjective⟩

variable {X : Type v} {I : Type w} {Y : I → Type a}
    (κ : X → Type u) [∀ x, Field (κ x)] (ky : ∀ i, Y i → Type u) [∀ i y, Field (ky i y)]
    (p : ∀ i, Y i → X) (ρ : ∀ i y, κ (p i y) →+* ky i y)

/-- The genuine Σ-description of a field-valued point: an image point plus a field map. -/
abbrev Point {A : Type*} (k : A → Type u) [∀ a, Field (k a)] (K : Type u) [Field K] :=
  Σ a, k a →+* K

/-- Pushforward along the chosen family member uses the given residue-field
map and the original point map. -/
def push {K : Type u} [Field K] (i : I) (s : Point (ky i) K) : Point κ K :=
  ⟨p i s.1, s.2.comp (ρ i s.1)⟩

/-- Every field-valued point lifts along some member of the family. -/
def AllFields : Prop := ∀ (K : Type u) (_ : Field K) (s : Point κ K),
    ∃ (i : I) (t : Point (ky i) K), push κ ky p ρ i t = s

/-- Every target point lifts over its own residue field with identity
field map. -/
def ResidueIdentities : Prop := ∀ x : X, ∃ (i : I) (t : Point (ky i) (κ x)),
    push κ ky p ρ i t = ⟨x, RingHom.id _⟩

/-- Every target point has a preimage for which the given residue-field
map is bijective. -/
def TrivialResidues : Prop := ∀ x : X, ∃ (i : I) (y : Y i),
    p i y = x ∧ Function.Bijective (ρ i y)

/-- Testing identity points suffices to lift arbitrary field-valued points:
compose the lift over its residue field with the chosen test-field map. -/
theorem allFields_iff_residueIdentities :
    AllFields κ ky p ρ ↔ ResidueIdentities κ ky p ρ := by
  constructor
  · intro h x
    exact h (κ x) inferInstance ⟨x, RingHom.id _⟩
  · intro h K inst s
    obtain ⟨x, a⟩ := s
    obtain ⟨i, ⟨y, b⟩, eq⟩ := h x
    change (⟨p i y, b.comp (ρ i y)⟩ : Point κ (κ x)) = ⟨x, RingHom.id _⟩ at eq
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp eq
    have hb := eq_of_heq he
    refine ⟨i, ⟨y, a.comp b⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
    change (a.comp b).comp (ρ i y) = a
    rw [RingHom.comp_assoc, hb, RingHom.comp_id]

/-- A field map admitting a ring-homomorphism retraction is bijective.
The condition refers to the supplied residue-field map at the lifted point. -/
theorem residueIdentities_iff_trivialResidues :
    ResidueIdentities κ ky p ρ ↔ TrivialResidues κ ky p ρ := by
  constructor
  · intro h x
    obtain ⟨i, ⟨y, b⟩, eq⟩ := h x
    change (⟨p i y, b.comp (ρ i y)⟩ : Point κ (κ x)) = ⟨x, RingHom.id _⟩ at eq
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp eq
    have hb := eq_of_heq he
    exact ⟨i, y, rfl, fieldMap_bijective_of_retraction (ρ i y) b hb⟩
  · intro h x
    obtain ⟨i, y, rfl, bij⟩ := h x
    let e := RingEquiv.ofBijective (ρ i y) bij
    refine ⟨i, ⟨y, e.symm.toRingHom⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
    apply RingHom.ext
    exact e.symm_apply_apply

/-- Field-valued lifting characterizes completely decomposed families
in the given point-and-residue presentation. -/
theorem allFields_iff_trivialResidues :
    AllFields κ ky p ρ ↔ TrivialResidues κ ky p ρ :=
  (allFields_iff_residueIdentities κ ky p ρ).trans (residueIdentities_iff_trivialResidues κ ky p ρ)

/-- Transfer to any genuine presentation of field-valued points, with the naturality
square stated on the original maps rather than postulating the cover criterion. -/
theorem jointly_lifting_iff_trivialResidues
    (A : (K : Type u) → [Field K] → Type*) (B : (i : I) → (K : Type u) → [Field K] → Type*)
    (eX : ∀ (K : Type u) [Field K], A K ≃ Point κ K)
    (eY : ∀ (i : I) (K : Type u) [Field K], B i K ≃ Point (ky i) K)
    (act : ∀ (i : I) (K : Type u) [Field K], B i K → A K)
    (nat : ∀ (i : I) (K : Type u) [Field K] (t : B i K),
      eX K (act i K t) = push κ ky p ρ i (eY i K t)) :
    (∀ (K : Type u) (_ : Field K) (s : A K), ∃ (i : I) (t : B i K), act i K t = s)
      ↔ TrivialResidues κ ky p ρ := by
  rw [← allFields_iff_trivialResidues]
  constructor
  · intro h K inst s
    obtain ⟨i, t, ht⟩ := h K inst ((eX K).symm s)
    exact ⟨i, eY i K t, (nat i K t).symm.trans ((congrArg (eX K) ht).trans ((eX K).apply_symm_apply s))⟩
  · intro h K inst s
    obtain ⟨i, t, ht⟩ := h K inst (eX K s)
    refine ⟨i, (eY i K).symm t, (eX K).injective ?_⟩
    rw [nat, (eY i K).apply_symm_apply]
    exact ht

/-- For a nontrivial extension a lift after extending the testing field can exist
although there is no lift of the identity over its own residue field. -/
theorem larger_test_is_not_identity_test {K L : Type u} [Field K] [Field L]
    (f : K →+* L) (bad : ¬ Function.Surjective f) :
    (∃ b : L →+* L, b.comp f = f) ∧ ¬ ∃ r : L →+* K, r.comp f = RingHom.id K := by
  refine ⟨⟨RingHom.id L, RingHom.id_comp _⟩, ?_⟩
  rintro ⟨r, hr⟩
  exact bad (fieldMap_bijective_of_retraction f r hr).surjective
end HigherToposTheory.NisnevichFieldTests
