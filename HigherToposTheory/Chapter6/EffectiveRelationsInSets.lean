module

public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.EquivalenceRelation
import all HigherToposTheory.Chapter6.OrdinaryEffectiveEpimorphisms

/-!
# Effective relations in sets

[HTT Fact 6.1.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=553),
April 2017, printed p. 535. An internal equivalence relation in types is
the kernel pair of its quotient map, which is also its coequalizer.
Effective epimorphisms of types are exactly the surjective maps.
-/

public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory

variable {R X : Type u} {p₁ p₂ : R ⟶ X}

/-- The setoid represented by the two projections of the given internal relation. -/
def setoidOfTypeEquivalenceRelation (e : EquivalenceRelation p₁ p₂) : Setoid X :=
  ⟨TypeCat.Rel.ofPair p₁ p₂, TypeCat.equivalence_of_equivalenceRelation e⟩

/-- The actual quotient map of the relation represented by the two projections. -/
def quotientOfTypeEquivalenceRelation (e : EquivalenceRelation p₁ p₂) :
    X ⟶ Quotient (setoidOfTypeEquivalenceRelation e) :=
  TypeCat.ofHom (Quotient.mk _)

/-- Two elements have the same quotient precisely when the original relation relates them. -/
theorem quotientOfTypeEquivalenceRelation_eq_iff (e : EquivalenceRelation p₁ p₂) (x y : X) :
    quotientOfTypeEquivalenceRelation e x = quotientOfTypeEquivalenceRelation e y ↔
      TypeCat.Rel.ofPair p₁ p₂ x y :=
  ⟨Quotient.exact, @Quotient.sound X (setoidOfTypeEquivalenceRelation e) x y⟩

/-- The two original projections form the kernel pair of the quotient map. -/
theorem isKernelPair_quotientOfTypeEquivalenceRelation (e : EquivalenceRelation p₁ p₂) :
    IsKernelPair (quotientOfTypeEquivalenceRelation e) p₁ p₂ := by
  rw [IsKernelPair, Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext r
    exact (quotientOfTypeEquivalenceRelation_eq_iff e _ _).2 ⟨r, rfl, rfl⟩
  · rintro r s ⟨h₁, h₂⟩
    let a : PUnit.{u + 1} ⟶ R := TypeCat.ofHom (fun _ ↦ r)
    let b : PUnit.{u + 1} ⟶ R := TypeCat.ofHom (fun _ ↦ s)
    have hab := e.right_cancellation a b (by ext; exact h₁) (by ext; exact h₂)
    exact congrArg (fun f : PUnit.{u + 1} ⟶ R ↦ f PUnit.unit) hab
  · intro x y h
    exact (quotientOfTypeEquivalenceRelation_eq_iff e _ _).1 h

/-- The original relation has its ordinary quotient as a coequalizer, presented as a pushout. -/
theorem isPushout_quotientOfTypeEquivalenceRelation (e : EquivalenceRelation p₁ p₂) :
    IsPushout p₁ p₂ (quotientOfTypeEquivalenceRelation e) (quotientOfTypeEquivalenceRelation e) := by
  let q := quotientOfTypeEquivalenceRelation e
  have hq : Function.Surjective q := Quotient.mk_surjective
  let : IsSplitEpi q := (CategoryTheory.isSplitEpi_iff_surjective q).2 hq
  have h : IsKernelPair q p₁ p₂ := isKernelPair_quotientOfTypeEquivalenceRelation e
  exact isPushout_of_isColimit_cofork e.reflexivity₁ e.reflexivity₂ h.w
    (isColimitCoforkOfEffectiveEpi q _ h.isLimit)

/-- The given equivalence relation in sets is effective, with its ordinary quotient. -/
noncomputable def effectiveTypeEquivalenceRelation (e : EquivalenceRelation p₁ p₂) :
    EffectiveEquivalenceRelation p₁ p₂ where
  toEquivalenceRelation := e
  B := Quotient (setoidOfTypeEquivalenceRelation e)
  π := quotientOfTypeEquivalenceRelation e
  isKernelPair := isKernelPair_quotientOfTypeEquivalenceRelation e
  isPushout := isPushout_quotientOfTypeEquivalenceRelation e

/-- In the category of sets, a map is an effective epimorphism exactly when it is surjective. -/
theorem effectiveEpi_iff_surjective_types {X Y : Type u} (f : X ⟶ Y) :
    EffectiveEpi f ↔ Function.Surjective f := by
  constructor
  · intro hf
    let := hf
    exact CategoryTheory.surjective_of_epi f
  · intro hf
    let := (CategoryTheory.isSplitEpi_iff_surjective f).2 hf
    infer_instance

end HigherToposTheory
