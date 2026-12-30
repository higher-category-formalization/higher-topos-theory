module

import HigherToposTheory.Chapter7.NisnevichSchemeLifts
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Field-valued scheme tests and generic open lifts

The map `Spec ℂ ⟶ Spec ℝ` lifts its own complex-valued point by the
identity of `Spec ℂ`. The real identity point has no lift, because the
field extension `ℝ →+* ℂ` is nonsurjective. Adding the identity of
`Spec ℝ` as a second family member gives an actual completely decomposed
family. For the identity family the generic-point theorem constructs a
scheme morphism on a neighborhood of the real closed point. The étale
generic-point theorem also preserves a specified residue point for the
identity family over the nonreduced affine scheme `Spec (ZMod 9)`.
-/

open AlgebraicGeometry CategoryTheory Topology IsLocalRing Set
open HigherToposTheory.NisnevichSchemeLifts
open HigherToposTheory.NisnevichFieldTests

namespace HigherToposTheory.Examples.NisnevichSchemeLifts

noncomputable section

private abbrev realScheme := Spec (CommRingCat.of ℝ)
private abbrev complexScheme := Spec (CommRingCat.of ℂ)

/-- The map of spectra of the original real-to-complex field embedding. -/
def complexProjection : complexScheme ⟶ realScheme :=
  Spec.map (CommRingCat.ofHom Complex.ofRealHom)

private theorem ofRealHom_not_surjective : ¬ Function.Surjective Complex.ofRealHom := by
  intro h
  obtain ⟨r, hr⟩ := h Complex.I
  have he := congrArg Complex.im hr
  change (r : ℂ).im = Complex.I.im at he
  simp at he

/-- The actual complex-valued point given by the projection lifts, whereas
the identity real-valued point has no lift along that same scheme map. -/
theorem complex_projection_field_tests :
    (∃ t : complexScheme ⟶ complexScheme, t ≫ complexProjection = complexProjection) ∧
      ¬ (∃ t : realScheme ⟶ complexScheme, t ≫ complexProjection = 𝟙 realScheme) := by
  refine ⟨⟨𝟙 _, Category.id_comp _⟩, ?_⟩
  rintro ⟨t, ht⟩
  let r := Spec.preimage t
  have he : Spec.map (CommRingCat.ofHom Complex.ofRealHom ≫ r) = 𝟙 realScheme := by
    rw [Spec.map_comp]
    change Spec.map r ≫ complexProjection = _
    simpa [r] using ht
  have hr : r.hom.comp Complex.ofRealHom = RingHom.id ℝ :=
    congrArg CommRingCat.Hom.hom (Spec.map_eq_id.mp he)
  exact (larger_test_is_not_identity_test Complex.ofRealHom ofRealHom_not_surjective).2 ⟨r.hom, hr⟩

private def extensionFamily : PUnit.{1} → Scheme
  | _ => complexScheme

private def extensionMaps (i : PUnit.{1}) : extensionFamily i ⟶ realScheme :=
  complexProjection

/-- The one-member family consisting of the complex projection is not
completely decomposed. This uses the actual Spec field-point equivalence. -/
theorem extension_not_completelyDecomposed :
    ¬ CompletelyDecomposed extensionMaps := by
  intro h
  have lifts := (fieldValuedLifts_iff_completelyDecomposed extensionMaps).2 h
  obtain ⟨i, t, ht⟩ := lifts ℝ inferInstance (𝟙 realScheme)
  exact complex_projection_field_tests.2 ⟨t, ht⟩

private def mixedFamily : Bool → Scheme
  | false => realScheme
  | true => complexScheme

private def mixedMaps : ∀ b : Bool, mixedFamily b ⟶ realScheme
  | false => 𝟙 _
  | true => complexProjection

/-- The identity member supplies every actual field-valued lift even when
another member of the family has the nontrivial residue extension. -/
theorem mixed_completelyDecomposed : CompletelyDecomposed mixedMaps := by
  apply (fieldValuedLifts_iff_completelyDecomposed mixedMaps).1
  intro K _ s
  exact ⟨false, s, Category.comp_id s⟩

private def identityFamily : PUnit.{1} → Scheme
  | _ => realScheme

private def identityMaps (i : PUnit.{1}) : identityFamily i ⟶ realScheme := 𝟙 _

private theorem identity_completelyDecomposed : CompletelyDecomposed identityMaps := by
  apply (fieldValuedLifts_iff_completelyDecomposed identityMaps).1
  intro K _ s
  exact ⟨PUnit.unit, s, Category.comp_id s⟩

private theorem real_generic :
    closure ({closedPoint ℝ} : Set realScheme) ∈ irreducibleComponents realScheme := by
  let : Subsingleton realScheme := inferInstanceAs (Subsingleton (PrimeSpectrum ℝ))
  let : IrreducibleSpace realScheme := inferInstanceAs (IrreducibleSpace (PrimeSpectrum ℝ))
  have h : ({closedPoint ℝ} : Set realScheme) = univ := by
    ext x
    exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_singleton_iff.mpr (Subsingleton.elim _ _)⟩
  rw [h, closure_univ, irreducibleComponents_eq_singleton]
  exact mem_singleton _

/-- The actual reduced generic-point construction, invoked on the identity
family of the real affine point. This retains the open immersion and the
literal equality of scheme maps. -/
theorem real_generic_open_lift :
    ∃ (U : realScheme.Opens) (_ : closedPoint ℝ ∈ U)
      (σ : U.toScheme ⟶ realScheme), σ = U.ι := by
  let : ∀ i, LocallyOfFiniteType (identityMaps i) := fun _ ↦
    inferInstanceAs (LocallyOfFiniteType (𝟙 realScheme))
  obtain ⟨_, U, hη, σ, hσ⟩ :=
    generic_open_lift_of_completelyDecomposed identityMaps identity_completelyDecomposed
      (𝟙 realScheme) (closedPoint ℝ) real_generic
  change σ ≫ 𝟙 realScheme = U.ι ≫ 𝟙 realScheme at hσ
  exact ⟨U, hη, σ, (Category.comp_id σ).symm.trans (hσ.trans (Category.comp_id U.ι))⟩


section Nonreduced

private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance : IsLocalRing (ZMod 9) :=
  inferInstanceAs (IsLocalRing (ZMod (3 ^ 2)))
private local instance : IsArtinianRing (ZMod 9) :=
  isArtinian_of_finite

private abbrev nilScheme := Spec (CommRingCat.of (ZMod 9))
private abbrev nilPoint : nilScheme := closedPoint (ZMod 9)

/-- The affine scheme used for the étale generic-lift test is nonreduced,
as witnessed by the nonzero nilpotent residue class of three. -/
theorem nilScheme_not_reduced : ¬ IsReduced nilScheme := by
  intro h
  let : _root_.IsReduced (ZMod 9) := (affine_isReduced_iff _).1 h
  have hn : IsNilpotent (3 : ZMod 9) := ⟨2, by decide⟩
  exact (by decide : (3 : ZMod 9) ≠ 0) hn.eq_zero

private def nilFamily : PUnit.{1} → Scheme
  | _ => nilScheme

private def nilMaps (i : PUnit.{1}) : nilFamily i ⟶ nilScheme := 𝟙 _

private theorem nil_generic :
    closure ({nilPoint} : Set nilScheme) ∈ irreducibleComponents nilScheme := by
  let : Subsingleton nilScheme := inferInstanceAs (Subsingleton (PrimeSpectrum (ZMod 9)))
  have hc := irreducibleComponent_mem_irreducibleComponents nilPoint
  have he : ({nilPoint} : Set nilScheme) = irreducibleComponent nilPoint := by
    ext x
    exact ⟨fun _ ↦ (Subsingleton.elim x nilPoint).symm ▸ mem_irreducibleComponent,
      fun _ ↦ mem_singleton_iff.mpr (Subsingleton.elim x nilPoint)⟩
  rwa [he, (isClosed_irreducibleComponent (x := nilPoint)).closure_eq]

/-- Even for the original nonreduced affine scheme, the generic-open lift
preserves the specified residue point. The test uses the actual map from
the residue field, the given generic point and the literal stalk map of
the open neighborhood. -/
theorem nonreduced_generic_open_lift :
    ∃ (U : nilScheme.Opens) (hU : nilPoint ∈ U) (σ : U.toScheme ⟶ nilScheme),
      σ = U.ι ∧
      Spec.map (nilScheme.residue nilPoint) ≫ U.fromSpecStalkOfMem nilPoint hU ≫ σ =
        nilScheme.fromSpecResidueField nilPoint := by
  let : Etale (nilMaps PUnit.unit) := inferInstanceAs (Etale (𝟙 nilScheme))
  obtain ⟨U, hU, σ, hσ, hResidue⟩ :=
    generic_open_lift_of_residuePoint nilMaps PUnit.unit (𝟙 nilScheme) nilPoint
      nil_generic (nilScheme.fromSpecResidueField nilPoint) rfl
  change σ ≫ 𝟙 nilScheme = U.ι ≫ 𝟙 nilScheme at hσ
  exact ⟨U, hU, σ, (Category.comp_id σ).symm.trans (hσ.trans (Category.comp_id U.ι)), hResidue⟩

end Nonreduced

end

end HigherToposTheory.Examples.NisnevichSchemeLifts
