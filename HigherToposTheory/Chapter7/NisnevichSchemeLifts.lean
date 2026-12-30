module

public import HigherToposTheory.Chapter7.NisnevichFieldTests
public import HigherToposTheory.Chapter7.NisnevichEtaleStalkLift
import HigherToposTheory.Chapter7.NisnevichGenericStalk
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.SpreadingOut
public import Mathlib.AlgebraicGeometry.Properties

/-!
# Field-valued lifting and generic open lifts for schemes

This is the scheme-level prerequisite for the Nisnevich splitting argument
towards HTT Remark 7.2.4.22 (April 2017, p. 749). The test by every field-valued
point detects bijectivity of the original residue-field map. Over a reduced
locally Noetherian scheme the resulting lift at a generic point spreads to an
actual morphism on an open neighborhood of that point. For an étale family,
the nilpotent maximal ideal of the generic stalk also permits an actual
residue-point lift and spreading on the original possibly nonreduced scheme.

The construction uses the pinned Mathlib equivalence
`Scheme.SpecToEquivOfField` and its actual composition lemma, and
`spread_out_of_isGermInjective'`. It packages @Yonoha's
[Hub #3746 source handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3746#issuecomment-7975653653).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Topology IsLocalRing

universe u v

namespace HigherToposTheory.NisnevichSchemeLifts

open HigherToposTheory.NisnevichFieldTests

noncomputable section

/-- The actual residue field as a type, with the existing scheme field instance. -/
abbrev residueType (X : Scheme.{u}) (x : X) : Type u :=
  X.residueField x

/-- The stock scheme description of a field-valued point, using unbundled ring
homomorphisms in the second coordinate. -/
def schemeFieldPointEquiv (K : Type u) [Field K] (X : Scheme.{u}) :
    (Spec (.of K) ⟶ X) ≃ Point (residueType X) K :=
  (Scheme.SpecToEquivOfField K X).trans
    (Equiv.sigmaCongrRight (fun _ ↦
      { toFun := fun f ↦ f.hom
        invFun := CommRingCat.ofHom
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }))

variable {X : Scheme.{u}} {I : Type v} {Y : I → Scheme.{u}} (p : ∀ i, Y i ⟶ X)

/-- Completely decomposed families, with bijectivity of the given residue
field map at a point of a chosen family member. -/
def CompletelyDecomposed : Prop :=
  ∀ x : X, ∃ (i : I) (y : Y i), p i y = x ∧ Function.Bijective ((p i).residueFieldMap y)

/-- Every field-valued point of the original base scheme lifts to an actual
scheme morphism into a member of the family. -/
def FieldValuedLifts : Prop :=
  ∀ (K : Type u) (_ : Field K) (s : Spec (.of K) ⟶ X),
    ∃ (i : I) (t : Spec (.of K) ⟶ Y i), t ≫ p i = s

/-- Each point of the base has a lift of its literal residue-field inclusion. -/
def ResiduePointLifts : Prop :=
  ∀ x : X, ∃ (i : I) (t : Spec (X.residueField x) ⟶ Y i),
    t ≫ p i = X.fromSpecResidueField x

/-- The bijectivity test can equally be stated as invertibility of the
original morphism of bundled residue fields. -/
theorem completelyDecomposed_iff_residueFieldIsIso :
    CompletelyDecomposed p ↔
      ∀ x : X, ∃ (i : I) (y : Y i), p i y = x ∧ IsIso ((p i).residueFieldMap y) := by
  simp only [CompletelyDecomposed, ConcreteCategory.isIso_iff_bijective]

/-- The point equivalence is natural for composition with the actual member
of the scheme family, including its original residue homomorphism. -/
theorem schemeFieldPointEquiv_comp (i : I) (K : Type u) [Field K]
    (g : Spec (.of K) ⟶ Y i) :
    schemeFieldPointEquiv K X (g ≫ p i) =
      push (residueType X) (fun i ↦ residueType (Y i)) (fun i y ↦ p i y)
        (fun i y ↦ ((p i).residueFieldMap y).hom) i
        (schemeFieldPointEquiv K (Y i) g) := by
  change (⟨(g ≫ p i) (closedPoint K),
    (X.descResidueField (Scheme.stalkClosedPointTo (g ≫ p i))).hom⟩ : Point (residueType X) K) =
      ⟨p i (g (closedPoint K)), ((Y i).descResidueField (Scheme.stalkClosedPointTo g)).hom.comp
        ((p i).residueFieldMap (g (closedPoint K))).hom⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact congrArg CommRingCat.Hom.hom (Scheme.descResidueField_stalkClosedPointTo_comp (p i) g)

/-- Field-valued lifting is equivalent to being completely decomposed:
the field map is literally the residue-field map of the scheme morphism. -/
theorem fieldValuedLifts_iff_completelyDecomposed :
    FieldValuedLifts p ↔ CompletelyDecomposed p :=
  jointly_lifting_iff_trivialResidues
    (residueType X) (fun i ↦ residueType (Y i)) (fun i y ↦ p i y)
    (fun i y ↦ ((p i).residueFieldMap y).hom)
    (fun K _ ↦ Spec (.of K) ⟶ X) (fun i K _ ↦ Spec (.of K) ⟶ Y i)
    (fun K _ ↦ schemeFieldPointEquiv K X) (fun i K _ ↦ schemeFieldPointEquiv K (Y i))
    (fun i _ _ t ↦ t ≫ p i)
    (fun i K _ t ↦ schemeFieldPointEquiv_comp p i K t)

/-- Testing the literal residue-field inclusions suffices for all field
points, by precomposing their lifts with the actual map of spectra
classified by the point equivalence. -/
theorem fieldValuedLifts_iff_residuePointLifts :
    FieldValuedLifts p ↔ ResiduePointLifts p := by
  constructor
  · intro h x
    exact h (X.residueField x) inferInstance (X.fromSpecResidueField x)
  · intro h K _ s
    let r := Scheme.SpecToEquivOfField K X s
    obtain ⟨i, t, ht⟩ := h r.1
    refine ⟨i, Spec.map r.2 ≫ t, ?_⟩
    rw [Category.assoc, ht]
    exact (Scheme.SpecToEquivOfField K X).symm_apply_apply s

/-- Completely decomposed families are detected by the original residue-point tests. -/
theorem residuePointLifts_iff_completelyDecomposed :
    ResiduePointLifts p ↔ CompletelyDecomposed p :=
  (fieldValuedLifts_iff_residuePointLifts p).symm.trans
    (fieldValuedLifts_iff_completelyDecomposed p)

/-- An equivalent bundled-ring description of the field-valued tests, used
to test the generic stalk directly when it is a field. -/
def FieldLifts : Prop :=
  ∀ (K : CommRingCat.{u}), IsField K → ∀ s : Spec K ⟶ X,
    ∃ (i : I) (t : Spec K ⟶ Y i), t ≫ p i = s

/-- The unbundled and bundled field-point tests have the same original scheme
maps. -/
theorem fieldLifts_iff_fieldValuedLifts : FieldLifts p ↔ FieldValuedLifts p := by
  constructor
  · intro h K _ s
    exact h (.of K) (Field.toIsField K) s
  · intro h K hK s
    let : Field K := hK.toField
    exact h K inferInstance s

/-- The residue-field criterion in terms of bundled test rings. -/
theorem fieldLifts_iff_completelyDecomposed : FieldLifts p ↔ CompletelyDecomposed p :=
  (fieldLifts_iff_fieldValuedLifts p).trans (fieldValuedLifts_iff_completelyDecomposed p)

/-- Spread a specified stalk lift on a locally Noetherian scheme, retaining
both its actual restriction to the stalk and its map to the base. -/
theorem spread_stalk_lift {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (i : I) [LocallyOfFiniteType (p i)] (j : Z ⟶ X) (η : Z)
    (l : Spec (Z.presheaf.stalk η) ⟶ Y i)
    (hl : l ≫ p i = Z.fromSpecStalk η ≫ j) :
    ∃ (U : Z.Opens) (hU : η ∈ U) (σ : U.toScheme ⟶ Y i),
      l = U.fromSpecStalkOfMem η hU ≫ σ ∧ σ ≫ p i = U.ι ≫ j := by
  have hgi : Z.IsGermInjective := inferInstance
  let : Z.IsGermInjectiveAt η := hgi η
  exact spread_out_of_isGermInjective' j (p i) l hl

/-- At a generic point of a reduced locally Noetherian source the actual stalk
is a field. A lift of this field-valued point through the given family spreads
to a literal scheme morphism on an open neighborhood in the original source.
The witness member of the family may depend on the generic point. -/
theorem generic_open_lift_of_reduced {Z : Scheme.{u}} [IsReduced Z] [IsLocallyNoetherian Z]
    [∀ i, LocallyOfFiniteType (p i)] (lifts : FieldLifts p) (j : Z ⟶ X)
    (η : Z) (hη : closure {η} ∈ irreducibleComponents Z) :
    ∃ (i : I) (U : Z.Opens) (_ : η ∈ U) (σ : U.toScheme ⟶ Y i),
      σ ≫ p i = U.ι ≫ j := by
  have hk : IsField (Z.presheaf.stalk η) :=
    isField_stalk_of_closure_mem_irreducibleComponents Z η hη
  obtain ⟨i, t, ht⟩ := lifts _ hk (Z.fromSpecStalk η ≫ j)
  obtain ⟨U, hu, σ, _, he⟩ := spread_stalk_lift p i j η t ht
  exact ⟨i, U, hu, σ, he⟩

/-- The completely decomposed criterion supplies the generic open lift
through the actual scheme field tests. -/
theorem generic_open_lift_of_completelyDecomposed {Z : Scheme.{u}}
    [IsReduced Z] [IsLocallyNoetherian Z] [∀ i, LocallyOfFiniteType (p i)]
    (h : CompletelyDecomposed p) (j : Z ⟶ X)
    (η : Z) (hη : closure {η} ∈ irreducibleComponents Z) :
    ∃ (i : I) (U : Z.Opens) (_ : η ∈ U) (σ : U.toScheme ⟶ Y i),
      σ ≫ p i = U.ι ≫ j :=
  generic_open_lift_of_reduced p ((fieldLifts_iff_completelyDecomposed p).2 h) j η hη

/-- For an étale member of the family, a specified lift of the actual generic
residue-field point spreads to an open neighborhood in the original
locally Noetherian scheme, including the nonreduced case. The resulting
section restricts to the given residue-field point. -/
theorem generic_open_lift_of_residuePoint {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (i : I) [Etale (p i)] (j : Z ⟶ X) (η : Z)
    (hη : closure {η} ∈ irreducibleComponents Z)
    (t : Spec (Z.residueField η) ⟶ Y i)
    (ht : t ≫ p i = Z.fromSpecResidueField η ≫ j) :
    ∃ (U : Z.Opens) (hU : η ∈ U) (σ : U.toScheme ⟶ Y i),
      σ ≫ p i = U.ι ≫ j ∧
      Spec.map (Z.residue η) ≫ U.fromSpecStalkOfMem η hU ≫ σ = t := by
  have hnil := NisnevichGenericStalk.maximalIdeal_isNilpotent_of_generic Z η hη
  have ht' : t ≫ p i = Spec.map (Z.residue η) ≫ (Z.fromSpecStalk η ≫ j) := by
    rw [ht, Scheme.fromSpecResidueField, Category.assoc]
  obtain ⟨l, hl, hlResidue⟩ :=
    NisnevichEtaleStalkLift.exists_lift_Spec_of_isNilpotent_maximalIdeal
      hnil (p i) (Z.fromSpecStalk η ≫ j) t ht'
  obtain ⟨U, hU, σ, hStalk, hσ⟩ := spread_stalk_lift p i j η l hl
  refine ⟨U, hU, σ, hσ, ?_⟩
  rw [← hStalk]
  exact hlResidue

/-- The actual field-valued tests supply an étale generic open lift, together
with the chosen residue point and its preserved restriction. -/
theorem generic_open_lift_of_etale_fieldLifts {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    [∀ i, Etale (p i)] (lifts : FieldLifts p) (j : Z ⟶ X)
    (η : Z) (hη : closure {η} ∈ irreducibleComponents Z) :
    ∃ (i : I) (t : Spec (Z.residueField η) ⟶ Y i),
      t ≫ p i = Z.fromSpecResidueField η ≫ j ∧
      ∃ (U : Z.Opens) (hU : η ∈ U) (σ : U.toScheme ⟶ Y i),
        σ ≫ p i = U.ι ≫ j ∧
        Spec.map (Z.residue η) ≫ U.fromSpecStalkOfMem η hU ≫ σ = t := by
  obtain ⟨i, t, ht⟩ := lifts (Z.residueField η) (Field.toIsField _) (Z.fromSpecResidueField η ≫ j)
  exact ⟨i, t, ht, generic_open_lift_of_residuePoint p i j η hη t ht⟩

/-- A completely decomposed étale family therefore supplies the actual
component-neighborhood lift on an original locally Noetherian scheme. -/
theorem generic_open_lift_of_etale_completelyDecomposed {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    [∀ i, Etale (p i)] (h : CompletelyDecomposed p) (j : Z ⟶ X)
    (η : Z) (hη : closure {η} ∈ irreducibleComponents Z) :
    ∃ (i : I) (t : Spec (Z.residueField η) ⟶ Y i),
      t ≫ p i = Z.fromSpecResidueField η ≫ j ∧
      ∃ (U : Z.Opens) (hU : η ∈ U) (σ : U.toScheme ⟶ Y i),
        σ ≫ p i = U.ι ≫ j ∧
        Spec.map (Z.residue η) ≫ U.fromSpecStalkOfMem η hU ≫ σ = t :=
  generic_open_lift_of_etale_fieldLifts p ((fieldLifts_iff_completelyDecomposed p).2 h) j η hη

end

end HigherToposTheory.NisnevichSchemeLifts
