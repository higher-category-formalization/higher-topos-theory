module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Factoring a field-valued point through an immersion

For the geometric separation step for Nisnevich distinguished squares,
a field-valued point whose image lies in a closed subscheme factors through
the original closed immersion. The proof uses its actual residue field
isomorphism, obtained from surjectivity of the stalk map. It also applies
to the open part of the square.

This is a scheme-theoretic prerequisite to HTT Remark 7.2.4.22.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace HigherToposTheory.NisnevichGeometricCover

/-- Surjectivity on stalks gives an isomorphism of the original residue
field map at each point. -/
theorem residueFieldMap_isIso_of_surjectiveOnStalks {Z X : Scheme.{u}}
    (c : Z ⟶ X) [SurjectiveOnStalks c] (z : Z) :
    IsIso (c.residueFieldMap z) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(c.residueFieldMap z).hom.injective, ?_⟩
  intro a
  obtain ⟨b, hb⟩ := Z.residue_surjective z a
  obtain ⟨w, hw⟩ := c.stalkMap_surjective z b
  refine ⟨X.residue (c z) w, ?_⟩
  have eq := ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap c z) w
  exact eq.trans (congrArg (fun v ↦ Z.residue z v) hw |>.trans hb)

/-- A field-valued point lifts through a morphism surjective on stalks
whenever its closed point lies in the image of that morphism. -/
theorem exists_factor_fieldPoint_of_surjectiveOnStalks {Z X : Scheme.{u}}
    (c : Z ⟶ X) [SurjectiveOnStalks c] {K : Type u} [Field K]
    (t : Spec (.of K) ⟶ X) (h : t (closedPoint K) ∈ Set.range c) :
    ∃ l : Spec (.of K) ⟶ Z, l ≫ c = t := by
  obtain ⟨z, hz⟩ := h
  let q := c.residueFieldMap z
  let : IsIso q := residueFieldMap_isIso_of_surjectiveOnStalks c z
  let a := X.descResidueField (Scheme.stalkClosedPointTo t)
  let e := X.residueFieldCongr hz
  refine ⟨Spec.map (inv q ≫ e.hom ≫ a) ≫ Z.fromSpecResidueField z, ?_⟩
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc, Spec.map_comp,
    Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField]
  exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X t

/-- A field-valued point supported on a closed subscheme factors through
the actual closed immersion. -/
theorem exists_factor_fieldPoint_closed {Z X : Scheme.{u}}
    (c : Z ⟶ X) [IsClosedImmersion c] {K : Type u} [Field K]
    (t : Spec (.of K) ⟶ X) (h : t (closedPoint K) ∈ Set.range c) :
    ∃ l : Spec (.of K) ⟶ Z, l ≫ c = t :=
  exists_factor_fieldPoint_of_surjectiveOnStalks c t h

/-- A field-valued point supported on an open subscheme factors through
the actual open immersion. -/
theorem exists_factor_fieldPoint_open {U X : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] {K : Type u} [Field K]
    (t : Spec (.of K) ⟶ X) (h : t (closedPoint K) ∈ Set.range j) :
    ∃ l : Spec (.of K) ⟶ U, l ≫ j = t :=
  exists_factor_fieldPoint_of_surjectiveOnStalks j t h

end HigherToposTheory.NisnevichGeometricCover
