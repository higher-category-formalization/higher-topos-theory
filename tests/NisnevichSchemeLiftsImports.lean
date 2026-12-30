module

import HigherToposTheory

open AlgebraicGeometry CategoryTheory Topology
open HigherToposTheory.NisnevichFieldTests
open HigherToposTheory.NisnevichGenericStalk
open HigherToposTheory.NisnevichEtaleStalkLift
open HigherToposTheory.NisnevichSchemeLifts

example : List Lean.Name :=
  [``Point, ``push, ``AllFields, ``ResidueIdentities, ``TrivialResidues,
    ``allFields_iff_residueIdentities, ``residueIdentities_iff_trivialResidues,
    ``allFields_iff_trivialResidues, ``jointly_lifting_iff_trivialResidues,
    ``larger_test_is_not_identity_test, ``krullDimLE_zero_stalk_of_generic,
    ``maximalIdeal_isNilpotent_of_generic, ``existsUnique_etale_lift_localArtin,
    ``exists_lift_Spec_of_isNilpotent_maximalIdeal, ``residueType, ``schemeFieldPointEquiv,
    ``CompletelyDecomposed, ``FieldValuedLifts, ``ResiduePointLifts,
    ``completelyDecomposed_iff_residueFieldIsIso, ``schemeFieldPointEquiv_comp,
    ``fieldValuedLifts_iff_completelyDecomposed, ``fieldValuedLifts_iff_residuePointLifts,
    ``residuePointLifts_iff_completelyDecomposed, ``FieldLifts, ``fieldLifts_iff_fieldValuedLifts,
    ``fieldLifts_iff_completelyDecomposed, ``spread_stalk_lift,
    ``generic_open_lift_of_reduced, ``generic_open_lift_of_completelyDecomposed,
    ``generic_open_lift_of_residuePoint, ``generic_open_lift_of_etale_fieldLifts,
    ``generic_open_lift_of_etale_completelyDecomposed]

universe u v

-- The actual family, stalk and residue point are arbitrary, and both literal
-- equations are visible to a caller through the Book's public root.
example {X Z : Scheme.{u}} {I : Type v} {Y : I → Scheme.{u}}
    (p : ∀ i, Y i ⟶ X) [IsLocallyNoetherian Z] [∀ i, Etale (p i)]
    (h : CompletelyDecomposed p) (j : Z ⟶ X) (η : Z)
    (hη : closure {η} ∈ irreducibleComponents Z) :
    ∃ (i : I) (t : Spec (Z.residueField η) ⟶ Y i),
      t ≫ p i = Z.fromSpecResidueField η ≫ j ∧
      ∃ (U : Z.Opens) (hU : η ∈ U) (σ : U.toScheme ⟶ Y i),
        σ ≫ p i = U.ι ≫ j ∧
        Spec.map (Z.residue η) ≫ U.fromSpecStalkOfMem η hU ≫ σ = t :=
  generic_open_lift_of_etale_completelyDecomposed p h j η hη
