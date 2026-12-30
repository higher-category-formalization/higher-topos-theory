module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Generic stalks and infinitesimal lifting

At a generic point of an irreducible component of a scheme, the stalk has
Krull dimension at most zero. For a locally Noetherian scheme its maximal
ideal is therefore nilpotent. Formal étaleness then gives a unique lift of
an algebra map from the residue field to this original local ring.

This is the ring-theoretic step of the Nisnevich splitting argument related
to HTT Remark 7.2.4.22. The lift is for the actual quotient map by the
maximal ideal. See the source handoff in Hub #3746 by @Yonoha, and the
affine-neighborhood argument for reduced generic stalks in Mathlib's
`isField_stalk_of_closure_mem_irreducibleComponents`.
-/

@[expose] public section

open TopologicalSpace Opposite CategoryTheory TopCat Topology AlgebraicGeometry

universe u

namespace HigherToposTheory.NisnevichGenericStalk

set_option backward.isDefEq.respectTransparency.types false in
/-- At a generic point of an irreducible component, the stalk of an arbitrary
scheme has Krull dimension at most zero. -/
theorem krullDimLE_zero_stalk_of_generic
    (Z : Scheme.{u}) (η : Z) (hη : closure {η} ∈ irreducibleComponents Z) :
    Ring.KrullDimLE 0 (Z.presheaf.stalk η) := by
  wlog hZ : ∃ R, Z = Spec R
  · obtain ⟨i, x, rfl⟩ := Z.affineCover.exists_eq η
    have hk : Ring.KrullDimLE 0 ((Z.affineCover.X i).presheaf.stalk x) := by
      apply this _ x _ ⟨_, rfl⟩
      rw [(Z.affineCover.f i).isOpenEmbedding.closure_eq_preimage_closure_image,
        Set.image_singleton]
      exact preimage_mem_irreducibleComponents hη (Z.affineCover.f i).isOpenEmbedding
        ⟨Z.affineCover.f i x, subset_closure rfl, _, rfl⟩
    rw [Ring.krullDimLE_iff,
      ringKrullDim_eq_of_ringEquiv
        (asIso ((Z.affineCover.f i).stalkMap x)).commRingCatIsoToRingEquiv]
    exact Ring.krullDimLE_iff.mp hk
  obtain ⟨R, rfl⟩ := hZ
  replace hη : η.asIdeal ∈ minimalPrimes R := by
    rwa [← PrimeSpectrum.vanishingIdeal_singleton, PrimeSpectrum.vanishingIdeal_mem_minimalPrimes]
  exact Ring.KrullDimLE.of_isLocalization _ hη ((Spec.structureSheaf R).presheaf.stalk η)

/-- The maximal ideal of a generic stalk of a locally Noetherian scheme is
nilpotent, including for a nonreduced scheme. -/
theorem maximalIdeal_isNilpotent_of_generic
    (Z : Scheme.{u}) [IsLocallyNoetherian Z] (η : Z)
    (hη : closure {η} ∈ irreducibleComponents Z) :
    IsNilpotent (IsLocalRing.maximalIdeal (Z.presheaf.stalk η)) := by
  let : Ring.KrullDimLE 0 (Z.presheaf.stalk η) :=
    krullDimLE_zero_stalk_of_generic Z η hη
  rw [← Ring.KrullDimLE.nilradical_eq_maximalIdeal]
  exact IsNoetherianRing.isNilpotent_nilradical _

/-- A map from a formally étale algebra to the residue field of a Noetherian
local ring of Krull dimension at most zero uniquely lifts along the actual
maximal-ideal quotient of that ring. -/
theorem existsUnique_etale_lift_localArtin
    {R S B : Type*} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] [Algebra.FormallyEtale R S]
    [IsLocalRing B] [IsNoetherianRing B] [Ring.KrullDimLE 0 B]
    (g : S →ₐ[R] B ⧸ IsLocalRing.maximalIdeal B) :
    ∃! f : S →ₐ[R] B, (Ideal.Quotient.mkₐ R (IsLocalRing.maximalIdeal B)).comp f = g := by
  have hm : IsNilpotent (IsLocalRing.maximalIdeal B) := by
    rw [← Ring.KrullDimLE.nilradical_eq_maximalIdeal B]
    exact IsNoetherianRing.isNilpotent_nilradical B
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_lift _ hm g
  exact ⟨f, hf, fun t ht ↦
    Algebra.FormallyUnramified.lift_unique _ hm t f (ht.trans hf.symm)⟩

end HigherToposTheory.NisnevichGenericStalk
