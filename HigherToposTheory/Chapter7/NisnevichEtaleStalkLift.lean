module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Lifting an étale residue point over a nilpotent local stalk

A residue-field point of an étale morphism lifts over the local ring when
its maximal ideal is nilpotent. The affine neighbourhoods are chosen on
the actual schemes and retain the two specified maps. This is a
prerequisite for the nonreduced generic-stratum lifting argument toward
HTT Remark 7.2.4.22, following the chart construction in
[the native source handoff on Hub #3746](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3746#issuecomment-7976865772).
-/

public section

open CategoryTheory AlgebraicGeometry Topology

universe u

namespace HigherToposTheory.NisnevichEtaleStalkLift

private theorem lift_ring {R S B : CommRingCat.{u}} [IsLocalRing B]
    (h : IsNilpotent (IsLocalRing.maximalIdeal B))
    (a : R ⟶ S) (ha : a.hom.Etale) (r : R ⟶ B)
    (s : S ⟶ .of (IsLocalRing.ResidueField B))
    (hs : a ≫ s = r ≫ CommRingCat.ofHom (IsLocalRing.residue B)) :
    ∃ g : S ⟶ B, a ≫ g = r ∧
      g ≫ CommRingCat.ofHom (IsLocalRing.residue B) = s := by
  let : Algebra R S := a.hom.toAlgebra
  let : Algebra R B := r.hom.toAlgebra
  let : Algebra.Etale R S := ha.toAlgebra
  let s' : S →ₐ[R] B ⧸ IsLocalRing.maximalIdeal B :=
    { s.hom with
      commutes' := fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hs) x }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_lift _ h s'
  refine ⟨CommRingCat.ofHom g.toRingHom, ?_, ?_⟩
  · ext x
    exact g.commutes x
  · ext x
    exact DFunLike.congr_fun hg x

private theorem range_subset_of_closedPoint_mem {B : CommRingCat.{u}} [IsLocalRing B]
    {X : Scheme.{u}} (j : Spec B ⟶ X) (U : X.Opens)
    (hj : j (IsLocalRing.closedPoint B) ∈ U) : Set.range j ⊆ U := by
  have h : j ⁻¹ᵁ U = ⊤ := (IsLocalRing.closedPoint_mem_iff _).1 hj
  rintro _ ⟨b, rfl⟩
  have hb : b ∈ j ⁻¹ᵁ U := by rw [h]; trivial
  exact hb

set_option backward.isDefEq.respectTransparency false in
/-- Given a residue-field point over a local ring with nilpotent maximal
ideal, an étale morphism admits a lift agreeing with the original map to
the base and the original residue-field point. -/
theorem exists_lift_Spec_of_isNilpotent_maximalIdeal
    {B : CommRingCat.{u}} [IsLocalRing B]
    (h : IsNilpotent (IsLocalRing.maximalIdeal B))
    {Y X : Scheme.{u}} (p : Y ⟶ X) [Etale p] (j : Spec B ⟶ X)
    (t : Spec (.of (IsLocalRing.ResidueField B)) ⟶ Y)
    (ht : t ≫ p = Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)) ≫ j) :
    ∃ l : Spec B ⟶ Y, l ≫ p = j ∧
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)) ≫ l = t := by
  let q := CommRingCat.ofHom (IsLocalRing.residue B)
  have hclosed : Spec.map q (IsLocalRing.closedPoint (IsLocalRing.ResidueField B)) =
      IsLocalRing.closedPoint B := IsLocalRing.PrimeSpectrum.comap_residue B _
  have htclosed : p (t (IsLocalRing.closedPoint (IsLocalRing.ResidueField B))) =
      j (IsLocalRing.closedPoint B) := by
    have hh := congrArg (fun f : Spec (.of (IsLocalRing.ResidueField B)) ⟶ X =>
      f (IsLocalRing.closedPoint (IsLocalRing.ResidueField B))) ht
    change p (t (IsLocalRing.closedPoint (IsLocalRing.ResidueField B))) =
      j (Spec.map q (IsLocalRing.closedPoint (IsLocalRing.ResidueField B))) at hh
    rwa [hclosed] at hh
  obtain ⟨_, ⟨U, hU, rfl⟩, hjU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (j (IsLocalRing.closedPoint B))) isOpen_univ
  have htU : t (IsLocalRing.closedPoint (IsLocalRing.ResidueField B)) ∈ p ⁻¹ᵁ U := by
    change p _ ∈ U
    rwa [htclosed]
  obtain ⟨_, ⟨V, hV, rfl⟩, htV, iVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open htU (p ⁻¹ᵁ U).2
  let jU := IsOpenImmersion.lift hU.fromSpec j
    (by rw [hU.range_fromSpec]; exact range_subset_of_closedPoint_mem j U hjU)
  let tV := IsOpenImmersion.lift hV.fromSpec t
    (by rw [hV.range_fromSpec]; exact range_subset_of_closedPoint_mem t V htV)
  have hjU' : jU ≫ hU.fromSpec = j := IsOpenImmersion.lift_fac _ _ _
  have htV' : tV ≫ hV.fromSpec = t := IsOpenImmersion.lift_fac _ _ _
  let r := Spec.preimage jU
  let s := Spec.preimage tV
  let a := p.appLE U V iVU
  have hr : Spec.map r ≫ hU.fromSpec = j := by simpa only [r, Spec.map_preimage] using hjU'
  have hs : Spec.map s ≫ hV.fromSpec = t := by simpa only [s, Spec.map_preimage] using htV'
  have ha : Spec.map a ≫ hU.fromSpec = hV.fromSpec ≫ p :=
    IsAffineOpen.SpecMap_appLE_fromSpec p hU hV iVU
  have hsq : a ≫ s = r ≫ q := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).1
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, ha,
      ← Category.assoc, hs, hr]
    exact ht
  obtain ⟨g, hg, hgq⟩ := lift_ring h a (p.etale_appLE hU hV _) r s hsq
  refine ⟨Spec.map g ≫ hV.fromSpec, ?_, ?_⟩
  · rw [Category.assoc, ← ha, ← Category.assoc, ← Spec.map_comp, hg, hr]
  · rw [← Category.assoc, ← Spec.map_comp, hgq, hs]

end HigherToposTheory.NisnevichEtaleStalkLift
