module

public import HigherToposTheory.Chapter7.SmallEtaleAffineRestriction

/-! The original empty étale sieve changes covering status under a proper affine restriction. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory.SmallEtaleLimitSite.AffineRestrictionExample

abbrev base : Scheme := Spec (.of ℤ)
def emptyChart : base.AffineEtale :=
  Scheme.AffineEtale.mk (R := .of PUnit) (specPUnitIsInitial.to base)
def identityChart : base.AffineEtale := Scheme.AffineEtale.mk (𝟙 base)

def emptyToIdentity :
    (Scheme.AffineEtale.Spec base).obj emptyChart ⟶ (Scheme.AffineEtale.Spec base).obj identityChart :=
  (Scheme.Etale.forgetFullyFaithful base).preimage
    (Over.homMk (specPUnitIsInitial.to base) (by exact Category.comp_id (specPUnitIsInitial.to base)))

theorem bottom_cover_empty :
    (⊥ : Sieve ((Scheme.AffineEtale.Spec base).obj emptyChart)) ∈ base.smallEtaleTopology _ := by
  let f (i : PEmpty.{1}) : (Scheme.AffineEtale.Spec base).obj emptyChart ⟶
      (Scheme.AffineEtale.Spec base).obj emptyChart := i.elim
  let : IsEmpty ↥((Scheme.AffineEtale.Spec base).obj emptyChart).left :=
    inferInstanceAs (IsEmpty (Spec (.of PUnit)))
  have h : Sieve.ofArrows _ f ∈ base.smallEtaleTopology _ :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff f).2 (Set.eq_univ_of_forall fun x ↦ isEmptyElim x)
  simpa [Sieve.ofArrows, Presieve.ofArrows_of_isEmpty] using h

theorem bottom_not_cover_identity :
    (⊥ : Sieve ((Scheme.AffineEtale.Spec base).obj identityChart)) ∉ base.smallEtaleTopology _ := by
  let f (i : PEmpty.{1}) : (Scheme.AffineEtale.Spec base).obj identityChart ⟶
      (Scheme.AffineEtale.Spec base).obj identityChart := i.elim
  intro h
  have hf : Sieve.ofArrows _ f ∈ base.smallEtaleTopology _ := by
    simpa [Sieve.ofArrows, Presieve.ofArrows_of_isEmpty] using h
  have he := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).1 hf
  let x : base := Classical.choice (inferInstanceAs (Nonempty (PrimeSpectrum ℤ)))
  have hx : x ∈ ⋃ i, Set.range (f i).left := he ▸ Set.mem_univ _
  exact (Set.mem_iUnion.1 hx).elim fun i ↦ i.elim

/-- Pulling the empty sieve back along the proper affine étale arrow over Spec ℤ changes
whether it covers. The comparison carries that pullback to the actual small affine site. -/
theorem moving_affine_cover :
    let A := (toAffine base).inverse.obj emptyChart
    let e : (affineToEtale base).obj A ≅ (Scheme.AffineEtale.Spec base).obj emptyChart :=
      (Scheme.AffineEtale.Spec base).mapIso ((toAffine base).counitIso.app emptyChart)
    let S : Sieve ((affineToEtale base).obj A) := Sieve.pullback (e.hom ≫ emptyToIdentity) ⊥
    (⊥ : Sieve ((Scheme.AffineEtale.Spec base).obj identityChart)) ∉ base.smallEtaleTopology _ ∧
      Sieve.functorPullback (smallAffineInclusion base)
        (Sieve.functorPullback (inclusion base)
          (Sieve.pullback ((smallAffineInclusionIso base).hom.app A) S)) ∈ smallAffineTopology base A := by
  dsimp only
  refine ⟨bottom_not_cover_identity, pullback_original_cover base ?_⟩
  let e : (affineToEtale base).obj ((toAffine base).inverse.obj emptyChart) ≅
      (Scheme.AffineEtale.Spec base).obj emptyChart :=
    (Scheme.AffineEtale.Spec base).mapIso ((toAffine base).counitIso.app emptyChart)
  change (⊥ : Sieve ((affineToEtale base).obj ((toAffine base).inverse.obj emptyChart))) ∈ _
  exact base.smallEtaleTopology.pullback_stable e.hom bottom_cover_empty

end HigherToposTheory.SmallEtaleLimitSite.AffineRestrictionExample
