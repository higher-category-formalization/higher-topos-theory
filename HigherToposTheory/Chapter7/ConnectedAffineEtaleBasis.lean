module

public import HigherToposTheory.Chapter7.SmallEtaleLimitSite
public import HigherToposTheory.Chapter7.EtaleSchemeComponents
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Connected affine charts on the small étale site

Over a locally Noetherian scheme each connected component of an affine étale chart is
open, closed and affine. These charts give covers in the original topology of the small
finite-limit model via its actual affine étale inclusion.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open scoped Topology

namespace HigherToposTheory.SmallEtaleLimitSite

universe u

/-- In a Noetherian space, a connected component is clopen. Its complement is the
finite union of the irreducible components outside it. -/
theorem isClopen_connectedComponent_of_noetherian {A : Type u} [TopologicalSpace A]
    [NoetherianSpace A] (x : A) : IsClopen (connectedComponent x) := by
  let D := {Z ∈ irreducibleComponents A | ¬ Z ⊆ connectedComponent x}
  have hD : D.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ h ↦ h.1
  have he : ⋃₀ D = (connectedComponent x)ᶜ := by
    ext y
    constructor
    · rintro hy
      obtain ⟨Z, hZ, hyZ⟩ := mem_sUnion.1 hy
      intro h
      apply hZ.2
      have hs : Z ⊆ connectedComponent y := hZ.1.1.isConnected.subset_connectedComponent hyZ
      exact (connectedComponent_eq_iff_mem.2 h) ▸ hs
    · intro hy
      refine mem_sUnion.2 ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩,
        mem_irreducibleComponent⟩
      exact fun h ↦ hy (h mem_irreducibleComponent)
  have hc : IsClosed (⋃₀ D) := hD.isClosed_sUnion fun Z hZ ↦
    isClosed_of_mem_irreducibleComponents Z hZ.1
  exact ⟨isClosed_connectedComponent, isClosed_compl_iff.1 (he ▸ hc)⟩

/-- The actual connected affine objects of the original small model. -/
def connectedAffine (X : Scheme.{u}) : ObjectProperty (Site X) :=
  fun T ↦ IsAffine ((inclusion X).obj T).left ∧ ConnectedSpace ((inclusion X).obj T).left

set_option backward.isDefEq.respectTransparency false in
/-- A point of any actual étale object has a connected affine chart in Mathlib's original
affine étale category. -/
theorem exists_connectedAffine_chart {X : Scheme.{u}} [IsLocallyNoetherian X]
    (Y : X.Etale) (y : Y.left) :
    ∃ (A : X.AffineEtale) (f : (Scheme.AffineEtale.Spec X).obj A ⟶ Y),
      ConnectedSpace ((Scheme.AffineEtale.Spec X).obj A).left ∧ y ∈ Set.range f.left := by
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian (Y := X) Y.hom
  let U := Y.left.affineCover
  obtain ⟨i, z, rfl⟩ := U.exists_eq y
  have : IsLocallyNoetherian (U.X i) := LocallyOfFiniteType.isLocallyNoetherian (U.f i)
  have : IsAffine (U.X i) := Scheme.isAffine_affineCover _ _
  have : IsNoetherian (U.X i) := AlgebraicGeometry.IsNoetherian.mk
  have h := isClopen_connectedComponent_of_noetherian z
  let W : (U.X i).Opens := ⟨connectedComponent z, h.2⟩
  have : IsAffineHom W.ι := isAffineHom_of_isInducing W.ι W.ι.isOpenEmbedding.isInducing
    (by rw [Scheme.Opens.range_ι]; exact h.1)
  have : IsAffine W.toScheme := isAffine_of_isAffineHom W.ι
  let e := W.toScheme.isoSpec
  let g := (e.inv ≫ W.ι) ≫ U.f i
  let A := Scheme.AffineEtale.mk (g ≫ Y.hom)
  let f : (Scheme.AffineEtale.Spec X).obj A ⟶ Y := MorphismProperty.Over.homMk g rfl
  refine ⟨A, f, ?_, ⟨e.hom ⟨z, mem_connectedComponent⟩, ?_⟩⟩
  · have : ConnectedSpace W.toScheme :=
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    exact e.hom.homeomorph.connectedSpace_iff.1 ‹_›
  · change g (e.hom ⟨z, mem_connectedComponent⟩) = U.f i z
    simp only [g, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply e.hom e.inv, Iso.hom_inv_id]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The same chart has a representative in the small site via its original affine étale
inclusion and still contains the given point. -/
theorem exists_connectedAffine_site_chart {X : Scheme.{u}} [IsLocallyNoetherian X]
    (Y : X.Etale) (y : Y.left) :
    ∃ (A : X.AffineEtale) (f : (inclusion X).obj ((affineInclusion X).obj A) ⟶ Y),
      connectedAffine X ((affineInclusion X).obj A) ∧ y ∈ Set.range f.left := by
  obtain ⟨A, f, hconn, z, hz⟩ := exists_connectedAffine_chart Y y
  let e := (affineInclusionIso X).app A
  let e' : ((inclusion X).obj ((affineInclusion X).obj A)).left ≅
      ((Scheme.AffineEtale.Spec X).obj A).left := (EtaleSchemeComponents.underlying X).mapIso e
  refine ⟨A, e.hom ≫ f, ⟨?_, e'.hom.homeomorph.connectedSpace_iff.2 hconn⟩,
    ⟨e'.inv z, ?_⟩⟩
  · have : IsAffine ((Scheme.AffineEtale.Spec X).obj A).left :=
      inferInstanceAs (IsAffine (Spec _))
    exact IsAffine.of_isIso e'.hom
  · change (e'.hom ≫ f.left) (e'.inv z) = y
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply e'.inv e'.hom, e'.inv_hom_id]
    exact hz

set_option backward.isDefEq.respectTransparency false in
/-- Every small site object has a connected affine covering family in the induced topology. -/
theorem exists_connectedAffine_cover (X : Scheme.{u}) [IsLocallyNoetherian X] (T : Site X) :
    ∃ (I : Type u) (U : I → Site X) (f : ∀ i, U i ⟶ T),
      (∀ i, connectedAffine X (U i)) ∧ Sieve.ofArrows U f ∈ topology X T := by
  let Y := (inclusion X).obj T
  have h (y : Y.left) := exists_connectedAffine_site_chart Y y
  choose A f hA hf using h
  let g (y : Y.left) : (affineInclusion X).obj (A y) ⟶ T := (inclusion X).preimage (f y)
  refine ⟨Y.left, fun y ↦ (affineInclusion X).obj (A y), g, hA, ?_⟩
  rw [mem_topology_iff, Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  refine Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.2 ⟨y, ?_⟩
  simpa only [g, (inclusion X).map_preimage] using hf y

/-- Connected affine charts are cover dense for the original topology of the small model. -/
instance (X : Scheme.{u}) [IsLocallyNoetherian X] :
    (connectedAffine X).ι.IsCoverDense (topology X) where
  is_cover T := by
    obtain ⟨I, U, f, hU, hf⟩ := exists_connectedAffine_cover X T
    refine (topology X).superset_covering ?_ hf
    rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    intro i
    exact Presieve.in_coverByImage (connectedAffine X).ι
      (Y := ⟨U i, hU i⟩) (f i)

end HigherToposTheory.SmallEtaleLimitSite
