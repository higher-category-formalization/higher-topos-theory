module

public import HigherToposTheory.Chapter7.SmallEtaleLimitSite
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-! The literal small affine basis inside the finite-limit étale site. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory.SmallEtaleLimitSite

universe u

variable (X : Scheme.{u})

abbrev AffineSite : Type u := SmallModel.{u} X.AffineEtale

/-- The chosen equivalence from the small affine site to actual affine étale schemes. -/
def toAffine : AffineSite X ≌ X.AffineEtale := (equivSmallModel.{u} _).symm

/-- The actual affine inclusion on the chosen small representatives. -/
def smallAffineInclusion : AffineSite X ⥤ Site X :=
  (toAffine X).functor ⋙ affineInclusion X

/-- The small affine site viewed in the original étale site. -/
def affineToEtale : AffineSite X ⥤ X.Etale :=
  (toAffine X).functor ⋙ Scheme.AffineEtale.Spec X

def smallAffineInclusionIso :
    smallAffineInclusion X ⋙ inclusion X ≅ affineToEtale X :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (affineInclusionIso X)

private instance : (affineToHull X).Full where
  map_surjective f := by
    refine ⟨(Scheme.AffineEtale.Spec X).preimage ((hull X).ι.map f), ?_⟩
    apply (hull X).ι.map_injective
    exact (Scheme.AffineEtale.Spec X).map_preimage ((hull X).ι.map f)

private instance : (affineToHull X).Faithful := by
  let : (affineToHull X ⋙ (hull X).ι).Faithful :=
    inferInstanceAs ((Scheme.AffineEtale.Spec X).Faithful)
  exact Functor.Faithful.of_comp (affineToHull X) (hull X).ι

instance : (smallAffineInclusion X).Full := by
  unfold smallAffineInclusion affineInclusion
  infer_instance

instance : (smallAffineInclusion X).Faithful := by
  unfold smallAffineInclusion affineInclusion
  infer_instance

/-- Same-universe affine covers of the actual finite-limit site. -/
theorem exists_smallAffine_cover (U : Site X) :
    ∃ (ι : Type u) (A : ι → AffineSite X) (f : ∀ i, (smallAffineInclusion X).obj (A i) ⟶ U),
      Sieve.ofArrows _ f ∈ topology X U := by
  let D := (Scheme.AffineEtale.Spec X).oneHypercoverDenseData
    (Scheme.AffineEtale.topology X) X.smallEtaleTopology ((inclusion X).obj U)
  let A (i : D.I₀) := (toAffine X).inverse.obj (D.X i)
  let e (i : D.I₀) : (inclusion X).obj ((smallAffineInclusion X).obj (A i)) ≅
      (Scheme.AffineEtale.Spec X).obj (D.X i) :=
    (smallAffineInclusionIso X).app (A i) ≪≫
      (Scheme.AffineEtale.Spec X).mapIso ((toAffine X).counitIso.app (D.X i))
  let f (i : D.I₀) := (inclusion X).preimage ((e i).hom ≫ D.f i)
  refine ⟨D.I₀, A, f, (mem_topology_iff X _).2 ?_⟩
  refine X.smallEtaleTopology.superset_covering (S := Sieve.ofArrows _ D.f) ?_ D.mem₀
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro i
  exact ⟨_, f i, (e i).inv, Sieve.ofArrows_mk _ f i, by simp [f]⟩

instance : (smallAffineInclusion X).IsCoverDense (topology X) where
  is_cover U := by
    obtain ⟨ι, A, f, hf⟩ := exists_smallAffine_cover X U
    refine (topology X).superset_covering ?_ hf
    rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun i ↦ Presieve.in_coverByImage _ (f i)

instance : (affineToEtale X).Full := by unfold affineToEtale; infer_instance
instance : (affineToEtale X).Faithful := by unfold affineToEtale; infer_instance

instance : (affineToEtale X).IsCoverDense X.smallEtaleTopology where
  is_cover U := by
    refine X.smallEtaleTopology.superset_covering ?_
      ((Scheme.AffineEtale.Spec X).is_cover_of_isCoverDense X.smallEtaleTopology U)
    rintro V g ⟨⟨A, a, b, rfl⟩⟩
    let e : (affineToEtale X).obj ((toAffine X).inverse.obj A) ≅
        (Scheme.AffineEtale.Spec X).obj A :=
      (Scheme.AffineEtale.Spec X).mapIso ((toAffine X).counitIso.app A)
    exact ⟨⟨(toAffine X).inverse.obj A, a ≫ e.inv, e.hom ≫ b, by simp only [Category.assoc, Iso.inv_hom_id_assoc]⟩⟩

/-- The small affine topology induced directly from the original étale site. -/
def smallAffineTopology : GrothendieckTopology (AffineSite X) :=
  (affineToEtale X).inducedTopology X.smallEtaleTopology

theorem smallAffineTopology_eq :
    smallAffineTopology X = (smallAffineInclusion X).inducedTopology (topology X) := by
  unfold smallAffineTopology
  rw [← Functor.inducedTopology_eq_of_iso (smallAffineInclusionIso X)]
  have : ((smallAffineInclusion X) ⋙ inclusion X).IsCoverDense X.smallEtaleTopology := by
    constructor
    intro U
    refine X.smallEtaleTopology.superset_covering ?_
      ((affineToEtale X).is_cover_of_isCoverDense X.smallEtaleTopology U)
    rintro V g ⟨⟨A, a, b, rfl⟩⟩
    let e := (smallAffineInclusionIso X).app A
    exact ⟨⟨A, a ≫ e.inv, e.hom ≫ b, by simp only [Category.assoc, Iso.inv_hom_id_assoc]⟩⟩
  ext U S
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense,
    Functor.mem_inducedTopology_iff_of_isCoverDense, Sieve.functorPushforward_comp,
    mem_topology_iff]
  rfl

instance : (smallAffineInclusion X).IsDenseSubsite (smallAffineTopology X) (topology X) := by
  rw [smallAffineTopology_eq]
  infer_instance

instance : (smallAffineInclusion X).IsOneHypercoverDense.{u} (smallAffineTopology X)
    (topology X) :=
  Functor.IsOneHypercoverDense.of_hasPullbacks (exists_smallAffine_cover X)

/-- Restriction of an original étale sieve agrees with its transport and pullback to the
chosen affine representatives. -/
theorem pullback_original_sieve {A : AffineSite X} (S : Sieve ((affineToEtale X).obj A)) :
    Sieve.functorPullback (smallAffineInclusion X)
      (Sieve.functorPullback (inclusion X) (Sieve.pullback ((smallAffineInclusionIso X).hom.app A) S)) =
      S.functorPullback (affineToEtale X) := by
  ext B f
  change S ((smallAffineInclusion X ⋙ inclusion X).map f ≫
    (smallAffineInclusionIso X).hom.app A) ↔ S ((affineToEtale X).map f)
  rw [(smallAffineInclusionIso X).hom.naturality f]
  refine ⟨fun h ↦ ?_, fun h ↦ S.downward_closed h _⟩
  let e := (smallAffineInclusionIso X).app B
  have hh : S (e.inv ≫ e.hom ≫ (affineToEtale X).map f) :=
    S.downward_closed h e.inv
  rwa [e.inv_hom_id_assoc] at hh

instance : (affineToEtale X).IsDenseSubsite (smallAffineTopology X) X.smallEtaleTopology := by
  unfold smallAffineTopology
  infer_instance

theorem pullback_original_cover {A : AffineSite X} {S : Sieve ((affineToEtale X).obj A)}
    (hS : S ∈ X.smallEtaleTopology ((affineToEtale X).obj A)) :
    Sieve.functorPullback (smallAffineInclusion X)
      (Sieve.functorPullback (inclusion X) (Sieve.pullback ((smallAffineInclusionIso X).hom.app A) S)) ∈ smallAffineTopology X A := by
  rw [pullback_original_sieve]
  exact (affineToEtale X).cover_lift (smallAffineTopology X) X.smallEtaleTopology hS

end HigherToposTheory.SmallEtaleLimitSite
