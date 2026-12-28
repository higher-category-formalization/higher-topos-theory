module

public import HigherToposTheory.Chapter7.DisjointGeometricEtaleSpaceRestriction
public import HigherToposTheory.Chapter6.LocalModelStructure.Stalks
public import Mathlib.CategoryTheory.Sites.Point.Presheaf

/-! The actual affine geometric charts detect local equivalences. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Limits Opposite AlgebraicGeometry SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)]

set_option backward.isDefEq.respectTransparency false in
instance affineInclusionFull : (affineInclusion K).Full where
  map_surjective {X Y} f := by
    let F := Scheme.AffineEtale.Spec (base K)
    let h : chart K X.as ⟶ chart K Y.as := F.map f
    have he : X = Y := Discrete.ext (chart_hom_index K h)
    subst Y
    refine ⟨𝟙 X, ?_⟩
    rw [(affineInclusion K).map_id]
    apply F.map_injective
    rw [F.map_id]
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono (Sigma.ι (summands K) X.as)).mp
    exact (MorphismProperty.Over.w (𝟙 (F.obj ((affineInclusion K).obj X)))).trans
      (MorphismProperty.Over.w (F.map f)).symm

instance affineInclusionFaithful : (affineInclusion K).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance smallAffineBasisFull : (smallAffineBasis K).Full :=
  inferInstanceAs ((affineInclusion K ⋙ (smallAffineEquiv K).inverse).Full)

instance smallAffineBasisFaithful : (smallAffineBasis K).Faithful :=
  inferInstanceAs ((affineInclusion K ⋙ (smallAffineEquiv K).inverse).Faithful)

instance smallAffineSetsSheafify : HasSheafify (smallAffineTopology K) (Type u) :=
  hasSheafifyEssentiallySmallSite.{u} _ _

variable [∀ i, IsSepClosed (K i)]

set_option backward.isDefEq.respectTransparency false in
instance smallAffineBasisCoverDense : (smallAffineBasis K).IsCoverDense (smallAffineTopology K) where
  is_cover T := by
    let E := (smallAffineEquiv K).functor
    change Sieve.coverByImage (smallAffineBasis K) T ∈
      E.inducedTopology (Scheme.AffineEtale.topology (base K)) T
    rw [E.mem_inducedTopology_iff_of_isCoverDense]
    refine (Scheme.AffineEtale.topology (base K)).superset_covering ?_
      ((affineInclusion K).is_cover_of_isCoverDense _ (E.obj T))
    rintro Y g ⟨⟨i, a, b, rfl⟩⟩
    let e := (smallAffineEquiv K).counitIso.app ((affineInclusion K).obj i)
    let f : (smallAffineBasis K).obj i ⟶ T := E.preimage (e.hom ≫ b)
    refine ⟨_, f, a ≫ e.inv, Presieve.in_coverByImage (smallAffineBasis K) f, ?_⟩
    change a ≫ b = (a ≫ e.inv) ≫ E.map (E.preimage (e.hom ≫ b))
    rw [E.map_preimage]
    simp

theorem smallAffineBasis_mem_cover {T : SmallAffineEtale K} (R : Sieve T)
    (hR : R ∈ smallAffineTopology K T) (i : I) (f : smallAffineSummand K i ⟶ T) :
    R f := by
  have h := (smallAffineTopology K).pullback_stable f hR
  have hid := smallAffineSummand_cover_id K i (R.pullback f) h
  change R (𝟙 _ ≫ f) at hid
  rwa [Category.id_comp] at hid

/-- The represented point of the actual affine site at a geometric summand. -/
def affineSummandPoint (i : I) : GrothendieckTopology.Point.{u} (smallAffineTopology K) where
  fiber := shrinkYoneda.flip.obj (op (smallAffineSummand K i))
  jointly_surjective {T} R hR x := by
    obtain ⟨f, rfl⟩ := shrinkYonedaObjObjEquiv.symm.surjective x
    refine ⟨_, f, smallAffineBasis_mem_cover K R hR i f,
      shrinkYonedaObjObjEquiv.symm (𝟙 _), ?_⟩
    apply shrinkYonedaObjObjEquiv.injective
    change shrinkYonedaObjObjEquiv ((shrinkYoneda.map f).app (op (smallAffineSummand K i))
      (shrinkYonedaObjObjEquiv.symm (𝟙 _))) =
      shrinkYonedaObjObjEquiv (shrinkYonedaObjObjEquiv.symm f)
    exact (shrinkYonedaObjObjEquiv_map_app (Y := op (smallAffineSummand K i))
      (shrinkYonedaObjObjEquiv.symm (𝟙 (smallAffineSummand K i))) f).trans (by simp)

def affineSummandStalkIso (i : I) :
    (affineSummandPoint K i).presheafFiber (A := SSet.{u}) ≅
      (evaluation _ _).obj (op (smallAffineSummand K i)) :=
  GrothendieckTopology.pointBotPresheafFiberIso _ _

/-- These actual geometric points form a conservative family. -/
theorem affineSummandPoints_conservative :
    (ObjectProperty.ofObj (affineSummandPoint K)).IsConservativeFamilyOfPoints := by
  apply ObjectProperty.IsConservativeFamilyOfPoints.mk'
  intro T R h
  refine (smallAffineTopology K).superset_covering ?_
    ((smallAffineBasis K).is_cover_of_isCoverDense _ T)
  rintro Y g ⟨⟨⟨i⟩, a, b, rfl⟩⟩
  let x : (affineSummandPoint K i).fiber.obj T := shrinkYonedaObjObjEquiv.symm b
  obtain ⟨V, f, hf, y, hy⟩ := h ⟨affineSummandPoint K i, ⟨i⟩⟩ x
  obtain ⟨l, rfl⟩ := shrinkYonedaObjObjEquiv.symm.surjective y
  have hlf : l ≫ f = b := by
    change (shrinkYoneda.map f).app (op (smallAffineSummand K i))
      (shrinkYonedaObjObjEquiv.symm l) = shrinkYonedaObjObjEquiv.symm b at hy
    rw [shrinkYoneda_map_app_shrinkYonedaObjObjEquiv_symm] at hy
    exact shrinkYonedaObjObjEquiv.symm.injective hy
  exact R.downward_closed (hlf ▸ R.downward_closed hf l) a

/-- On the actual small affine site, local weak equivalences are precisely summandwise weak
equivalences. Both directions use the original affine geometric points. -/
theorem isLocalEquivalence_iff_summands {P Q : (SmallAffineEtale K)ᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    IsLocalEquivalence (smallAffineTopology K) f ↔
      ∀ i : I, simplicialGeometricWeakEquivalences (f.app (op (smallAffineSummand K i))) := by
  let : simplicialGeometricWeakEquivalences.{u}.RespectsIso := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hf (i : I) :
      simplicialGeometricWeakEquivalences ((affineSummandPoint K i).presheafFiber.map f) ↔
        simplicialGeometricWeakEquivalences (f.app (op (smallAffineSummand K i))) :=
    simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso (affineSummandStalkIso K i)).app (Arrow.mk f))
  rw [isLocalEquivalence_iff_of_isConservativeFamilyOfPoints f (affineSummandPoints_conservative K)]
  exact ⟨fun h i ↦ (hf i).1 (h _ ⟨i⟩), fun h _ ⟨i⟩ ↦ (hf i).2 (h i)⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
