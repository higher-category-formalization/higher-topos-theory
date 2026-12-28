module

public import HigherToposTheory.Chapter7.EtaleConnectedCoproductRealization
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.MorphismProperty.CommaSites
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.CategoryTheory.Sites.Subcanonical

import all HigherToposTheory.Chapter7.EtaleConnectedCoproductRealization

/-!
# Sheafification of formal coproducts of étale charts

The comparison on the original small étale site is induced by the actual scheme
coproduct injections. Its image sieve is precisely the restriction of the
pullback of their covering sieve. Equality between different summand labels
can occur only on an empty test scheme.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace HigherToposTheory.EtaleSchemeComponents

open SmallEtaleLimitSite

universe u

variable (X : Scheme.{u})

/-- Restrict an actual étale representable to the original small site. -/
abbrev restrictedEtaleYoneda : X.Etale ⥤ (Site X)ᵒᵖ ⥤ Type u :=
  Presheaf.restrictedYoneda (inclusion X)

set_option backward.isDefEq.respectTransparency false in
/-- Every actual étale representable restricts to a sheaf in the original induced topology. -/
theorem restrictedEtaleYoneda_isSheaf (Y : X.Etale) :
    Presheaf.IsSheaf (topology X) ((restrictedEtaleYoneda X).obj Y) := by
  have hle : Scheme.etaleTopology.{u} ≤ Scheme.fppfTopology.{u} :=
    Precoverage.toGrothendieck_mono (Scheme.precoverage_mono (fun _ _ _ _ ↦ ⟨inferInstance, inferInstance⟩))
  let : Scheme.etaleTopology.{u}.Subcanonical := .of_le hle
  have : RepresentablyFlat (Scheme.Etale.forget X) := flat_of_preservesFiniteLimits _
  have : (Scheme.Etale.forget X).IsContinuous X.smallEtaleTopology (Scheme.etaleTopology.over X) := by
    rw [Functor.isContinuous_iff_coverPreserving]
    change CoverPreserving
      ((MorphismProperty.Over.forget @Etale ⊤ X).restrictedTopology (Scheme.etaleTopology.over X))
        (Scheme.etaleTopology.over X) (MorphismProperty.Over.forget @Etale ⊤ X)
    exact Functor.coverPreserving_restrictedTopology _ _
  let : X.smallEtaleTopology.Subcanonical :=
    GrothendieckTopology.subcanonical_of_full_of_faithful (Scheme.Etale.forget X)
      X.smallEtaleTopology (Scheme.etaleTopology.over X)
  rw [isSheaf_iff_isSheaf_of_type]
  exact (inclusion X).op_comp_isSheaf_of_isSheaf_type (topology X)
    (K := X.smallEtaleTopology) (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Y))

abbrev realizationCharts (A : FormalCoproduct.{u} (Site X)) : A.I → X.Etale :=
  fun i ↦ (inclusion X).obj (A.obj i)

private def summandLeg (A : FormalCoproduct.{u} (Site X)) (i : A.I) :
    yoneda.obj (A.obj i) ⟶ (restrictedEtaleYoneda X).obj ((realize X).obj A) :=
  CategoryTheory.yonedaEquiv.symm (Sigma.ι (realizationCharts X A) i)

/-- The comparison from formal representable summands to the actual scheme coproduct. -/
def coproductRestriction (A : FormalCoproduct.{u} (Site X)) :
    FormalCoproduct.yoneda.obj A ⟶ (restrictedEtaleYoneda X).obj ((realize X).obj A) :=
  Sigma.desc (summandLeg X A)

@[reassoc]
private theorem coproductRestriction_leg (A : FormalCoproduct.{u} (Site X)) (i : A.I) :
    Sigma.ι (fun j ↦ yoneda.obj (A.obj j)) i ≫ coproductRestriction X A = summandLeg X A i :=
  Sigma.ι_comp_desc _ i

set_option backward.isDefEq.respectTransparency false in
/-- On a section of one summand the comparison postcomposes the original injection. -/
theorem coproductRestriction_chart (A : FormalCoproduct.{u} (Site X)) {T : Site X}
    (i : A.I) (f : T ⟶ A.obj i) :
    (coproductRestriction X A).app (op T) ((chartSections A T).symm ⟨i, f⟩) =
      (inclusion X).map f ≫ Sigma.ι (realizationCharts X A) i := by
  rw [chartSections_symm_mk]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (coproductRestriction_leg X A i) (op T)) f

set_option backward.isDefEq.respectTransparency false in
/-- The comparison is natural on formal maps, with their realized scheme maps. -/
theorem coproductRestriction_naturality {A B : FormalCoproduct.{u} (Site X)} (r : A ⟶ B) :
    FormalCoproduct.yoneda.map r ≫ coproductRestriction X B =
      coproductRestriction X A ≫ (restrictedEtaleYoneda X).map ((realize X).map r) := by
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, yoneda_map_chart, Category.assoc, coproductRestriction_leg,
    (show Sigma.ι (fun j ↦ yoneda.obj (A.obj j)) i ≫
        coproductRestriction X A ≫ (restrictedEtaleYoneda X).map ((realize X).map r) =
      summandLeg X A i ≫ (restrictedEtaleYoneda X).map ((realize X).map r) from
      (Category.assoc _ _ _).symm.trans (coproductRestriction_leg_assoc X A i _))]
  apply CategoryTheory.yonedaEquiv.injective
  rw [← CategoryTheory.yonedaEquiv_naturality, CategoryTheory.yonedaEquiv_comp]
  unfold summandLeg
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (realize_map_chart X r i).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual summand injection is an open immersion. -/
theorem isOpenImmersion_etaleCoproductLeg {I : Type u} (U : I → X.Etale) (i : I) :
    IsOpenImmersion (Sigma.ι U i).left := by
  let e : (∐ U).left ≅ ∐ fun i ↦ (U i).left := PreservesCoproduct.iso (underlying X) U
  have h : Sigma.ι (fun i ↦ (U i).left) i ≫ e.inv = (Sigma.ι U i).left :=
    ι_comp_sigmaComparison (underlying X) U i
  rw [← h]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The open summands cover the actual scheme coproduct in the original étale topology. -/
theorem etaleCoproductLeg_cover {I : Type u} (U : I → X.Etale) :
    Sieve.ofArrows U (Sigma.ι U) ∈ X.smallEtaleTopology (∐ U) := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  apply Set.eq_univ_of_forall
  intro z
  let e : (∐ U).left ≅ ∐ fun i ↦ (U i).left := PreservesCoproduct.iso (underlying X) U
  obtain ⟨⟨i, y⟩, hy⟩ := (sigmaMk (fun i ↦ (U i).left)).surjective (e.hom z)
  refine Set.mem_iUnion.2 ⟨i, y, ?_⟩
  have h : Sigma.ι (fun i ↦ (U i).left) i ≫ e.inv = (Sigma.ι U i).left :=
    ι_comp_sigmaComparison (underlying X) U i
  change ((Sigma.ι U i).left) y = z
  rw [← h, Scheme.Hom.comp_apply, ← sigmaMk_mk, hy, ← Scheme.Hom.comp_apply, e.hom_inv_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Local lifts of an actual map are exactly the pulls of the actual coproduct
covering family back to the original site. -/
theorem coproductRestriction_imageSieve (A : FormalCoproduct.{u} (Site X)) {T : Site X}
    (a : (inclusion X).obj T ⟶ (realize X).obj A) :
    Presheaf.imageSieve (coproductRestriction X A) a =
      ((Sieve.ofArrows (realizationCharts X A) (Sigma.ι (realizationCharts X A))).pullback a).functorPullback
        (inclusion X) := by
  ext V g
  change (∃ t, (coproductRestriction X A).app (op V) t = (inclusion X).map g ≫ a) ↔
    Sieve.ofArrows (realizationCharts X A) (Sigma.ι (realizationCharts X A)) ((inclusion X).map g ≫ a)
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨⟨i, f⟩, rfl⟩ := (chartSections A V).symm.surjective t
    rw [coproductRestriction_chart] at ht
    exact ⟨_, (inclusion X).map f, Sigma.ι (realizationCharts X A) i, ⟨i⟩, ht⟩
  · rintro ⟨_, f, _, ⟨i⟩, hf⟩
    refine ⟨(chartSections A V).symm ⟨i, (inclusion X).preimage f⟩, ?_⟩
    rw [coproductRestriction_chart, Functor.map_preimage, hf]

/-- Cover density supplies lifts to the actual open chart summands in the small site. -/
theorem coproductRestriction_locallySurjective (A : FormalCoproduct.{u} (Site X)) :
    Presheaf.IsLocallySurjective (topology X) (coproductRestriction X A) :=
  ⟨fun a ↦ by
    rw [coproductRestriction_imageSieve]
    exact (inclusion X).cover_lift (topology X) X.smallEtaleTopology
      (X.smallEtaleTopology.pullback_stable a (etaleCoproductLeg_cover X (realizationCharts X A)))⟩

set_option backward.isDefEq.respectTransparency false in
private theorem empty_cover (T : Site X) [IsEmpty ((inclusion X).obj T).left] :
    (⊥ : Sieve T) ∈ topology X T := by
  rw [mem_topology_iff, Sieve.functorPushforward_bot]
  let V := fun _ : PEmpty.{1} ↦ (inclusion X).obj T
  let f (i : PEmpty.{1}) : V i ⟶ (inclusion X).obj T := nomatch i
  have h : Sieve.ofArrows V f = ⊥ := by
    ext U g
    constructor
    · rintro ⟨_, _, _, ⟨i⟩, _⟩
      cases i
    · intro hg
      exact False.elim hg
  rw [← h, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  exact Set.eq_univ_of_forall (fun z ↦ isEmptyElim z)

set_option backward.isDefEq.respectTransparency false in
/-- Different labels can agree only over an empty test scheme, where the empty
sieve covers. Thus the coproduct comparison is locally injective. -/
theorem coproductRestriction_locallyInjective (A : FormalCoproduct.{u} (Site X)) :
    Presheaf.IsLocallyInjective (topology X) (coproductRestriction X A) := by
  constructor
  intro T x y h
  obtain ⟨⟨i, f⟩, rfl⟩ := (chartSections A T.unop).symm.surjective x
  obtain ⟨⟨j, g⟩, rfl⟩ := (chartSections A T.unop).symm.surjective y
  rw [coproductRestriction_chart, coproductRestriction_chart] at h
  by_cases hempty : IsEmpty ((inclusion X).obj T.unop).left
  · exact (topology X).superset_covering bot_le (empty_cover X T.unop)
  · let : Nonempty ((inclusion X).obj T.unop).left := not_isEmpty_iff.1 hempty
    let e : ((realize X).obj A).left ≅ ∐ fun i ↦ (realizationCharts X A i).left :=
      PreservesCoproduct.iso (underlying X) (realizationCharts X A)
    have hι (i : A.I) : Sigma.ι (fun i ↦ (realizationCharts X A i).left) i ≫ e.inv =
        (Sigma.ι (realizationCharts X A) i).left := ι_comp_sigmaComparison (underlying X) (realizationCharts X A) i
    have he := congrArg (fun k : (inclusion X).obj T.unop ⟶ (realize X).obj A ↦ k.left) h
    change ((inclusion X).map f).left ≫ (Sigma.ι (realizationCharts X A) i).left =
      ((inclusion X).map g).left ≫ (Sigma.ι (realizationCharts X A) j).left at he
    rw [← hι i, ← hι j, ← Category.assoc, ← Category.assoc, cancel_mono e.inv] at he
    have hp := schemeSummand_injective (fun i ↦ (realizationCharts X A i).left)
      (a₁ := ⟨i, ((inclusion X).map f).left⟩) (a₂ := ⟨j, ((inclusion X).map g).left⟩) he
    obtain rfl : i = j := congrArg Sigma.fst hp
    have hfg : f = g := (inclusion X).map_injective (MorphismProperty.Over.Hom.ext
      ((cancel_mono (Sigma.ι (fun i ↦ (realizationCharts X A i).left) i)).1 he))
    subst g
    rw [Presheaf.equalizerSieve_self_eq_top]
    exact (topology X).top_mem _

/-- The actual scheme coproduct represents the original formal sum after sheafification. -/
def sheafifyCoproductRestriction (A : FormalCoproduct.{u} (Site X)) :
    sheafify (topology X) (FormalCoproduct.yoneda.obj A) ≅
      (restrictedEtaleYoneda X).obj ((realize X).obj A) := by
  let f := coproductRestriction X A
  letI := coproductRestriction_locallySurjective X A
  letI := coproductRestriction_locallyInjective X A
  have h : (topology X).W f := GrothendieckTopology.W_of_isLocallyBijective _ _
  letI := (GrothendieckTopology.W_iff _ _).1 h
  have : IsIso (sheafifyMap (topology X) f) :=
    inferInstanceAs (IsIso ((sheafToPresheaf (topology X) (Type u)).map
      ((presheafToSheaf (topology X) (Type u)).map f)))
  exact asIso (sheafifyMap (topology X) f) ≪≫
    (isoSheafify (topology X) (restrictedEtaleYoneda_isSheaf X ((realize X).obj A))).symm

set_option backward.isDefEq.respectTransparency false in
/-- The sheafified isomorphism extends the same actual coproduct injections. -/
@[reassoc (attr := simp)]
theorem toSheafify_coproductRestriction (A : FormalCoproduct.{u} (Site X)) :
    toSheafify (topology X) (FormalCoproduct.yoneda.obj A) ≫
      (sheafifyCoproductRestriction X A).hom = coproductRestriction X A := by
  unfold sheafifyCoproductRestriction
  rw [Iso.trans_hom, asIso_hom, ← Category.assoc, ← toSheafify_naturality, Category.assoc]
  change coproductRestriction X A ≫
    (isoSheafify (topology X) (restrictedEtaleYoneda_isSheaf X ((realize X).obj A))).hom ≫
    (isoSheafify (topology X) (restrictedEtaleYoneda_isSheaf X ((realize X).obj A))).inv = _
  simp only [Iso.hom_inv_id, Category.comp_id]

end HigherToposTheory.EtaleSchemeComponents
