module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.GeometricPresheafFactorization
public import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter5.PresentableSmallLimits
import all HigherToposTheory.Chapter6.GeometricPresheafFactorization
import HigherToposTheory.Chapter6.GiraudLeftExactness
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all HigherToposTheory.Chapter6.GiraudRepresentableLimits
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback
import HigherToposTheory.Chapter5.PresheafSmallLimits
import HigherToposTheory.Chapter6.PresheafGiraudColimits
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import all HigherToposTheory.Chapter5.SimpsonPresentability
import all HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.PresheafAmbient

/-!
# Topos inputs for the original geometric factorization

To test a compact-site reflector, extend its Yoneda restriction after
embedding into the original presheaf presentation of the topos.
Proposition 6.1.5.2 then applies entirely to presheaves. The original
reflector and its invertible counit compare this extension to the given
compact-site reflector by Theorem 5.1.5.6.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.GeometricPresheafFactorization

open PresheafAmbient

private theorem admitsFiniteColimits_op_of_limitDiagrams {X : SSet.{v}}
    (h : ∀ (K : SSet.{v}) [K.Finite] (d : K ⟶ X), ∃ q : simplicialLeftCone K ⟶ X,
      simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q) :
    AdmitsFiniteColimits X.op :=
  admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ d ↦ by
    obtain ⟨q, hq, hlim⟩ := h K d
    refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- An original topos is presentable at the bound of its presheaf presentation. -/
public theorem presentable_of_topos {X : SSet.{max (u+1) w}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u,w} X) : IsPresentableQuasicategory.{u, max (u+1) w} X := by
  obtain ⟨A, hA, L, R, hAdj, hFull, _, κ, hκ⟩ := hX
  apply ((isPresentableQuasicategory_tfae.{u,w} X).out 5 1).1
  exact ⟨A, hA, L, R, hAdj, hFull, κ, hκ.isRegular, fun hK q hq ↦ hκ.preserves_colimit hK q hq⟩

set_option backward.isDefEq.respectTransparency false in
/-- Original presheaves have their identity accessible left exact localization. -/
public theorem presheaves_isInfinityTopos (A : SSet.{u}) [A.Quasicategory] :
    IsInfinityTopos.{u,w} (PresheafAmbient.presheaves.{u,w} A) := by
  let P := PresheafAmbient.presheaves.{u,w} A
  let : P.Quasicategory := presheaves_quasicategory A
  have hFull := categoricalEquivalences.fullyFaithful (categoricalEquivalences.id_mem P)
  have hAdj : IsQuasicategoryLeftAdjoint (𝟙 P) (𝟙 P) :=
    adjunction_of_equivalence_and_inverse hFull (by rw [Category.id_comp]; exact .refl _)
  let : P.op.Quasicategory := quasicategory_op
  have hLex : IsLeftExact (𝟙 P) := by
    apply (isKappaLeftExact_iff_op _ _).2
    rw [SSet.opFunctor.map_id]
    exact isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 _
  refine ⟨A, inferInstance, 𝟙 P, 𝟙 P, hAdj, hFull, hLex, Cardinal.aleph0,
    inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
  · intro K _ _ d
    exact admitsSmallColimits_presheaves A d
  · intro K _ _ q hq
    change IsColimitDiagram (q ≫ (𝟙 P ≫ 𝟙 P))
    rwa [Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Left exactness on representables extends to the supplied reflector of an
original topos. The comparison uses the same reflector and original counit. -/
public theorem leftExactReflector_of_topos
    {X : SSet.{max (u+1) w}} [X.Quasicategory] (hX : IsInfinityTopos.{u,w} X)
    (B : SSet.{u}) [B.Quasicategory] (hB : AdmitsFiniteColimits B.op)
    {L : PresheafAmbient.presheaves.{u,w} B ⟶ X} {G : X ⟶ PresheafAmbient.presheaves.{u,w} B}
    (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hYon : IsLeftExact (yoneda.{u,w} B ≫ L)) : IsLeftExact L := by
  have hColX : PresheafAmbient.AdmitsSmallColimits.{u} X := (presentable_of_topos hX).2
  obtain ⟨A, hA, L₀, R₀, hAdj₀, hFull₀, hLex₀, _⟩ := hX
  let : A.Quasicategory := hA
  let : (ambientSite.{u,w} B).Quasicategory := hYon.1
  have hColA : PresheafAmbient.AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u,w} A) :=
    fun d ↦ admitsSmallColimits_presheaves A d
  obtain ⟨H, hH, hHY⟩ := exists_yonedaExtension B hColA
    ((yoneda.{u,w} B ≫ L) ≫ R₀)
  have hSite : AdmitsFiniteColimits (ambientSite.{u,w} B).op :=
    admitsFiniteColimits_op_of_limitDiagrams fun K _ d ↦ by
      obtain ⟨q, hq, hlim, _⟩ := exists_limitDiagram_yoneda_with_image hB d
      exact ⟨q, hq, hlim⟩
  have hHYLex : IsLeftExact (yoneda.{u,w} B ≫ H) := by
    apply (isLeftExact_iff_preservesFiniteLimitDiagrams hSite _).2
    intro K _ q hq
    apply (isLimitDiagram_iff_of_areHomotopic (hHY.comp_left q)).2
    simpa only [← Category.assoc] using
      hAdj₀.isLimitDiagram_comp _ (hYon.isLimitDiagram_postcomp ‹K.Finite› hq)
  have hHLex := isLeftExact_of_yoneda_giraud hB hColA
    (presheaves_hasSmallUniversalColimits A) (hasDisjointCoproducts A) (isEffectiveGroupoid A)
    H hH hHYLex
  have hCompare : AreHomotopic (H ≫ L₀) L := by
    apply yonedaExtension_unique B hColX
      (fun c hc ↦ by
        rw [← Category.assoc]
        exact hAdj₀.isColimitDiagram_comp _ (hH c hc))
      (fun c hc ↦ hAdj.isColimitDiagram_comp c hc)
    have hExtension : AreHomotopic (yoneda.{u,w} B ≫ (H ≫ L₀))
        ((yoneda.{u,w} B ≫ L) ≫ (R₀ ≫ L₀)) := by
      simpa only [Category.assoc] using hHY.comp_right L₀
    have hCounit := (counitAreHomotopic hAdj₀ hFull₀).comp_left (yoneda.{u,w} B ≫ L)
    exact hExtension.trans (by simpa only [Category.comp_id] using hCounit)
  have hPresheaves : AdmitsFiniteColimits (PresheafAmbient.presheaves.{u,w} B).op :=
    admitsFiniteColimits_op_of_limitDiagrams fun K _ d ↦ by
      let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
      exact exists_limitDiagram B d
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams hPresheaves L).2
  intro K _ q hq
  apply (isLimitDiagram_iff_of_areHomotopic (hCompare.comp_left q)).1
  simpa only [Category.assoc] using hLex₀.isLimitDiagram_postcomp ‹K.Finite›
    (hHLex.isLimitDiagram_postcomp ‹K.Finite› hq)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- The original colimit-preserving Yoneda extension of a left exact site map
is left exact. The two universe lifts preserve the same finite cone, as in
the independently checked #3340 consumer for this factorization. -/
public theorem originalLimitsOfYonedaExtension {C D : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) : PreservesLimitsOfYonedaExtension.{u,w} C D := by
  unfold PreservesLimitsOfYonedaExtension
  intro g hg E hE hEy
  let : D.Quasicategory := hg.2.1
  let : (ambientSite.{u,w} C).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff C).2 inferInstance)
  let : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u,w} D).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let V := SSet.uliftFunctor.{u+1,u}
  let j := V.map g ≫ printedYonedaEmbedding D
  let f := ambientSiteMap.{u,w} g ≫ yoneda.{u,w} D
  have hMap : ambientLift.{u,w}.map j = f := Functor.map_comp _ _ _
  have wide {K : SSet.{max (u+1) w}} [K.Finite] (d : K ⟶ ambientSite.{u,w} C) :
      ∃ r : simplicialLeftCone K ⟶ ambientSite.{u,w} C,
        simplicialLeftConeDiagram.app K ≫ r = d ∧ IsLimitDiagram r ∧ IsLimitDiagram (r ≫ f) := by
    rw [← hMap]
    apply exists_limitDiagram_ulift_with_image j
    intro J _ d'
    obtain ⟨r, hr, hl, hg'⟩ := exists_limitDiagram_ulift_with_image g
      (fun K _ p ↦ by
        obtain ⟨q, hq, hlim⟩ := exists_finiteLimitDiagram_of_op hC p
        exact ⟨q, hq, hlim, hg.isLimitDiagram_postcomp ‹K.Finite› hlim⟩) d'
    refine ⟨r, hr, hl, ?_⟩
    rw [← Category.assoc]
    exact isLimitDiagram_printedYoneda_of_lifted _ hg'
  have hFin : AdmitsFiniteColimits (ambientSite.{u,w} C).op :=
    admitsFiniteColimits_op_of_limitDiagrams fun K _ d ↦ by
      obtain ⟨q, hq, hl, _⟩ := wide d
      exact ⟨q, hq, hl⟩
  refine isLeftExact_of_yoneda_giraud hC (admitsSmallColimits_presheaves D)
    (presheaves_hasSmallUniversalColimits D) (hasDisjointCoproducts D) (isEffectiveGroupoid D) E hE ?_
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams hFin _).2
  intro K _ q hq
  obtain ⟨r, hr, hl, hi⟩ := wide (K := K) (simplicialLeftConeDiagram.app K ≫ q)
  have hfq := (isLimitDiagram_postcomp_iff_of_same_base f hq hl hr.symm).2 hi
  have hfq' : IsLimitDiagram (q ≫ (ambientSiteMap.{u,w} g ≫ yoneda.{u,w} D)) := hfq
  exact (isLimitDiagram_iff_of_areHomotopic (hEy.comp_left q)).1 hfq'

end HigherToposTheory.GeometricPresheafFactorization
