module

public import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
public import HigherToposTheory.Chapter5.TauCompactSmallLimits
public import HigherToposTheory.Chapter5.IndAmbientUniversalProperty
public import HigherToposTheory.Chapter5.RightExact

import HigherToposTheory.Chapter5.SmallFilteredPosets
import Mathlib.SetTheory.Cardinal.Regular
import all HigherToposTheory.Chapter5.SimpsonPresentability
import all HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter4.FiniteColimits
import all HigherToposTheory.Chapter5.KappaAccessibleQuasicategories
import all HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
import HigherToposTheory.Chapter5.IndDegreewiseSmallMappingSpaces
import all HigherToposTheory.Chapter5.IndPrintedEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.RightExactColimits
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all HigherToposTheory.Chapter5.IndAmbientUniversalProperty
import all HigherToposTheory.Chapter5.IndAmbientEquivalenceCriterion
import all HigherToposTheory.Chapter5.TauCompactSmallLimits
import all HigherToposTheory.Chapter5.IndCompactMappingSpaces
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# The finite-limit compact site of a presentable quasicategory

The construction in HTT Proposition 6.1.5.3, up to the extension of left
exactness from representables to the reflector. The small generating
universe, the selected cardinal, and the ambient category remain explicit.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
  (quasicategory_ulift_iff fullyFaithfulSSetULift uliftNonDegenerateEquiv IsKappaSmall)
open HigherToposTheory.IndAmbient (ambientInd ambientSource ambientYoneda lift liftCone liftCone_diagram
  liftCone_descendCone descendCone isColimitDiagram_liftCone_iff shrinkLiftIso)
open HigherToposTheory.IndCompactMappingSpaces (HasSmallModel)
open HigherToposTheory.TauCompactSmallLimits (kappaCompactFullSubcategory exists_limitCone_in_tauCompactFullSubcategory)
open scoped Simplicial

universe u v w b

namespace HigherToposTheory.GiraudPresheafPresentation

noncomputable section


/-! The regular rank above the supplied cardinal bound. -/

open Cardinal in

private theorem exists_sharpRegularRank (κ μ : Cardinal.{u}) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ Cardinal.aleph0 < τ ∧ κ < τ ∧ μ < τ ∧ HasSharpCardinalBound κ τ := by
  let bound := max Cardinal.aleph0 (max κ μ)
  let θ := (2 : Cardinal.{u}) ^ bound
  let τ := Order.succ θ
  have hInf : Cardinal.aleph0 ≤ bound := le_max_left _ _
  have hκ : κ ≤ bound := (le_max_left κ μ).trans (le_max_right Cardinal.aleph0 (max κ μ))
  have hμ : μ ≤ bound := (le_max_right κ μ).trans (le_max_right Cardinal.aleph0 (max κ μ))
  have hθ : bound < θ := Cardinal.cantor bound
  have hτ : θ < τ := Order.lt_succ _
  refine ⟨τ, Cardinal.isRegular_succ (hInf.trans hθ.le), hInf.trans_lt (hθ.trans hτ),
    hκ.trans_lt (hθ.trans hτ), hμ.trans_lt (hθ.trans hτ), ?_⟩
  intro a ha b hb
  have ha' : a ≤ θ := Order.lt_succ_iff.mp ha
  have hb' : b ≤ bound := hb.le.trans hκ
  have hmul : bound * b ≤ bound := by
    calc
      bound * b ≤ bound * bound := by gcongr
      _ = bound := Cardinal.mul_eq_left hInf le_rfl (Cardinal.aleph0_pos.trans_le hInf).ne'
  calc
    a ^ b ≤ θ ^ b := Cardinal.power_le_power_right ha'
    _ = (2 : Cardinal.{u}) ^ (bound * b) := (Cardinal.power_mul).symm
    _ ≤ θ := Cardinal.power_le_power_left two_ne_zero hmul
    _ < τ := hτ

/-! Colimits and finite limits in the native Ind presentation. -/

set_option backward.isDefEq.respectTransparency false in
private theorem nativeInd_admitsSmallColimits_of_presentation
    {A : SSet.{u}} [A.Quasicategory] {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    {κ : Cardinal.{u}} {f : ambientInd.{u,u,w} A κ ⟶ X}
    (hf : categoricalEquivalences f) (hX : PresheafAmbient.AdmitsSmallColimits.{u} X) :
    PresheafAmbient.AdmitsSmallColimits.{u} (indObjects A κ).toSSet := by
  let D := (indObjects A κ).toSSet
  let U := lift.{u+1,w}
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨g, _, _, hg⟩ := categoricalEquivalences.exists_inverse_adjunctions hf
  have hloc : IsLocalizationFunctor g := ⟨f, hg, categoricalEquivalences.fullyFaithful hf⟩
  intro K hK d
  let : FunctorToTypes.Small.{u} (U.obj K) := IndAmbient.small_lift K
  obtain ⟨c, hc, hcLim⟩ := hloc.hasColimitsOfShape (fun p ↦ hX p) (U.map d)
  let q := descendCone.{u+1,w} c
  have hq : liftCone.{u+1,w} q = c := liftCone_descendCone c
  refine ⟨q, ?_, (isColimitDiagram_liftCone_iff q).1 (hq.symm ▸ hcLim)⟩
  apply (fullyFaithfulSSetULift.{u+1,w}).map_injective
  change U.map _ = U.map d
  rw [← liftCone_diagram, hq]
  exact hc

set_option backward.isDefEq.respectTransparency false in
private theorem finiteLimits_nativePresheaves {A : SSet.{u}} {K : SSet.{u+1}} [K.Finite]
    (d : K ⟶ PresheafAmbient.presheaves.{u,u+1} A) :
    ∃ q : simplicialLeftCone K ⟶ PresheafAmbient.presheaves.{u,u+1} A,
      simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q := by
  let P := PresheafAmbient.presheaves.{u,u+1} A
  let e : P ≅ printedPresheaves A := uliftFunctorSelfIso _
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : P.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let p := d ≫ e.hom
  obtain ⟨v, hv⟩ := presheaves.finiteLimits_functorSpace _ inferInstance p
  let c := simplicialOvercategoryVertexEquiv p v
  have hc : IsLimitDiagram c.val := (isInfinityLimit_iff_isLimitDiagram _ _).1 hv
  let q := c.val ≫ e.inv
  have hq : simplicialLeftConeDiagram.app K ≫ q = d := by
    change simplicialJoinInr Δ[0] K ≫ (c.val ≫ e.inv) = d
    rw [← Category.assoc, c.property, Category.assoc, e.hom_inv_id, Category.comp_id]
  exact ⟨q, hq, (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso e.inv) c.val).2 hc⟩

set_option backward.isDefEq.respectTransparency false in
private theorem admitsFiniteLimits_of_nativeReflection
    {A : SSet.{u}} {X : SSet.{u+1}} [X.Quasicategory]
    {L : PresheafAmbient.presheaves.{u,u+1} A ⟶ X} {G : X ⟶ PresheafAmbient.presheaves.{u,u+1} A}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G) :
    AdmitsFiniteColimits X.op := by
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u,u+1} A).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  apply admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
  intro K inst d
  obtain ⟨q, hq, hlim⟩ := ReflectiveTargetLimits.exists_target_limit hAdj hG finiteLimits_nativePresheaves d
  refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
  apply (isInfinityLimit_iff_isLimitDiagram _ _).2
  simpa only [Equiv.apply_symm_apply] using hlim

/-! Accessibility at the regular rank of the reflector. -/

set_option backward.isDefEq.respectTransparency false in
private theorem accessibility_at_reflection_rank
    {X : SSet.{max (u+1) w}} [X.Quasicategory] {A : SSet.{u}} [A.Quasicategory]
    {L : PresheafAmbient.presheaves.{u,w} A ⟶ X} {G : X ⟶ PresheafAmbient.presheaves.{u,w} A}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hX : PresheafAmbient.AdmitsSmallColimits.{u} X) {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hCont : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} G τ) :
    IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} X τ := by
  let B := PresheafAmbient.presheaves.{u,w} A
  let j := PresheafAmbient.yoneda.{u,w} A
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hB : PresheafAmbient.AdmitsSmallColimits.{u} B :=
    admitsSmallColimits_lift (B := printedPresheaves A) (fun d ↦ exists_colimitDiagram_functorSpaces d)
  have hSmallCont : IsSmallKappaContinuous.{max (u+1) w,u,u} G τ :=
    ⟨⟨inferInstance, hτ, fun _ d ↦ hX d⟩, inferInstance, hCont⟩
  have hLgen (a : (ambientSource.{u,w} A) _⦋0⦌) :
      IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const ((j ≫ L).app (op ⦋0⦌) a)) τ := by
    have hs : IsKappaCompactObject.{max (u+1) w,u,u} τ (j.app (op ⦋0⦌) a) :=
      (isKappaCompactObject_iff τ _).2
        ⟨⟨inferInstance, hτ, fun _ d ↦ hB d⟩, isSmallKappaCompact_ambientYonedaVertex a τ⟩
    have hi := IsQuasicategoryLeftAdjoint.isKappaCompactObject_image.{max (u+1) w,u,u}
      (F := L) (G := G) hAdj hSmallCont hs
    change IsSmallKappaCompact.{max (u+1) w,u,u}
      (SSet.const (L.app (op ⦋0⦌) (j.app (op ⦋0⦌) a))) τ
    exact ((isKappaCompactObject_iff τ (L.app (op ⦋0⦌) (j.app (op ⦋0⦌) a))).1 hi).2
  have hL : ∀ {K : SSet.{max (u+1) w}} (c : simplicialRightCone K ⟶ B),
      IsColimitDiagram c → IsColimitDiagram (c ≫ L) := fun c hc ↦ hAdj.isColimitDiagram_comp c hc
  have hLocal := essentiallySmall_of_fullyFaithful_to_presheaves G hG
  have hXτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} X τ :=
    fun _ d ↦ hX d
  obtain ⟨I, V, hV, hAll⟩ := exists_small_compactPrintedPresheaf_representatives A hτ
  let S := Set.range (fun i : I ↦ L.app (op ⦋0⦌) (ULift.up (V i)))
  let P : ObjectProperty X.HomotopyCategory := fun z ↦ HomotopyCategory.objEquiv z ∈ S
  have hSmall : IsEssentiallySmallQuasicategory.{u} (fullSubcategory X P).toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall X).1 hLocal S (small_range _)
  have hCompact (x : (fullSubcategory X P).toSSet _⦋0⦌) :
      IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const x.val) τ := by
    obtain ⟨i, hi⟩ := (mem_fullSubcategory_obj_zero P _).1 x.property
    change L.app (op ⦋0⦌) (ULift.up (V i)) = x.val at hi
    rw [← hi]
    exact compactImages_of_presheafExtension hτ hXτ (fun q hq ↦ hL q hq) hLgen (hV i)
  apply accessible_of_essentiallySmall_compact_generator hτ hXτ P hSmall hCompact
  intro M hreplete hclosed hbase x
  obtain ⟨T, hT⟩ := ULift.up_surjective (G.app (op ⦋0⦌) x)
  have hTiso : Nonempty (HomotopyCategory.mk (L.app (op ⦋0⦌) (ULift.up T)) ≅ HomotopyCategory.mk x) := by
    rw [hT]
    exact localizationCounitVertexIso hAdj hG x
  apply hreplete hTiso
  obtain ⟨E, d, hsmallN, hN, _, hc, hx, hbaseD, _⟩ := exists_printedCompactPresheaf_presentation A T hτ
  let F := smallSimplicialSubsetDiagram (printedYonedaDensityIndex A T) τ
  let N := nerve (SmallSimplicialSubsets (printedYonedaDensityIndex A T) τ)
  let c : simplicialRightCone N ⟶ printedPresheaves A :=
    simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ E
  let : FunctorToTypes.Small.{u} N := hsmallN
  let : FunctorToTypes.Small.{u} (lift.{u+1,w}.obj N) := IndAmbient.small_lift N
  let q := liftCone.{u+1,w} c ≫ L
  have hN' : IsKappaFiltered (lift.{u+1,w}.obj N) τ :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff _ _).2
        ((isKappaFiltered_iff_shared _ _).1 hN))
  have hApex : colimitConeApex q = L.app (op ⦋0⦌) (ULift.up T) := by
    have hx' : colimitConeApex c = T :=
      (congrArg SSet.yonedaEquiv hx).trans (SSet.yonedaEquiv_const T)
    rw [colimitConeApex_comp, colimitConeApex_lift, hx']
  rw [← hApex]
  apply hclosed hN' q (hL _ ((isColimitDiagram_liftCone_iff c).2 hc))
  intro a
  obtain ⟨a, rfl⟩ := ULift.up_surjective a
  have hdiagram : simplicialRightConeDiagram.app (lift.{u+1,w}.obj N) ≫ q =
      lift.{u+1,w}.map (d ≫ (printedCompactPresheaves A τ).ι) ≫ L := by
    change simplicialRightConeDiagram.app _ ≫ liftCone.{u+1,w} c ≫ L = _
    rw [← Category.assoc, liftCone_diagram, hbaseD]
  rw [hdiagram]
  let z := d.app (op ⦋0⦌) a
  obtain ⟨i, ⟨iso⟩⟩ := hAll z.val ((mem_printedCompactPresheaves_vertex A τ _).1 z.property)
  let y : (fullSubcategory X P).toSSet _⦋0⦌ :=
    ⟨L.app (op ⦋0⦌) (ULift.up (V i)), (mem_fullSubcategory_obj_zero P _).2 ⟨i, rfl⟩⟩
  have hi := (liftHomotopyCategory.{u,w} (printedPresheaves A) ⋙ mapHomotopyCategory L).mapIso iso
  exact hreplete ⟨hi⟩ (hbase y)

/-! Finite colimit cones and exactness under universe lift. -/

set_option backward.isDefEq.respectTransparency false in
private theorem admitsFiniteColimits_transport {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (hA : AdmitsFiniteColimits A) {f : A ⟶ B} (hf : categoricalEquivalences f) : AdmitsFiniteColimits B := by
  obtain ⟨g, hg, hfg, _⟩ := categoricalEquivalences.exists_inverse_adjunctions hf
  let hLoc : IsLocalizationFunctor f := ⟨g, hfg, categoricalEquivalences.fullyFaithful hg⟩
  apply (admitsFiniteColimits_iff_exists_isInfinityColimit B).2
  intro K inst d
  obtain ⟨c, hBase, hc⟩ := hLoc.hasColimitsOfShape (fun p ↦ by
    obtain ⟨v, hv⟩ := (admitsFiniteColimits_iff_exists_isInfinityColimit A).1 hA K p
    exact ⟨(simplicialUndercategoryVertexEquiv p v).val, (simplicialUndercategoryVertexEquiv p v).property,
      (isInfinityColimit_iff_isColimitDiagram _ _).1 hv⟩) d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hBase⟩, ?_⟩
  apply (isInfinityColimit_iff_isColimitDiagram _ _).2
  simpa only [Equiv.apply_symm_apply] using hc

set_option backward.isDefEq.respectTransparency false in
private theorem admitsFiniteColimits_of_lift {X : SSet.{u}} (hX : AdmitsFiniteColimits (lift.{u,w}.obj X)) :
    AdmitsFiniteColimits X := by
  let U := lift.{u,w}
  apply (admitsFiniteColimits_iff_exists_isInfinityColimit _).2
  intro K inst d
  let : (U.obj K).Finite := ⟨Finite.of_equiv K.N (uliftNonDegenerateEquiv.{u,w} K).symm⟩
  obtain ⟨v, hv⟩ := (admitsFiniteColimits_iff_exists_isInfinityColimit _).1 hX (U.obj K) (U.map d)
  let c := simplicialUndercategoryVertexEquiv (U.map d) v
  let q := descendCone.{u,w} c.val
  have hq : liftCone.{u,w} q = c.val := liftCone_descendCone c.val
  have hBase : simplicialRightConeDiagram.app K ≫ q = d := by
    apply (fullyFaithfulSSetULift.{u,w}).map_injective
    change U.map _ = U.map d
    rw [← liftCone_diagram, hq]
    exact c.property
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hBase⟩, ?_⟩
  apply (isInfinityColimit_iff_isColimitDiagram _ _).2
  rw [Equiv.apply_symm_apply]
  exact (isColimitDiagram_liftCone_iff q).1 (hq.symm ▸ (isInfinityColimit_iff_isColimitDiagram _ _).1 hv)

set_option backward.isDefEq.respectTransparency false in
private theorem admitsFiniteColimits_lift {X : SSet.{u}} (hX : AdmitsFiniteColimits X) :
    AdmitsFiniteColimits (lift.{u,w}.obj X) := by
  let U := lift.{u,w}
  let ff := fullyFaithfulSSetULift.{u,w}
  apply (admitsFiniteColimits_iff_exists_isInfinityColimit _).2
  intro K _ d
  let : FunctorToTypes.Small.{u} K := fun n ↦ Small.mk' ((Finite.equivFin (K.obj n)).trans Equiv.ulift.{u}.symm)
  let J : SSet.{u} := FunctorToTypes.shrink.{u} K
  let i := shrinkLiftIso.{u,w} K
  let : (U.obj J).Finite := SSet.finite_of_iso i.symm
  let : J.Finite := ⟨Finite.of_equiv ((U.obj J).N) (uliftNonDegenerateEquiv.{u,w} J)⟩
  let D := ff.preimage (i.hom ≫ d)
  have hD : U.map D = i.hom ≫ d := ff.map_preimage _
  obtain ⟨v, hv⟩ := (admitsFiniteColimits_iff_exists_isInfinityColimit X).1 hX J D
  let c := simplicialUndercategoryVertexEquiv D v
  have hc : IsColimitDiagram c.val := (isInfinityColimit_iff_isColimitDiagram _ _).1 hv
  let c' := liftCone.{u,w} c.val
  have hc' : IsColimitDiagram c' := (isColimitDiagram_liftCone_iff c.val).2 hc
  let j := simplicialRightConeFunctor.map i.inv
  let q := j ≫ c'
  have hq : simplicialRightConeDiagram.app K ≫ q = d := by
    change simplicialRightConeDiagram.app K ≫ (simplicialRightConeFunctor.map i.inv ≫ c') = d
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality i.inv, Category.assoc, liftCone_diagram]
    change i.inv ≫ U.map (simplicialRightConeDiagram.app J ≫ c.val) = d
    have hBase : simplicialRightConeDiagram.app J ≫ c.val = D := c.property
    rw [hBase, hD, Iso.inv_hom_id_assoc]
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
  apply (isInfinityColimit_iff_isColimitDiagram _ _).2
  rw [Equiv.apply_symm_apply]
  exact (isColimitDiagram_iff_of_iso i.symm c').1 hc'

set_option backward.isDefEq.respectTransparency false in
private theorem isRightExact_lift {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (hX : AdmitsFiniteColimits X) {f : X ⟶ Y} (hf : IsRightExact f) : IsRightExact (lift.{u,w}.map f) := by
  let U := lift.{u,w}
  let : (U.obj X).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (U.obj Y).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  apply (isRightExact_iff_preservesFiniteColimits
    (kappaClosed_aleph0_of_admitsFiniteColimits (admitsFiniteColimits_lift.{u,w} hX)) _).2
  intro K hK c hc
  let : K.Finite := hK
  let : FunctorToTypes.Small.{u} K := fun n ↦ Small.mk' ((Finite.equivFin (K.obj n)).trans Equiv.ulift.{u}.symm)
  let J : SSet.{u} := FunctorToTypes.shrink.{u} K
  let e := shrinkLiftIso.{u,w} K
  let : (U.obj J).Finite := SSet.finite_of_iso e.symm
  let : J.Finite := ⟨Finite.of_equiv ((U.obj J).N) (uliftNonDegenerateEquiv.{u,w} J)⟩
  let r := simplicialRightConeFunctor.map e.hom ≫ c
  let q := descendCone.{u,w} r
  have hLift : liftCone.{u,w} q = r := liftCone_descendCone r
  have hr := (isColimitDiagram_iff_of_iso e c).1 hc
  have hq := (isColimitDiagram_liftCone_iff q).1 (hLift.symm ▸ hr)
  have hPost := (isRightExact_iff_preservesFiniteColimits (kappaClosed_aleph0_of_admitsFiniteColimits hX) f).1
    hf (K := J) (inferInstance : J.Finite) hq
  have h := (isColimitDiagram_liftCone_iff (q ≫ f)).2 hPost
  have hEq : liftCone.{u,w} (q ≫ f) = simplicialRightConeFunctor.map e.hom ≫ (c ≫ U.map f) := by
    calc
      _ = liftCone.{u,w} q ≫ U.map f := by simp only [U, liftCone, Functor.map_comp, Category.assoc]
      _ = _ := by rw [hLift, Category.assoc]
  exact (isColimitDiagram_iff_of_iso e (c ≫ U.map f)).2 (hEq ▸ h)

private theorem isLeftExact_lift {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (hX : AdmitsFiniteColimits X.op) {f : X ⟶ Y} (hf : IsLeftExact f) : IsLeftExact (lift.{u,w}.map f) := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  apply (isKappaLeftExact_iff_op (lift.{u,w}.map f) Cardinal.aleph0).2
  exact isRightExact_lift hX ((isKappaLeftExact_iff_op f Cardinal.aleph0).1 hf)

/-! The small model of the actual compact full subcategory. -/

private theorem compactFullSubcategories_eq {D : SSet.{u+1}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    smallKappaCompactObjects.{u+1,u,u} D κ = kappaCompactFullSubcategory.{u+1,u,u} D κ := by
  apply congrArg (fullSubcategory D)
  funext x
  let a := SSet.HomotopyCategory.objEquiv x
  exact propext ⟨fun h ↦ (isKappaCompactObject_iff κ a).2 ⟨⟨inferInstance, hκ, fun _ d ↦ hD d⟩, h⟩,
    fun h ↦ ((isKappaCompactObject_iff κ a).1 h).2⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_comp_of_same_limit
    {K B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory] (d : K ⟶ B)
    {q r : simplicialLeftCone K ⟶ B}
    (hq : simplicialLeftConeDiagram.app K ≫ q = d) (hr : simplicialLeftConeDiagram.app K ≫ r = d)
    (hqL : IsLimitDiagram q) (hrL : IsLimitDiagram r)
    (i : B ⟶ C) (hqi : IsLimitDiagram (q ≫ i)) : IsLimitDiagram (r ≫ i) := by
  let : B.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  have hBase (c : simplicialLeftCone K ⟶ B) (hc : simplicialLeftConeDiagram.app K ≫ c = d) :
      simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c = opFunctor.map d := by
    unfold oppositeLimitConeDiagram
    rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, ← Functor.map_comp, hc]
  have hPost (c : simplicialLeftCone K ⟶ B) :
      oppositeLimitConeDiagram (c ≫ i) = oppositeLimitConeDiagram c ≫ opFunctor.map i := by
    simp only [oppositeLimitConeDiagram, Functor.map_comp, Category.assoc]
  have hqL' := (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hqL
  have hrL' := (isLimitDiagram_iff_isColimitDiagram_opposite r).1 hrL
  have hqi' := (isLimitDiagram_iff_isColimitDiagram_opposite (q ≫ i)).1 hqi
  rw [hPost] at hqi'
  apply (isLimitDiagram_iff_isColimitDiagram_opposite (r ≫ i)).2
  rw [hPost]
  exact isColimitDiagram_comp_of_same_colimit _ (hBase q hq) (hBase r hr) hqL' hrL' _ hqi'

set_option backward.isDefEq.respectTransparency false in
private theorem finiteLimits_tauCompactOfInd
    {A : SSet.{u}} [A.Quasicategory] {κ τ : Cardinal.{u}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hSharp : HasSharpCardinalBound κ τ)
    (hKappaModel : HasSmallModel ((kappaCompactFullSubcategory.{u+1,u,u} (indObjects A κ).toSSet κ).toSSet) τ)
    (hDLimits : AdmitsFiniteColimits (indObjects A κ).toSSet.op) :
    let D := (indObjects A κ).toSSet
    let Q := kappaCompactFullSubcategory.{u+1,u,u} D τ
    AdmitsFiniteColimits Q.toSSet.op ∧ IsLeftExact Q.ι := by
  let D := (indObjects A κ).toSSet
  let Q := kappaCompactFullSubcategory.{u+1,u,u} D τ
  let i := Q.ι
  let : Q.toSSet.Quasicategory := fullSubcategory_quasicategory _
  have hId : SimplicialMap.IsCategoricalEquivalence (𝟙 D) :=
    .of_categoricalEquivalences _ (SSet.categoricalEquivalences.id_mem _)
  have hLift {K : SSet.{u+1}} [K.Finite] (d : K ⟶ Q.toSSet) :
      ∃ q : simplicialLeftCone K ⟶ Q.toSSet, simplicialLeftConeDiagram.app K ≫ q = d ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ i) := by
    obtain ⟨v, hv⟩ := (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hDLimits) K (d ≫ i)
    let c := simplicialOvercategoryVertexEquiv (d ≫ i) v
    have hcBase : simplicialLeftConeDiagram.app K ≫ c.val = d ≫ i := c.property
    have hc := (isInfinityLimit_iff_isLimitDiagram _ _).1 hv
    let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
    have hK : IsKappaSmall K κ := hasCardinalLT_of_finite K.N κ (Fact.out : κ.IsRegular).aleph0_le
    have hd (x : K _⦋0⦌) : IsKappaCompactObject.{u+1,u,u} τ
        ((simplicialLeftConeDiagram.app K ≫ c.val).app (op ⦋0⦌) x) := by
      rw [hcBase]
      exact (mem_fullSubcategory_obj_zero _ _).1 (d.app (op ⦋0⦌) x).property
    obtain ⟨q, hqi, hq⟩ := exists_limitCone_in_tauCompactFullSubcategory hτ hSharp (𝟙 D) hId
      hKappaModel (K := K) hK c.val hc hd
    have hqBase : simplicialLeftConeDiagram.app K ≫ q = d := by
      apply (cancel_mono i).1
      rw [Category.assoc, hqi]
      exact hcBase
    exact ⟨q, hqBase, hq, hqi.symm ▸ hc⟩
  have hQ : AdmitsFiniteColimits Q.toSSet.op := by
    apply admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
    intro K inst d
    obtain ⟨q, hqBase, hq, _⟩ := hLift d
    refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hqBase⟩, ?_⟩
    apply (isInfinityLimit_iff_isLimitDiagram _ _).2
    simpa only [Equiv.apply_symm_apply] using hq
  refine ⟨hQ, (isLeftExact_iff_preservesFiniteLimitDiagrams hQ i).2 ?_⟩
  intro K inst c hc
  let d : K ⟶ Q.toSSet := simplicialLeftConeDiagram.app K ≫ c
  obtain ⟨q, hqBase, hq, hqi⟩ := hLift (K := K) d
  exact isLimitDiagram_comp_of_same_limit d hqBase rfl hq hc i hqi

set_option backward.isDefEq.respectTransparency false in
private theorem compactModel_indPresentation
    {D : SSet.{u+1}} [D.Quasicategory] {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hAcc : IsKappaAccessibleQuasicategoryInAmbient.{u,u,u+1} D τ)
    {B : SSet.{u}} [B.Quasicategory]
    {g : ambientSource.{u,u+1} B ⟶ (smallKappaCompactObjects.{u+1,u,u} D τ).toSSet}
    (hg : categoricalEquivalences g) :
    ∃ (F : ambientInd.{u,u,u+1} B τ ⟶ D)
      (q : ambientSource.{u,u+1} B ⟶ (smallKappaCompactObjects.{u+1,u,u} D τ).toSSet),
      categoricalEquivalences F ∧ categoricalEquivalences q ∧
      ambientYoneda.{u,u,u+1} (A := B) hτ ≫ F = q ≫ (smallKappaCompactObjects.{u+1,u,u} D τ).ι := by
  obtain ⟨hD, _, hGen⟩ := accessible_compactObjects_generate hτ hAcc
  let Q := smallKappaCompactObjects.{u+1,u,u} D τ
  let : Q.toSSet.Quasicategory := fullSubcategory_quasicategory _
  let : (ambientInd.{u,u,u+1} B τ).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let j := IndAmbient.ambientToRepresentables.{u,u,u+1} (A := B) hτ
  let : (ambientSource.{u,u+1} B).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff B).2 inferInstance)
  have hj := IndAmbient.categoricalEquivalences_ambientToRepresentables.{u,u,u+1} (A := B) hτ
  obtain ⟨k, hjk, hkj⟩ := (categoricalEquivalences_iff_exists_inverse j).1 hj
  have hk := (categoricalEquivalences_iff_exists_inverse k).2 ⟨j, hkj, hjk⟩
  let q := j ≫ k ≫ g
  have hq : categoricalEquivalences q := categoricalEquivalences.comp_mem _ _ hj
    (categoricalEquivalences.comp_mem _ _ hk hg)
  obtain ⟨F, hF, hKan⟩ := IndAmbient.exists_isPointwiseLeftKan.{u,u,u+1} (D := D) hτ hD (k ≫ g ≫ Q.ι)
  have hCont : PreservesSmallKappaFilteredColimits.{u+1,u,u} F τ :=
    IndAmbient.preservesColimits_of_isPointwiseLeftKan.{u,u,u+1} (D := D) (f := F) hτ hKan
  have hRes : ambientYoneda hτ ≫ F = q ≫ Q.ι := by
    rw [← IndAmbient.ambientToRepresentables_inclusion, Category.assoc, hF]
    simp only [q, Category.assoc]
    rfl
  refine ⟨F, q, ?_, hq, hRes⟩
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  apply (IndAmbient.printedInd_equivalenceCriterion_in_ambient hτ F hD hCont).2.2
  dsimp only
  rw [hRes]
  refine ⟨SimplicialMap.IsFullyFaithful.comp_of_quasicategories (categoricalEquivalences.fullyFaithful hq)
    (isFullyFaithful_fullSubcategory_ι _), fun x ↦ ?_, generates_comp_of_categoricalEquivalences hq hGen⟩
  exact (isSmallKappaCompact_const_iff_isKappaCompactVertex _ τ).1
    ((mem_fullSubcategory_obj_zero _ _).1 (q.app (op ⦋0⦌) x).property)

set_option backward.isDefEq.respectTransparency false in
private theorem select_nativeFiniteLimitIndSite
    {A : SSet.{u}} [A.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} (indObjects A κ).toSSet) (μ : Cardinal.{u}) :
    AdmitsFiniteColimits (indObjects A κ).toSSet.op ∧
    ∃ (τ : Cardinal.{u}) (_ : τ.IsRegular), Cardinal.aleph0 < τ ∧ μ < τ ∧
      ∃ (B : SSet.{u}) (_ : B.Quasicategory),
      AdmitsFiniteColimits B.op ∧
      ∃ (F : ambientInd.{u,u,u+1} B τ ⟶ (indObjects A κ).toSSet)
        (i : ambientSource.{u,u+1} B ⟶ (indObjects A κ).toSSet),
        categoricalEquivalences F ∧ IsLeftExact i ∧
        (∀ x : (indObjects A κ).toSSet _⦋0⦌, IsKappaCompactObject.{u+1,u,u} τ x →
          ∃ y : (ambientSource.{u,u+1} B) _⦋0⦌,
            Nonempty (HomotopyCategory.mk (i.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk x)) ∧
        ∃ hτ : τ.IsRegular, ambientYoneda.{u,u,u+1} (A := B) hτ ≫ F = i := by
  let D := (indObjects A κ).toSSet
  let I : ambientInd.{u,u,u+1} A κ ≅ D := uliftFunctorSelfIso _
  have hI : categoricalEquivalences I.hom := categoricalEquivalences.of_isIso _
  have hAcc : IsKappaAccessibleQuasicategoryInAmbient.{u,u,u+1} D κ := ⟨A, inferInstance, I.hom, hI⟩
  obtain ⟨_, hSmall, _⟩ := accessible_compactObjects_generate hκ hAcc
  obtain ⟨S, hS, e, he⟩ := exists_ambientSmallModel.{u,u+1} hSmall
  let : S.Quasicategory := hS
  obtain ⟨τ, hτ, hUncountable, hκτ, hSτ, hSharp⟩ := exists_sharpRegularRank κ (max μ (Cardinal.mk S.N))
  let : Fact κ.IsRegular := ⟨hκ⟩
  let : Fact τ.IsRegular := ⟨hτ⟩
  have hSsmall : IsKappaSmall S τ := (hasCardinalLT_iff_cardinal_mk_lt _ _).2 ((le_max_right _ _).trans_lt hSτ)
  have hSsmall' : IsKappaSmall (ambientSource.{u,u+1} S) τ :=
    (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff _ τ).2
      ((LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff S τ).2 hSsmall)
  let : (ambientSource.{u,u+1} S).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff S).2 inferInstance)
  have hModel : HasSmallModel ((kappaCompactFullSubcategory.{u+1,u,u} D κ).toSSet) τ := by
    rw [← compactFullSubcategories_eq hD hκ]
    exact ⟨ambientSource.{u,u+1} S, e, inferInstance, hSsmall', .of_categoricalEquivalences _ he⟩
  obtain ⟨G₀, _, _, L, hAdj, hG, hCont⟩ := exists_accessiblePresheafReflector_of_indPresentation hκ hI hD
  let G := G₀ ≫ lift.{u+1,u+1}.map (indObjects A κ).ι
  have hDfinite := admitsFiniteLimits_of_nativeReflection (G := G) hAdj hG
  have hContτ : PreservesSmallKappaFilteredColimits.{u+1,u,u} G τ := fun hK c hc ↦
    hCont (IsKappaFiltered.of_le hK hκ hκτ.le) c hc
  have hAccτ := accessibility_at_reflection_rank (G := G) hAdj hG hD hτ hContτ
  obtain ⟨_, hSmallτ, _⟩ := accessible_compactObjects_generate hτ hAccτ
  obtain ⟨B, hB, eB, heB⟩ := exists_ambientSmallModel.{u,u+1} hSmallτ
  let : B.Quasicategory := hB
  let : (ambientSource.{u,u+1} B).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff B).2 hB)
  let Q := smallKappaCompactObjects.{u+1,u,u} D τ
  let : Q.toSSet.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨F, q, hF, hq, hRes⟩ := compactModel_indPresentation hτ hAccτ heB
  have hQ : AdmitsFiniteColimits Q.toSSet.op ∧ IsLeftExact Q.ι := by
    change AdmitsFiniteColimits (smallKappaCompactObjects.{u+1,u,u} D τ).toSSet.op ∧
      IsLeftExact (smallKappaCompactObjects.{u+1,u,u} D τ).ι
    rw [compactFullSubcategories_eq hD hτ]
    exact finiteLimits_tauCompactOfInd hUncountable hSharp hModel hDfinite
  obtain ⟨r, hr, _, _⟩ := categoricalEquivalences.exists_inverse_adjunctions hq
  let : Q.toSSet.op.Quasicategory := quasicategory_op
  let : (ambientSource.{u,u+1} B).op.Quasicategory := quasicategory_op
  have hSource : AdmitsFiniteColimits (ambientSource.{u,u+1} B).op :=
    admitsFiniteColimits_transport hQ.1 ((SSet.categoricalEquivalences_op_iff r).2 hr)
  have hBfinite' : AdmitsFiniteColimits ((lift.{u,u+1}.obj B).op) :=
    admitsFiniteColimits_of_lift.{u+1,u+1} hSource
  have hBfinite : AdmitsFiniteColimits B.op := admitsFiniteColimits_of_lift.{u,u+1} hBfinite'
  have hqExact : IsLeftExact q := by
    apply (isLeftExact_iff_preservesFiniteLimitDiagrams hSource q).2
    intro _ _ c hc
    exact (isLimitDiagram_comp_iff_of_categoricalEquivalences hq c).2 hc
  have hCover (x : D _⦋0⦌) (hx : IsKappaCompactObject.{u+1,u,u} τ x) :
      ∃ y : (ambientSource.{u,u+1} B) _⦋0⦌,
        Nonempty (HomotopyCategory.mk ((q ≫ Q.ι).app (op ⦋0⦌) y) ≅ HomotopyCategory.mk x) := by
    let xQ : Q.toSSet _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero _ _).2
      ((isKappaCompactObject_iff τ x).1 hx).2⟩
    let hSurj : (mapHomotopyCategory q).EssSurj :=
      ((SimplicialMap.isGeometricEquivalence_iff q).1 (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hq)).2
    obtain ⟨y, ⟨e⟩⟩ := (essImage_vertex q xQ).1
      (hSurj.mem_essImage (HomotopyCategory.mk xQ))
    exact ⟨y, ⟨(mapHomotopyCategory Q.ι).mapIso e⟩⟩
  exact ⟨hDfinite, τ, hτ, hUncountable, (le_max_left _ _).trans_lt hSτ,
    B, hB, hBfinite, F, q ≫ Q.ι, hF, hqExact.comp hQ.2, hCover, hτ, hRes⟩

/-! The literal comparison with the original Yoneda map. -/

set_option backward.isDefEq.respectTransparency false in
private theorem isLeftExact_of_categoricalEquivalence {X Y : SSet.{b}} [X.Quasicategory] [Y.Quasicategory]
    (hX : AdmitsFiniteColimits X.op) {f : X ⟶ Y} (hf : categoricalEquivalences f) : IsLeftExact f := by
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams hX f).2
  intro _ _ c hc
  exact (isLimitDiagram_comp_iff_of_categoricalEquivalences hf c).2 hc

set_option backward.isDefEq.respectTransparency false in
private theorem isLeftExact_of_areHomotopic {X Y : SSet.{b}} [X.Quasicategory] [Y.Quasicategory]
    (hX : AdmitsFiniteColimits X.op) {f g : X ⟶ Y} (h : AreHomotopic f g) (hf : IsLeftExact f) :
    IsLeftExact g := by
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams hX g).2
  intro K inst c hc
  exact (isLimitDiagram_iff_of_areHomotopic (h.comp_left c)).1
    ((isLeftExact_iff_preservesFiniteLimitDiagrams hX f).1 hf K c hc)

set_option backward.isDefEq.respectTransparency false in
private theorem restrict_presheafReflector_to_indYoneda
    {B : SSet.{u}} [B.Quasicategory] {X : SSet.{max (u+1) w}} [X.Quasicategory] {τ : Cardinal.{u}}
    (hτ : τ.IsRegular) {F : ambientInd.{u,u,w} B τ ⟶ X} (hF : categoricalEquivalences F)
    {g : X ⟶ ambientInd.{u,u,w} B τ} (hg : categoricalEquivalences g) (hFg : IsQuasicategoryLeftAdjoint F g)
    {L : PresheafAmbient.presheaves.{u,w} B ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L (g ≫ lift.{u+1,w}.map (indObjects B τ).ι))
    (hG : SimplicialMap.IsFullyFaithful (g ≫ lift.{u+1,w}.map (indObjects B τ).ι)) :
    AreHomotopic (PresheafAmbient.yoneda.{u,w} B ≫ L) (ambientYoneda hτ ≫ F) := by
  let I := ambientInd.{u,u,w} B τ
  let j := ambientYoneda.{u,u,w} (A := B) hτ
  let i := lift.{u+1,w}.map (indObjects B τ).ι
  let G := g ≫ i
  let : I.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (printedPresheaves B).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u,w} B).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hYoneda : j ≫ i = PresheafAmbient.yoneda.{u,w} B := by
    change lift.{u+1,w}.map (printedIndYoneda B hτ) ≫ lift.{u+1,w}.map (indObjects B τ).ι = _
    rw [← Functor.map_comp, printedIndYoneda_ι]
  have hGF := counitAreHomotopic hFg (categoricalEquivalences.fullyFaithful hg)
  have hFG : AreHomotopic (F ≫ g) (𝟙 I) := by
    apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    apply ((SSet.categoricalEquivalences_iff_postcomposition F).1 hF I).injective
    rw [SSet.post_functionSpaceIsoClass, SSet.post_functionSpaceIsoClass, Category.id_comp, Category.assoc]
    simpa only [Category.comp_id] using (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hGF.comp_left F)
  have hLeft : AreHomotopic ((F ≫ g) ≫ (i ≫ L)) (i ≫ L) := by
    have hId : (𝟙 I) ≫ (i ≫ L) = i ≫ L := Category.id_comp _
    exact hId ▸ hFG.comp_right (i ≫ L)
  have hRight : AreHomotopic ((F ≫ g) ≫ (i ≫ L)) F := by
    simpa only [G, Category.assoc, Category.comp_id] using (counitAreHomotopic hAdj hG).comp_left F
  have hCore : AreHomotopic (i ≫ L) F := hLeft.symm.trans hRight
  rw [← hYoneda, Category.assoc]
  exact hCore.comp_left j

set_option backward.isDefEq.respectTransparency false in
/-- A presentable original quasicategory has a finite-limit compact site at
an uncountable regular rank above the supplied cardinal. The Ind equivalence,
presheaf reflector, and its coherent comparison on the literal Yoneda
restriction all use this same site and rank. The site embeds fully faithfully,
and its corestriction to the entire original full subcategory of compact
objects at that same rank is a categorical equivalence. -/
public theorem exists_finiteSiteReflection_withCompactModel_above
    {X : SSet.{max (u+1) w}} [X.Quasicategory] (hX : IsIndPresentableQuasicategory.{u,w} X) (μ : Cardinal.{u}) :
    ∃ (τ : Cardinal.{u}) (hτ : τ.IsRegular), Cardinal.aleph0 < τ ∧ μ < τ ∧
      ∃ (B : SSet.{u}) (_ : B.Quasicategory),
      AdmitsFiniteColimits B.op ∧
      ∃ (F : ambientInd.{u,u,w} B τ ⟶ X) (_ : categoricalEquivalences F)
        (i : ambientSource.{u,w} B ⟶ X),
        ambientYoneda.{u,u,w} hτ ≫ F = i ∧ IsLeftExact i ∧ SimplicialMap.IsFullyFaithful i ∧
        (∀ x : X _⦋0⦌, IsKappaCompactObject.{max (u+1) w,u,u} τ x →
          ∃ y : (ambientSource.{u,w} B) _⦋0⦌,
            Nonempty (HomotopyCategory.mk (i.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk x)) ∧
        AdmitsFiniteColimits (ambientSource.{u,w} B).op ∧
        (∃ q : ambientSource.{u,w} B ⟶ (kappaCompactFullSubcategory.{max (u+1) w,u,u} X τ).toSSet,
          categoricalEquivalences q ∧ q ≫ (kappaCompactFullSubcategory.{max (u+1) w,u,u} X τ).ι = i) ∧
        ∃ (g : X ⟶ ambientInd.{u,u,w} B τ) (L : PresheafAmbient.presheaves.{u,w} B ⟶ X),
          let G := g ≫ lift.{u+1,w}.map (indObjects B τ).ι
          IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
            PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} G τ ∧
            AreHomotopic (PresheafAmbient.yoneda.{u,w} B ≫ L) i ∧
            IsLeftExact (PresheafAmbient.yoneda.{u,w} B ≫ L) := by
  obtain ⟨⟨κ, hκ, A, hA, f, hf⟩, hCol⟩ := hX
  let : A.Quasicategory := hA
  let D := (indObjects A κ).toSSet
  let W := lift.{u+1,w}
  let : (W.obj D).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hD : PresheafAmbient.AdmitsSmallColimits.{u} D :=
    nativeInd_admitsSmallColimits_of_presentation hf hCol
  obtain ⟨hDfinite, τ, _, hUncountable, hμτ, B, hB, hBfinite, F, i, hF, hi, hCover, hτ, hFi⟩ :=
    select_nativeFiniteLimitIndSite hκ hD μ
  let : B.Quasicategory := hB
  let N := (indObjects B τ).toSSet
  let S := (SSet.uliftFunctor.{u+1,u}).obj B
  let eN : N ≅ ambientInd.{u,u,u+1} B τ := (uliftFunctorSelfIso N).symm
  let eS : S ≅ ambientSource.{u,u+1} B := (uliftFunctorSelfIso S).symm
  let j := printedIndYoneda B hτ
  let F' := W.map (eN.hom ≫ F) ≫ f
  let i' := W.map (eS.hom ≫ i) ≫ f
  have hF' : categoricalEquivalences F' := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eN.hom) hF)) hf
  have hSquare : j ≫ eN.hom = eS.hom ≫ ambientYoneda.{u,u,u+1} hτ := by
    ext d x
    rfl
  have hWideRestriction : ambientYoneda.{u,u,w} hτ ≫ F' = i' := by
    change W.map j ≫ (W.map (eN.hom ≫ F) ≫ f) = W.map (eS.hom ≫ i) ≫ f
    have hEq : j ≫ (eN.hom ≫ F) = eS.hom ≫ i := by rw [← Category.assoc, hSquare, Category.assoc, hFi]
    rw [← Category.assoc, ← Functor.map_comp, hEq]
  let : S.Quasicategory := (quasicategory_ulift_iff _).2 hB
  let : (ambientSource.{u,u+1} B).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (ambientSource.{u,w} B).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hSfinite : AdmitsFiniteColimits S.op := admitsFiniteColimits_lift.{u,u+1} hBfinite
  have hWideFinite : AdmitsFiniteColimits (ambientSource.{u,w} B).op :=
    admitsFiniteColimits_lift.{u+1,w} hSfinite
  have hWideD : AdmitsFiniteColimits (W.obj D).op := admitsFiniteColimits_lift.{u+1,w} hDfinite
  have hWideExact : IsLeftExact i' :=
    (isLeftExact_lift hSfinite ((isLeftExact_of_categoricalEquivalence hSfinite
      (categoricalEquivalences.of_isIso eS.hom)).comp hi)).comp
      (isLeftExact_of_categoricalEquivalence hWideD hf)
  let : (ambientInd.{u,u,w} B τ).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hiFull : SimplicialMap.IsFullyFaithful i' := hWideRestriction ▸
    SimplicialMap.IsFullyFaithful.comp_of_quasicategories (IndAmbient.ambientYoneda_fullyFaithful hτ)
      (categoricalEquivalences.fullyFaithful hF')
  have hWideCover (x : X _⦋0⦌) (hx : IsKappaCompactObject.{max (u+1) w,u,u} τ x) :
      ∃ y : (ambientSource.{u,w} B) _⦋0⦌,
        Nonempty (HomotopyCategory.mk (i'.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk x) := by
    let hf' : SimplicialMap.IsCategoricalEquivalence f := .of_categoricalEquivalences _ hf
    let hSurj : (mapHomotopyCategory f).EssSurj := ((SimplicialMap.isGeometricEquivalence_iff f).1 hf').2
    obtain ⟨⟨z⟩, ⟨e⟩⟩ := (essImage_vertex f x).1 (hSurj.mem_essImage (HomotopyCategory.mk x))
    have hzImage : IsKappaCompactObject.{max (u+1) w,u,u} τ (f.app (op ⦋0⦌) (ULift.up z)) :=
      (isKappaCompactObject_iff τ _).2 ⟨hx.1,
        isSmallKappaCompact_of_retract (Retract.ofIso e) ((isKappaCompactObject_iff τ x).1 hx).2⟩
    have hWideCol : PresheafAmbient.AdmitsSmallColimits.{u} (W.obj D) := admitsSmallColimits_lift hD
    have hzWide := TauCompactSmallLimits.isKappaCompactObject_of_map_of_categoricalEquivalence hf'
      (⟨inferInstance, hτ, fun _ d ↦ hWideCol d⟩ : HasSmallKappaFilteredColimits.{max (u+1) w,u,u} (W.obj D) τ)
      hzImage
    have hz : IsKappaCompactVertex.{u,u,u+1} τ z := (IndAmbient.isKappaCompactVertex_lift_iff τ z).1
      ((isSmallKappaCompact_const_iff_isKappaCompactVertex _ τ).1 ((isKappaCompactObject_iff τ _).1 hzWide).2)
    have hzNative : IsKappaCompactObject.{u+1,u,u} τ z :=
      (isKappaCompactObject_iff τ z).2 ⟨⟨inferInstance, hτ, fun _ d ↦ hD d⟩,
        (isSmallKappaCompact_const_iff_isKappaCompactVertex z τ).2 hz⟩
    obtain ⟨y, ⟨ey⟩⟩ := hCover z hzNative
    have hey : eS.hom.app (op ⦋0⦌) (eS.inv.app (op ⦋0⦌) y) = y := by
      change (eS.inv ≫ eS.hom).app (op ⦋0⦌) y = y
      rw [Iso.inv_hom_id]
      rfl
    refine ⟨ULift.up (eS.inv.app (op ⦋0⦌) y), ⟨?_⟩⟩
    change HomotopyCategory.mk (f.app (op ⦋0⦌) (ULift.up (i.app (op ⦋0⦌)
      (eS.hom.app (op ⦋0⦌) (eS.inv.app (op ⦋0⦌) y))))) ≅ HomotopyCategory.mk x
    rw [hey]
    exact (mapHomotopyCategory f).mapIso ((liftHomotopyCategory D).mapIso ey) ≪≫ e
  let I := ambientInd.{u,u,w} B τ
  let k := ambientYoneda.{u,u,w} (A := B) hτ
  let P : ObjectProperty X.HomotopyCategory := fun x ↦
    IsKappaCompactObject.{max (u+1) w,u,u} τ (HomotopyCategory.objEquiv x)
  let Q := fullSubcategory X P
  let : Q.toSSet.Quasicategory := fullSubcategory_quasicategory P
  have hICol : HasSmallKappaFilteredColimits.{max (u+1) w,u,u} I τ :=
    ⟨inferInstance, hτ, IndAmbient.ambientInd_admitsSmallKappaFilteredColimits B τ⟩
  have hK (y : (ambientSource.{u,w} B) _⦋0⦌) : IsKappaCompactObject.{max (u+1) w,u,u} τ (k.app (op ⦋0⦌) y) := by
    obtain ⟨⟨a⟩⟩ := y
    exact (isKappaCompactObject_iff τ _).2 ⟨hICol,
      (isSmallKappaCompact_const_iff_isKappaCompactVertex _ τ).2
        (IndAmbient.ambientIndYoneda_compactVertex hτ a)⟩
  have hICompact (y : (ambientSource.{u,w} B) _⦋0⦌) : IsKappaCompactObject.{max (u+1) w,u,u} τ (i'.app (op ⦋0⦌) y) := by
    rw [← hWideRestriction]
    exact TauCompactSmallLimits.isKappaCompactObject_map_of_categoricalEquivalence
      (.of_categoricalEquivalences _ hF') (hK y)
  let q := Subcomplex.lift i' (range_le_fullSubcategory_of_vertices P i' hICompact)
  have hq : q ≫ Q.ι = i' := Subcomplex.lift_ι _ _
  have hι : SimplicialMap.IsFullyFaithful Q.ι := isFullyFaithful_fullSubcategory_ι P
  have hqFull : SimplicialMap.IsFullyFaithful q := by
    apply (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory q).2
    intro x y
    have hComp := (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory (q ≫ Q.ι)).1
      (hq.symm ▸ hiFull) x y
    let : IsIso (homotopyHomMap Q.ι (x := q.app (op ⦋0⦌) x) (y := q.app (op ⦋0⦌) y) rfl rfl) :=
      (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory Q.ι).1 hι _ _
    change IsIso (homotopyHomMap (q ≫ Q.ι) (x := x) (y := y) rfl rfl) at hComp
    change IsIso (homotopyHomMap q (x := x) (y := y) rfl rfl)
    rw [← homotopyHomMap_comp q Q.ι _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl] at hComp
    exact IsIso.of_isIso_comp_right (homotopyHomMap q (x := x) (y := y) rfl rfl)
      (homotopyHomMap Q.ι (x := q.app (op ⦋0⦌) x) (y := q.app (op ⦋0⦌) y) rfl rfl)
  have hqSurj : (mapHomotopyCategory q).EssSurj := by
    constructor
    intro z
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    have hx : IsKappaCompactObject.{max (u+1) w,u,u} τ (Q.ι.app (op ⦋0⦌) x) :=
      (mem_fullSubcategory_obj_zero P _).1 x.property
    obtain ⟨a, ⟨e⟩⟩ := hWideCover _ hx
    obtain ⟨ff⟩ := hι.ordinary
    refine ⟨HomotopyCategory.mk a, ⟨ff.preimageIso ?_⟩⟩
    change HomotopyCategory.mk ((q ≫ Q.ι).app (op ⦋0⦌) a) ≅ HomotopyCategory.mk (Q.ι.app (op ⦋0⦌) x)
    rwa [hq]
  have hqCat : SimplicialMap.IsCategoricalEquivalence q :=
    (SimplicialMap.isGeometricEquivalence_iff q).2 ⟨hqFull, hqSurj⟩
  obtain ⟨g, hFg, hg, L, hAdj, hG, hCont⟩ := exists_accessiblePresheafReflector_of_indPresentation hτ hF' hCol
  have hRes := restrict_presheafReflector_to_indYoneda hτ hF' hg hFg hAdj hG
  rw [hWideRestriction] at hRes
  exact ⟨τ, hτ, hUncountable, hμτ, B, hB, hBfinite, F', hF', i', hWideRestriction, hWideExact, hiFull, hWideCover,
    hWideFinite, ⟨q, hqCat.categoricalEquivalences, hq⟩, g, L, hAdj, hG, hCont, hRes, isLeftExact_of_areHomotopic hWideFinite hRes.symm hWideExact⟩


set_option backward.isDefEq.respectTransparency false in
/-- A presentable original quasicategory has a finite-limit compact site at
an uncountable regular rank above the supplied cardinal. The Ind equivalence,
presheaf reflector, and its coherent comparison on the literal Yoneda
restriction all use this same site and rank. The site embeds fully faithfully,
and its original image contains every compact object at that rank up to isomorphism. -/
public theorem exists_finiteSiteReflection_coveringCompactObjects_above
    {X : SSet.{max (u+1) w}} [X.Quasicategory] (hX : IsIndPresentableQuasicategory.{u,w} X) (μ : Cardinal.{u}) :
    ∃ (τ : Cardinal.{u}) (hτ : τ.IsRegular), Cardinal.aleph0 < τ ∧ μ < τ ∧
      ∃ (B : SSet.{u}) (_ : B.Quasicategory),
      AdmitsFiniteColimits B.op ∧
      ∃ (F : ambientInd.{u,u,w} B τ ⟶ X) (_ : categoricalEquivalences F)
        (i : ambientSource.{u,w} B ⟶ X),
        ambientYoneda.{u,u,w} hτ ≫ F = i ∧ IsLeftExact i ∧ SimplicialMap.IsFullyFaithful i ∧
        (∀ x : X _⦋0⦌, IsKappaCompactObject.{max (u+1) w,u,u} τ x →
          ∃ y : (ambientSource.{u,w} B) _⦋0⦌,
            Nonempty (HomotopyCategory.mk (i.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk x)) ∧
        ∃ (g : X ⟶ ambientInd.{u,u,w} B τ) (L : PresheafAmbient.presheaves.{u,w} B ⟶ X),
          let G := g ≫ lift.{u+1,w}.map (indObjects B τ).ι
          IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
            PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} G τ ∧
            AreHomotopic (PresheafAmbient.yoneda.{u,w} B ≫ L) i ∧
            IsLeftExact (PresheafAmbient.yoneda.{u,w} B ≫ L) := by
  obtain ⟨τ, hτ, hUncountable, hμτ, B, hB, hFinite, F, hF, i, hFi, hi, hFull, hCover, _, _, hReflection⟩ :=
    exists_finiteSiteReflection_withCompactModel_above hX μ
  exact ⟨τ, hτ, hUncountable, hμτ, B, hB, hFinite, F, hF, i, hFi, hi, hFull, hCover, hReflection⟩

set_option backward.isDefEq.respectTransparency false in
/-- A presentable original quasicategory has a finite-limit compact site at
an uncountable regular rank above the supplied cardinal. The Ind equivalence,
presheaf reflector, and its coherent comparison on the literal Yoneda
restriction all use this same site and rank. -/
public theorem exists_finiteSiteReflection_above
    {X : SSet.{max (u+1) w}} [X.Quasicategory] (hX : IsIndPresentableQuasicategory.{u,w} X) (μ : Cardinal.{u}) :
    ∃ (τ : Cardinal.{u}) (hτ : τ.IsRegular), Cardinal.aleph0 < τ ∧ μ < τ ∧
      ∃ (B : SSet.{u}) (_ : B.Quasicategory),
      AdmitsFiniteColimits B.op ∧
      ∃ (F : ambientInd.{u,u,w} B τ ⟶ X) (_ : categoricalEquivalences F)
        (i : ambientSource.{u,w} B ⟶ X),
        ambientYoneda.{u,u,w} hτ ≫ F = i ∧ IsLeftExact i ∧
        ∃ (g : X ⟶ ambientInd.{u,u,w} B τ) (L : PresheafAmbient.presheaves.{u,w} B ⟶ X),
          let G := g ≫ lift.{u+1,w}.map (indObjects B τ).ι
          IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
            PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} G τ ∧
            AreHomotopic (PresheafAmbient.yoneda.{u,w} B ≫ L) i ∧
            IsLeftExact (PresheafAmbient.yoneda.{u,w} B ≫ L) := by
  obtain ⟨τ, hτ, hUncountable, hμτ, B, hB, hFinite, F, hF, i, hFi, hi, _, _, hReflection⟩ :=
    exists_finiteSiteReflection_coveringCompactObjects_above hX μ
  exact ⟨τ, hτ, hUncountable, hμτ, B, hB, hFinite, F, hF, i, hFi, hi, hReflection⟩

end
end HigherToposTheory.GiraudPresheafPresentation
