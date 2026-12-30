module

public import HigherToposTheory.Chapter5.CompactGeneratorSlices
import all HigherToposTheory.Chapter5.AccessibleFunctorQuasicategories
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import all HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
import all HigherToposTheory.Chapter5.FilteredSections
import all HigherToposTheory.Chapter5.LocalizationColimits

/-!
# Transport in the restricted arrow family

For the original arrow family used in HTT 5.4.4.3, the projection of a
coCartesian section cylinder to the ambient source category is an equivalence
of diagrams. The ambient source projection detects colimits in a strict
fiber when the ambient colimits have apexes in the chosen full subcategory.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet CartesianMonoidalCategory
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (arrowEndpoint quasicategory_op opEdgeMap opEdgeMap_comp)
open scoped CategoryTheory.MonoidalCategory Simplicial

universe u v shape

namespace HigherToposTheory.FunctorAccessibility

noncomputable section

variable {D C K : SSet.{u}} (i : D ⟶ C) (F : K ⟶ C)

private abbrev endpointFamily : arrowFamily i F ⟶ K ⊗ D :=
  lift (projection i F) (source i F)

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_endpointFamily :
    IsPullback (arrow i F) (endpointFamily i F)
      (lift (arrowEndpoint C 1) (arrowEndpoint C 0)) (F ⊗ₘ i) := by
  have w : arrow i F ≫ lift (arrowEndpoint C 1) (arrowEndpoint C 0) =
      endpointFamily i F ≫ (F ⊗ₘ i) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc, arrow_target]
    · simp only [Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc, arrow_source]
  let l (s : PullbackCone (lift (arrowEndpoint C 1) (arrowEndpoint C 0)) (F ⊗ₘ i)) :=
    familyLift i F s.fst (s.snd ≫ snd K D) (s.snd ≫ fst K D)
      (by simpa only [Category.assoc, lift_snd, tensorHom_snd] using
        congrArg (· ≫ snd C C) s.condition)
      (by simpa only [Category.assoc, lift_fst, tensorHom_fst] using
        congrArg (· ≫ fst C C) s.condition)
  have hl₀ s : l s ≫ arrow i F = s.fst := by simp [l]
  have hl₁ s : l s ≫ endpointFamily i F = s.snd := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, l, familyLift_projection]
    · simp only [Category.assoc, lift_snd, l, familyLift_source]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w l hl₀ hl₁ ?_)
  intro s g hg₀ hg₁
  apply family_hom_ext
  · rw [hg₀, hl₀]
  · simpa only [Category.assoc, lift_snd, l, familyLift_source] using congrArg (· ≫ snd K D) hg₁
  · simpa only [Category.assoc, lift_fst, l, familyLift_projection] using congrArg (· ≫ fst K D) hg₁

private theorem isBifibration_op_endpointFamily [C.Quasicategory] :
    IsBifibration (bifibrationOp (endpointFamily i F)) :=
  (isBifibration_iff_bifibrationOp _).1
    ((isBifibration_arrowEndpoint C).of_isPullback (isPullback_endpointFamily i F))

/-- The original restricted arrow family is coCartesian over the same
simplicial parameter. The proof uses the endpoint bifibration with the
target factor first. -/
theorem isCocartesianFibration_projection [C.Quasicategory] [D.Quasicategory] :
    IsCocartesianFibration (projection i F) := by
  let : D.op.Quasicategory := quasicategory_op
  have h := (isBifibration_op_endpointFamily i F).isCartesianFibration_snd
  change IsCartesianFibration (SSet.opFunctor.map (projection i F))
  rw [bifibrationOp_snd, lift_fst] at h
  exact h

open RelativeColimitEdgeTransport in
/-- Source projection to the ambient category from an original strict endpoint
fiber. Here `1` denotes the initial endpoint and `0` the final endpoint. -/
abbrev endpointAmbientSource (e : (Δ[1] : SSet.{u}) ⟶ K) (j : Fin 2) :
    endpointFiber (projection i F) e j ⟶ C :=
  pullback.fst (projection i F) (stdSimplex.δ j ≫ e) ≫ source i F ≫ i

private theorem opEdgeMap_simplex {X : SSet.{u}} (b : (Δ[1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (opEdgeMap b) = SSet.opObjEquiv.symm (SSet.yonedaEquiv b) := by
  apply SSet.opObjEquiv.injective
  rw [opEdgeMap, SSet.yonedaEquiv_comp, SSet.opFunctor_map, Equiv.apply_symm_apply,
    show SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) by
        apply stdSimplex.ext
        intro j
        fin_cases j <;> rfl, ← SSet.yonedaEquiv_map, ← SSet.yonedaEquiv_comp]
  rfl

private theorem isIso_source_of_isCocartesian [C.Quasicategory] [D.Quasicategory]
    (b : (Δ[1] : SSet.{u}) ⟶ arrowFamily i F)
    (hb : IsCocartesianEdge (projection i F) b) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (b ≫ source i F ≫ i)))) := by
  let : D.op.Quasicategory := quasicategory_op
  have h := (isBifibration_op_endpointFamily i F).isCartesianEdge_snd_iff (opEdgeMap b)
  rw [bifibrationOp_snd, bifibrationOp_fst, lift_fst, lift_snd, ← opEdgeMap_comp,
    opEdgeMap_simplex] at h
  have hOp := h.1 hb
  let f := Edge.mk' (SSet.yonedaEquiv (b ≫ source i F))
  have hf : IsIso (homMk f) := by
    apply isIso_of_isIso_opEdge
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hOp
    exact ⟨inv.ofEq rfl⟩
  have himage : IsIso (homMk (f.map i)) := by
    change IsIso ((SSet.mapHomotopyCategory i).map (homMk f))
    infer_instance
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 himage
  exact ⟨inv.ofEq (by simp [f, Edge.map_edge, SSet.yonedaEquiv_comp])⟩

open RelativeColimitEdgeTransport in
/-- The actual transport cylinder gives the equivalence of ambient source
projections for any diagram transported over an original edge. -/
theorem transport_ambientSource [C.Quasicategory] [D.Quasicategory]
    {A : SSet.{u}} {e : (Δ[1] : SSet.{u}) ⟶ K}
    {a : A ⟶ endpointFiber (projection i F) e 1}
    (t : Transport (projection i F) e a) :
    functionSpaceIsoClass (a ≫ endpointAmbientSource i F e 1) =
      functionSpaceIsoClass (t.diagram ≫ endpointAmbientSource i F e 0) := by
  let q := projection i F
  let H : A ⊗ Δ[1] ⟶ C :=
    (β_ A (Δ[1] : SSet.{u})).hom ≫ t.family ≫ pullback.fst q e ≫ source i F ≫ i
  have h := functionSpaceIsoClass_eq_of_cylinder H fun x ↦ by
    let b := lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ t.family
    have hb : IsCocartesianEdge q (b ≫ pullback.fst q e) :=
      (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback
        (isCocartesianFibration_projection i F) (IsPullback.of_hasPullback q e) b).1
        (t.isCocartesianEdge_family x)
    apply (isIso_homMk_iff_nonempty_invStruct _).1
    have hEdge : cylinderEdge H x = SSet.yonedaEquiv
        ((b ≫ pullback.fst q e) ≫ source i F ≫ i) := by
      simp only [cylinderEdge, H, b, Category.assoc, lift_braiding_hom_assoc]
    rw [hEdge]
    exact
      isIso_source_of_isCocartesian i F (b ≫ pullback.fst q e) hb
  have h₀ : SSet.ι₀ ≫ H = a ≫ endpointAmbientSource i F e 1 := by
    dsimp only [H]
    rw [← Category.assoc, show SSet.ι₀ ≫ (β_ A (Δ[1] : SSet.{u})).hom =
      parameterEndpoint A 1 by rw [SSet.ι₀, lift_braiding_hom, parameterEndpoint,
        stdSimplex.δ_one_eq_const, SSet.comp_const]]
    rw [← Category.assoc, t.family_source, Category.assoc, ← Category.assoc (endpointInclusion _ _ _), endpointInclusion_fst]
  have h₁ : SSet.ι₁ ≫ H = t.diagram ≫ endpointAmbientSource i F e 0 := by
    dsimp only [H]
    rw [← Category.assoc, show SSet.ι₁ ≫ (β_ A (Δ[1] : SSet.{u})).hom =
      parameterEndpoint A 0 by rw [SSet.ι₁, lift_braiding_hom, parameterEndpoint,
        stdSimplex.δ_zero_eq_const, SSet.comp_const]]
    rw [← Category.assoc, t.family_target, Category.assoc, ← Category.assoc (endpointInclusion _ _ _), endpointInclusion_fst]
  rwa [h₀, h₁] at h

section FiberColimits

open LeanFormalizations.Quasicategories (IsKappaSmall cocartesianFibrations_of_isPullback)
open RelativeColimitEdgeTransport

variable {C K : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
variable (F : K ⟶ C)

/-- An ambient colimit presentation for a diagram in the full subcategory,
with its original apex marked as belonging to that subcategory. -/
abbrev HasMarkedColimit {L : SSet.{u}} (d : L ⟶ (fullSubcategory C P : SSet.{u})) : Prop :=
  ∃ c : simplicialRightCone L ⟶ C, simplicialRightConeDiagram.app L ≫ c = d ≫ (fullSubcategory C P).ι ∧
    IsColimitDiagram c ∧ P (SSet.HomotopyCategory.mk
      (c.app (op ⦋0⦌) (simplicialRightConeVertex L)))

private theorem strictFiber_quasicategory (s : (Δ[0] : SSet.{u}) ⟶ K) :
    (pullback (projection (fullSubcategory C P).ι F) s).Quasicategory := by
  let i := (fullSubcategory C P).ι
  let : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  have hq := (isCocartesianFibration_iff_shared _).1 (isCocartesianFibration_projection i F)
  let : InnerFibration (pullback.snd (projection i F) s) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hq.1)
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  exact quasicategory_of_innerFibration (pullback.snd (projection i F) s)

private theorem isColimitDiagram_thinFiber_iff {L : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C)
    (b : simplicialRightCone L ⟶ joinComma (fullSubcategory C P).ι x)
    (h : HasMarkedColimit P ((simplicialRightConeDiagram.app L ≫ b) ≫ pullback.snd _ _)) :
    IsColimitDiagram b ↔ IsColimitDiagram (b ≫ pullback.snd _ _ ≫ (fullSubcategory C P).ι) := by
  let i := (fullSubcategory C P).ι
  let π := pullback.fst (simplicialOvercategoryProjection x) i ≫ simplicialOvercategoryProjection x
  have hπ : π = pullback.snd (simplicialOvercategoryProjection x) i ≫ i := pullback.condition
  rw [← hπ]
  refine ⟨?_, isColimitDiagram_joinComma_of_isColimitDiagram_ambient P x b⟩
  intro hb
  let a := simplicialRightConeDiagram.app L ≫ b
  obtain ⟨c, hcBase, hc, hP⟩ := h
  have hc' : simplicialRightConeDiagram.app L ≫ c = a ≫ π := by
    rw [hπ, ← Category.assoc]
    exact hcBase
  obtain ⟨c', hc'Base, hc'π, hc'Colim⟩ := exists_joinCommaColimit_over P x a c hc' hc hP
  let v := (simplicialUndercategoryVertexEquiv a).symm ⟨b, rfl⟩
  let w := (simplicialUndercategoryVertexEquiv a).symm ⟨c', hc'Base⟩
  have hv : IsInfinityColimit a v := by
    simpa only [isInfinityColimit_iff_isColimitDiagram, v, Equiv.apply_symm_apply] using hb
  have hw : IsInfinityColimit a w := by
    simpa only [isInfinityColimit_iff_isColimitDiagram, w, Equiv.apply_symm_apply] using hc'Colim
  let : (simplicialUndercategory (a ≫ π)).Quasicategory := quasicategory_simplicialUndercategory _
  have ht := isInitial_app_iff_of_isInitial (simplicialUndercategoryPostcomp a π) hw hv
  change IsInfinityColimit (a ≫ π) _ ↔ IsInfinityColimit (a ≫ π) _ at ht
  simp only [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp,
    v, w, Equiv.apply_symm_apply] at ht
  exact ht.1 (hc'π.symm ▸ hc)

set_option backward.isDefEq.respectTransparency false in
/-- The ambient source projection of the literal strict fiber detects
colimits of the given shape whenever ambient colimits of diagrams of that
shape have marked apexes. This equivalence applies to the entire given cone. -/
theorem isColimitDiagram_strictFiber_iff {L : SSet.{u}} (s : (Δ[0] : SSet.{u}) ⟶ K)
    (b : simplicialRightCone L ⟶ pullback (projection (fullSubcategory C P).ι F) s)
    (h : ∀ d : L ⟶ (fullSubcategory C P : SSet.{u}), HasMarkedColimit P d) :
    IsColimitDiagram b ↔ IsColimitDiagram
      (b ≫ pullback.fst (projection (fullSubcategory C P).ι F) s ≫ source (fullSubcategory C P).ι F ≫
        (fullSubcategory C P).ι) := by
  let i := (fullSubcategory C P).ι
  let x := s ≫ F
  let : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  let : (pullback (projection i F) s).Quasicategory := strictFiber_quasicategory P F s
  let : (joinComma i x).Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection x))).1
  let r := isPullback_restrict i F s
  let f := joinCommaToArrow i x ≫ r.isoPullback.hom
  have hf : categoricalEquivalences f := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_joinCommaToArrow i x) (categoricalEquivalences.of_isIso _)
  let p := pullback.fst (projection i F) s ≫ source i F ≫ i
  have hp : f ≫ p = pullback.snd (simplicialOvercategoryProjection x) i ≫ i := by
    dsimp only [f, p]
    rw [Category.assoc, ← Category.assoc r.isoPullback.hom, r.isoPullback_hom_fst,
      restrict_source_assoc, joinCommaToArrow_source_assoc]
  obtain ⟨g, hfg, hgf⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg := (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩
  have he := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgf).comp_left b
  have he' := (he.comp_right p).symm
  rw [Category.comp_id, Category.assoc, Category.assoc g, hp, ← Category.assoc b] at he'
  have test := isColimitDiagram_thinFiber_iff P x (b ≫ g) (h _)
  refine (isColimitDiagram_comp_iff_of_categoricalEquivalences hg b).symm.trans (test.trans ?_)
  exact ⟨isColimit_of_equal_class ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 he'),
    isColimit_of_equal_class ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 he'.symm)⟩

/-- Colimits of the original small filtered diagrams in the strict fibers,
from ambient colimits whose apexes are in the chosen full subcategory. -/
theorem admitsSmallFilteredFiberColimits_projection_of_markedColimits {κ τ : Cardinal.{v}}
    (h : ∀ {L : SSet.{u}}, IsKappaSmall L τ → IsKappaFiltered L κ →
      ∀ d : L ⟶ (fullSubcategory C P : SSet.{u}), HasMarkedColimit P d) :
    AdmitsSmallFilteredFiberColimits (projection (fullSubcategory C P).ι F) κ τ := by
  let i := (fullSubcategory C P).ι
  let : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  intro L hL hκ s a
  let x := s ≫ F
  let : (pullback (projection i F) s).Quasicategory := strictFiber_quasicategory P F s
  let : (joinComma i x).Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection x))).1
  let f := joinCommaToArrow i x ≫ (isPullback_restrict i F s).isoPullback.hom
  have hf : categoricalEquivalences f := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_joinCommaToArrow i x) (categoricalEquivalences.of_isIso _)
  apply exists_colimitDiagram_of_categoricalEquivalences hf _ a
  intro b
  obtain ⟨c, hcBase, hc, hP⟩ := h hL hκ (b ≫ pullback.snd _ _)
  have he : simplicialRightConeDiagram.app L ≫ c =
      b ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection x := by
    rw [hcBase, Category.assoc, pullback.condition]
  obtain ⟨b', hb', _, hcol⟩ := exists_joinCommaColimit_over P x b c he hc hP
  exact ⟨b', hb', hcol⟩

/-- Transport in the restricted family preserves the original small filtered
cones when colimits of their ambient source diagrams have marked apexes. -/
theorem preservesSmallFilteredFiberColimits_projection_of_markedColimits {κ τ : Cardinal.{v}}
    (h : ∀ {L : SSet.{u}}, IsKappaSmall L τ → IsKappaFiltered L κ →
      ∀ d : L ⟶ (fullSubcategory C P : SSet.{u}), HasMarkedColimit P d) :
    PreservesSmallFilteredFiberColimits (projection (fullSubcategory C P).ι F) κ τ := by
  let i := (fullSubcategory C P).ι
  let q := projection i F
  let : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  have hq := (isCocartesianFibration_iff_shared _).1 (isCocartesianFibration_projection i F)
  have hlocal : IsLocallyCocartesianFibration q :=
    ⟨(innerFibration_iff _).2 hq.1, fun e ↦ (isCocartesianFibration_iff_shared _).2
      (cocartesianFibrations_of_isPullback (IsPullback.of_hasPullback q e) hq)⟩
  intro e
  obtain ⟨t⟩ := nonempty_transport hlocal e (𝟙 _)
  refine ⟨t, fun {L} hL hκ b hb ↦ ?_⟩
  have hsource := (isColimitDiagram_strictFiber_iff P F (stdSimplex.δ (1 : Fin 2) ≫ e) b (h hL hκ)).1 hb
  apply (isColimitDiagram_strictFiber_iff P F (stdSimplex.δ (0 : Fin 2) ≫ e) (b ≫ t.diagram) (h hL hκ)).2
  have ht : functionSpaceIsoClass
      (b ≫ endpointAmbientSource i F e 1) =
      functionSpaceIsoClass ((b ≫ t.diagram) ≫ endpointAmbientSource i F e 0) := by
    simpa only [Category.comp_id, Transport.precomp_diagram] using
      transport_ambientSource i F (t.precomp b)
  exact isColimit_of_equal_class ht.symm hsource

end FiberColimits

section SmallModels

open MonoidalClosed

/-- If the shape and target have small degrees in the chosen universe, so
does their actual simplicial function space. -/
theorem degreewiseSmall_functorSimplicialSet (A B : SSet.{u})
    [hA : FunctorToTypes.Small.{shape} A] [hB : FunctorToTypes.Small.{shape} B] :
    FunctorToTypes.Small.{shape} ((ihom A).obj B) := by
  intro n
  let T := SSet.stdSimplex.{u}.obj n.unop
  let (d : SimplexCategoryᵒᵖ) : Small.{shape} (B.obj d) := hB d
  let (d : SimplexCategoryᵒᵖ) : Small.{shape} ((A ⊗ T).obj d) := by
    let : Small.{shape} (A.obj d) := hA d
    let : Finite (T.obj d) := Finite.of_equiv _ SSet.stdSimplex.objEquiv.symm
    let : Fintype (T.obj d) := Fintype.ofFinite _
    let : Small.{shape} (T.obj d) := Small.mk' ((Fintype.equivFin (T.obj d)).trans Equiv.ulift.symm)
    change Small.{shape} (A.obj d × T.obj d)
    infer_instance
  let encode (x : ((ihom A).obj B).obj n) (d : SimplexCategoryᵒᵖ) :
      (A ⊗ T).obj d → B.obj d :=
    (uncurry (SSet.yonedaEquiv.symm x)).app d
  apply small_of_injective (f := encode)
  intro x y h
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  exact congrFun (congrFun h d) z

/-- Postcomposition with a small model of the generator category gives a
small model of the functor category on the original parameter. -/
theorem smallModel_functorSimplicialSet (A : SSet.{u}) {B D : SSet.{u}}
    [B.Quasicategory] [D.Quasicategory]
    [FunctorToTypes.Small.{shape} A] [FunctorToTypes.Small.{shape} B]
    {j : B ⟶ D} (hj : categoricalEquivalences j) :
    FunctorToTypes.Small.{shape} ((ihom A).obj B) ∧
      categoricalEquivalences ((ihom A).map j) :=
  ⟨degreewiseSmall_functorSimplicialSet A B, hj.ihom_map A⟩

end SmallModels

end

end HigherToposTheory.FunctorAccessibility
