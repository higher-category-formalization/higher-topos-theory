module

public import HigherToposTheory.Chapter6.PullbackStableSaturationCommonRank
public import HigherToposTheory.Chapter6.PullbackStableSaturationAttachmentReflector
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import all HigherToposTheory.Chapter6.PullbackStableSaturationSuppliedFactorization
import HigherToposTheory.Chapter6.PullbackStableSaturationFixedBase
import all HigherToposTheory.Chapter6.PullbackStableSaturationAttachmentComposite
import HigherToposTheory.Chapter5.CompactPushouts
import all HigherToposTheory.Chapter5.AccessibleSmallSetLocalization
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-!
# Small generation of pullback-stable saturation

In [HTT Proposition 6.2.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=589)
(April 2017, printed pp. 571–575), the same regular rank serves for the compact
generators, the localization towers and their fixed-base pullbacks. The
remaining varying-base comparison changes the middle vertex of a pullback
cospan from the target of the original edge to its reflection.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w i

namespace HigherToposTheory.PullbackStableSaturation

open LocalEquivalences ContinuousOrdinalDiagrams

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem smallHorn₂₀ : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{v}) := by
  intro d
  let : Finite ((Δ[2] : SSet.{v}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  exact small_of_injective (f := (horn 2 (0 : Fin 3)).ι.app d) Subtype.val_injective

private theorem compactSelfPushoutApex {C : SSet.{v}} {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{v,u,w} C κ)
    (f : (Δ[1] : SSet.{v}) ⟶ C) (F : (Δ[1] : SSet.{v}) ⟶ (ihom Δ[1]).obj C)
    (hf : HasCompactEndpoints.{v,u,w} κ f) (hF : IsColimitDiagram (arrowCoherentPushoutSquare F))
    (hRow : arrowAt F (stdSimplex.obj₀Equiv.symm 0) = f) (hSide : F ≫ arrowEndpoint C 0 = f) :
    IsKappaCompactObject.{v,u,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) 1) := by
  let K : SSet.{v} := Λ[2, 0]
  let q := arrowCoherentPushoutSquare F
  let d := simplicialRightConeDiagram.app K ≫ q
  have hRow' (i : Fin 2) : arrowAt F (stdSimplex.obj₀Equiv.symm i) =
      (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ uncurry F := by
    simpa only [curry_uncurry] using arrowAt_curry (uncurry F) i
  have h₁ : SSet.horn₂₀.ι₀₁ ≫ d = f := by
    change SSet.horn₂₀.ι₀₁ ≫ simplicialJoinInl (Λ[2, 0] : SSet.{v}) Δ[0] ≫ q = f
    rw [show q = _ from (pushoutChart_uncurry F).symm, ← Category.assoc SSet.horn₂₀.ι₀₁,
      ← Category.assoc, spanBase_chart_first]
    exact (hRow' 0).symm.trans hRow
  have h₂ : SSet.horn₂₀.ι₀₂ ≫ d = f := by
    change SSet.horn₂₀.ι₀₂ ≫ simplicialJoinInl (Λ[2, 0] : SSet.{v}) Δ[0] ≫ q = f
    rw [show q = _ from (pushoutChart_uncurry F).symm, ← Category.assoc SSet.horn₂₀.ι₀₂,
      ← Category.assoc, spanBase_chart_second, ← curry_arrowEndpoint, curry_uncurry, hSide]
  have hCorners (x : K _⦋0⦌) :
      IsKappaCompactObject.{v,u,w} κ (d.app (op ⦋0⦌) x) := by
    let ev := (evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋0⦌)
    obtain (⟨z, rfl⟩ | ⟨z, rfl⟩) := Types.eq_or_eq_of_isPushout (SSet.horn₂₀.isPushout.map ev) x
    · change IsKappaCompactObject.{v,u,w} κ ((SSet.horn₂₀.ι₀₁ ≫ d).app (op ⦋0⦌) z)
      rw [h₁]
      simpa only [endpoint, Equiv.symm_apply_apply] using hf (stdSimplex.obj₀Equiv z)
    · change IsKappaCompactObject.{v,u,w} κ ((SSet.horn₂₀.ι₀₂ ≫ d).app (op ⦋0⦌) z)
      rw [h₂]
      simpa only [endpoint, Equiv.symm_apply_apply] using hf (stdSimplex.obj₀Equiv z)
  have h := hF.isKappaCompactObject_pushout hC hCorners
  have hApex : simplicialRightConePoint.app K ≫ q =
      stdSimplex.δ (0 : Fin 2) ≫ arrowAt F (stdSimplex.obj₀Equiv.symm 1) := by
    let leg := SSet.horn₂₀.ι₀₁.{v}
    let apex : (Δ[0] : SSet.{v}) ⟶ Δ[2] :=
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌)
    have hPoint : apex ≫ spanCoconeTriangle leg = simplicialRightConePoint.app K := by
      let iso := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 1 0
      let incl := LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[1] : SSet.{v}) Δ[0]
      let join := LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[0] : SSet.{v}) ⋙
        Under.forget (Δ[0] : SSet.{v})
      calc
        _ = (incl ≫ iso.hom) ≫ (iso.inv ≫ join.map leg) :=
          congrArg (· ≫ spanCoconeTriangle leg)
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{v} 1 0).symm
        _ = incl ≫ join.map leg := by rw [Category.assoc, Iso.hom_inv_id_assoc]
        _ = _ := (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality leg
          (𝟙 (Δ[0] : SSet.{v}))).trans (Category.id_comp _)
    have hChart : apex ≫ (squareTriangle (0 : Fin 2) ≫ (β_ (Δ[1] : SSet.{v}) Δ[1]).hom) =
        stdSimplex.δ (0 : Fin 2) ≫ (SSet.ι₁ : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1]) := by
      apply SSet.yonedaEquiv.injective
      apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext
      intro k
      fin_cases k
      rfl
    rw [← hPoint, Category.assoc, show q = _ from (pushoutChart_uncurry F).symm,
      ← Category.assoc (spanCoconeTriangle leg), spanCoconeTriangle_chart_first,
      ← Category.assoc, hChart, Category.assoc, hRow' 1, ite_eq_right (by decide)]
  rw [hApex, delta_zero_comp_eq_const_edgeTarget, SSet.yonedaEquiv_const] at h
  exact h

private theorem postcompositionSquare_source {C : SSet.{v}} (t : (Δ[2] : SSet.{v}) ⟶ C) :
    postcompositionSquare t ≫ arrowEndpoint C 0 = SSet.const
      (t.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  rw [postcompositionSquare, curry_arrowEndpoint, ← Category.assoc]
  have h : leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ postcompositionChart =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  rw [h, SSet.const_comp]

/-- Postcomposition by the terminal equivalence preserves membership of every
supplied pullback. Cartesian cancellation leaves the very same top edge
in a pullback of the precomposition edge. -/
private theorem pullbacks_of_composite_equivalence {C : SSet.{v}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {T : Set ((Δ[1] : SSet.{v}) ⟶ C)}
    {f e g : (Δ[1] : SSet.{v}) ⟶ C}
    (ht : IsCompositeTriangle f e g) (he : IsEquivalenceEdge e)
    (hf : IsClosedUnderPullbacksFrom (fun _ ↦ True) T f) :
    IsClosedUnderPullbacksFrom (fun _ ↦ True) T g := by
  intro G hG hg _
  obtain ⟨t, ht₂, ht₀, ht₁⟩ := ht
  let U := postcompositionSquare t
  have hU₁ : arrowAt U (stdSimplex.obj₀Equiv.symm 1) = g :=
    (postcompositionSquare_row₁ t).trans ht₁
  have hU₀ : arrowAt U (stdSimplex.obj₀Equiv.symm 0) = f :=
    (postcompositionSquare_row₀ t).trans ht₂
  have hUt : U ≫ arrowEndpoint C 1 = e := (postcompositionSquare_target t).trans ht₀
  have hUG : stdSimplex.δ (0 : Fin 2) ≫ G = stdSimplex.δ (0 : Fin 2) ≫ U :=
    arrowFace_eq_of_row_eq (hg.trans hU₁.symm)
  have hEqU : IsEquivalenceEdge U := by
    apply isEquivalenceEdge_of_arrowEndpoints
    · rw [postcompositionSquare_source]
      exact isEquivalenceEdge_const _
    · exact hUt.symm ▸ he
  let p := arrowEndpoint C 1
  let : InnerFibration p := hp.1
  have hUC : IsCartesianEdge p U := by
    have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p
      (f := SSet.Edge.mk' (SSet.yonedaEquiv U))).1 hEqU).1
    change IsPCartesianEdge p (SSet.yonedaEquiv.symm (SSet.yonedaEquiv U)) at h
    rwa [Equiv.symm_apply_apply] at h
  have hTerminal := stdSimplex.isTerminalObj₀.{v}
  let π := hTerminal.from C
  let E := SSet.Edge.mk' (SSet.yonedaEquiv e)
  have heC : IsCartesianEdge π e := by
    have h := (isCartesianEdge_iff_isIso_homMk_of_isTerminal π hTerminal E).2 he
    change IsCartesianEdge π (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e)) at h
    rwa [Equiv.symm_apply_apply] at h
  obtain ⟨b, hb₀, hb₁, _⟩ := heC.exists_triangle (G ≫ p)
    (by rw [← hUt, ← Category.assoc, ← Category.assoc, hUG]) (hTerminal.from (Δ[2] : SSet.{v}))
    (hTerminal.hom_ext _ _) (hTerminal.hom_ext _ _)
  obtain ⟨q, hq₀, hq₁, _⟩ := hUC.exists_triangle G hUG b (hb₀.trans hUt.symm) hb₁
  let F := stdSimplex.δ (2 : Fin 3) ≫ q
  have hF : IsLimitDiagram (arrowCoherentSquare F) := by
    apply (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1
    apply (hp.isCartesianEdge_first_iff_long q (hq₀.symm ▸ hUC)).2
    exact hq₁.symm ▸ (isCartesianEdge_arrowTarget_iff_isLimitDiagram G).2 hG
  have hFaces : stdSimplex.δ.{v} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by decide
  have hSource : stdSimplex.δ (1 : Fin 2) ≫ F = stdSimplex.δ (1 : Fin 2) ≫ G := by
    change stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.δ (2 : Fin 3) ≫ q) = _
    rw [← Category.assoc, hFaces, Category.assoc, hq₁]
  have hTarget : stdSimplex.δ (0 : Fin 2) ≫ F = stdSimplex.δ (1 : Fin 2) ≫ U := by
    have h : stdSimplex.δ.{v} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by decide
    change stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.δ (2 : Fin 3) ≫ q) = _
    rw [← Category.assoc, h, Category.assoc, hq₀]
  have hFf := (arrowRow_eq_of_face_eq hTarget).trans hU₀
  exact (arrowRow_eq_of_face_eq hSource) ▸ hf F hF hFf trivial

section CommonRank

variable {C : SSet.{max (u + 1) w}} [C.Quasicategory]
variable {S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)} {κ : Cardinal.{u}}

private abbrev compactFamily (S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)) (κ : Cardinal.{u}) :=
  {f | CompactGenerators.{max (u + 1) w,u,u} κ S f}

private theorem CommonCompactRank.compactSelfPushout (h : CommonCompactRank S κ) :
    ∀ (f : (Δ[1] : SSet.{max (u + 1) w}) ⟶ C)
      (F : (Δ[1] : SSet.{max (u + 1) w}) ⟶ (ihom Δ[1]).obj C),
      HasCompactEndpoints.{max (u + 1) w,u,u} κ f → IsColimitDiagram (arrowCoherentPushoutSquare F) →
      arrowAt F (stdSimplex.obj₀Equiv.symm 0) = f → F ≫ arrowEndpoint C 0 = f →
      IsKappaCompactObject.{max (u + 1) w,u,u} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) 1) :=
  let hCol : PresheafAmbient.AdmitsSmallColimits.{u,max (u + 1) w} C := h.colimits
  compactSelfPushoutApex
    (show HasSmallKappaFilteredColimits.{max (u + 1) w,u,u} C κ from
      ⟨inferInstance, h.regular, fun {K} hK _ d ↦ @hCol K hK d⟩)

variable {J : Type u} {a : J → ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)}

private theorem CommonCompactRank.hasLocalReplacements (h : CommonCompactRank S κ)
    (ha : ∀ j, a j ∈ compactFamily S κ)
    (hRep : ∀ f ∈ compactFamily S κ, ∃ j, Nonempty (HomotopyCategory.mk (arrowVertex (a j)) ≅
      HomotopyCategory.mk (arrowVertex f))) :
    HasLocalReplacements.{max (u + 1) w,u} (compactFamily S κ) := by
  exact hasLocalReplacements_of_regularAttachmentTowers.{max (u + 1) w,u} h.regular
    (fun j : ULift.{max (u + 1) w} J ↦ a j.down) (fun j ↦ ha j.down)
    (fun f hf ↦ let ⟨j, hj⟩ := hRep f hf; ⟨ULift.up j, hj⟩) h.colimits
    (fun j y ↦ h.accessible.locallySmall (endpoint (a j.down) 0) y) h.compactSelfPushout

private theorem CommonCompactRank.terminalLocalization (h : CommonCompactRank S κ)
    (ha : ∀ j, CompactGenerators.{max (u + 1) w,u,u} κ S (a j))
    (hRep : ∀ f, CompactGenerators.{max (u + 1) w,u,u} κ S f →
      ∃ j, Nonempty (HomotopyCategory.mk (arrowVertex (a j)) ≅ HomotopyCategory.mk (arrowVertex f))) (x : C _⦋0⦌) :
    letI := regularAttachmentBot.{max (u + 1) w,u} κ
    letI : SuccOrder (ULift.{max (u + 1) w} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
    ∃ D : LocalAttachmentTower.{max (u + 1) w,u} (J := RegularAttachmentStages.{max (u + 1) w,u} κ)
        (fun j : ULift.{max (u + 1) w} J ↦ a j.down) x,
      IsColimitDiagram ((prefixCone (⊤ : RegularAttachmentStages.{max (u + 1) w,u} κ)).hom ≫ D.diagram) ∧
      endpoint D.terminalEdge 0 = x ∧
      IsLocalizationMorphism (localObjects (compactFamily S κ)) D.terminalEdge ∧
      IsClosedUnderPullbacksFrom (fun _ ↦ True) (strongClosure.{max (u + 1) w,u} (compactFamily S κ))
        D.terminalEdge := by
  let := regularAttachmentBot.{max (u + 1) w,u} κ
  let : SuccOrder (ULift.{max (u + 1) w} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
  let : Small.{u} (RegularAttachmentStages.{max (u + 1) w,u} κ) :=
    Small.mk' (Equiv.optionCongr (Equiv.ulift : ULift.{max (u + 1) w} κ.ord.ToType ≃ κ.ord.ToType))
  obtain ⟨D, hD⟩ := h.attachmentTower a x
  have hLocal := isLocal_terminalAttachmentStage.{max (u + 1) w,u} h.regular
    (fun j : ULift.{max (u + 1) w} J ↦ a j.down) x (fun j ↦ ha j.down)
    (fun f hf ↦ let ⟨j, hj⟩ := hRep f hf; ⟨ULift.up j, hj⟩)
    (h.hasColimits _ smallHorn₂₀) h.compactSelfPushout D hD
  have hSource := congrArg SSet.yonedaEquiv D.terminalEdge_source
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace, SSet.yonedaEquiv_const] at hSource
  let hInit := hasInitialObject_of_admitsSmallColimits h.colimits
  refine ⟨D, hD, hSource, D.isLocalizationMorphism_terminalEdge hInit h.colimits
    (fun j ↦ ha j.down) hLocal, ?_⟩
  rw [LocalAttachmentTower.terminalEdge]
  exact FixedBase.pullback_tower_mem D hInit h.universal h.presentations h.hasColimits
    h.compactPullback (fun j ↦ ha j.down)

private theorem CommonCompactRank.arrowTargetCartesian (h : CommonCompactRank S κ) :
    IsCartesianFibration (arrowEndpoint C 1) := by
  let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{max (u + 1) w}) := fun _ ↦ inferInstance
  exact (h.universal (Δ[0] : SSet.{max (u + 1) w})).1

/-- At the common rank, all supplied pullbacks of any localization morphism
for the original compact generators belong to their strong closure. The
comparison with the actual regular tower uses the supplied reflector unit. -/
theorem CommonCompactRank.pullback_mem_of_localizationMorphism (h : CommonCompactRank S κ)
    (ha : ∀ j, CompactGenerators.{max (u + 1) w,u,u} κ S (a j))
    (hRep : ∀ f, CompactGenerators.{max (u + 1) w,u,u} κ S f →
      ∃ j, Nonempty (HomotopyCategory.mk (arrowVertex (a j)) ≅ HomotopyCategory.mk (arrowVertex f)))
    {L : C ⟶ (localSubcategory {f | CompactGenerators.{max (u + 1) w,u,u} κ S f}).toSSet}
    (η : AdjunctionUnitTransformation L (localSubcategory _).ι) (hη : η.IsUnit)
    (g : (Δ[1] : SSet.{max (u + 1) w}) ⟶ C)
    (hg : IsLocalizationMorphism (localObjects {f | CompactGenerators.{max (u + 1) w,u,u} κ S f}) g) :
    IsClosedUnderPullbacksFrom (fun _ ↦ True)
      (strongClosure.{max (u + 1) w,u} {f | CompactGenerators.{max (u + 1) w,u,u} κ S f}) g := by
  let := regularAttachmentBot.{max (u + 1) w,u} κ
  let : SuccOrder (ULift.{max (u + 1) w} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
  obtain ⟨D, _, hSource, hLocal, hFixed⟩ := h.terminalLocalization ha hRep (endpoint g 0)
  obtain ⟨e, he, ht⟩ := exists_equivalence_between_localizationMorphisms
    h.colimits η hη D.terminalEdge g hSource hLocal hg
  exact pullbacks_of_composite_equivalence h.arrowTargetCartesian ht
    ((isEquivalenceEdge_edgeMap_iff e).2 he) hFixed

/-- The varying-base comparison of HTT 6.2.1.2 for the actual regular
attachment tower at the target of `f`. The terminal equivalence identifies
the end of that tower with the vertex used in the two supplied triangles.
The required membership is for the literal first factor over `Y′`.
The other factor is supplied by fixed-base change. -/
@[expose] def RegularAttachmentMovingComparison
    (S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)) (κ : Cardinal.{u})
    (a : J → ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)) : Prop :=
  letI := regularAttachmentBot.{max (u + 1) w,u} κ
  letI : SuccOrder (ULift.{max (u + 1) w} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
  ∀ (f unit g : (Δ[1] : SSet.{max (u + 1) w}) ⟶ C)
    (D : LocalAttachmentTower.{max (u + 1) w,u} (J := RegularAttachmentStages.{max (u + 1) w,u} κ)
      (fun j : ULift.{max (u + 1) w} J ↦ a j.down) (endpoint f 1)),
    IsColimitDiagram ((prefixCone (⊤ : RegularAttachmentStages.{max (u + 1) w,u} κ)).hom ≫ D.diagram) →
    ∀ e : (Δ[1] : SSet.{max (u + 1) w}) ⟶ C, IsEquivalenceEdge e →
    IsCompositeTriangle D.terminalEdge e unit → IsCompositeTriangle f unit g →
    ∀ (F G : (Δ[1] : SSet.{max (u + 1) w}) ⟶ (ihom Δ[1]).obj C),
      IsLimitDiagram (arrowCoherentSquare F) → IsLimitDiagram (arrowCoherentSquare G) →
      arrowAt F (stdSimplex.obj₀Equiv.symm 1) = f →
      arrowAt G (stdSimplex.obj₀Equiv.symm 1) = g →
      IsCompositeTriangle (F ≫ arrowEndpoint C 1) unit (G ≫ arrowEndpoint C 1) →
      ∃ A : (Δ[1] : SSet.{max (u + 1) w}) ⟶ (ihom Δ[1]).obj C,
        stdSimplex.δ (1 : Fin 2) ≫ A = stdSimplex.δ (1 : Fin 2) ≫ F ∧
        stdSimplex.δ (0 : Fin 2) ≫ A = stdSimplex.δ (1 : Fin 2) ≫ G ∧
        A ≫ arrowEndpoint C 1 = SSet.const (endpoint (G ≫ arrowEndpoint C 1) 0) ∧
        A ≫ arrowEndpoint C 0 ∈ strongClosure.{max (u + 1) w,u}
          {f | CompactGenerators.{max (u + 1) w,u,u} κ S f}

private theorem localizationMorphism_unit {B : SSet.{v}} [B.Quasicategory]
    {T : Set ((Δ[1] : SSet.{v}) ⟶ B)}
    {L : B ⟶ (localSubcategory T).toSSet}
    (η : AdjunctionUnitTransformation L (localSubcategory T).ι) (hη : η.IsUnit) (y : B _⦋0⦌) :
    IsLocalizationMorphism (localObjects T) (SSet.yonedaEquiv.symm (η.component y).edge) := by
  apply (isLocalizationMorphism_localObjects_iff T _).2
  refine ⟨?_, isLocalEquivalence_unit η hη y⟩
  have hy : endpoint (SSet.yonedaEquiv.symm (η.component y).edge) 1 =
      (L ≫ (localSubcategory T).ι).app (op ⦋0⦌) y := by
    have hVertex := SSet.yonedaEquiv_comp (stdSimplex.δ (0 : Fin 2))
      (SSet.yonedaEquiv.symm (η.component y).edge)
    rw [yonedaEquiv_endpointFace] at hVertex
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (η.component y).edge) =
      endpoint (SSet.yonedaEquiv.symm (η.component y).edge) 1 at hVertex
    rw [← hVertex, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (η.component y).tgt_eq
  change IsLocal T (endpoint (SSet.yonedaEquiv.symm (η.component y).edge) 1)
  rw [hy]
  exact local_inclusion_obj (L.app (op ⦋0⦌) y)

/-- Both edges into the reflected target in the original triangle have
arbitrary fixed-base pullbacks in the same strong closure. -/
theorem CommonCompactRank.exists_localizing_composite_with_pullbacks (h : CommonCompactRank S κ)
    (ha : ∀ j, CompactGenerators.{max (u + 1) w,u,u} κ S (a j))
    (hRep : ∀ f, CompactGenerators.{max (u + 1) w,u,u} κ S f →
      ∃ j, Nonempty (HomotopyCategory.mk (arrowVertex (a j)) ≅ HomotopyCategory.mk (arrowVertex f)))
    {L : C ⟶ (localSubcategory {f | CompactGenerators.{max (u + 1) w,u,u} κ S f}).toSSet}
    (η : AdjunctionUnitTransformation L (localSubcategory _).ι) (hη : η.IsUnit)
    (f : (Δ[1] : SSet.{max (u + 1) w}) ⟶ C)
    (hf : f ∈ strongClosure.{max (u + 1) w,u} {f | CompactGenerators.{max (u + 1) w,u,u} κ S f}) :
    let unit := SSet.yonedaEquiv.symm (η.component (endpoint f 1)).edge
    let W := strongClosure.{max (u + 1) w,u} {f | CompactGenerators.{max (u + 1) w,u,u} κ S f}
    IsClosedUnderPullbacksFrom (fun _ ↦ True) W unit ∧
      ∃ g ∈ W, IsCompositeTriangle f unit g ∧ IsClosedUnderPullbacksFrom (fun _ ↦ True) W g := by
  obtain ⟨g, hg, ht, hLocal⟩ := exists_localizationMorphism_composite_of_mem_strongClosure
    h.colimits (h.hasLocalReplacements ha hRep) η hη f hf
  exact ⟨h.pullback_mem_of_localizationMorphism ha hRep η hη _ (localizationMorphism_unit η hη _),
    g, hg, ht, h.pullback_mem_of_localizationMorphism ha hRep η hη g hLocal⟩

/-- The original supplied pullback belongs to the strong closure once the
moving comparison for the target tower is available. The base edge of the
second pullback is the literal composite of the supplied side and the same
reflector unit used in the original triangle. -/
theorem CommonCompactRank.suppliedPullback_mem_of_movingComparison (h : CommonCompactRank S κ)
    (ha : ∀ j, CompactGenerators.{max (u + 1) w,u,u} κ S (a j))
    (hRep : ∀ f, CompactGenerators.{max (u + 1) w,u,u} κ S f →
      ∃ j, Nonempty (HomotopyCategory.mk (arrowVertex (a j)) ≅ HomotopyCategory.mk (arrowVertex f)))
    (hMoving : RegularAttachmentMovingComparison S κ a)
    {L : C ⟶ (localSubcategory {f | CompactGenerators.{max (u + 1) w,u,u} κ S f}).toSSet}
    (η : AdjunctionUnitTransformation L (localSubcategory _).ι) (hη : η.IsUnit)
    (F : (Δ[1] : SSet.{max (u + 1) w}) ⟶ (ihom Δ[1]).obj C)
    (hF : IsLimitDiagram (arrowCoherentSquare F))
    (hf : arrowAt F (stdSimplex.obj₀Equiv.symm 1) ∈
      strongClosure.{max (u + 1) w,u} {f | CompactGenerators.{max (u + 1) w,u,u} κ S f}) :
    arrowAt F (stdSimplex.obj₀Equiv.symm 0) ∈
      strongClosure.{max (u + 1) w,u} {f | CompactGenerators.{max (u + 1) w,u,u} κ S f} := by
  let f := arrowAt F (stdSimplex.obj₀Equiv.symm 1)
  let unit := SSet.yonedaEquiv.symm (η.component (endpoint f 1)).edge
  obtain ⟨_, g, _, ht, hgFixed⟩ := h.exists_localizing_composite_with_pullbacks ha hRep η hη f hf
  change IsCompositeTriangle f unit g at ht
  let p := arrowEndpoint C 1
  have hUnitSource : endpoint unit 0 = endpoint f 1 := by
    have he := congrArg SSet.yonedaEquiv (delta_one_comp_eq_const_edgeSource unit)
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at he
    change C.δ (1 : Fin 2) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (η.component (endpoint f 1)).edge)) =
      endpoint unit 0 at he
    rw [Equiv.apply_symm_apply, (η.component (endpoint f 1)).src_eq] at he
    exact he.symm
  have hSide : stdSimplex.δ (0 : Fin 2) ≫ (F ≫ p) = stdSimplex.δ (1 : Fin 2) ≫ unit := by
    rw [delta_zero_comp_eq_const_edgeTarget, delta_one_comp_eq_const_edgeSource]
    exact congrArg SSet.const ((arrowAt_endpoint F (stdSimplex.obj₀Equiv.symm 1) 1).symm.trans
      hUnitSource.symm)
  obtain ⟨b, hb₂, hb₀⟩ := exists_triangle (F ≫ p) unit hSide
  let side := stdSimplex.δ (1 : Fin 3) ≫ b
  have hBase : IsCompositeTriangle (F ≫ p) unit side := ⟨b, hb₂, hb₀, rfl⟩
  have hLift : (SSet.yonedaEquiv.symm (arrowVertex g)) ≫ p = stdSimplex.δ (0 : Fin 2) ≫ side := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace]
    have hEnd := arrowAt_endpoint (SSet.const (X := Δ[1]) (arrowVertex g))
      (stdSimplex.obj₀Equiv.symm 1) 1
    change endpoint (edgeOfArrowVertex (arrowVertex g)) 1 = p.app (op ⦋0⦌) (arrowVertex g) at hEnd
    rw [edgeOfArrowVertex_arrowVertex] at hEnd
    have he := congrArg SSet.yonedaEquiv (ht.target_eq.symm.trans hBase.target_eq)
    simp only [SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace] at he
    exact hEnd.symm.trans he
  obtain ⟨G, hGt, hGSide, hGc⟩ := h.arrowTargetCartesian.2 side
    (SSet.yonedaEquiv.symm (arrowVertex g)) hLift
  have hG := (isCartesianEdge_arrowTarget_iff_isLimitDiagram G).1 hGc
  have hGg : arrowAt G (stdSimplex.obj₀Equiv.symm 1) = g := by
    have he := congrArg SSet.yonedaEquiv hGt
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace, Equiv.apply_symm_apply] at he
    exact (congrArg edgeOfArrowVertex he).trans (edgeOfArrowVertex_arrowVertex _)
  have hBase' : IsCompositeTriangle (F ≫ arrowEndpoint C 1) unit (G ≫ arrowEndpoint C 1) :=
    hGSide.symm ▸ hBase
  let := regularAttachmentBot.{max (u + 1) w,u} κ
  let : SuccOrder (ULift.{max (u + 1) w} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
  obtain ⟨D, hD, hSource, hLocal, _⟩ := h.terminalLocalization ha hRep (endpoint f 1)
  obtain ⟨e, he, hTerminal⟩ := exists_equivalence_between_localizationMorphisms h.colimits η hη
    D.terminalEdge unit (hSource.trans hUnitSource.symm) hLocal (localizationMorphism_unit η hη _)
  obtain ⟨A, hA₂, hA₀, hAz, hFirst⟩ :=
    hMoving f unit g D hD _ ((isEquivalenceEdge_edgeMap_iff e).2 he) hTerminal ht
      F G hF hG rfl hGg hBase'
  exact suppliedPullback_mem_of_comparisonFactors F G A hA₂ hA₀ hAz hFirst
    (hgFixed G hG hGg trivial)

/-- Least-class equality at the chosen rank for the supplied original
representatives. -/
theorem CommonCompactRank.pullbackStableClosure_eq_strongClosure_of_movingComparison
    (h : CommonCompactRank S κ)
    (ha : ∀ j, CompactGenerators.{max (u + 1) w,u,u} κ S (a j))
    (hRep : ∀ f, CompactGenerators.{max (u + 1) w,u,u} κ S f →
      ∃ j, Nonempty (HomotopyCategory.mk (arrowVertex (a j)) ≅ HomotopyCategory.mk (arrowVertex f)))
    (hMoving : RegularAttachmentMovingComparison S κ a) :
    pullbackStableClosure.{max (u + 1) w,u} S = strongClosure.{max (u + 1) w,u} (Set.range a) := by
  let T := compactFamily S κ
  let W := strongClosure.{max (u + 1) w,u} T
  have hRange : strongClosure.{max (u + 1) w,u} (Set.range a) = W :=
    strongClosure_eq_of_subfamily (by rintro _ ⟨j, rfl⟩; exact ha j) hRep
  obtain ⟨L, _, η, hη, _⟩ := exists_reflector_with_coherent_units h.colimits
    (h.hasLocalReplacements ha hRep)
  have hStable : IsPullbackStableArrowClass W := by
    intro F hF hf
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace] at hf ⊢
    exact h.suppliedPullback_mem_of_movingComparison ha hRep hMoving η hη F hF hf
  rw [hRange]
  apply Set.Subset.antisymm
  · intro f hf
    exact hf W (isStronglySaturated_strongClosure T) hStable
      (fun _ hf ↦ subset_strongClosure T (h.generator hf))
  · exact compactGenerators_strongClosure_le (hasInitialObject_of_admitsSmallColimits h.colimits)

/-- The small-generation conclusion of HTT Proposition 6.2.1.2, with the
varying-base comparison isolated at the regular attachment tower. -/
theorem exists_smallGeneration_pullbackStableClosure_of_movingComparison
    (hC : IsIndPresentableQuasicategory.{u,w} C)
    (hU : HasSmallUniversalColimits.{max (u + 1) w,u} C)
    (hPull : HasPullbacksCommutingWithFilteredColimits.{max (u + 1) w,u} C)
    {I : Type i} [Small.{u} I] (s : I → ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C))
    (μ : Cardinal.{u})
    (hMoving : ∀ ⦃κ : Cardinal.{u}⦄, CommonCompactRank (Set.range s) κ →
      ∀ ⦃J : Type u⦄ (a : J → ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)),
        (∀ j, CompactGenerators.{max (u + 1) w,u,u} κ (Set.range s) (a j)) →
        RegularAttachmentMovingComparison (Set.range s) κ a) :
    ∃ κ > μ, CommonCompactRank (Set.range s) κ ∧
      ∃ (J : Type u) (a : J → ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)),
        (∀ j, CompactGenerators.{max (u + 1) w,u,u} κ (Set.range s) (a j)) ∧
        (∀ f, CompactGenerators.{max (u + 1) w,u,u} κ (Set.range s) f →
          ∃ j, Nonempty (HomotopyCategory.mk (arrowVertex (a j)) ≅ HomotopyCategory.mk (arrowVertex f))) ∧
        pullbackStableClosure.{max (u + 1) w,u} (Set.range s) =
          strongClosure.{max (u + 1) w,u} (Set.range a) := by
  obtain ⟨κ, hκ, h⟩ := exists_commonCompactRank_above hC hU hPull s μ
  obtain ⟨J, a, ha, hRep, _⟩ := h.smallGenerators
  exact ⟨κ, hκ, h, J, a, ha, hRep,
    h.pullbackStableClosure_eq_strongClosure_of_movingComparison ha hRep (hMoving h a ha)⟩

end CommonRank

end
end HigherToposTheory.PullbackStableSaturation
