module

public import HigherToposTheory.Chapter6.PullbackStableSaturationTerminalLocality
import all HigherToposTheory.Chapter6.PullbackStableSaturationTerminalLocality
public import HigherToposTheory.Chapter6.PullbackStableSaturationAttachmentComposite
import all HigherToposTheory.Chapter6.PullbackStableSaturationAttachmentComposite
public import HigherToposTheory.Chapter5.AccessibleSmallSetLocalization
import all HigherToposTheory.Chapter5.AccessibleSmallSetLocalization
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import all LeanFormalizations.Quasicategories.ArrowHomotopyComparison

/-!
# The original reflector of the attachment tower

The terminal edge is a local equivalence with local target, so it is a
localization morphism for the literal local subcategory. Its comparison
with the supplied coherent reflector unit uses geometric precomposition
on the original mapping spaces. The comparison equivalence occurs in an
actual triangle. A supplied triangle composing a class member with the
unit at its target also retains a localization morphism as its long edge.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.PullbackStableSaturation

open ContinuousOrdinalDiagrams LocalEquivalences

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : SSet.{u}} [C.Quasicategory]
variable {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}

private theorem compositeTriangle_of_homMk_comp
    {x y z : C _⦋0⦌} {a : C.Edge x y} {b : C.Edge y z} {c : C.Edge x z}
    (h : HomotopyCategory.homMk a ≫ HomotopyCategory.homMk b = HomotopyCategory.homMk c) :
    IsCompositeTriangle (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm b.edge)
      (SSet.yonedaEquiv.symm c.edge) := by
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
  refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_⟩ <;>
    apply SSet.yonedaEquiv.injective
  · rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₂, Equiv.apply_symm_apply]
  · rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₀, Equiv.apply_symm_apply]
  · rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₁, Equiv.apply_symm_apply]

/-- The actual terminal edge of the tower is a localization morphism for
the literal full subcategory once its terminal vertex is local. -/
theorem LocalAttachmentTower.isLocalizationMorphism_terminalEdge
    {I J : Type u} [LinearOrder J] [OrderBot J] [OrderTop J] [SuccOrder J] [WellFoundedLT J]
    [Small.{w} J] {s : I → ((Δ[1] : SSet.{u}) ⟶ C)} {x : C _⦋0⦌}
    (D : LocalAttachmentTower.{u,w} (J := J) s x)
    (hInit : HasInitialObject C) (hColim : PresheafAmbient.AdmitsSmallColimits.{w,u} C)
    (hs : ∀ i, s i ∈ S)
    (hLocal : IsLocal S (SSet.yonedaEquiv (stagePoint (⊤ : J) ≫ D.diagram))) :
    IsLocalizationMorphism (localObjects S) D.terminalEdge := by
  apply (isLocalizationMorphism_localObjects_iff _ _).2
  refine ⟨?_, D.terminalEdge_isLocalEquivalence hInit (fun K hK p ↦ @hColim K hK p) hs⟩
  have h := congrArg SSet.yonedaEquiv D.terminalEdge_target
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace] at h
  exact h.symm ▸ hLocal

/-- A local equivalence with local target compares to the supplied coherent
reflector unit by an actual equivalence and an actual composition triangle. -/
theorem exists_equivalence_from_reflectorUnit
    (hC : PresheafAmbient.AdmitsSmallColimits.{w,u} C)
    {L : C ⟶ (localSubcategory S).toSSet}
    (η : AdjunctionUnitTransformation L (localSubcategory S).ι) (hη : η.IsUnit)
    (f : (Δ[1] : SSet.{u}) ⟶ C) (hf : IsLocalEquivalence S f) (hy : IsLocal S (endpoint f 1)) :
    ∃ d : C.Edge (((L ≫ (localSubcategory S).ι).app (op ⦋0⦌)) (endpoint f 0)) (endpoint f 1),
      IsIso (HomotopyCategory.homMk d) ∧
      IsCompositeTriangle (SSet.yonedaEquiv.symm (η.component (endpoint f 0)).edge)
        (SSet.yonedaEquiv.symm d.edge) f := by
  let : Quasicategory (localSubcategory S : SSet.{u}) := fullSubcategory_quasicategory (localObjects S)
  let x := endpoint f 0
  let y := endpoint f 1
  let i := (localSubcategory S).ι
  let v : (localSubcategory S : SSet.{u}) _⦋0⦌ :=
    ⟨y, (mem_fullSubcategory_obj_zero (localObjects S) y).2 hy⟩
  let e := originalTypedEdge f
  let u := η.component x
  let E := ordinaryUnitHomEquiv η hη (HomotopyCategory.mk x) (HomotopyCategory.mk v)
  let p := E.symm (HomotopyCategory.homMk e)
  have hEdge : ∃ d : C.Edge (((L ≫ i).app (op ⦋0⦌)) x) y,
      HomotopyCategory.homMk d = (mapHomotopyCategory i).map p := by
    with_unfolding_all
      exact exists_edge_of_homotopyCategory_hom ((mapHomotopyCategory i).map p)
  obtain ⟨d, hd⟩ := hEdge
  have hcomp : HomotopyCategory.homMk u ≫ HomotopyCategory.homMk d = HomotopyCategory.homMk e := by
    rw [hd]
    exact E.apply_symm_apply _
  have hc := compositeTriangle_of_homMk_comp hcomp
  change IsCompositeTriangle (edgeMap u) (edgeMap d) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f)) at hc
  rw [Equiv.symm_apply_apply] at hc
  have hT := isStronglySaturated_isLocalEquivalence (fun K hK p' ↦ @hC K hK p') S
  obtain ⟨t, ht₂, ht₀, ht₁⟩ := hc
  have hdLocal : IsLocalEquivalence S (edgeMap d) :=
    ht₀ ▸ (hT.twoOfThree t).2.1 (ht₂.symm ▸ isLocalEquivalence_unit η hη x) (ht₁.symm ▸ hf)
  exact ⟨d, isIso_of_isLocalEquivalence_edgeMap S d (local_inclusion_obj _) hy hdLocal,
    t, ht₂, ht₀, ht₁⟩

/-- The same identification, oriented from the actual local target to the
reflector. In this direction the long edge of the comparison triangle is
literally the supplied coherent unit. -/
theorem exists_equivalence_to_reflectorUnit
    (hC : PresheafAmbient.AdmitsSmallColimits.{w,u} C)
    {L : C ⟶ (localSubcategory S).toSSet}
    (η : AdjunctionUnitTransformation L (localSubcategory S).ι) (hη : η.IsUnit)
    (f : (Δ[1] : SSet.{u}) ⟶ C) (hf : IsLocalEquivalence S f) (hy : IsLocal S (endpoint f 1)) :
    ∃ d : C.Edge (endpoint f 1) (((L ≫ (localSubcategory S).ι).app (op ⦋0⦌)) (endpoint f 0)),
      IsIso (HomotopyCategory.homMk d) ∧
      IsCompositeTriangle f (SSet.yonedaEquiv.symm d.edge)
        (SSet.yonedaEquiv.symm (η.component (endpoint f 0)).edge) := by
  obtain ⟨e, he, t, ht₂, ht₀, ht₁⟩ := exists_equivalence_from_reflectorUnit hC η hη f hf hy
  let u := η.component (endpoint f 0)
  let k := originalTypedEdge f
  have hcomp : HomotopyCategory.homMk u ≫ HomotopyCategory.homMk e = HomotopyCategory.homMk k := by
    apply HomotopyCategory.homMk_comp_homMk
    exact ⟨SSet.yonedaEquiv t,
      by
        change C.δ (2 : Fin 3) (SSet.yonedaEquiv t) = u.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, ht₂]
        exact Equiv.apply_symm_apply _ _,
      by
        change C.δ (0 : Fin 3) (SSet.yonedaEquiv t) = e.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, ht₀]
        exact Equiv.apply_symm_apply _ _,
      by
        change C.δ (1 : Fin 3) (SSet.yonedaEquiv t) = k.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, ht₁]
        rfl⟩
  have hInv : ∃ d : C.Edge (endpoint f 1) (((L ≫ (localSubcategory S).ι).app (op ⦋0⦌)) (endpoint f 0)),
      HomotopyCategory.homMk d = inv (HomotopyCategory.homMk e) :=
    exists_edge_of_homotopyCategory_hom (inv (HomotopyCategory.homMk e))
  obtain ⟨d, hd⟩ := hInv
  have hco : HomotopyCategory.homMk k ≫ HomotopyCategory.homMk d = HomotopyCategory.homMk u := by
    rw [hd, ← hcomp, Category.assoc]
    exact (congrArg (HomotopyCategory.homMk u ≫ ·) (IsIso.hom_inv_id _)).trans (Category.comp_id _)
  have hoc := compositeTriangle_of_homMk_comp hco
  change IsCompositeTriangle (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f))
    (SSet.yonedaEquiv.symm d.edge) (SSet.yonedaEquiv.symm u.edge) at hoc
  rw [Equiv.symm_apply_apply] at hoc
  exact ⟨d, hd.symm ▸ inferInstance, hoc⟩

/-- The supplied composite of a class member with the unit at its target
is a localization morphism into the actual reflected target. -/
theorem composite_reflectorUnit_mem_and_isLocalizationMorphism
    (hC : PresheafAmbient.AdmitsSmallColimits.{w,u} C)
    (hReplacements : HasLocalReplacements.{u,w} S)
    {L : C ⟶ (localSubcategory S).toSSet}
    (η : AdjunctionUnitTransformation L (localSubcategory S).ι) (hη : η.IsUnit)
    (f g : (Δ[1] : SSet.{u}) ⟶ C) (hf : f ∈ strongClosure.{u,w} S)
    (ht : IsCompositeTriangle f (SSet.yonedaEquiv.symm (η.component (endpoint f 1)).edge) g) :
    g ∈ strongClosure.{u,w} S ∧ IsLocalizationMorphism (localObjects S) g := by
  let y := endpoint f 1
  let v := η.component y
  let a := SSet.yonedaEquiv.symm v.edge
  have hUnit : a ∈ strongClosure.{u,w} S := by
    rw [strongClosure_eq_stronglySaturatedClosure]
    exact reflector_unit_mem_stronglySaturatedClosure hC hReplacements η hη y
  change IsCompositeTriangle f a g at ht
  have hTarget := ht.target_eq
  obtain ⟨t, ht₂, ht₀, ht₁⟩ := ht
  have hg : g ∈ strongClosure.{u,w} S :=
    ht₁ ▸ (isStronglySaturated_strongClosure S |>.twoOfThree t).1 (ht₂.symm ▸ hf) (ht₀.symm ▸ hUnit)
  refine ⟨hg, (isLocalizationMorphism_localObjects_iff _ _).2 ⟨?_, ?_⟩⟩
  · have h := congrArg SSet.yonedaEquiv hTarget
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace] at h
    change endpoint a 1 = endpoint g 1 at h
    have hyv : IsLocal S (endpoint a 1) := by
      have he : endpoint a 1 = ((L ≫ (localSubcategory S).ι).app (op ⦋0⦌)) y := by
        have hVertex := SSet.yonedaEquiv_comp (stdSimplex.δ (0 : Fin 2)) a
        rw [yonedaEquiv_endpointFace] at hVertex
        change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ a) = endpoint a 1 at hVertex
        rw [← hVertex, stdSimplex.yonedaEquiv_δ_comp,
          show a = SSet.yonedaEquiv.symm v.edge from rfl, Equiv.apply_symm_apply, v.tgt_eq]
      rw [he]
      exact local_inclusion_obj (L.app (op ⦋0⦌) y)
    change IsLocal S (endpoint g 1)
    exact h ▸ hyv
  · exact stronglySaturatedClosure_subset_localEquivalences hC S
      (strongClosure_eq_stronglySaturatedClosure S ▸ hg)

/-- The actual short edges extend to a triangle whose long edge is a
localization morphism in the original strongly saturated class. -/
theorem exists_localizationMorphism_composite_of_mem_strongClosure
    (hC : PresheafAmbient.AdmitsSmallColimits.{w,u} C)
    (hReplacements : HasLocalReplacements.{u,w} S)
    {L : C ⟶ (localSubcategory S).toSSet}
    (η : AdjunctionUnitTransformation L (localSubcategory S).ι) (hη : η.IsUnit)
    (f : (Δ[1] : SSet.{u}) ⟶ C) (hf : f ∈ strongClosure.{u,w} S) :
    ∃ g ∈ strongClosure.{u,w} S,
      IsCompositeTriangle f (SSet.yonedaEquiv.symm (η.component (endpoint f 1)).edge) g ∧
        IsLocalizationMorphism (localObjects S) g := by
  let y := endpoint f 1
  let v := η.component y
  let a := SSet.yonedaEquiv.symm v.edge
  have hFace : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ a := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, show a = SSet.yonedaEquiv.symm v.edge from rfl,
      Equiv.apply_symm_apply, v.src_eq]
    exact (originalTypedEdge f).tgt_eq
  obtain ⟨t, ht₂, ht₀⟩ := exists_triangle f a hFace
  let g := stdSimplex.δ (1 : Fin 3) ≫ t
  have ht : IsCompositeTriangle f a g := ⟨t, ht₂, ht₀, rfl⟩
  have hg := composite_reflectorUnit_mem_and_isLocalizationMorphism hC hReplacements η hη f g hf ht
  exact ⟨g, hg.1, ht, hg.2⟩

/-- The literal composite of the attachment tower agrees with the actual
reflector unit through the supplied local target and a comparison triangle. -/
theorem LocalAttachmentTower.exists_equivalence_terminalToReflectorUnit
    {I J : Type u} [LinearOrder J] [OrderBot J] [OrderTop J] [SuccOrder J] [WellFoundedLT J]
    [Small.{w} J] {s : I → ((Δ[1] : SSet.{u}) ⟶ C)} {x : C _⦋0⦌}
    (D : LocalAttachmentTower.{u,w} (J := J) s x)
    (hInit : HasInitialObject C) (hC : PresheafAmbient.AdmitsSmallColimits.{w,u} C)
    (hs : ∀ i, s i ∈ S)
    (hLocal : IsLocal S (SSet.yonedaEquiv (stagePoint (⊤ : J) ≫ D.diagram)))
    {L : C ⟶ (localSubcategory S).toSSet}
    (η : AdjunctionUnitTransformation L (localSubcategory S).ι) (hη : η.IsUnit) :
    ∃ e : C.Edge (SSet.yonedaEquiv (stagePoint (⊤ : J) ≫ D.diagram))
        (((L ≫ (localSubcategory S).ι).app (op ⦋0⦌)) x),
      IsIso (HomotopyCategory.homMk e) ∧
        IsCompositeTriangle D.terminalEdge (SSet.yonedaEquiv.symm e.edge)
          (SSet.yonedaEquiv.symm (η.component x).edge) := by
  have hS := congrArg SSet.yonedaEquiv D.terminalEdge_source
  have hT := congrArg SSet.yonedaEquiv D.terminalEdge_target
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace, SSet.yonedaEquiv_const] at hS
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace] at hT
  change endpoint D.terminalEdge 0 = x at hS
  change endpoint D.terminalEdge 1 = SSet.yonedaEquiv (stagePoint (⊤ : J) ≫ D.diagram) at hT
  have ht := (isLocalizationMorphism_localObjects_iff S D.terminalEdge).1
    (D.isLocalizationMorphism_terminalEdge hInit hC hs hLocal)
  have h := exists_equivalence_to_reflectorUnit hC η hη D.terminalEdge ht.2 ht.1
  rw [hS, hT] at h
  exact h

/-- Two supplied localization morphisms from the same object are related
by an actual comparison equivalence and a triangle with those same edges. -/
theorem exists_equivalence_between_localizationMorphisms
    (hC : PresheafAmbient.AdmitsSmallColimits.{w,u} C)
    {L : C ⟶ (localSubcategory S).toSSet}
    (η : AdjunctionUnitTransformation L (localSubcategory S).ι) (hη : η.IsUnit)
    (f g : (Δ[1] : SSet.{u}) ⟶ C) (hSrc : endpoint f 0 = endpoint g 0)
    (hf : IsLocalizationMorphism (localObjects S) f) (hg : IsLocalizationMorphism (localObjects S) g) :
    ∃ e : C.Edge (endpoint f 1) (endpoint g 1), IsIso (HomotopyCategory.homMk e) ∧
      IsCompositeTriangle f (SSet.yonedaEquiv.symm e.edge) g := by
  have hf' := (isLocalizationMorphism_localObjects_iff S f).1 hf
  have hg' := (isLocalizationMorphism_localObjects_iff S g).1 hg
  obtain ⟨a, ha, hfa⟩ := exists_equivalence_to_reflectorUnit hC η hη f hf'.2 hf'.1
  have hgb := exists_equivalence_from_reflectorUnit hC η hη g hg'.2 hg'.1
  rw [← hSrc] at hgb
  obtain ⟨b, hb, hbg⟩ := hgb
  have hEdge : ∃ e : C.Edge (endpoint f 1) (endpoint g 1),
      HomotopyCategory.homMk e = HomotopyCategory.homMk a ≫ HomotopyCategory.homMk b :=
    by
      with_unfolding_all
        exact exists_edge_of_homotopyCategory_hom (HomotopyCategory.homMk a ≫ HomotopyCategory.homMk b)
  obtain ⟨e, he⟩ := hEdge
  have hIso : IsIso (HomotopyCategory.homMk e) := he.symm ▸ inferInstance
  exact ⟨e, hIso, hfa.assoc hbg (compositeTriangle_of_homMk_comp he.symm)⟩

set_option maxHeartbeats 600000 in
/-- At each original object, its actual regular attachment tower supplies a
replacement for the literal local subcategory used by the reflector. -/
theorem hasLocalReplacements_of_regularAttachmentTowers
    {B : SSet.{max u w}} [B.Quasicategory] {I : Type (max u w)} [Small.{w} I]
    {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    {U : Set ((Δ[1] : SSet.{max u w}) ⟶ B)} (s : I → ((Δ[1] : SSet.{max u w}) ⟶ B))
    (hs : ∀ i, CompactGenerators.{max u w,w,w} κ U (s i))
    (hRep : ∀ f, CompactGenerators.{max u w,w,w} κ U f →
      ∃ i, Nonempty (HomotopyCategory.mk (arrowVertex (s i)) ≅ HomotopyCategory.mk (arrowVertex f)))
    (hC : PresheafAmbient.AdmitsSmallColimits.{w,max u w} B)
    (hSmall : ∀ i y,
      IsEssentiallySmallSpace.{w} (HigherToposTheory.rightMappingSpace (endpoint (s i) 0) y))
    (hCompact : ∀ (f : (Δ[1] : SSet.{max u w}) ⟶ B)
      (F : (Δ[1] : SSet.{max u w}) ⟶ (ihom Δ[1]).obj B),
      HasCompactEndpoints.{max u w,w,w} κ f → IsColimitDiagram (arrowCoherentPushoutSquare F) →
      arrowAt F (stdSimplex.obj₀Equiv.symm 0) = f → F ≫ arrowEndpoint B 0 = f →
      IsKappaCompactObject.{max u w,w,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) 1)) :
    HasLocalReplacements.{max u w,w} {f | CompactGenerators.{max u w,w,w} κ U f} := by
  have hColim (K : SSet.{max u w}) (hK : FunctorToTypes.Small.{w} K) (d : K ⟶ B) :
      ∃ c, IsInfinityColimit d c := by
    obtain ⟨q, hq, hqc⟩ := @hC K hK d
    let c := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩
    exact ⟨c, (isInfinityColimit_iff_isColimitDiagram d c).2 (by
      change IsColimitDiagram ((simplicialUndercategoryVertexEquiv d c).val)
      rw [show c = (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩ from rfl,
        Equiv.apply_symm_apply]
      exact hqc)⟩
  have hSpan : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{max u w}) := by
    intro d
    let : Finite ((Δ[2] : SSet.{max u w}).obj d) :=
      Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    exact small_of_injective (f := (horn 2 (0 : Fin 3)).ι.app d) Subtype.val_injective
  let := regularAttachmentBot.{u,w} κ
  let : SuccOrder (ULift.{u} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
  let : Small.{w} (RegularAttachmentStages.{u,w} κ) :=
    Small.mk' (Equiv.optionCongr (Equiv.ulift : ULift.{u} κ.ord.ToType ≃ κ.ord.ToType))
  intro x
  obtain ⟨D, hD⟩ := exists_regular_local_attachment_tower hκ s x hSmall hColim
  have hInit := hasInitialObject_of_admitsSmallColimits hC
  have hMem := D.terminalEdge_mem (isStronglySaturated_strongClosure {f | CompactGenerators.{max u w,w,w} κ U f})
    hInit (fun i ↦ subset_strongClosure _ (hs i))
  have hLocal := isLocal_terminalAttachmentStage hκ s x hs hRep (hColim _ hSpan) hCompact D hD
  have hS := congrArg SSet.yonedaEquiv D.terminalEdge_source
  have hT := congrArg SSet.yonedaEquiv D.terminalEdge_target
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace, SSet.yonedaEquiv_const] at hS
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace] at hT
  exact ⟨D.terminalEdge, strongClosure_eq_stronglySaturatedClosure _ ▸ hMem, hS, hT.symm ▸ hLocal⟩

end

end HigherToposTheory.PullbackStableSaturation
