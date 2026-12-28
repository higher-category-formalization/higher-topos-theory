module

public import HigherToposTheory.Chapter7.CompactEtalePushouts
import HigherToposTheory.Chapter6.InfinityConnectiveFiniteLimits
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.OpenSubsetSlices

/-!
# Finite colimits in compact comma fibers

Étale-locally constant compact objects contain the initial object and are
closed under pushouts. Consequently they are closed under finite colimits,
and the strict compact comma at each base object admits finite colimits.
Evaluation at the final slice vertex transports these colimits to the
actual Cartesian sections over that slice.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Every initial object of an ∞-topos is étale-locally constant with empty compact value. -/
theorem IsEtaleLocallyConstantCompact.of_isInitial {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hZ : IsInfinityTopos.{u, u + 1} Z) {x : Z _⦋0⦌} (hx : IsInitial Z x) :
    IsEtaleLocallyConstantCompact x := by
  obtain ⟨q⟩ := hZ.nonempty_geometricMorphism_to_spaces
  let e : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan PEmpty.{u + 1})
  have he : IsInitial spaces.{u} e := (isInitial_spaces_iff_isEmpty e).2 (by
    rw [spaces.vertexEquiv_ofKan]
    exact ⟨PEmpty.elim⟩)
  let E := initialIsInitial (C := SSet.{u + 1})
  let c := (simplicialJoinLeftUnitIso E (Δ[0] : SSet.{u + 1})).inv ≫ SSet.const e
  have ht : simplicialJoinInr _ Δ[0] ≫ c = SSet.const e := by
    dsimp only [c]
    rw [← simplicialJoinLeftUnitIso_hom E, Iso.hom_inv_id_assoc]
  have hc : IsColimitDiagram c := (isColimitDiagram_iff_isInitial_of_isInitial E c).2 (by
    rw [ht, SSet.yonedaEquiv_const]
    exact he)
  have hq : IsInitial Z (q.inverseImage.app (op ⦋0⦌) e) := by
    have h := (isColimitDiagram_iff_isInitial_of_isInitial E (c ≫ q.inverseImage)).1
      (q.adjunction.isColimitDiagram_comp c hc)
    rwa [← Category.assoc, ht, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  obtain ⟨i⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hq).isInitial_homotopyCategory
  obtain ⟨j⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hx).isInitial_homotopyCategory
  exact (of_constant q (isCompactObject_of_finite_discreteKan PEmpty.{u + 1})).of_iso
    ⟨i.uniqueUpToIso j⟩

private theorem undercategoryProjection_vertex_eq_colimitConeApex {K Z : SSet.{u + 1}}
    {p : K ⟶ Z} (a : (simplicialUndercategory p) _⦋0⦌) :
    (simplicialUndercategoryProjection p).app (op ⦋0⦌) a =
      colimitConeApex (simplicialUndercategoryVertexEquiv p a).val := by
  unfold colimitConeApex
  rw [simplicialUndercategoryVertexEquiv_apply_val, ← simplicialUndercategoryProjection_homEquiv,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The apex of any finite colimit cone of étale-locally constant compact objects
is étale-locally constant compact. -/
theorem IsColimitDiagram.isEtaleLocallyConstantCompact_finite {Z K : SSet.{u + 1}}
    [Z.Quasicategory] [K.Finite] (hZ : IsInfinityTopos.{u, u + 1} Z)
    {c : simplicialRightCone K ⟶ Z} (hc : IsColimitDiagram c)
    (hcompact : ∀ k, IsEtaleLocallyConstantCompact
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) :
    IsEtaleLocallyConstantCompact (colimitConeApex c) := by
  let P : ObjectProperty Z.HomotopyCategory := fun x ↦
    IsEtaleLocallyConstantCompact (HomotopyCategory.objEquiv x)
  have hZFin : AdmitsFiniteColimits Z := by
    intro B hB d
    let := small_of_finite.{u, u + 1} B hB
    exact hZ.admitsSmallColimits d
  have hPush : StableUnderColimitsOfShape P (Λ[2, 0] : SSet.{u + 1}) := by
    intro p hp a ha
    let b := simplicialUndercategoryVertexEquiv p a
    rw [undercategoryProjection_vertex_eq_colimitConeApex a]
    apply ((isInfinityColimit_iff_isColimitDiagram p a).1 ha).isEtaleLocallyConstantCompact_pushout hZ
    intro k
    change IsEtaleLocallyConstantCompact ((simplicialJoinInl _ Δ[0] ≫ b.val).app _ k)
    rw [b.property]
    exact (mem_fullSubcategory_obj_zero P _).1 (hp _ ⟨k, rfl⟩)
  let p := simplicialRightConeDiagram.app K ≫ c
  let a : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have ha : IsInfinityColimit p a := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hc
  have h := stableUnderColimitsOfShape_of_finite hZFin P
    (fun i hi ↦ hi.of_iso ⟨i⟩) (fun _ hx ↦ IsEtaleLocallyConstantCompact.of_isInitial hZ hx)
    hPush K p (range_le_fullSubcategory_of_vertices P p hcompact) a ha
  change IsEtaleLocallyConstantCompact ((simplicialUndercategoryProjection p).app _ a) at h
  rwa [undercategoryProjection_vertex_eq_colimitConeApex a, Equiv.apply_symm_apply] at h

/-- The strict compact comma over an arbitrary base object `U` and with the original fixed
target `F` admits finite colimits. The colimit extends the input diagram in the same fiber. -/
theorem admitsFiniteColimits_compactCommaFiber {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (U F : Y _⦋0⦌) :
    AdmitsFiniteColimits
      (pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U)) := by
  intro K hK d
  let := small_of_finite.{u, u + 1} K hK
  refine exists_compactCommaFiberColimit_of_closed hY U F (fun c hc hcompact ↦ ?_) d
  let : (SliceClassification.sliceOver U).Quasicategory :=
    quasicategory_simplicialOvercategory (SSet.const U)
  have h := hc.isEtaleLocallyConstantCompact_finite
    (isInfinityTopos_simplicialOvercategory hY U) hcompact
  change IsEtaleLocallyConstantCompact (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) at h
  rwa [SSet.yonedaEquiv_comp] at h

/-- Cartesian sections of the original compact comma over the slice projection admit finite
colimits. Evaluation at the identity vertex identifies the extended cone with a colimit in
the original strict fiber. -/
theorem admitsFiniteColimits_compactCommaCartesianSliceSections {Y : SSet.{u + 1}}
    [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (U F : Y _⦋0⦌) :
    AdmitsFiniteColimits (cartesianSections
      (pullback.snd (compactArrowPointCommaBase Y F) (SliceClassification.sliceProj U)) :
        SSet.{u + 1}) := by
  intro K hK d
  let p := compactArrowPointCommaBase Y F
  let a := SSet.const (X := (Δ[0] : SSet.{u + 1})) U
  obtain ⟨e, he, _⟩ := exists_trivialKanFibration_compactCommaCartesianSliceEvaluation hY U F
  obtain ⟨c, hc, hcol⟩ := admitsFiniteColimits_compactCommaFiber hY U F K (d ≫ e)
  have hrlp : (monomorphisms SSet.{u + 1}).rlp e := by
    rwa [← trivialKanFibrations_eq_rlp_monomorphisms]
  have hsq : CommSq d (simplicialJoinInl K Δ[0]) e c := ⟨hc.symm⟩
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{u + 1})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  let := hrlp (simplicialJoinInl K Δ[0]) (monomorphisms.infer_property _)
  let : InnerFibration (pullback.snd p a) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p a)
      (isCartesianFibration_compactArrowPointCommaBase hY F)).innerFibration
  let : (pullback p a).Quasicategory := quasicategory_of_innerFibration (pullback.snd p a)
  let : InnerFibration e := by
    rw [SSet.innerFibration_iff]
    intro A B i hi
    cases hi with
    | intro _ _ _ => exact hrlp _ (monomorphisms.infer_property _)
  let := quasicategory_of_innerFibration e
  refine ⟨hsq.lift, hsq.fac_left, ?_⟩
  apply (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalence_of_rlp_monomorphisms hrlp) hsq.lift).1
  rwa [hsq.fac_right]

end

end HigherToposTheory
