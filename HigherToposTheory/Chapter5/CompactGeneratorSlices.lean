module

public import HigherToposTheory.Chapter5.AccessibleFunctorQuasicategories
public import HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.AccessibleFunctorQuasicategories
import all HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks

/-!
# Colimits in the restricted slices of a compact generator subcategory

These constructions use the original comma and cone in the proof of
HTT Proposition 5.4.4.3 (April 2017, printed p. 434). At a chosen rank,
a specified ambient colimit lifts to the literal compact slice when its
apex is compact. Postcomposition in the target retains the ambient cone.
-/

public section

open CategoryTheory Limits SSet Opposite
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory.FunctorAccessibility

noncomputable section

variable {C D J T : SSet.{u}}

/-- A specified ambient colimit cone lifts to the overcategory on exactly
that cone. The apex and the restriction to the diagram are retained. -/
theorem exists_overcategoryCone_over (p : T ⟶ C) (d : J ⟶ simplicialOvercategory p)
    (c : simplicialRightCone J ⟶ C)
    (hbase : simplicialRightConeDiagram.app J ≫ c = d ≫ simplicialOvercategoryProjection p)
    (hc : IsColimitDiagram c) :
    ∃ b : simplicialRightCone J ⟶ simplicialOvercategory p,
      simplicialRightConeDiagram.app J ≫ b = d ∧ b ≫ simplicialOvercategoryProjection p = c ∧ IsColimitDiagram b := by
  let a := (simplicialUndercategoryVertexEquiv (d ≫ simplicialOvercategoryProjection p)).symm ⟨c, hbase⟩
  have ha : IsInfinityColimit (d ≫ simplicialOvercategoryProjection p) a := by
    apply (isInfinityColimit_iff_isColimitDiagram _ _).2
    simpa only [a, Equiv.apply_symm_apply] using hc
  obtain ⟨w, hw⟩ := exists_simplicialOvercategory_vertex_of_isInitial
    (overcategoryDiagramTranspose p d) ha
  let y := (simplicialUndercategoryOvercategoryIso p d).inv.app (op ⦋0⦌) w
  have hy : (simplicialUndercategoryPostcomp d (simplicialOvercategoryProjection p)).app (op ⦋0⦌) y = a := by
    rw [← simplicialUndercategoryOvercategoryIso_hom_projection p d]
    change (simplicialOvercategoryProjection (overcategoryDiagramTranspose p d)).app (op ⦋0⦌)
      (((simplicialUndercategoryOvercategoryIso p d).inv ≫
        (simplicialUndercategoryOvercategoryIso p d).hom).app (op ⦋0⦌) w) = a
    rwa [Iso.inv_hom_id]
  let b : simplicialRightCone J ⟶ simplicialOvercategory p :=
    (simplicialUndercategoryVertexEquiv d y).val
  have hb : b ≫ simplicialOvercategoryProjection p = c := by
    change (simplicialUndercategoryVertexEquiv d y).val ≫ simplicialOvercategoryProjection p = c
    rw [← simplicialUndercategoryVertexEquiv_postcomp, hy]
    exact congrArg Subtype.val ((simplicialUndercategoryVertexEquiv _).apply_symm_apply ⟨c, hbase⟩)
  exact ⟨b, (simplicialUndercategoryVertexEquiv d y).property, hb,
    isColimitDiagram_of_isColimitDiagram_comp_projection p b (hb.symm ▸ hc)⟩

variable (P : ObjectProperty C.HomotopyCategory)

/-- The objects of the overcategory whose sources lie in the full subcategory. -/
abbrev sliceSourceProperty (p : (Δ[0] : SSet.{u}) ⟶ C) :
    ObjectProperty (simplicialOvercategory p).HomotopyCategory :=
  fun a ↦ P ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection p)).obj a)

private def commaToFullSlice (p : (Δ[0] : SSet.{u}) ⟶ C) :
    joinComma (fullSubcategory C P).ι p ⟶ (fullSubcategory (simplicialOvercategory p) (sliceSourceProperty P p) : SSet.{u}) :=
  Subcomplex.lift (pullback.fst _ _) (range_le_fullSubcategory_of_vertices _ _ (fun x ↦ by
    change P (SSet.HomotopyCategory.mk ((pullback.fst (simplicialOvercategoryProjection p) (fullSubcategory C P).ι ≫
      simplicialOvercategoryProjection p).app (op ⦋0⦌) x))
    rw [pullback.condition]
    exact ((mem_fullSubcategory_obj_zero P _).1
      ((pullback.snd (simplicialOvercategoryProjection p) (fullSubcategory C P).ι).app (op ⦋0⦌) x).property)))

private def fullSliceToComma (p : (Δ[0] : SSet.{u}) ⟶ C) :
    (fullSubcategory (simplicialOvercategory p) (sliceSourceProperty P p) : SSet.{u}) ⟶ joinComma (fullSubcategory C P).ι p :=
  let s := (fullSubcategory (simplicialOvercategory p) (sliceSourceProperty P p)).ι
  let h : Subcomplex.range (s ≫ simplicialOvercategoryProjection p) ≤ fullSubcategory C P :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (mem_fullSubcategory_obj_zero (sliceSourceProperty P p) x.val).1 x.property
  pullback.lift s (Subcomplex.lift _ h) (Subcomplex.lift_ι _ _).symm

/-- Restricting the source of the overcategory to a full subcategory is
itself the full subcategory over those source vertices. -/
def joinCommaIsoFullSlice (p : (Δ[0] : SSet.{u}) ⟶ C) :
    joinComma (fullSubcategory C P).ι p ≅ (fullSubcategory (simplicialOvercategory p) (sliceSourceProperty P p) : SSet.{u}) where
  hom := commaToFullSlice P p
  inv := fullSliceToComma P p
  hom_inv_id := by
    apply pullback.hom_ext
    · simp [commaToFullSlice, fullSliceToComma]
    · apply (cancel_mono (fullSubcategory C P).ι).1
      rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc]
      simp [commaToFullSlice, fullSliceToComma, pullback.condition]
  inv_hom_id := by
    apply (cancel_mono (fullSubcategory (simplicialOvercategory p) (sliceSourceProperty P p)).ι).1
    simp [commaToFullSlice, fullSliceToComma]

@[reassoc (attr := simp)]
theorem joinCommaIsoFullSlice_projection (p : (Δ[0] : SSet.{u}) ⟶ C) :
    (joinCommaIsoFullSlice P p).hom ≫ (fullSubcategory (simplicialOvercategory p) (sliceSourceProperty P p)).ι =
      pullback.fst _ _ := by simp [joinCommaIsoFullSlice, commaToFullSlice]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical comma projection to the ambient category detects
colimit cones directly. -/
theorem isColimitDiagram_joinComma_of_isColimitDiagram_ambient [C.Quasicategory]
    (p : (Δ[0] : SSet.{u}) ⟶ C) (b : simplicialRightCone J ⟶ joinComma (fullSubcategory C P).ι p)
    (hb : IsColimitDiagram (b ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection p)) : IsColimitDiagram b := by
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : (joinComma (fullSubcategory C P).ι p).Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection p))).1
  let e := joinCommaIsoFullSlice P p
  apply (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso e.hom) b).1
  let d : simplicialRightCone J ⟶ (fullSubcategory (simplicialOvercategory p) (sliceSourceProperty P p) : SSet.{u}) :=
    b ≫ e.hom
  let j := (fullSubcategory (simplicialOvercategory p) (sliceSourceProperty P p)).ι
  have hd : IsColimitDiagram (d ≫ j) := by
    apply isColimitDiagram_of_isColimitDiagram_comp_projection p (d ≫ j)
    have eq : (d ≫ j) ≫ simplicialOvercategoryProjection p =
        b ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection p := by
      change ((b ≫ (joinCommaIsoFullSlice P p).hom) ≫ _) ≫ _ = _
      rw [Category.assoc, Category.assoc, joinCommaIsoFullSlice_projection_assoc]
    exact (congrArg (IsColimitDiagram (K := J)) eq).mpr hb
  let d₀ := simplicialRightConeDiagram.app J ≫ d
  let a := (simplicialUndercategoryVertexEquiv d₀).symm ⟨d, rfl⟩
  have ha : IsInfinityColimit d₀ a := by
    apply isInfinityColimit_of_fullSubcategory (sliceSourceProperty P p) d₀ a
    rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
    simpa only [a, Equiv.apply_symm_apply] using hd
  simpa only [a, Equiv.apply_symm_apply] using (isInfinityColimit_iff_isColimitDiagram _ _).1 ha

/-- The restricted slice lifts each specified ambient colimit whose apex
is in the generator subcategory. Both its restriction and the entire
projected colimit cone are the original maps. -/
theorem exists_joinCommaColimit_over [C.Quasicategory]
    (p : (Δ[0] : SSet.{u}) ⟶ C) (d : J ⟶ joinComma (fullSubcategory C P).ι p)
    (c : simplicialRightCone J ⟶ C)
    (hbase : simplicialRightConeDiagram.app J ≫ c = d ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection p)
    (hc : IsColimitDiagram c)
    (hP : P (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex J)))) :
    ∃ b : simplicialRightCone J ⟶ joinComma (fullSubcategory C P).ι p,
      simplicialRightConeDiagram.app J ≫ b = d ∧
        b ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection p = c ∧ IsColimitDiagram b := by
  let a := pullback.fst (simplicialOvercategoryProjection p) (fullSubcategory C P).ι
  let s := pullback.snd (simplicialOvercategoryProjection p) (fullSubcategory C P).ι
  obtain ⟨v, hv, hvc, _⟩ := exists_overcategoryCone_over p (d ≫ a) c
    (hbase.trans (Category.assoc _ _ _).symm) hc
  have hRange : Subcomplex.range c ≤ fullSubcategory C P := by
    apply simplicialJoin_range_le_fullSubcategory
    · change Subcomplex.range (simplicialRightConeDiagram.app J ≫ c) ≤ _
      have h : simplicialRightConeDiagram.app J ≫ c = (d ≫ s) ≫ (fullSubcategory C P).ι := by
        rw [hbase, pullback.condition]
        exact (Category.assoc _ _ _).symm
      rw [h]
      exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
    · change Subcomplex.range (simplicialRightConePoint.app J ≫ c) ≤ _
      apply range_le_fullSubcategory_of_vertices
      intro z
      have hz : z = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      have he := (SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u}))
        (simplicialRightConePoint.app J ≫ c)).symm
      rw [Category.id_comp, SSet.yonedaEquiv_comp] at he
      rw [hz, he]
      exact hP
  let b : simplicialRightCone J ⟶ joinComma (fullSubcategory C P).ι p :=
    pullback.lift v (Subcomplex.lift c hRange) (hvc.trans (Subcomplex.lift_ι _ _).symm)
  have hb : b ≫ a ≫ simplicialOvercategoryProjection p = c := by
    rw [← Category.assoc, pullback.lift_fst]
    exact hvc
  refine ⟨b, ?_, hb, isColimitDiagram_joinComma_of_isColimitDiagram_ambient P p b (hb.symm ▸ hc)⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    exact hv
  · apply (cancel_mono (fullSubcategory C P).ι).1
    simp only [Category.assoc]
    rw [pullback.lift_snd_assoc, Subcomplex.lift_ι, ← pullback.condition]
    exact hbase

/-- The compact objects at the chosen rank, tested on filtered shapes in the
ambient universe. The full subcategory is `kappaCompactObjectSubcategory`. -/
abbrev compactVertices (C : SSet.{u}) (τ : Cardinal.{v}) : ObjectProperty C.HomotopyCategory :=
  fun x ↦ IsKappaCompactObject.{u, v, u} τ (SSet.HomotopyCategory.objEquiv x)

/-- For the compact-generator slice, the ambient cone lifts as soon as
its original apex is compact, independently of how compactness was proved. -/
theorem exists_compactGeneratorSliceColimit_over [C.Quasicategory] {τ : Cardinal.{v}}
    (p : (Δ[0] : SSet.{u}) ⟶ C)
    (d : J ⟶ joinComma (fullSubcategory C (compactVertices C τ)).ι p) (c : simplicialRightCone J ⟶ C)
    (hbase : simplicialRightConeDiagram.app J ≫ c = d ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection p)
    (hc : IsColimitDiagram c)
    (hcompact : IsKappaCompactObject.{u, v, u} τ
      (SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ c))) :
    ∃ b : simplicialRightCone J ⟶ joinComma (fullSubcategory C (compactVertices C τ)).ι p,
      simplicialRightConeDiagram.app J ≫ b = d ∧
        b ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection p = c ∧ IsColimitDiagram b := by
  apply exists_joinCommaColimit_over (compactVertices C τ) p d c hbase hc
  have e : c.app (op ⦋0⦌) (simplicialRightConeVertex J) =
      SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ c) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  change IsKappaCompactObject.{u, v, u} τ (c.app (op ⦋0⦌) (simplicialRightConeVertex J))
  rw [e]
  exact hcompact

/-- A chosen presentation cone ending at the original point gives a map
to the literal generator comma. -/
def joinCommaOfCone (i : D ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) (d : J ⟶ D)
    (c : simplicialRightCone J ⟶ C) (hbase : simplicialRightConeDiagram.app J ≫ c = d ≫ i)
    (htip : simplicialRightConePoint.app J ≫ c = x) : J ⟶ joinComma i x :=
  let e := simplicialOvercategoryHomEquiv x J
  let a := e.symm ⟨c, htip⟩
  pullback.lift a d (by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact hbase)

@[reassoc (attr := simp)]
theorem joinCommaOfCone_source (i : D ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) (d : J ⟶ D)
    (c : simplicialRightCone J ⟶ C) (hbase : simplicialRightConeDiagram.app J ≫ c = d ≫ i)
    (htip : simplicialRightConePoint.app J ≫ c = x) :
    joinCommaOfCone i x d c hbase htip ≫ pullback.snd _ _ = d :=
  pullback.lift_snd _ _ _

/-- On a specified presentation of the vertex, the entire restriction of
the canonical slice cone is exactly the presentation cone. -/
theorem joinCommaOfCone_canonicalCone (i : D ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (d : J ⟶ D) (c : simplicialRightCone J ⟶ C)
    (hbase : simplicialRightConeDiagram.app J ≫ c = d ≫ i)
    (htip : simplicialRightConePoint.app J ≫ c = x) :
    simplicialRightConeFunctor.map (joinCommaOfCone i x d c hbase htip) ≫ joinCommaCone i x = c := by
  unfold joinCommaCone
  change simplicialJoinBifunctor.map
    (joinCommaOfCone i x d c hbase htip ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialOvercategoryHomEquiv x _ (pullback.fst (simplicialOvercategoryProjection x) i)).val = c
  rw [← simplicialOvercategoryHomEquiv_naturality, joinCommaOfCone, pullback.lift_fst,
    Equiv.apply_symm_apply]

/-- A cofinal presentation of the original vertex identifies the colimit
test on its chosen cone with that on the canonical generator slice. -/
theorem isColimitDiagram_joinCommaCone_iff_of_cofinal_presentation [C.Quasicategory]
    (i : D ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) (d : J ⟶ D) (c : simplicialRightCone J ⟶ C)
    (hbase : simplicialRightConeDiagram.app J ≫ c = d ≫ i)
    (htip : simplicialRightConePoint.app J ≫ c = x)
    (hcof : IsCofinal (joinCommaOfCone i x d c hbase htip)) :
    IsColimitDiagram (joinCommaCone i x) ↔ IsColimitDiagram c :=
  (hcof.isColimitDiagram_reindex_iff (joinCommaCone i x)).symm.trans
    (congrArg (IsColimitDiagram (K := J)) (joinCommaOfCone_canonicalCone i x d c hbase htip)).to_iff

end

end HigherToposTheory.FunctorAccessibility
