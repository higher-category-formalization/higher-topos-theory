module

import all HigherToposTheory.Chapter6.SpacesUniversalColimits
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalRepresentativeIdentification
import all HigherToposTheory.Chapter6.SpacesDescent.KanOriginalOverEdge
import all HigherToposTheory.Chapter6.SpacesDescent.KanSliceChartIso
import all HigherToposTheory.Chapter6.SpacesDescent.KanPostcomposeProjection
import all HigherToposTheory.Chapter6.OriginalHemisphere.KanReindexingAssembly
import all LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback

open CategoryTheory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open BifibrantSliceNerve KanAmbientComparison

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "V" => SSet.{u}
local notation "W" => SSet.{u+1}
local notation "S" => spaces.{u}

local instance (priority := 2000) : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance : ModelCategory V := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

local notation "D" => liftedModelEnrichment.{u,u+1,u} V
local notation "B" => DerivedQuillenAdjunction.bifibrant D
local notation "ι" => DerivedQuillenAdjunction.bifibrantInclusion D
local notation "U" => ForgetEnrichment W D

private abbrev ambientVertex (a : B) : S _⦋0⦌ :=
  ambientNerveIso.hom.app _ (objectVertex a)

private def ambientEdge {a b : B} (m : ForgetEnrichment.of W a ⟶ ForgetEnrichment.of W b) :
    Edge (ambientVertex a) (ambientVertex b) :=
  (ordinaryPointEdge (C := B) m).map ambientNerveIso.hom

private theorem ambientVertex_surjective : Function.Surjective (ambientVertex.{u}) := by
  intro x
  let t := ambientNerveIso.inv.app _ x
  refine ⟨coherentNerveVertexEquiv B t, ?_⟩
  change ambientNerveIso.hom.app _ ((coherentNerveVertexEquiv B).symm
    (coherentNerveVertexEquiv B t)) = x
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun k : S ⟶ S ↦ k.app _ x) ambientNerveIso.inv_hom_id

private theorem ambientEdge_surjective {a b : B} (e : Edge (ambientVertex a) (ambientVertex b)) :
    ∃ m : ForgetEnrichment.of W a ⟶ ForgetEnrichment.of W b, ambientEdge m = e := by
  let k := SSet.yonedaEquiv.symm e.edge ≫ ambientNerveIso.inv
  let E : (ForgetEnrichment.of W a ⟶ ForgetEnrichment.of W b) ≃ CoherentNerveEdge a b :=
    (eHomEquiv W).trans ((SSet.unitHomEquiv _).trans (coherentNerveEdgeEquiv a b).symm)
  have hface (v : (simplicialNerveFunctor.obj B) _⦋0⦌) :
      (SSet.const (ambientNerveIso.hom.app _ v) : (Δ[0] : W) ⟶ S) ≫
        ambientNerveIso.inv = SSet.const v := by
    rw [← SSet.const_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let t : CoherentNerveEdge a b := ⟨k, by
    constructor
    · change coherentNerveVertexEquiv B (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ k)) = a
      rw [show stdSimplex.δ (1 : Fin 2) ≫ k = SSet.const (objectVertex a) by
        rw [← Category.assoc, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, hface]]
      exact (congrArg (coherentNerveVertexEquiv B) (SSet.yonedaEquiv_const _)).trans
        ((coherentNerveVertexEquiv B).apply_symm_apply a)
    · change coherentNerveVertexEquiv B (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ k)) = b
      rw [show stdSimplex.δ (0 : Fin 2) ≫ k = SSet.const (objectVertex b) by
        rw [← Category.assoc, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, hface]]
      exact (congrArg (coherentNerveVertexEquiv B) (SSet.yonedaEquiv_const _)).trans
        ((coherentNerveVertexEquiv B).apply_symm_apply b)⟩
  refine ⟨E.symm t, Edge.ext (SSet.yonedaEquiv.symm.injective ?_)⟩
  rw [ambientEdge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (E (E.symm t)).val) ≫
    ambientNerveIso.hom = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact Category.assoc _ _ _ |>.trans (by rw [Iso.inv_hom_id, Category.comp_id])

set_option maxHeartbeats 600000 in
private theorem ambientEdge_comp {a b c : B}
    (m : ForgetEnrichment.of W a ⟶ ForgetEnrichment.of W b)
    (n : ForgetEnrichment.of W b ⟶ ForgetEnrichment.of W c) :
    Nonempty (Edge.CompStruct (ambientEdge m) (ambientEdge n) (ambientEdge (m ≫ n))) := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff m n (m ≫ n)).2 rfl
  let t' := t.map (ordinaryToSimplicialNerve (ForgetEnrichment W B))
  let T : Edge.CompStruct (ordinaryPointEdge (C := B) m) (ordinaryPointEdge (C := B) n)
      (ordinaryPointEdge (C := B) (m ≫ n)) :=
    ⟨t'.simplex, t'.d₂.trans (congrArg Edge.edge (ordinaryNerve_edge m)),
      t'.d₀.trans (congrArg Edge.edge (ordinaryNerve_edge n)),
      t'.d₁.trans (congrArg Edge.edge (ordinaryNerve_edge (m ≫ n)))⟩
  exact ⟨T.map ambientNerveIso.hom⟩

private abbrev modelMap {a b : B}
    (m : ForgetEnrichment.of W a ⟶ ForgetEnrichment.of W b) : modelObject a ⟶ modelObject b :=
  (down V).functor.map ((ι).forget.map m)

private theorem factorAmbientMap {a b : B}
    (m : ForgetEnrichment.of W a ⟶ ForgetEnrichment.of W b) :
    ∃ (c : B) (j : ForgetEnrichment.of W a ⟶ ForgetEnrichment.of W c)
      (p : ForgetEnrichment.of W c ⟶ ForgetEnrichment.of W b),
      j ≫ p = m ∧ IsIso (HomotopyCategory.homMk (ambientEdge j)) ∧ Fibration (modelMap p) := by
  let l : ForgetEnrichment.of W a.val ⟶ ForgetEnrichment.of W b.val := (ι).forget.map m
  let M := MorphismProperty.factorizationData (trivialCofibrations U) (fibrations U) l
  let : IsCofibrant (ForgetEnrichment.of W a.val) := a.property.1
  let : IsFibrant (ForgetEnrichment.of W b.val) := b.property.2
  obtain ⟨hi, hi'⟩ := (mem_trivialCofibrations_iff M.i).1 M.hi
  let : Cofibration M.i := hi
  let : Fibration M.p := (fibration_iff _).2 M.hp
  let c : B := ⟨ForgetEnrichment.to W M.Z, isCofibrant_of_cofibration M.i, isFibrant_of_fibration M.p⟩
  let j := restrictMap (a := a) (b := c) M.i
  let p := restrictMap (a := c) (b := b) M.p
  have hj := restrictMap_ι (a := a) (b := c) M.i
  have hp := restrictMap_ι (a := c) (b := b) M.p
  have hh : IsIso (ordinaryPointHom (C := B) j) :=
    trivialCofibration_ordinaryPointHom_isIso kanModelHomAxiom j (hj.symm ▸ hi) (hj.symm ▸ hi')
  refine ⟨c, j, p, inclusion_injective ?_, ?_, ?_⟩
  · rw [Functor.map_comp, hj, hp, M.fac]
  · change IsIso ((SSet.mapHomotopyCategory ambientNerveIso.hom).map (ordinaryPointHom (C := B) j))
    infer_instance
  · change Fibration ((down V).functor.map ((ι).forget.map p))
    exact (fibration_iff _).2 (hp.symm ▸ M.hp)

local notation "⟪" e "⟫" => HomotopyCategory.homMk e

/-- A strict Kan triangle carrying the three specified original faces. The
two comparisons toward the replacement are equivalences. The upper and
lower comparison triangles retain the specified horizontal edges. -/
structure CommonKanTriangle {x y z : S _⦋0⦌} (f : Edge x y) (g : Edge y z) (h : Edge x z) where
  X : B
  Y : B
  Z : B
  p : ForgetEnrichment.of W X ⟶ ForgetEnrichment.of W Y
  q : ForgetEnrichment.of W Y ⟶ ForgetEnrichment.of W Z
  pFibration : Fibration (modelMap p)
  qFibration : Fibration (modelMap q)
  target : ambientVertex Z = z
  jX : Edge x (ambientVertex X)
  jY : Edge y (ambientVertex Y)
  jXEquivalence : IsIso ⟪jX⟫
  jYEquivalence : IsIso ⟪jY⟫
  k : Edge x (ambientVertex Y)
  top : Edge.CompStruct f jY k
  bottom : Edge.CompStruct jX (ambientEdge p) k
  right : Edge.CompStruct jY ((ambientEdge q).ofEq rfl target) g
  composite : Nonempty (Edge.CompStruct jX ((ambientEdge (p ≫ q)).ofEq rfl target) h)

/-- Factor the two successive maps with one shared middle replacement.
The supplied composite is compared using its supplied 2-simplex. -/
theorem exists_commonKanTriangle {x y z : S _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (σ : Edge.CompStruct f g h) :
    Nonempty (CommonKanTriangle f g h) := by
  obtain ⟨a, rfl⟩ := ambientVertex_surjective x
  obtain ⟨b, rfl⟩ := ambientVertex_surjective y
  obtain ⟨c, rfl⟩ := ambientVertex_surjective z
  obtain ⟨m, rfl⟩ := ambientEdge_surjective f
  obtain ⟨n, rfl⟩ := ambientEdge_surjective g
  obtain ⟨Y, j, q, rfl, hj, hq⟩ := factorAmbientMap n
  obtain ⟨X, i, p, hm, hi, hp⟩ := factorAmbientMap (m ≫ j)
  let t := ambientEdge (m ≫ j)
  let T := (ambientEdge_comp m j).some
  let T' := (ambientEdge_comp i p).some.ofEq rfl rfl (congrArg (fun k ↦ (ambientEdge k).edge) hm)
  let R := (ambientEdge_comp j q).some
  refine ⟨⟨X, Y, c, p, q, hp, hq, rfl, ambientEdge i, ambientEdge j, hi, hj,
    t, T, T', R, ?_⟩⟩
  apply LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
  change ⟪ambientEdge i⟫ ≫ ⟪ambientEdge (p ≫ q)⟫ = _
  rw [← HomotopyCategory.homMk_comp_homMk (ambientEdge_comp p q).some,
    ← Category.assoc, HomotopyCategory.homMk_comp_homMk T',
    ← HomotopyCategory.homMk_comp_homMk T, Category.assoc,
    HomotopyCategory.homMk_comp_homMk R, HomotopyCategory.homMk_comp_homMk σ]

private theorem ambientEdge_modelMap {a b : B}
    (m : ForgetEnrichment.of W a ⟶ ForgetEnrichment.of W b) :
    kanOriginalEdge (modelObject_bifibrant a) (modelObject_bifibrant b) (modelMap m) =
      SSet.yonedaEquiv.symm (ambientEdge m).edge := by
  let ha := modelObject_bifibrant a
  let hb := modelObject_bifibrant b
  let l : ForgetEnrichment.of W (liftedApex V (modelObject a) ha) ⟶
      ForgetEnrichment.of W (liftedApex V (modelObject b) hb) := m
  have hl : liftedKanArrow ha hb (modelMap m) = l := inclusion_injective
    ((down V).functor.map_injective (liftedKanArrow_original ha hb (modelMap m)))
  change (coherentNerveEdgeOfPoint (C := B) (eHomEquiv W
    (liftedKanArrow ha hb (modelMap m)))).val ≫ ambientNerveIso.hom = _
  rw [hl, ambientEdge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  exact congrArg (· ≫ ambientNerveIso.hom) (Equiv.symm_apply_apply SSet.yonedaEquiv
    (coherentNerveEdgeOfPoint (C := B) (eHomEquiv W l)).val).symm

private theorem ambientVertex_point (a : B) :
    originalEndpointPoint (modelObject a) (modelObject_bifibrant a) ≫ ambientNerveIso.hom =
      pointClass (ambientVertex a) := by
  have ha : originalEndpointPoint (modelObject a) (modelObject_bifibrant a) =
      SSet.const (objectVertex a) := by
    change EnrichedOver.nervePoint (ForgetEnrichment.of W (liftedApex V
      (modelObject a) (modelObject_bifibrant a))) = _
    rw [modelObject_lifted]
    exact (nativeVertex_eq_nervePoint a).symm
  rw [ha, SSet.const_comp]

open KanSliceBaseChange

/-- A fixed endpoint chart from the provider's Kan slice to the original
slice. It depends only on the endpoint, so the two strict fibrations use
the same chart at their shared object. -/
def ambientSliceChart (a : B) : nerve (modelObject a) ⟶ pointSlice S (ambientVertex a) :=
  (simplicialNerveFunctor.mapIso (kanSliceChartIso (modelObject_bifibrant a))).inv ≫
    kanOriginalSliceComparison (modelObject_bifibrant a) (ambientVertex_point a)

theorem ambientSliceChart_equivalence (a : B) : categoricalEquivalences (ambientSliceChart a) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (kanOriginalSliceComparison_equivalence _ _)

set_option maxHeartbeats 850000 in
/-- With endpoint charts fixed, the actual right mate agrees with the
strict pullback of a fibrational edge in the common model. -/
theorem ambientSliceChart_mate {a b : B}
    (m : ForgetEnrichment.of W a ⟶ ForgetEnrichment.of W b) [Fibration (modelMap m)]
    (G : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm (ambientEdge m).edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm (ambientEdge m).edge) 0))
    (hG : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm (ambientEdge m).edge)).IsAssociatedRight G) :
    AreHomotopic (nervePullback (modelMap m) ≫ ambientSliceChart a)
      (ambientSliceChart b ≫ typedSlicePullback (ambientEdge m) G) := by
  let ha := modelObject_bifibrant a
  let hb := modelObject_bifibrant b
  let p := modelMap m
  let e := SSet.yonedaEquiv.symm (ambientEdge m).edge
  have he : kanOriginalEdge ha hb p = e := ambientEdge_modelMap m
  have HE {e' : (Δ[1] : W) ⟶ S} (h' : kanOriginalEdge ha hb p = e')
      (G' : simplicialOvercategory (edgeEndpointPoint e' 1) ⟶
        simplicialOvercategory (edgeEndpointPoint e' 0))
      (hG' : (slicePullbackCorrespondence e').IsAssociatedRight G') :
      ∀ (h₀ : originalEndpointPoint _ ha ≫ ambientNerveIso.hom = edgeEndpointPoint e' 0)
        (h₁ : originalEndpointPoint _ hb ≫ ambientNerveIso.hom = edgeEndpointPoint e' 1),
        AreHomotopic (nervePullback p ≫
          (simplicialNerveFunctor.mapIso (kanSliceChartIso ha)).inv ≫
            kanOriginalSliceComparison ha h₀)
          (((simplicialNerveFunctor.mapIso (kanSliceChartIso hb)).inv ≫
            kanOriginalSliceComparison hb h₁) ≫ G') := by
    subst e'
    intro h₀ h₁
    obtain ⟨_, _, d, hs, ht⟩ := kanOriginalOverEdge ha hb p
    let ca := simplicialNerveFunctor.mapIso (kanSliceChartIso ha)
    let cb := simplicialNerveFunctor.mapIso (kanSliceChartIso hb)
    let A := ca.inv ≫ kanOriginalSliceComparison ha h₀
    let B' := cb.inv ≫ kanOriginalSliceComparison hb h₁
    have hA : categoricalEquivalences A := categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _) (kanOriginalSliceComparison_equivalence ha h₀)
    have hB : categoricalEquivalences B' := categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _) (kanOriginalSliceComparison_equivalence hb h₁)
    have hc : ca.inv ≫ simplicialNerveFunctor.map (bifibrantPostcompose ha hb p) =
        nervePostcompose p ≫ cb.inv := by
      apply (cancel_mono cb.hom).1
      have hc' : simplicialNerveFunctor.map (bifibrantPostcompose ha hb p) ≫ cb.hom =
          ca.hom ≫ nervePostcompose p := strictSliceChart_nervePostcompose ha hb p
      rw [Category.assoc, hc', Iso.inv_hom_id_assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    have hs' : (ca.inv ≫ d) ≫ overEdgeToSource _ = A := by
      rw [Category.assoc, hs]
    have ht' : (ca.inv ≫ d) ≫ overEdgeToTarget _ = nervePostcompose p ≫ B' := by
      rw [Category.assoc, ht, ← Category.assoc ca.inv, hc, Category.assoc]
    simpa only [A] using spaces_reindexing_mate_of_overEdge p _ (ca.inv ≫ d) A B' hA hB hs' ht' G' hG'
  have hc (a' : B) {v : (Δ[0] : W) ⟶ S}
      (hv : pointClass (ambientVertex a') = v) :
      kanOriginalSliceComparison (modelObject_bifibrant a') ((ambientVertex_point a').trans hv) =
        kanOriginalSliceComparison (modelObject_bifibrant a') (ambientVertex_point a') ≫
          eqToHom (congrArg simplicialOvercategory hv) := by
    subst v
    rw [eqToHom_refl, Category.comp_id]
  have h₀ := (endpoint_zero (ambientEdge m)).symm
  have h₁ := (endpoint_one (ambientEdge m)).symm
  have hc' := (HE he G hG ((ambientVertex_point a).trans h₀)
      ((ambientVertex_point b).trans h₁)).comp_right
    (eqToHom (congrArg simplicialOvercategory (endpoint_zero (ambientEdge m))))
  rw [hc a h₀, hc b h₁] at hc'
  simpa only [ambientSliceChart, typedSlicePullback, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id] using hc'

end
end HigherToposTheory.RelativeHomotopyBoundary
