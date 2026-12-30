module

public import HigherToposTheory.Chapter7.CalibratedRationalOverconvergence

import Mathlib.CategoryTheory.Filtered.Final
import all HigherToposTheory.Chapter7.CalibratedValuativeQuotient

/-!
# Restriction of set-valued overconvergence to a rational chart

The smaller map has source the original open chart and target its literal rank-one image.
A generization of a point of the chart still lies in the chart, even when some of the
point's other refinements lie outside. Mathlib's stalk comparison identifies the local
test with the original stalk maps at the points of the chart. For a compact chart, the
mounted wide-neighborhood theorem applies to the smaller map. Tracing ambient wide
neighborhoods of a domain contained in the chart gives a final functor. In the
restriction of the ambient sheaf, evaluation on a trace is evaluation on the original
intersection, by `Opens.functor_map_eq_inf`. Composing this trace with the final
rational enlargement functor gives the classical test on the chart.
-/

public section

open CategoryTheory Limits Opposite Set TopCat TopologicalSpace Topology

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

variable {X Y : TopCat.{u}} (p : X ⟶ Y) (U : Opens X)

/-- The restriction to an open chart with the literal image as target. -/
@[expose] def openChartMap : (Opens.toTopCat X).obj U ⟶ TopCat.of (p '' (U : Set X)) :=
  TopCat.ofHom ⟨fun x ↦ ⟨p x.val, x.val, x.property, rfl⟩,
    (p.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

variable (η : Y → X) (hgen : ∀ x : X, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y)

/-- The original chosen generic point lies in every open containing one of its
specializations. This lifts the section to the actual image of the chart. -/
@[expose] def openChartGeneric (y : p '' (U : Set X)) : U :=
  ⟨η y.val, by
    obtain ⟨x, hx, he⟩ := y.property
    rw [← he]
    exact (hgen x).mem_open U.isOpen hx⟩

theorem openChartGeneric_specializes (x : U) :
    openChartGeneric p U η hgen (openChartMap p U x) ⤳ x :=
  (subtype_specializes_iff _ _).2 (hgen x.val)

include hη in
theorem openChartMap_generic (y : p '' (U : Set X)) :
    openChartMap p U (openChartGeneric p U η hgen y) = y :=
  Subtype.ext (hη y.val)

/-- Restriction computed on the original opens, via the open embedding. -/
noncomputable abbrev openChartRestriction (F : X.Sheaf (Type u)) :=
  (U.isOpenEmbedding.sheafPullback (Type u)).obj F

set_option backward.isDefEq.respectTransparency false in
/-- On the genuine smaller map, the stalk condition is precisely the original
generization-stalk test at points belonging to the chart. -/
theorem overconvergent_chartPullback_iff (F : X.Sheaf (Type u)) :
    Overconvergent (openChartMap p U) (openChartGeneric p U η hgen)
      (openChartGeneric_specializes p U η hgen)
      ((TopCat.Sheaf.pullback (Type u) U.inclusion').obj F) ↔
    ∀ x : U, IsIso (F.presheaf.stalkSpecializes (hgen x.val)) := by
  unfold Overconvergent
  refine forall_congr' fun x ↦ ?_
  let z := openChartGeneric p U η hgen (openChartMap p U x)
  let g : z ⤳ x := openChartGeneric_specializes p U η hgen x
  let a := stalkComparison U.inclusion' F x
  let b := stalkComparison U.inclusion' F z
  let r := ((TopCat.Sheaf.pullback (Type u) U.inclusion').obj F).presheaf.stalkSpecializes g
  let s := F.presheaf.stalkSpecializes (hgen x.val)
  have : IsIso a := isIso_stalkComparison U.inclusion' F x
  have : IsIso b := isIso_stalkComparison U.inclusion' F z
  have h : a ≫ r = s ≫ b := stalkComparison_specializes U.inclusion' F g
  change IsIso r ↔ IsIso s
  constructor
  · intro hr
    have : IsIso (s ≫ b) := h ▸ inferInstanceAs (IsIso (a ≫ r))
    exact IsIso.of_isIso_comp_right s b
  · intro hs
    have : IsIso (a ≫ r) := h.symm ▸ inferInstanceAs (IsIso (s ≫ b))
    exact IsIso.of_isIso_comp_left a r

/-- The same stalk test for restriction evaluated by the actual images of opens. -/
theorem overconvergent_chartRestriction_iff (F : X.Sheaf (Type u)) :
    Overconvergent (openChartMap p U) (openChartGeneric p U η hgen)
      (openChartGeneric_specializes p U η hgen) (openChartRestriction U F) ↔
    ∀ x : U, IsIso (F.presheaf.stalkSpecializes (hgen x.val)) := by
  let e := (U.isOpenEmbedding.sheafPullbackIso (Type u)).app F
  exact (⟨Overconvergent.of_iso _ _ _ e.inv, Overconvergent.of_iso _ _ _ e.hom⟩ :
    _ ↔ _).trans (overconvergent_chartPullback_iff p U η hgen F)

include hη in
set_option backward.isDefEq.respectTransparency false in
/-- Intrinsic readback on the compact smaller chart detects the ambient stalk
condition restricted to that chart. -/
theorem chartWideReadback_iff [PrespectralSpace X] [QuasiSeparatedSpace X] [T2Space Y]
    (hU : IsCompact (U : Set X)) (F : X.Sheaf (Type u)) :
    (∀ V : Opens U, IsCompact (V : Set U) →
      Nonempty (IsColimit (wideNeighborhoodReadback (openChartMap p U)
        (openChartRestriction U F).presheaf V))) ↔
    ∀ x : U, IsIso (F.presheaf.stalkSpecializes (hgen x.val)) := by
  let q := openChartMap p U
  let η' := openChartGeneric p U η hgen
  let hg := openChartGeneric_specializes p U η hgen
  let hs := openChartMap_generic p U η hgen hη
  let G := openChartRestriction U F
  let : CompactSpace ↑((Opens.toTopCat X).obj U) := isCompact_iff_compactSpace.mp hU
  let : CompactSpace ↑(TopCat.of (p '' (U : Set X))) :=
    isCompact_iff_compactSpace.mp (hU.image p.hom.continuous)
  let : PrespectralSpace ↑((Opens.toTopCat X).obj U) := U.isOpenEmbedding.prespectralSpace
  let : QuasiSeparatedSpace ↑((Opens.toTopCat X).obj U) := U.isOpenEmbedding.quasiSeparatedSpace
  have hc : IsClosedMap q := q.hom.continuous.isClosedMap
  rw [← overconvergent_chartRestriction_iff p U η hgen F]
  exact ⟨fun h ↦ overconvergent_of_wideNeighborhoodReadback q η' hg hs hc
      (PrespectralSpace.isBasis_opens ↑((Opens.toTopCat X).obj U)) G h,
    fun h V hV ↦ wideNeighborhoodReadback_of_overconvergent q η' hg hs G hc h V hV⟩

variable (K : Opens X)

/-- Tracing an ambient wide neighborhood gives a wide neighborhood for the
corestricted chart map. -/
theorem isWideNeighborhood_trace {W : Opens X} (hW : IsWideNeighborhood p K W) :
    IsWideNeighborhood (openChartMap p U) ((Opens.map U.inclusion').obj K)
      ((Opens.map U.inclusion').obj W) := by
  rintro x ⟨z, hz, h⟩
  exact hW ⟨z.val, hz, congrArg Subtype.val h⟩

/-- The trace functor on the original wide-neighborhood systems. -/
noncomputable abbrev wideNeighborhoodTrace :
    (WideNeighborhoods p K)ᵒᵖ ⥤
      (WideNeighborhoods (openChartMap p U) ((Opens.map U.inclusion').obj K))ᵒᵖ :=
  (Monotone.functor (f := fun W : WideNeighborhoods p K ↦
    ⟨(Opens.map U.inclusion').obj W.val, isWideNeighborhood_trace p U K W.property⟩)
    (fun _ _ h ↦ ((Opens.map U.inclusion').map (homOfLE h)).le)).op

set_option backward.isDefEq.respectTransparency false in
/-- For a compact chart, the traces of ambient wide neighborhoods of a domain
in the chart are cofinal. The ambient lift avoids the image of the complement
of the smaller neighborhood inside the chart. -/
theorem wideNeighborhoodTrace_final [T2Space Y] (hU : IsCompact (U : Set X)) (hKU : K ≤ U) :
    (wideNeighborhoodTrace p U K).Final := by
  let : CompactSpace ↑((Opens.toTopCat X).obj U) := isCompact_iff_compactSpace.mp hU
  refine Functor.final_of_exists_of_isFiltered _ (fun V ↦ ?_) (fun {_ W} f g ↦
    ⟨W, 𝟙 W, congrArg (fun k ↦ k ≫ _) (Subsingleton.elim f g)⟩)
  let B := (p ∘ U.inclusion') '' (V.unop.val : Set ↑((Opens.toTopCat X).obj U))ᶜ
  have hB : IsClosed B := ((V.unop.val.isOpen.isClosed_compl.isCompact).image
    (p.hom.continuous.comp U.inclusion'.hom.continuous)).isClosed
  let W : Opens X := ⟨p ⁻¹' Bᶜ, hB.isOpen_compl.preimage p.hom.continuous⟩
  have hw : IsWideNeighborhood p K W := by
    rintro x ⟨z, hz, he⟩ ⟨w, hw, hew⟩
    exact hw (V.unop.property
      ⟨⟨z, hKU hz⟩, hz, Subtype.ext (he.trans hew.symm)⟩)
  have hle : (Opens.map U.inclusion').obj W ≤ V.unop.val := by
    intro x hx
    by_contra hn
    exact hx ⟨x, hn, rfl⟩
  exact ⟨op ⟨W, hw⟩, ⟨(homOfLE hle).op⟩⟩

/-- The restricted ambient cocone uses the original sheaf on the actual
intersections with the chart. Here it is expressed by the trace functor. -/
noncomputable abbrev restrictedWideNeighborhoodReadback (F : X.Sheaf (Type u)) :=
  (wideNeighborhoodReadback (openChartMap p U) (openChartRestriction U F).presheaf
    ((Opens.map U.inclusion').obj K)).whisker (wideNeighborhoodTrace p U K)

/-- The restricted ambient cocone and the intrinsic smaller-chart cocone have
equivalent colimit conditions. -/
noncomputable def restrictedWideNeighborhoodReadbackEquiv [T2Space Y]
    (hU : IsCompact (U : Set X)) (hKU : K ≤ U) (F : X.Sheaf (Type u)) :
    IsColimit (restrictedWideNeighborhoodReadback p U K F) ≃
      IsColimit (wideNeighborhoodReadback (openChartMap p U)
        (openChartRestriction U F).presheaf ((Opens.map U.inclusion').obj K)) :=
  haveI := wideNeighborhoodTrace_final p U K hU hKU
  Functor.Final.isColimitWhiskerEquiv _ _

end HigherToposTheory.SpectralQuotientSheafDescent

namespace HigherToposTheory.CalibratedValuativeQuotient.CalibrationData

open HigherToposTheory.BoundedSpectrum HigherToposTheory.RationalValuationTopology
open HigherToposTheory.SpectralQuotientSheafDescent
open HigherToposTheory.SpectralValuativeQuotient (nativeMap)
open scoped NNReal

variable {A K X : Type u} {G : X → Type u}
  [CommRing A] [Field K] [PseudoMetricSpace A] [IsTopologicalRing A]
  [TopologicalSpace X] [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)]
  [∀ x, IsOrderedAddMonoid (G x)]
  {v : (x : X) → AddValuation A (WithTop (G x))} {i : K →+* A}
  {rk : K →*₀ ℝ≥0} {N : Control A} (D : CalibrationData v i rk N)
  (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v)
  (realize : ∀ q : Points i (fun c ↦ (rk c : ℝ)) N, ∃ x : X,
    (v x).IsEquiv (D.rankOneRepresentative q))

/-- The classical restriction cocone from the traces of the actual rational
enlargements to the test domain in the smaller chart. -/
noncomputable abbrev rationalWideningTraceReadback (U : Opens (TopCat.of X))
    (d : A) (bs : List A) (ha : Admits d bs) (F : (TopCat.of X).Sheaf (Type u)) :=
  (restrictedWideNeighborhoodReadback (nativeMap (D.pointMap hTop)) U
    (rationalOpen (v := v) hTop d bs ha) F).whisker
    (D.rationalWideningInclusion hTop d bs ha)

include realize in
/-- Readback along the traces of the actual enlarged rationals agrees with
readback on the intrinsic wide neighborhoods of the smaller chart. -/
noncomputable def rationalWideningTraceReadbackEquiv [CompactSpace X]
    (U : Opens (TopCat.of X)) (hU : IsCompact (U : Set X)) (d : A) (bs : List A)
    (ha : Admits d bs) (hle : rationalOpen (v := v) hTop d bs ha ≤ U)
    (F : (TopCat.of X).Sheaf (Type u)) :
    IsColimit (D.rationalWideningTraceReadback hTop U d bs ha F) ≃
      IsColimit (wideNeighborhoodReadback (openChartMap (nativeMap (D.pointMap hTop)) U)
        (openChartRestriction U F).presheaf
        ((Opens.map U.inclusion').obj (rationalOpen (v := v) hTop d bs ha))) :=
  haveI := D.rationalWideningInclusion_final hTop realize d bs ha
  (Functor.Final.isColimitWhiskerEquiv _ _).trans
    (restrictedWideNeighborhoodReadbackEquiv (nativeMap (D.pointMap hTop)) U _ hU hle F)

omit [PseudoMetricSpace A] [IsTopologicalRing A] in
/-- Rational domains contained in the chart give a basis on the chart itself. -/
theorem rational_open_basis_in_chart (U : Opens (TopCat.of X)) :
    Opens.IsBasis {V : Opens ↑((Opens.toTopCat (TopCat.of X)).obj U) |
      ∃ d bs, ∃ ha : Admits d bs, rationalOpen (v := v) hTop d bs ha ≤ U ∧
        (Opens.map U.inclusion').obj (rationalOpen (v := v) hTop d bs ha) = V} := by
  apply Opens.isBasis_iff_nbhd.2
  intro V x hx
  let V' := U.isOpenEmbedding.functor.obj V
  have hx' : x.val ∈ V' := ⟨x, hx, rfl⟩
  obtain ⟨L, ⟨d, bs, ha, rfl⟩, hxL, hLV'⟩ :=
    Opens.isBasis_iff_nbhd.1 (rationalDomains_isBasis (v := v) hTop) hx'
  have hLU : rationalOpen (v := v) hTop d bs ha ≤ U := by
    intro z hz
    obtain ⟨w, _, hw⟩ := hLV' hz
    rw [← hw]
    exact w.property
  refine ⟨_, ⟨d, bs, ha, hLU, rfl⟩, hxL, ?_⟩
  rw [← Opens.map_functor_eq V]
  exact ((Opens.map U.inclusion').map (homOfLE hLV')).le

set_option backward.isDefEq.respectTransparency false in
/-- On a compact smaller rational chart, the traces of the classical rational
enlargements test exactly the ambient generization maps at points of that chart. -/
theorem rationalChartTraceReadback_iff [CompactSpace X] [PrespectralSpace X] [QuasiSeparatedSpace X]
    (d₀ : A) (bs₀ : List A) (ha₀ : Admits d₀ bs₀)
    (hCompact : ∀ d bs (ha : Admits d bs),
      rationalOpen (v := v) hTop d bs ha ≤ rationalOpen (v := v) hTop d₀ bs₀ ha₀ →
      IsCompact (domain v d bs))
    (F : (TopCat.of X).Sheaf (Type u)) :
    (∀ d bs (ha : Admits d bs),
      rationalOpen (v := v) hTop d bs ha ≤ rationalOpen (v := v) hTop d₀ bs₀ ha₀ →
      Nonempty (IsColimit (D.rationalWideningTraceReadback hTop
        (rationalOpen (v := v) hTop d₀ bs₀ ha₀) d bs ha F))) ↔
    ∀ x : rationalOpen (v := v) hTop d₀ bs₀ ha₀,
      IsIso (F.presheaf.stalkSpecializes (D.rankOneSection_specializes hTop realize x.val)) := by
  let U : Opens (TopCat.of X) := rationalOpen (v := v) hTop d₀ bs₀ ha₀
  let p := nativeMap (D.pointMap hTop)
  let q := openChartMap p U
  let η := D.rankOneSection realize
  let hg := D.rankOneSection_specializes hTop realize
  have hs (y : Points i (fun c ↦ (rk c : ℝ)) N) : p (η y) = y := by
    exact D.point_rankOneSection realize y
  have hU : IsCompact (U : Set X) := hCompact d₀ bs₀ ha₀ le_rfl
  let : CompactSpace ↑((Opens.toTopCat (TopCat.of X)).obj U) :=
    isCompact_iff_compactSpace.mp hU
  have hc : IsClosedMap q := q.hom.continuous.isClosedMap
  constructor
  · intro h
    apply (overconvergent_chartRestriction_iff p U η hg F).1
    apply overconvergent_of_wideNeighborhoodReadback q _ _ (openChartMap_generic p U η hg hs)
      hc (rational_open_basis_in_chart (v := v) hTop U) _
    rintro _ ⟨d, bs, ha, hle, rfl⟩
    exact (h d bs ha hle).map (D.rationalWideningTraceReadbackEquiv hTop realize U hU d bs ha hle F)
  · intro h d bs ha hle
    let V := (Opens.map U.inclusion').obj (rationalOpen (v := v) hTop d bs ha)
    have hV : IsCompact (V : Set ↑((Opens.toTopCat (TopCat.of X)).obj U)) := by
      apply U.isOpenEmbedding.isInducing.isCompact_preimage' (hCompact d bs ha hle)
      rw [Opens.set_range_inclusion' U]
      exact hle
    exact ((chartWideReadback_iff p U η hg hs hU F).2 h V hV).map
      (D.rationalWideningTraceReadbackEquiv hTop realize U hU d bs ha hle F).symm

end HigherToposTheory.CalibratedValuativeQuotient.CalibrationData
