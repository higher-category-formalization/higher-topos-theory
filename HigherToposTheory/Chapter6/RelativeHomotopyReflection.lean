module

public import HigherToposTheory.Chapter6.RelativeHomotopyTruncation

import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all LeanFormalizations.Quasicategories.EnrichedEquivalence
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# The unit triangle for relative homotopy objects

A morphism into a discrete object factors across the given truncation unit.
The factorization is a composition triangle on the specified edges in the
original quasicategory.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

private abbrev V := SimplicialGeometricHomotopyCategory.{u}

private def homToEnriched {C : SSet.{u}} (a b : C _⦋0⦌) :
    (HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) ≃ (eVertex C a ⟶ eVertex C b) :=
  (hoToForgetEnrichmentFF C).homEquiv.trans
    (Iso.homCongr (eqToIso (hoToForgetEnrichment_obj a)) (eqToIso (hoToForgetEnrichment_obj b)))

private def homEquiv {C : SSet.{u}} (a b : C _⦋0⦌) :
    (HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) ≃
      (𝟙_ V ⟶ (SimplicialMap.homotopyEnrichmentVertex C a ⟶[V]
        SimplicialMap.homotopyEnrichmentVertex C b)) :=
  (homToEnriched a b).trans (eHomEquiv V)

set_option backward.isDefEq.respectTransparency false in
private theorem homEquiv_precomp {C : SSet.{u}} {a b c : C _⦋0⦌}
    (e : Edge a b) (d : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c) :
    homEquiv a c (HomotopyCategory.homMk e ≫ d) =
      homEquiv b c d ≫ homotopyHomPrecompose (homotopyEnrichmentEdge e)
        (SimplicialMap.homotopyEnrichmentVertex C c) := by
  change (eHomEquiv V) (homToEnriched a c (HomotopyCategory.homMk e ≫ d)) =
    (eHomEquiv V) (homToEnriched b c d) ≫ eHomWhiskerRight V (eEdge e) (eVertex C c)
  rw [LeanFormalizations.Quasicategories.EnrichedEquivalence.precomp]
  apply congrArg (eHomEquiv V)
  rw [eEdge_eq]
  simp only [homToEnriched, Equiv.trans_apply, Iso.homCongr_apply, eqToIso.hom, eqToIso.inv,
    Functor.FullyFaithful.homEquiv_apply, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Functor.map_comp]

/-- The unit induces a bijection on homotopy-category morphisms into a local
object, for the very edge supplied as the unit. -/
theorem bijective_precompose_localizationUnit {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {a b c : C _⦋0⦌} (η : Edge a b)
    (hη : IsLocalizationMorphism P (SSet.yonedaEquiv.symm η.edge))
    (hc : P (HomotopyCategory.mk c)) :
    Function.Bijective
      (fun k : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c ↦ HomotopyCategory.homMk η ≫ k) := by
  let p := homotopyHomPrecompose (homotopyEnrichmentEdge η) (SimplicialMap.homotopyEnrichmentVertex C c)
  let : IsIso p := (isLocalizationMorphism_iff_isIso_precompose_edge P η).1 hη |>.2 c hc
  let e := (homEquiv b c).trans ((Iso.homCongr (Iso.refl _) (asIso p)).trans (homEquiv a c).symm)
  convert e.bijective using 1
  funext k
  apply (homEquiv a c).injective
  rw [homEquiv_precomp]
  simp [e, p, Iso.homCongr_apply]

/-- An actual morphism into a local vertex admits a factorization through the
specified unit, witnessed by a 2-simplex with the given unit as a face. -/
theorem exists_unitTriangle {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {a b c : C _⦋0⦌} (η : Edge a b)
    (hη : IsLocalizationMorphism P (SSet.yonedaEquiv.symm η.edge))
    (hc : P (HomotopyCategory.mk c)) (g : Edge a c) :
    ∃ k : Edge b c, Nonempty (Edge.CompStruct η k g) ∧
      ∀ k' : Edge b c, Edge.CompStruct η k' g →
        HomotopyCategory.homMk k' = HomotopyCategory.homMk k := by
  have h := bijective_precompose_localizationUnit P η hη hc
  obtain ⟨m, hm⟩ := h.2 (HomotopyCategory.homMk g)
  obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom m
  have he : HomotopyCategory.homMk η ≫ HomotopyCategory.homMk k = HomotopyCategory.homMk g :=
    hk ▸ hm
  exact ⟨k, ArrowHomotopyComparison.compStruct_of_homMk_comp_eq he,
    fun k' t ↦ h.1 ((HomotopyCategory.homMk_comp_homMk t).trans he.symm)⟩

/-- The pointwise unit square consists of two literal composition triangles
with a shared long edge. Its bottom class is determined by the given units. -/
theorem exists_reflectedUnitSquare {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {a b a' b' : C _⦋0⦌}
    (η : Edge a a') (θ : Edge b b')
    (hη : IsLocalizationMorphism P (SSet.yonedaEquiv.symm η.edge))
    (hθ : IsLocalizationMorphism P (SSet.yonedaEquiv.symm θ.edge)) (f : Edge a b) :
    ∃ g : Edge a' b', ∃ l : Edge a b',
      Nonempty (Edge.CompStruct f θ l) ∧ Nonempty (Edge.CompStruct η g l) ∧
      ∀ g' : Edge a' b', ∀ l' : Edge a b',
        Edge.CompStruct f θ l' → Edge.CompStruct η g' l' →
          HomotopyCategory.homMk g' = HomotopyCategory.homMk g := by
  have hb' := (isLocalizationMorphism_iff_isIso_precompose_edge P θ).1 hθ |>.1
  obtain ⟨l, hl⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk f ≫ HomotopyCategory.homMk θ)
  obtain ⟨g, hg, _⟩ := exists_unitTriangle P η hη hb' l
  refine ⟨g, l, ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hl.symm, hg, ?_⟩
  intro g' l' t u
  apply (bijective_precompose_localizationUnit P η hη hb').1
  exact (HomotopyCategory.homMk_comp_homMk u).trans
    ((HomotopyCategory.homMk_comp_homMk t).symm.trans
      (hl.symm.trans (HomotopyCategory.homMk_comp_homMk hg.some).symm))

/-- An invertible upper edge induces an invertible edge in the pointwise
unit square. The proof uses the given units to factor the inverse. -/
theorem isIso_reflectedUnitSquare {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {a b a' b' : C _⦋0⦌}
    (η : Edge a a') (θ : Edge b b') (f : Edge a b) (g : Edge a' b')
    (hη : IsLocalizationMorphism P (SSet.yonedaEquiv.symm η.edge))
    (hθ : IsLocalizationMorphism P (SSet.yonedaEquiv.symm θ.edge))
    (hf : IsIso (HomotopyCategory.homMk f))
    (sq : HomotopyCategory.homMk η ≫ HomotopyCategory.homMk g =
      HomotopyCategory.homMk f ≫ HomotopyCategory.homMk θ) :
    IsIso (HomotopyCategory.homMk g) := by
  have ha' := ((isLocalizationMorphism_iff_isIso_precompose_edge P η).1 hη).1
  have hb' := ((isLocalizationMorphism_iff_isIso_precompose_edge P θ).1 hθ).1
  let := hf
  obtain ⟨v, hv⟩ := (bijective_precompose_localizationUnit P θ hθ ha').2
    (inv (HomotopyCategory.homMk f) ≫ HomotopyCategory.homMk η)
  dsimp only at hv
  have hgv : HomotopyCategory.homMk g ≫ v = 𝟙 _ := by
    apply (bijective_precompose_localizationUnit P η hη ha').1
    dsimp only
    rw [← Category.assoc, sq, Category.assoc, hv]
    simp
  have hvg : v ≫ HomotopyCategory.homMk g = 𝟙 _ := by
    apply (bijective_precompose_localizationUnit P θ hθ hb').1
    dsimp only
    rw [← Category.assoc, hv, Category.assoc, sq]
    simp
  exact ⟨⟨v, hgv, hvg⟩⟩

/-- A 0-truncated vertex as an object of the actual full subcategory of
discrete objects. -/
@[expose] def discreteVertex {C : SSet.{u}} {a : C _⦋0⦌} (h : IsTruncatedObject 0 a) :
    (truncatedObjects 0 C : SSet.{u}) _⦋0⦌ :=
  ⟨a, (mem_fullSubcategory_obj_zero (truncatedObjectProperty 0 C) a).2 h⟩

private theorem discrete_edge_mem {C : SSet.{u}} {a b : C _⦋0⦌}
    (e : Edge a b) (ha : IsTruncatedObject 0 a) (hb : IsTruncatedObject 0 b) :
    e.edge ∈ (truncatedObjects 0 C).obj (op ⦋1⦌) := by
  let f := SSet.yonedaEquiv.symm e.edge
  have h := range_le_fullSubcategory_of_vertices (truncatedObjectProperty 0 C) f (by
    intro z
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    fin_cases i
    · change IsTruncatedObject 0 (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      exact (edgeMap_source e).symm ▸ ha
    · change IsTruncatedObject 0 (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
      exact (edgeMap_target e).symm ▸ hb)
  apply h
  exact ⟨SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), SSet.yonedaEquiv_symm_app_id e.edge⟩

/-- Insert an edge between discrete objects into the literal full
subcategory. -/
def discreteEdge {C : SSet.{u}} {a b : C _⦋0⦌} (e : Edge a b)
    (ha : IsTruncatedObject 0 a) (hb : IsTruncatedObject 0 b) :
    Edge (discreteVertex ha) (discreteVertex hb) :=
  ⟨⟨e.edge, discrete_edge_mem e ha hb⟩, Subtype.ext e.src_eq, Subtype.ext e.tgt_eq⟩

theorem discreteEdge_map {C : SSet.{u}} {a b : C _⦋0⦌} (e : Edge a b)
    (ha : IsTruncatedObject 0 a) (hb : IsTruncatedObject 0 b) :
    ((discreteEdge e ha hb).map (truncatedObjects 0 C).ι).edge = e.edge := by
  rfl

/-- If a localization at a vertex exists, the map into another local object
is itself a localization when it induces the same universal property on
homotopy-category morphisms. -/
theorem isLocalizationMorphism_of_bijective_precompose {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {a b c : C _⦋0⦌}
    (η : Edge a b) (hη : IsLocalizationMorphism P (SSet.yonedaEquiv.symm η.edge))
    (θ : Edge a c) (hc : P (HomotopyCategory.mk c))
    (hθ : ∀ z : C _⦋0⦌, P (HomotopyCategory.mk z) → Function.Bijective
      (fun k : HomotopyCategory.mk c ⟶ HomotopyCategory.mk z ↦ HomotopyCategory.homMk θ ≫ k)) :
    IsLocalizationMorphism P (SSet.yonedaEquiv.symm θ.edge) := by
  have hb := ((isLocalizationMorphism_iff_isIso_precompose_edge P η).1 hη).1
  obtain ⟨e, hComp, _⟩ := exists_unitTriangle P η hη hc θ
  have he := HomotopyCategory.homMk_comp_homMk hComp.some
  obtain ⟨v, hv⟩ := (hθ b hb).2 (HomotopyCategory.homMk η)
  dsimp only at hv
  have hev : HomotopyCategory.homMk e ≫ v = 𝟙 _ := by
    apply (bijective_precompose_localizationUnit P η hη hb).1
    dsimp only
    rw [← Category.assoc, he, hv, Category.comp_id]
  have hve : v ≫ HomotopyCategory.homMk e = 𝟙 _ := by
    apply (hθ c hc).1
    dsimp only
    rw [← Category.assoc, hv, he, Category.comp_id]
  have heIso : IsIso (HomotopyCategory.homMk e) := ⟨⟨v, hev, hve⟩⟩
  refine (isLocalizationMorphism_iff_isIso_precompose_edge P θ).2 ⟨hc, fun z hz ↦ ?_⟩
  let := (isIso_eEdge_iff e).2 heIso
  let he' : IsIso (eHomWhiskerRight _ (eEdge e) (eVertex C z)) :=
    isIso_preHom (eEdge e) (eVertex C z)
  let hη' : IsIso (eHomWhiskerRight _ (eEdge η) (eVertex C z)) :=
    ((isLocalizationMorphism_iff_isIso_precompose_edge P η).1 hη).2 z hz
  change IsIso (eHomWhiskerRight _ (eEdge θ) (eVertex C z))
  rw [← eEdge_comp hComp.some, eHomWhiskerRight_comp]
  infer_instance

/-- A supplied adjunction gives the comparison for arbitrary specified
localization units in the source and target. -/
theorem map_localizationMorphism_of_adjunction {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint F G)
    (P : ObjectProperty C.HomotopyCategory) (Q : ObjectProperty D.HomotopyCategory)
    {a b : C _⦋0⦌} (η : Edge a b)
    (hη : IsLocalizationMorphism P (SSet.yonedaEquiv.symm η.edge))
    (hFb : Q (HomotopyCategory.mk (F.app (op ⦋0⦌) b)))
    (hG : ∀ z : D _⦋0⦌, Q (HomotopyCategory.mk z) →
      P (HomotopyCategory.mk (G.app (op ⦋0⦌) z)))
    {t : D _⦋0⦌} (θ : Edge (F.app (op ⦋0⦌) a) t)
    (hθ : IsLocalizationMorphism Q (SSet.yonedaEquiv.symm θ.edge)) :
    IsLocalizationMorphism Q (SSet.yonedaEquiv.symm (η.map F).edge) := by
  refine isLocalizationMorphism_of_bijective_precompose Q θ hθ (η.map F) hFb (fun z hz ↦ ?_)
  obtain ⟨ε, hε⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1 adj
  let T := ordinaryAdjunction ε hε
  let e := (T.homEquiv (HomotopyCategory.mk b) (HomotopyCategory.mk z)).trans
    ((Equiv.ofBijective _ (bijective_precompose_localizationUnit P η hη (hG z hz))).trans
      (T.homEquiv (HomotopyCategory.mk a) (HomotopyCategory.mk z)).symm)
  change Function.Bijective (fun k : (mapHomotopyCategory F).obj (HomotopyCategory.mk b) ⟶
    HomotopyCategory.mk z ↦ (mapHomotopyCategory F).map (HomotopyCategory.homMk η) ≫ k)
  have w : e = (fun k : (mapHomotopyCategory F).obj (HomotopyCategory.mk b) ⟶
      HomotopyCategory.mk z ↦ (mapHomotopyCategory F).map (HomotopyCategory.homMk η) ≫ k) := by
    funext k
    apply (T.homEquiv (HomotopyCategory.mk a) (HomotopyCategory.mk z)).injective
    have hw : (T.homEquiv (HomotopyCategory.mk a) (HomotopyCategory.mk z)) (e k) =
        HomotopyCategory.homMk η ≫ (T.homEquiv (HomotopyCategory.mk b) (HomotopyCategory.mk z)) k :=
      Equiv.apply_symm_apply _ _
    exact hw.trans (T.homEquiv_naturality_left _ _).symm
  exact w ▸ e.bijective

/-- Preceding the original localization edge by an equivalence still gives
a localization. The composition is the third side of the supplied triangle. -/
theorem isLocalizationMorphism_of_equivalence_comp {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {a b c : C _⦋0⦌}
    {e : Edge a b} {η : Edge b c} {θ : Edge a c} (σ : Edge.CompStruct e η θ)
    (he : IsIso (HomotopyCategory.homMk e))
    (hη : IsLocalizationMorphism P (SSet.yonedaEquiv.symm η.edge)) :
    IsLocalizationMorphism P (SSet.yonedaEquiv.symm θ.edge) := by
  have h := (isLocalizationMorphism_iff_isIso_precompose_edge P η).1 hη
  refine (isLocalizationMorphism_iff_isIso_precompose_edge P θ).2 ⟨h.1, fun z hz ↦ ?_⟩
  let := (isIso_eEdge_iff e).2 he
  let h₁ : IsIso (eHomWhiskerRight _ (eEdge e) (eVertex C z)) :=
    isIso_preHom (eEdge e) (eVertex C z)
  let h₂ : IsIso (eHomWhiskerRight _ (eEdge η) (eVertex C z)) := h.2 z hz
  change IsIso (eHomWhiskerRight _ (eEdge θ) (eVertex C z))
  rw [← eEdge_comp σ, eHomWhiskerRight_comp]
  infer_instance

universe v w

/-- Presentability supplies a literal edge for 0-truncation with the given
vertex as its source. -/
theorem exists_zeroTruncationUnit {C : SSet.{max (v + 1) w}} [C.Quasicategory]
    (hC : IsIndPresentableQuasicategory.{v,w} C) (a : C _⦋0⦌) :
    ∃ b : C _⦋0⦌, ∃ η : Edge a b,
      IsLocalizationMorphism (truncatedObjectProperty 0 C) (SSet.yonedaEquiv.symm η.edge) := by
  obtain ⟨F, hF⟩ := TruncationReflection.exists_truncationLocalizationMorphism
    (k := 0) (by decide) hC a
  let η : Edge a (C.δ 0 (SSet.yonedaEquiv F)) := ⟨SSet.yonedaEquiv F, by
    change C.δ 1 (SSet.yonedaEquiv F) = a
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact hF.1, rfl⟩
  refine ⟨_, η, ?_⟩
  change IsLocalizationMorphism _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv F))
  simpa only [Equiv.symm_apply_apply] using hF.2

private theorem exists_finite_limits
    {C : SSet.{max (v + 1) w}} [C.Quasicategory] (hC : IsIndPresentableQuasicategory.{v,w} C)
    {K : SSet.{max (v + 1) w}} (hK : K.Finite) (p : K ⟶ C) :
    ∃ c, IsInfinityLimit p c := by
  let := hK
  let : FunctorToTypes.Small.{v} K := fun _ ↦ inferInstance
  obtain ⟨q, hq, hlim⟩ :=
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).2 hC).exists_limitDiagram p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
  simpa only [Equiv.apply_symm_apply] using hlim

set_option backward.isDefEq.respectTransparency false in
/-- The original 0-truncation unit is carried to a literal localization edge
by a left exact left adjoint between presentable quasicategories. -/
theorem map_zeroTruncationUnit {C D : SSet.{max (v + 1) w}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsIndPresentableQuasicategory.{v,w} C) (hD : IsIndPresentableQuasicategory.{v,w} D)
    {F : C ⟶ D} {G : D ⟶ C} (hF : IsLeftExact F) (hAdj : IsQuasicategoryLeftAdjoint F G)
    {a b : C _⦋0⦌} (η : Edge a b)
    (hη : IsLocalizationMorphism (truncatedObjectProperty 0 C) (SSet.yonedaEquiv.symm η.edge)) :
    IsLocalizationMorphism (truncatedObjectProperty 0 D) (SSet.yonedaEquiv.symm (η.map F).edge) := by
  have hG : IsLeftExact G := (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 (fun _ ↦ exists_finite_limits hD ‹_›)) G).2 (fun _ _ q hq ↦ hAdj.isLimitDiagram_comp q hq)
  have hb : IsTruncatedObject 0 b :=
    ((isLocalizationMorphism_iff_isIso_precompose_edge _ η).1 hη).1
  obtain ⟨_, θ, hθ⟩ := exists_zeroTruncationUnit hD (F.app (op ⦋0⦌) a)
  refine map_localizationMorphism_of_adjunction hAdj _ _ η hη
    (hF.isTruncatedObject_map (fun _ ↦ exists_finite_limits hC) 0 hb) (fun z hz ↦ ?_) θ hθ
  exact hG.isTruncatedObject_map (fun _ ↦ exists_finite_limits hD) 0 hz


end

end HigherToposTheory.RelativeHomotopyBoundary
