module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.LocalizedColimitCones
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.CechMonomorphism

/-!
# Colimits in a full subcategory with a localized cone point

Let `C` be an ∞-category, `C₀ ⊆ C` a full subcategory and `d` a diagram in `C₀`. Suppose that `d`
has a colimit `x` in `C`, and that `r` is a cone over `d` in `C₀` with cone point `y`. If the map
`x ⟶ y` induced by `r` exhibits `y` as a `C₀`-localization of `x`
([HTT, Definition 5.2.7.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=385)), then
`r` is a colimit diagram in `C₀` (`isColimitDiagram_of_isLocalizationMorphism_apexEdge`). No other
object of `C` needs a localization. The cone in `C`, the cone `r` and the map `x ⟶ y` are the parts
of one diagram `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C`, with inner cone, outer cone and `CechTruncation.apexEdge Φ`.

Let `A` be the full subcategory of `C` on the objects of `C₀` and `x`. All objects of `A` have a
`C₀`-localization, so the inclusion `C₀ ⊆ A` has a left adjoint `L`. It preserves the colimit of `d`
and inverts `x ⟶ y`, so the image of `r` under `L` is a colimit diagram, and this image is `r`.

`Chapter7/LocalizedColimitCones` uses the same method to construct a colimit of `d` in `C₀`, with a
cone point equivalent to a localization of `x`. Here the cone `r` is given, and it is recognized as
a colimit diagram. The two lemmas on full subcategories come from that file.

Private declarations of `LocalizationLeftAdjoints` and `LocalizationUnitCriterion` are used for
maps in the enriched homotopy category, and of `CechMonomorphism` for the edges of a join.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.LocalizationLeftAdjoints
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinInl simplicialJoinInr
  simplicialJoinBifunctor)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : SSet.{u}}

/-- An arrow of a full subcategory of `C` whose image in `C` is a localization is a localization. -/
private theorem isLocalizationMorphism_of_comp_ι [C.Quasicategory]
    {P W : ObjectProperty C.HomotopyCategory}
    (f : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory C W : SSet.{u}))
    (hf : IsLocalizationMorphism P (f ≫ (fullSubcategory C W).ι)) :
    IsLocalizationMorphism (P.inverseImage (mapHomotopyCategory (fullSubcategory C W).ι)) f := by
  let : (fullSubcategory C W : SSet.{u}).Quasicategory := fullSubcategory_quasicategory W
  let e := Edge.mk' (SSet.yonedaEquiv f)
  have he : SSet.yonedaEquiv.symm e.edge = f := Equiv.symm_apply_apply _ _
  have he' : SSet.yonedaEquiv.symm (e.map (fullSubcategory C W).ι).edge =
      f ≫ (fullSubcategory C W).ι := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, he]
  rw [← he', isLocalizationMorphism_iff_isIso_precompose_edge] at hf
  rw [← he, isLocalizationMorphism_iff_isIso_precompose_edge]
  exact ⟨hf.1, fun z hz ↦ (isIso_precompose_iff_map (isFullyFaithful_fullSubcategory_ι W) e z).2
    (hf.2 _ hz)⟩

private theorem isLocalizationMorphism_id [C.Quasicategory] {P : ObjectProperty C.HomotopyCategory}
    {c : C _⦋0⦌} (hc : P (HomotopyCategory.mk c)) :
    IsLocalizationMorphism P (SSet.yonedaEquiv.symm (Edge.id c).edge) := by
  refine (isLocalizationMorphism_iff_isIso_precompose_edge P _).2 ⟨hc, fun z _ ↦ ?_⟩
  have := (isIso_eEdge_iff (Edge.id c)).2 (by
    rw [HomotopyCategory.homMk_id]
    infer_instance)
  exact isIso_preHom (eEdge (Edge.id c)) _

/-- A functor to a full subcategory which is a localization inverts the localization morphisms. -/
private theorem isEquivalenceEdge_comp_of_isLocalizationMorphism [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} {L : C ⟶ (fullSubcategory C P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι) {f : (Δ[1] : SSet.{u}) ⟶ C}
    (hf : IsLocalizationMorphism P f) : IsEquivalenceEdge (f ≫ L) := by
  let : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  let e := Edge.mk' (SSet.yonedaEquiv f)
  have he : SSet.yonedaEquiv.symm e.edge = f := Equiv.symm_apply_apply _ _
  rw [← he, isLocalizationMorphism_iff_isIso_precompose_edge] at hf
  have h := (isIso_map_edge_iff_preHom_rightAdjoint hL e).2 fun y ↦
    hf.2 _ ((mem_fullSubcategory_obj_zero P _).1 y.property)
  refine isIso_homMk_of_edge_eq _ _ ?_ h
  rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp]

/-- **Colimits in a full subcategory through a localization of the cone point.** Let the inner
cone of `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` be a colimit diagram in `C`, and let its outer cone be a diagram `r`
in the full subcategory of `C` on the objects with the property `P`. If the map between the two cone
points is a `P`-localization, then `r` is a colimit diagram in this subcategory. -/
theorem isColimitDiagram_of_isLocalizationMorphism_apexEdge {K : SSet.{u}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory}
    {Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Φ))
    (he : IsLocalizationMorphism P (CechTruncation.apexEdge Φ))
    {r : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u})}
    (hr : simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ =
      r ≫ (fullSubcategory C P).ι) : IsColimitDiagram r := by
  let s : (Δ[0] : SSet.{u}) ⟶ C := simplicialJoinInr K Δ[0] ≫ simplicialJoinInl _ Δ[0] ≫ Φ
  let x : C _⦋0⦌ := SSet.yonedaEquiv s
  let W : ObjectProperty C.HomotopyCategory := fun y ↦ P y ∨ y = HomotopyCategory.mk x
  let A := fullSubcategory C W
  let : (A : SSet.{u}).Quasicategory := fullSubcategory_quasicategory W
  let P' : ObjectProperty (A : SSet.{u}).HomotopyCategory :=
    P.inverseImage (mapHomotopyCategory A.ι)
  let : (fullSubcategory (A : SSet.{u}) P' : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory P'
  have hPr (y : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋0⦌) :
      P (HomotopyCategory.mk ((r ≫ (fullSubcategory C P).ι).app (op ⦋0⦌) y)) :=
    (mem_fullSubcategory_obj_zero P _).1 (r.app (op ⦋0⦌) y).property
  -- The diagram lies in `A`.
  have hinl : simplicialJoinInl K Δ[0] ≫ simplicialJoinInl _ Δ[0] ≫ Φ =
      simplicialJoinInl K Δ[0] ≫ r ≫ (fullSubcategory C P).ι := by
    rw [← hr, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality]
  have hinr : simplicialJoinInr (simplicialJoin K Δ[0]) Δ[0] ≫ Φ =
      simplicialJoinInr K Δ[0] ≫ r ≫ (fullSubcategory C P).ι := by
    rw [← hr, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  let Φ' : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶
      (A : SSet.{u}) := Subcomplex.lift Φ (by
    apply simplicialJoin_range_le_fullSubcategory
    · apply simplicialJoin_range_le_fullSubcategory
      · refine range_le_fullSubcategory_of_vertices _ _ fun k ↦ .inl ?_
        rw [hinl]
        exact hPr _
      · refine range_le_fullSubcategory_of_vertices _ _ fun y ↦ .inr ?_
        obtain rfl : y = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
          stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
        exact congrArg HomotopyCategory.mk (by
          rw [← SSet.yonedaEquiv_comp, Category.id_comp])
    · refine range_le_fullSubcategory_of_vertices _ _ fun k ↦ .inl ?_
      rw [hinr]
      exact hPr _)
  have hΦ' : Φ' ≫ A.ι = Φ := Subcomplex.lift_ι _ _
  have he' : IsLocalizationMorphism P' (CechTruncation.apexEdge Φ') :=
    isLocalizationMorphism_of_comp_ι _ (by
      have : CechTruncation.apexEdge Φ' ≫ A.ι = CechTruncation.apexEdge Φ := by
        simp only [CechTruncation.apexEdge, Category.assoc, hΦ']
      rwa [this])
  -- All objects of `A` have a localization.
  have hloc (c : (A : SSet.{u}) _⦋0⦌) : ∃ f : (Δ[1] : SSet.{u}) ⟶ (A : SSet.{u}),
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = c ∧ IsLocalizationMorphism P' f := by
    by_cases hc : P (HomotopyCategory.mk c.val)
    · exact ⟨_, edgeMap_source _, isLocalizationMorphism_id (P := P') (c := c) hc⟩
    · have hc' : c.val = x := congrArg HomotopyCategory.objEquiv
        (((mem_fullSubcategory_obj_zero W _).1 c.property).resolve_left hc)
      refine ⟨_, Subtype.ext (Eq.trans ?_ hc'.symm), he'⟩
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ CechTruncation.apexEdge Φ = s := by
        rw [CechTruncation.apexEdge]
        simp only [← Category.assoc]
        rw [CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, simplicialJoinInl_naturality,
          Category.assoc]
      have h2 : (CechTruncation.apexEdge Φ' ≫ A.ι) = CechTruncation.apexEdge Φ := by
        simp only [CechTruncation.apexEdge, Category.assoc, hΦ']
      change (CechTruncation.apexEdge Φ' ≫ A.ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x
      rw [h2]
      dsimp only [x]
      rw [← h1, SSet.yonedaEquiv_comp]
      congr 1
      apply stdSimplex.obj₀Equiv.injective
      rfl
  obtain ⟨L, hL⟩ := isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism P' hloc
  have hcol : IsColimitDiagram (simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Φ') :=
    isColimitDiagram_of_fullSubcategory W _ (by rwa [Category.assoc, hΦ'])
  have hcol' := (CechTruncation.isColimitDiagram_outer_iff_isEquivalenceEdge_apexEdge
    (Ψ := Φ' ≫ L) (by
      rw [← Category.assoc]
      exact hL.isColimitDiagram_comp _ hcol)).2 (by
        have := isEquivalenceEdge_comp_of_isLocalizationMorphism hL he'
        simpa only [CechTruncation.apexEdge, Category.assoc] using this)
  obtain ⟨ψ, _, hψ⟩ := exists_isIso_fullSubcategory_of_le (P := P) (W := W) fun _ h ↦ .inl h
  let φ := inv ψ
  have hφ : φ ≫ (fullSubcategory (A : SSet.{u}) P').ι ≫ A.ι = (fullSubcategory C P).ι :=
    (IsIso.inv_comp_eq ψ).2 hψ.symm
  have hrφ : simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ' =
      (r ≫ φ) ≫ (fullSubcategory (A : SSet.{u}) P').ι := by
    rw [← cancel_mono A.ι, Category.assoc, hΦ', hr, Category.assoc, Category.assoc, hφ]
  rw [← Category.assoc, hrφ, Category.assoc] at hcol'
  have h := (isColimitDiagram_iff_of_areHomotopic
    ((hL.areHomotopic_counit (isFullyFaithful_fullSubcategory_ι P')).comp_left (r ≫ φ))).1 hcol'
  rw [Category.comp_id] at h
  exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso φ) r).1 h

end

end HigherToposTheory
