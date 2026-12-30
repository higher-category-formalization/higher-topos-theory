module

public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter6.ConnectivityBaseChange
public import HigherToposTheory.Chapter6.ConnectiveMorphisms
public import HigherToposTheory.Chapter6.DisjointCoproductPullback
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.LeftExactAt
public import HigherToposTheory.Chapter6.MapsToDiscreteObjects

import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.KanTruncationCharacterization
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.ConstantConeShapes
import HigherToposTheory.Chapter6.GroupoidObjects
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.SimplicialObjectFaceSquare
import all HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Essential image closure and pointed delooping

For a fully faithful functor `F : Y ⟶ X` between quasicategories, its essential image
`essentialImageSubcategory F ⊆ X` is equivalent to `Y`. Consequently, any diagram in `X` whose
vertices lie in the essential image of `F` lifts up to homotopy to a diagram in `Y`. When `Y`
admits colimits (resp. limits) of that shape and `F` preserves them, the essential image of `F` is
closed under those colimits (resp. limits).

Combining this closure with Čech nerves gives a pointed delooping principle in any quasicategory
satisfying `ConnectivityAmbient`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial arrowEndpoint exists_edge_of_homotopyCategory_hom
   exists_coherentIso_of_isomorphic_vertices quasicategoryIsofibrations_pre_of_mono
   categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
   kanComplex_standardPoint
   rightMappingSpaceMap rightMappingSpaceMap_comp rightMappingSpace_kanComplex
   simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr simplicialJoinStdIso
   simplicialJoinStdIso_inl simplicialJoinStdIso_inr simplicialJoinStdIso_naturality
   simplicialJoinInl_naturality simplicialJoinInr_naturality
   simplicialJoinUnderLeft simplicialJoinUnderLeft_preservesColimitsOfShape
   mono_inl mono_inr)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Lifting diagrams into the essential image of a fully faithful functor -/

section EssentialImage

variable {Y X : SSet.{u}}

/-- A fully faithful functor `F : Y ⟶ X` between quasicategories induces a categorical
equivalence onto its essential image full subcategory. -/
theorem SimplicialMap.IsFullyFaithful.isCategoricalEquivalence_toEssentialImage
    [Y.Quasicategory] [X.Quasicategory] {F : Y ⟶ X} (hF : SimplicialMap.IsFullyFaithful F) :
    SimplicialMap.IsCategoricalEquivalence (toEssentialImage F) := by
  let E := essentialImageSubcategory F
  let q := toEssentialImage F
  let : (E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨hff_ι⟩ := (isFullyFaithful_fullSubcategory_ι (essentialImageProperty F)).ordinary
  have hEss : (SSet.mapHomotopyCategory q).EssSurj := ⟨fun z ↦ by
    obtain ⟨y, ⟨iso⟩⟩ := (mem_fullSubcategory_obj_zero _ (SSet.HomotopyCategory.objEquiv z).val).1
      (SSet.HomotopyCategory.objEquiv z).property
    have hqι : (SSet.mapHomotopyCategory E.ι).obj ((SSet.mapHomotopyCategory q).obj y) =
        (SSet.mapHomotopyCategory F).obj y := by
      cases y using SSet.HomotopyCategory.rec with
      | mk y₀ =>
        change SSet.HomotopyCategory.mk ((q ≫ E.ι).app (op ⦋0⦌) y₀) =
          SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) y₀)
        rw [toEssentialImage_ι]
    have hz : (SSet.mapHomotopyCategory E.ι).obj z =
        SSet.HomotopyCategory.mk (SSet.HomotopyCategory.objEquiv z).val := by
      cases z using SSet.HomotopyCategory.rec with
      | mk v => rfl
    exact ⟨y, ⟨hff_ι.preimageIso ((eqToIso hqι) ≪≫ iso ≪≫ (eqToIso hz.symm))⟩⟩⟩
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
    categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse, and_iff_right hEss]
  intro y₁ y₂
  have hMap : LeanFormalizations.Quasicategories.rightMappingSpaceMap F y₁ y₂ =
      LeanFormalizations.Quasicategories.rightMappingSpaceMap q y₁ y₂ ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap E.ι
          (q.app (op ⦋0⦌) y₁) (q.app (op ⦋0⦌) y₂) := by
    change LeanFormalizations.Quasicategories.rightMappingSpaceMap (q ≫ E.ι) y₁ y₂ = _
    exact LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp q E.ι y₁ y₂
  let _ := isIso_rightMappingSpaceMap_fullSubcategory_ι (essentialImageProperty F)
    (q.app (op ⦋0⦌) y₁) (q.app (op ⦋0⦌) y₂)
  let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex y₁ y₂
  let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (q.app (op ⦋0⦌) y₁) (q.app (op ⦋0⦌) y₂)
  let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (F.app (op ⦋0⦌) y₁) (F.app (op ⦋0⦌) y₂)
  have hF_inv := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    F).1 hF y₁ y₂
  rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan] at hF_inv ⊢
  rw [hMap] at hF_inv
  exact (categoricalEquivalences.cancel_right_of_respectsIso
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap q y₁ y₂)
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap E.ι
      (q.app (op ⦋0⦌) y₁) (q.app (op ⦋0⦌) y₂))).1 hF_inv

/-- Any diagram `d : K ⟶ X` whose vertices lie in the essential image of a fully faithful functor
`F : Y ⟶ X` lifts up to homotopy to a diagram `d' : K ⟶ Y`. -/
theorem SimplicialMap.IsFullyFaithful.exists_lift_of_mem_essImage
    [Y.Quasicategory] [X.Quasicategory] {F : Y ⟶ X} (hF : SimplicialMap.IsFullyFaithful F)
    {K : SSet.{u}} (d : K ⟶ X)
    (hd : ∀ k : K _⦋0⦌,
      (SSet.mapHomotopyCategory F).essImage (SSet.HomotopyCategory.mk (d.app (op ⦋0⦌) k))) :
    ∃ d' : K ⟶ Y, AreHomotopic (d' ≫ F) d := by
  let E := essentialImageSubcategory F
  let : (E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hq : categoricalEquivalences (toEssentialImage F) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      (SimplicialMap.IsFullyFaithful.isCategoricalEquivalence_toEssentialImage hF)
  obtain ⟨r, -, hrq⟩ := (SSet.categoricalEquivalences_iff_exists_inverse (toEssentialImage F)).1 hq
  let d₀ : K ⟶ (E : SSet.{u}) := Subcomplex.lift d (range_le_fullSubcategory_of_vertices _ d hd)
  refine ⟨d₀ ≫ r, ?_⟩
  have h1 : AreHomotopic (r ≫ toEssentialImage F) (𝟙 (E : SSet.{u})) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hrq
  have h2 : AreHomotopic (d₀ ≫ (r ≫ toEssentialImage F) ≫ E.ι) (d₀ ≫ 𝟙 (E : SSet.{u}) ≫ E.ι) :=
    (h1.comp_right E.ι).comp_left d₀
  have hL : d₀ ≫ (r ≫ toEssentialImage F) ≫ E.ι = (d₀ ≫ r) ≫ F := by
    rw [Category.assoc, Category.assoc, toEssentialImage_ι]
  have hR : d₀ ≫ 𝟙 (E : SSet.{u}) ≫ E.ι = d := by
    rw [Category.id_comp, Subcomplex.lift_ι]
  rwa [hL, hR] at h2

/-- A homotopy between two maps `p, q : K ⟶ X` induces an isomorphism in `hX` at every vertex. -/
theorem AreHomotopic.iso_app_zero [X.Quasicategory] {K : SSet.{u}} {p q : K ⟶ X}
    (h : AreHomotopic p q) (k : K _⦋0⦌) :
    Nonempty (SSet.HomotopyCategory.mk (p.app (op ⦋0⦌) k) ≅
      SSet.HomotopyCategory.mk (q.app (op ⦋0⦌) k)) := by
  obtain ⟨β, hβ⟩ := h.exists_homotopy
  have := hβ k
  exact ⟨asIso (homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy k))⟩

/-- Lifting a homotopy of diagrams along a monomorphism `i : K ⟶ L` produces a homotopic extension
with prescribed restriction on `K`. -/
private theorem exists_areHomotopic_extension_of_mono [X.Quasicategory] {K L : SSet.{u}}
    (i : K ⟶ L) [Mono i] (q₀ : L ⟶ X) {d : K ⟶ X} (hd : AreHomotopic (i ≫ q₀) d) :
    ∃ q₁ : L ⟶ X, i ≫ q₁ = d ∧ AreHomotopic q₀ q₁ := by
  let R := (pre i).app X
  have hR := quasicategoryIsofibrations_pre_of_mono i X
  obtain ⟨-, hlift⟩ := (SSet.quasicategoryIsofibrations_iff R).1 hR
  obtain ⟨iso⟩ : Nonempty (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K X (i ≫ q₀)) ≅
      SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K X d)) :=
    Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hd)
  obtain ⟨k, hk₀, hk₁⟩ := exists_coherentIso_of_isomorphic_vertices iso
  have sq : CommSq (SSet.const (SSet.functionSpaceVertexEquiv L X q₀))
      coherentIso.sourceInclusion R k := by
    constructor
    rw [coherentIso.sourceInclusion_eq_const, SSet.const_comp, SSet.const_comp, hk₀,
      SSet.functionSpaceVertexEquiv_pre]
  obtain ⟨⟨⟨l, hl₀, hl₁⟩⟩⟩ := hlift.sq_hasLift sq
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : L ⟶ X,
      l.app (op ⦋0⦌) coherentIso.x₁ = SSet.functionSpaceVertexEquiv L X q₁ :=
    ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
  have hq₀ : l.app (op ⦋0⦌) coherentIso.x₀ = SSet.functionSpaceVertexEquiv L X q₀ := by
    have := congrArg SSet.yonedaEquiv hl₀
    rw [coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_const, ← SSet.yonedaEquiv_symm_zero,
      SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply] at this
    exact this
  have hiq₁ : i ≫ q₁ = d := by
    apply (SSet.functionSpaceVertexEquiv K X).injective
    rw [← SSet.functionSpaceVertexEquiv_pre, ← hq₁]
    have := ConcreteCategory.congr_hom (congr_app hl₁ (op ⦋0⦌)) coherentIso.x₁
    exact this.trans hk₁
  have hhom : AreHomotopic q₀ q₁ := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    apply Quotient.sound
    have he : IsIso (homMk (coherentIso.hom.map l)) :=
      (isIso_homMk_iff_nonempty_invStruct _).2 ⟨(coherentIso.invStructHom.map l).ofEq rfl⟩
    let isoL := asIso (homMk (coherentIso.hom.map l))
    exact ⟨(eqToIso (congrArg SSet.HomotopyCategory.mk hq₀.symm)) ≪≫ isoL ≪≫
      (eqToIso (congrArg SSet.HomotopyCategory.mk hq₁))⟩
  exact ⟨q₁, hiq₁, hhom⟩

/-- Two colimit diagrams on the same base diagram have isomorphic cone points in the homotopy
category. -/
theorem IsColimitDiagram.iso_apex [X.Quasicategory] {K : SSet.{u}}
    {q₁ q₂ : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X}
    (h₁ : IsColimitDiagram q₁) (h₂ : IsColimitDiagram q₂)
    (heq : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q₁ =
      simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q₂) :
    Nonempty (SSet.HomotopyCategory.mk
        (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ q₁)) ≅
      SSet.HomotopyCategory.mk
        (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ q₂))) := by
  let d := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q₁
  let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let v₁ : (simplicialUndercategory d) _⦋0⦌ := (simplicialUndercategoryVertexEquiv d).symm ⟨q₁, rfl⟩
  let v₂ : (simplicialUndercategory d) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv d).symm ⟨q₂, heq.symm⟩
  have hv₁ : LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory d) v₁ := h₁
  have hv₂ : LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory d) v₂ := by
    change IsInfinityColimit d v₂
    exact (isInfinityColimit_iff_isColimitDiagram d v₂).2 (by
      simpa only [v₂, Equiv.apply_symm_apply] using h₂)
  obtain ⟨hInit₁⟩ := (SimplicialMap.IsHInitial.of_isInitial hv₁).isInitial_homotopyCategory
  obtain ⟨hInit₂⟩ := (SimplicialMap.IsHInitial.of_isInitial hv₂).isInitial_homotopyCategory
  let isoU : SSet.HomotopyCategory.mk v₁ ≅ SSet.HomotopyCategory.mk v₂ :=
    hInit₁.uniqueUpToIso hInit₂
  let π := simplicialUndercategoryProjection d
  have hπ (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
      (hq : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q = d) :
      π.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩) =
        SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ q) := by
    have h := congrArg SSet.yonedaEquiv
      (simplicialUndercategoryProjection_homEquiv d
        (SSet.const ((simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩) : (Δ[0] : SSet.{u}) ⟶ _))
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    rw [h]
    congr 2
    have h2 : (simplicialUndercategoryHomEquiv d Δ[0]
        (SSet.const ((simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩))).val =
        ((simplicialUndercategoryVertexEquiv d)
          ((simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩)).val := by
      rw [← SSet.yonedaEquiv_symm_zero]; rfl
    rw [h2, Equiv.apply_symm_apply]
  have h1 : (SSet.mapHomotopyCategory π).obj (SSet.HomotopyCategory.mk v₁) =
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ q₁)) := by
    change SSet.HomotopyCategory.mk (π.app (op ⦋0⦌) v₁) = _
    rw [hπ q₁ rfl]
  have h2 : (SSet.mapHomotopyCategory π).obj (SSet.HomotopyCategory.mk v₂) =
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ q₂)) := by
    change SSet.HomotopyCategory.mk (π.app (op ⦋0⦌) v₂) = _
    rw [hπ q₂ heq.symm]
  exact ⟨(eqToIso h1.symm) ≪≫ (SSet.mapHomotopyCategory π).mapIso isoU ≪≫ (eqToIso h2)⟩

/-- Two limit diagrams on the same base diagram have isomorphic cone points in the homotopy
category. -/
theorem IsLimitDiagram.iso_apex [X.Quasicategory] {K : SSet.{u}}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X}
    (h₁ : IsLimitDiagram q₁) (h₂ : IsLimitDiagram q₂)
    (heq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q₁ =
      simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q₂) :
    Nonempty (SSet.HomotopyCategory.mk
        (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ q₁)) ≅
      SSet.HomotopyCategory.mk
        (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ q₂))) := by
  let d := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q₁
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory d
  let v₁ : (simplicialOvercategory d) _⦋0⦌ := (simplicialOvercategoryVertexEquiv d).symm ⟨q₁, rfl⟩
  let v₂ : (simplicialOvercategory d) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv d).symm ⟨q₂, heq.symm⟩
  have hv₁ : IsFinal (simplicialOvercategory d) v₁ := h₁
  have hv₂ : IsFinal (simplicialOvercategory d) v₂ := by
    change IsInfinityLimit d v₂
    exact (isInfinityLimit_iff_isLimitDiagram d v₂).2 (by
      simpa only [v₂, Equiv.apply_symm_apply] using h₂)
  obtain ⟨hFin₁⟩ := (SimplicialMap.isHFinal_of_isFinal hv₁).isTerminal_homotopyCategory
  obtain ⟨hFin₂⟩ := (SimplicialMap.isHFinal_of_isFinal hv₂).isTerminal_homotopyCategory
  let isoO : SSet.HomotopyCategory.mk v₁ ≅ SSet.HomotopyCategory.mk v₂ :=
    hFin₁.uniqueUpToIso hFin₂
  let π := simplicialOvercategoryProjection d
  have hπ (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X)
      (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = d) :
      π.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩) =
        SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ q) := by
    have h := congrArg SSet.yonedaEquiv
      (simplicialOvercategoryProjection_homEquiv d
        (SSet.const ((simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩) : (Δ[0] : SSet.{u}) ⟶ _))
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    rw [h]
    congr 2
    have h2 : (simplicialOvercategoryHomEquiv d Δ[0]
        (SSet.const ((simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩))).val =
        ((simplicialOvercategoryVertexEquiv d)
          ((simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩)).val := by
      rw [← SSet.yonedaEquiv_symm_zero]; rfl
    rw [h2, Equiv.apply_symm_apply]
  have h1 : (SSet.mapHomotopyCategory π).obj (SSet.HomotopyCategory.mk v₁) =
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ q₁)) := by
    change SSet.HomotopyCategory.mk (π.app (op ⦋0⦌) v₁) = _
    rw [hπ q₁ rfl]
  have h2 : (SSet.mapHomotopyCategory π).obj (SSet.HomotopyCategory.mk v₂) =
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ q₂)) := by
    change SSet.HomotopyCategory.mk (π.app (op ⦋0⦌) v₂) = _
    rw [hπ q₂ heq.symm]
  exact ⟨(eqToIso h1.symm) ≪≫ (SSet.mapHomotopyCategory π).mapIso isoO ≪≫ (eqToIso h2)⟩

/-- The essential image of a fully faithful functor `F : Y ⟶ X` is closed under colimits of shape
`K`, provided `Y` admits colimits of shape `K` and `F` preserves them. -/
theorem SimplicialMap.IsFullyFaithful.mem_essImage_of_isColimitDiagram
    [Y.Quasicategory] [X.Quasicategory] {F : Y ⟶ X} (hF : SimplicialMap.IsFullyFaithful F)
    {K : SSet.{u}}
    (hY : ∀ d : K ⟶ Y, ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Y,
      simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ c = d ∧ IsColimitDiagram c)
    (hPres : ∀ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Y,
      IsColimitDiagram c → IsColimitDiagram (c ≫ F))
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (hq : IsColimitDiagram q)
    (hVert : ∀ k : K _⦋0⦌, (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk ((simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q).app (op ⦋0⦌) k))) :
    (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ q))) := by
  let d := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q
  obtain ⟨d', hd'⟩ := SimplicialMap.IsFullyFaithful.exists_lift_of_mem_essImage hF d hVert
  obtain ⟨c, hcd', hc⟩ := hY d'
  have hcF : IsColimitDiagram (c ≫ F) := hPres c hc
  have hbase : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ (c ≫ F) = d' ≫ F := by
    rw [← Category.assoc, hcd']
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) := mono_inl K Δ[0]
  obtain ⟨q₁, hq₁base, hq₁hom⟩ :=
    exists_areHomotopic_extension_of_mono (simplicialJoinInl K (Δ[0] : SSet.{u})) (c ≫ F)
      (hbase.symm ▸ hd')
  have hq₁colim : IsColimitDiagram q₁ := (isColimitDiagram_iff_of_areHomotopic hq₁hom).1 hcF
  obtain ⟨iso₁⟩ := hq₁hom.iso_app_zero (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u})))
  obtain ⟨iso₂⟩ := hq₁colim.iso_apex hq hq₁base
  have happ (r : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) :
      r.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}))) =
        SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ r) := by
    rw [SSet.yonedaEquiv_comp]
  have hsrc : (c ≫ F).app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}))) =
      F.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ c)) := by
    rw [happ (c ≫ F), ← Category.assoc, SSet.yonedaEquiv_comp]
  rw [hsrc, happ q₁] at iso₁
  exact ⟨SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ c)),
    ⟨iso₁ ≪≫ iso₂⟩⟩

/-- The essential image of a fully faithful functor `F : Y ⟶ X` is closed under limits of shape
`K`, provided `Y` admits limits of shape `K` and `F` preserves them. -/
theorem SimplicialMap.IsFullyFaithful.mem_essImage_of_isLimitDiagram
    [Y.Quasicategory] [X.Quasicategory] {F : Y ⟶ X} (hF : SimplicialMap.IsFullyFaithful F)
    {K : SSet.{u}}
    (hY : ∀ d : K ⟶ Y, ∃ c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Y,
      simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c = d ∧ IsLimitDiagram c)
    (hPres : ∀ c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Y,
      IsLimitDiagram c → IsLimitDiagram (c ≫ F))
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) (hq : IsLimitDiagram q)
    (hVert : ∀ k : K _⦋0⦌, (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk ((simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q).app (op ⦋0⦌) k))) :
    (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ q))) := by
  let d := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  obtain ⟨d', hd'⟩ := SimplicialMap.IsFullyFaithful.exists_lift_of_mem_essImage hF d hVert
  obtain ⟨c, hcd', hc⟩ := hY d'
  have hcF : IsLimitDiagram (c ≫ F) := hPres c hc
  have hbase : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ (c ≫ F) = d' ≫ F := by
    rw [← Category.assoc, hcd']
  let : Mono (simplicialJoinInr (Δ[0] : SSet.{u}) K) := mono_inr Δ[0] K
  obtain ⟨q₁, hq₁base, hq₁hom⟩ :=
    exists_areHomotopic_extension_of_mono (simplicialJoinInr (Δ[0] : SSet.{u}) K) (c ≫ F)
      (hbase.symm ▸ hd')
  have hq₁lim : IsLimitDiagram q₁ := (isLimitDiagram_iff_of_areHomotopic hq₁hom).1 hcF
  obtain ⟨iso₁⟩ := hq₁hom.iso_app_zero (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K))
  obtain ⟨iso₂⟩ := hq₁lim.iso_apex hq hq₁base
  have happ (r : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) :
      r.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K)) =
        SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ r) := by
    rw [SSet.yonedaEquiv_comp]
  have hsrc : (c ≫ F).app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K)) =
      F.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ c)) := by
    rw [happ (c ≫ F), ← Category.assoc, SSet.yonedaEquiv_comp]
  rw [hsrc, happ q₁] at iso₁
  exact ⟨SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ c)),
    ⟨iso₁ ≪≫ iso₂⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The essential image of a fully faithful left exact functor `F : Y ⟶ X` (from a quasicategory
`Y` admitting finite limits) is closed under pullbacks. -/
theorem SimplicialMap.IsFullyFaithful.mem_essImage_of_isPullbackSquare
    [Y.Quasicategory] [X.Quasicategory] {F : Y ⟶ X} (hF : SimplicialMap.IsFullyFaithful F)
    (hY : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y),
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Y,
        simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = d ∧ IsLimitDiagram q)
    (hLex : IsLeftExact F)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (hσ : IsPullbackSquare σ)
    (h01 : (SSet.mapHomotopyCategory F).essImage (SSet.HomotopyCategory.mk
      (SSet.yonedaEquiv (lift (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (0 : Fin 2)) ≫ σ))))
    (h10 : (SSet.mapHomotopyCategory F).essImage (SSet.HomotopyCategory.mk
      (SSet.yonedaEquiv (lift (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2)) ≫ σ))))
    (h11 : (SSet.mapHomotopyCategory F).essImage (SSet.HomotopyCategory.mk
      (SSet.yonedaEquiv (lift (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (0 : Fin 2)) ≫ σ)))) :
    (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk (DisjointCoproductPullback.upperLeftCorner σ)) := by
  have hlim : IsLimitDiagram (cospanConeProductIso.hom ≫ σ) :=
    (DisjointCoproductPullback.isPullbackSquare_iff_isLimitDiagram_cospan σ).1 hσ
  have hApex : simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      cospanConeProductIso.hom = lift (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (1 : Fin 2)) := by
    rw [simplicialJoinInl_cospanConeProductIso]
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext; intro i; fin_cases i; rfl
  have hApexEq : SSet.yonedaEquiv
      (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ cospanConeProductIso.hom ≫ σ) =
      DisjointCoproductPullback.upperLeftCorner σ := by
    rw [← Category.assoc, hApex, DisjointCoproductPullback.upperLeftCorner]
  rw [← hApexEq]
  let : (Λ[2, 2] : SSet.{u}).Finite := inferInstance
  refine SimplicialMap.IsFullyFaithful.mem_essImage_of_isLimitDiagram hF (hY (Λ[2, 2] : SSet.{u}))
    (fun c hc ↦ hLex.isLimitDiagram_postcomp (K := (Λ[2, 2] : SSet.{u})) (q := c) inferInstance hc)
    (cospanConeProductIso.hom ≫ σ) hlim ?_
  intro k
  have hk : ((simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      cospanConeProductIso.hom ≫ σ).app (op ⦋0⦌) k) =
      SSet.yonedaEquiv ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2]) ≫
        productSquareCospan ≫ σ) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  rw [hk]
  obtain ⟨i, hk_val⟩ : ∃ i : Fin 3, k.val = stdSimplex.obj₀Equiv.symm i :=
    ⟨stdSimplex.obj₀Equiv k.val, (Equiv.symm_apply_apply _ _).symm⟩
  let v₀ : (Λ[2, 2] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 3), by rw [horn_obj_zero]; trivial⟩
  let v₁ : (Λ[2, 2] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm (1 : Fin 3), by rw [horn_obj_zero]; trivial⟩
  let v₂ : (Λ[2, 2] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm (2 : Fin 3), by rw [horn_obj_zero]; trivial⟩
  have hleg0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      SSet.horn₂₂.ι₀₂ = SSet.const v₀ := by
    apply SSet.yonedaEquiv.injective; apply Subtype.ext
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]; rfl
  have hleg1 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      SSet.horn₂₂.ι₁₂ = SSet.const v₁ := by
    apply SSet.yonedaEquiv.injective; apply Subtype.ext
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]; rfl
  have hleg2 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      SSet.horn₂₂.ι₀₂ = SSet.const v₂ := by
    apply SSet.yonedaEquiv.injective; apply Subtype.ext
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]; rfl
  fin_cases i
  · have hkeq : k = v₀ := Subtype.ext hk_val
    rw [hkeq, ← hleg0, Category.assoc, ← Category.assoc SSet.horn₂₂.ι₀₂,
      productSquareCospan_first]
    have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        SSet.ι₁ = lift (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (0 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro j; fin_cases j; rfl
    rw [← Category.assoc, hpt]; exact h01
  · have hkeq : k = v₁ := Subtype.ext hk_val
    rw [hkeq, ← hleg1, Category.assoc, ← Category.assoc SSet.horn₂₂.ι₁₂,
      productSquareCospan_second]
    have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) =
        lift (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro j; fin_cases j; rfl
    rw [← Category.assoc, hpt]; exact h10
  · have hkeq : k = v₂ := Subtype.ext hk_val
    rw [hkeq, ← hleg2, Category.assoc, ← Category.assoc SSet.horn₂₂.ι₀₂,
      productSquareCospan_first]
    have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        SSet.ι₁ = lift (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (0 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro j; fin_cases j; rfl
    rw [← Category.assoc, hpt]; exact h11

end EssentialImage

/-! ### Section 2: Čech delooping and pointed connectivity -/

section CechDelooping

variable {Y X : SSet.{u}}

/-- If the structure map `s : z → t` to a final object is `(m + 1)`-connective, then every point
`p : t → z` is `m`-connective. This is the case `p ≫ s ≃ id` of
`ConnectivityAmbient.isNConnective_of_comp_of_succ` (HTT Proposition 6.5.1.16). -/
private theorem isNConnective_point_of_isFinal (hX : ConnectivityAmbient X) {t z : X _⦋0⦌}
    (ht : IsFinal X t) {s : Edge z t} (m : ℕ)
    (hs : IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) s) (p : Edge t z) :
    IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) p := by
  let := hX.quasicategory
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
  have hcomp : homMk p ≫ homMk s = homMk (Edge.id t) := hterm.hom_ext _ _
  refine hX.isNConnective_of_comp_of_succ hcomp hs (isNConnective_of_isIso _ ?_ _)
  rw [SSet.HomotopyCategory.homMk_id]
  infer_instance

/-- If `K` is a `(k + 1)`-truncated Kan complex (`-1 ≤ k`), then any point `Δ[0] ⟶ K` is a
`k`-truncated map of Kan complexes. -/
theorem isTruncatedKanMap_const_of_isHomotopyTruncated_succ {K : SSet.{u}} [K.KanComplex]
    {k : ℤ} (hk : -1 ≤ k) (hK : IsHomotopyTruncated (k + 1) K) (w : K _⦋0⦌) :
    IsTruncatedKanMap k (SSet.const w : (Δ[0] : SSet.{u}) ⟶ K) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  refine (isTruncatedKanMap_iff_exists k (SSet.const w : (Δ[0] : SSet.{u}) ⟶ K)).2
    ⟨kanPointOvercategoryReplacement w, fun y ↦ ?_⟩
  have hPath : IsHomotopyTruncated k (LeanFormalizations.Quasicategories.cylinderMappingFiber y w) := by
    have h := (kan_isHomotopyTruncated_iff_pathComplexes (by omega : -1 ≤ k + 1)).1 hK y w
    simpa only [add_sub_cancel_right] using h
  have hRM := (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber k y w).2 hPath
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso y w).hom) k).1 hRM

/-- If `t` is final and `z` is `(k + 1)`-truncated (`-1 ≤ k`), then every point `p : Edge t z` is
a `k`-truncated morphism. -/
theorem isTruncatedMorphism_of_isFinal_of_isTruncatedObject_succ
    [X.Quasicategory] {k : ℤ} (hk : -1 ≤ k) {t z : X _⦋0⦌} (ht : IsFinal X t)
    (hz : IsTruncatedObject (k + 1) z) (p : Edge t z) :
    IsTruncatedMorphism k p := by
  rw [isTruncatedMorphism_iff]
  intro e
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (LeanFormalizations.Quasicategories.rightMappingSpace e t).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex e t
  let : (LeanFormalizations.Quasicategories.rightMappingSpace e z).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex e z
  have hEt : IsHomotopyTruncated (-2) (LeanFormalizations.Quasicategories.rightMappingSpace e t) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso e t).hom) (-2)).1
      (((isTruncatedObject_neg_two_iff_isFinal t).2 ht) e)
  have hEz : IsHomotopyTruncated (k + 1)
      (LeanFormalizations.Quasicategories.rightMappingSpace e z) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso e z).hom) (k + 1)).1
      (hz e)
  obtain ⟨r, hr₁, hr₂⟩ := isHomotopyTruncated_neg_two_iff.1 hEt
  let w : (LeanFormalizations.Quasicategories.rightMappingSpace e z) _⦋0⦌ :=
    SSet.yonedaEquiv (r ≫ edgePostcompose e p)
  have hw : r ≫ edgePostcompose e p = SSet.const w := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have hConst : IsTruncatedKanMap k (SSet.const w :
      (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace e z) :=
    isTruncatedKanMap_const_of_isHomotopyTruncated_succ hk hEz w
  have hrInv : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse r :=
    ⟨stdSimplex.isTerminalObj₀.from _, hr₂, hr₁⟩
  exact (isTruncatedKanMap_iff_of_homotopySquare (a := r) (b := 𝟙 _) hrInv
    (hasSimplicialHomotopyInverse_of_isIso _)
    ⟨by rw [Category.comp_id, hw]; exact homotopyRefl _⟩ k).1 hConst

set_option backward.isDefEq.respectTransparency false in
/-- In a Čech nerve `V` of a point `p : Edge t z` with `t` final and `z` `(k + 1)`-truncated
(`-1 ≤ k`), the degree-1 term `V₁` is `k`-truncated. -/
theorem IsCechNerveOf.isTruncatedObject_degree_one [X.Quasicategory] {k : ℤ} (hk : -1 ≤ k)
    {t z : X _⦋0⦌} (ht : IsFinal X t) (hz : IsTruncatedObject (k + 1) z)
    {p : Edge t z} {V : AugmentedSimplicialObjectIn X} (hV : IsCechNerveOf V p) :
    IsTruncatedObject k (SSet.yonedaEquiv (V.forget.degree 1)) := by
  have hlim : IsLimitDiagram (augmentationPullbackSquare V) := (isCechNerve_iff V).1 hV.1 |>.2
  let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X := faceSquareShapeIso.inv ≫ augmentationPullbackSquare V
  have hpb : IsPullbackSquare σ := (isLimitDiagram_iff_isPullbackSquare _).1 hlim
  let F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X := curry σ
  have hFlim : IsLimitDiagram (arrowCoherentSquare F) :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1
      ((isCartesianEdge_arrowTarget_iff_isPullbackSquare F).2 (by
        simpa [F, uncurry_curry] using hpb))
  let v₀ := F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let v₁ := F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let s₀ := (arrowEndpoint X 0).app (op ⦋0⦌) v₀
  let t₀ := (arrowEndpoint X 1).app (op ⦋0⦌) v₀
  let s₁ := (arrowEndpoint X 0).app (op ⦋0⦌) v₁
  let t₁ := (arrowEndpoint X 1).app (op ⦋0⦌) v₁
  let e₀ : Edge s₀ t₀ := arrowVertexEdge v₀
  let e₁ : Edge s₁ t₁ := arrowVertexEdge v₁
  have hV₀ : SSet.yonedaEquiv (V.forget.degree 0) = t := hV.degree_zero
  have hVneg : SSet.yonedaEquiv V.augmentationVertex = z := by
    change SSet.yonedaEquiv (SSet.const augmentedEmptyVertex ≫ V) = z
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, hV.augmentation]
  have hCorner (c : SimplicialObjectRestriction.FaceCospan.{u}) :
      (augmentationPullbackSquare V).app (op ⦋0⦌)
        ((simplicialJoinInr (Δ[0] : SSet.{u}) _).app (op ⦋0⦌) (nerveVertex c)) =
      V.app (op ⦋0⦌) (nerveVertex (augmentationCospanFunctor.obj c)) :=
    ConcreteCategory.congr_hom
      (congr_app (congrArg (· ≫ V) augmentationPullbackSquareIndex_inr.{u}) (op ⦋0⦌))
      (nerveVertex c)
  have hEndpoint (j : Fin 2) (i : Fin 2) :
      (arrowEndpoint X j).app (op ⦋0⦌) (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
      SSet.yonedaEquiv (SSet.const (squareShapeVertex j i) ≫ σ) := by
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        F ≫ arrowEndpoint X j =
        (SSet.const (squareShapeVertex j i) : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ σ := by
      have h2 := LeanFormalizations.Quasicategories.curry_arrowEndpoint j σ
      rw [← Category.assoc, Category.assoc _ F, show F ≫ arrowEndpoint X j = _ from h2,
        ← Category.assoc]
      congr 1
    have h3 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h3
    exact h3
  have h00 : SSet.const (squareShapeVertex (0 : Fin 2) 0) ≫ faceSquareShapeIso.{u}.inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) := by
    rw [Iso.comp_inv_eq]
    dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
    rw [Iso.prod_hom, Iso.refl_hom, ← Category.assoc, simplicialJoinInl_naturality,
      Category.id_comp]
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, simplicialJoinInl_horn22LeftConeIsoSquare]
    apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
  have h10 : (SSet.const (squareShapeVertex (1 : Fin 2) 0) :
        (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ faceSquareShapeIso.{u}.inv =
      (SSet.const (nerveVertex (AsSmall.up.obj WalkingCospan.left)) :
        (Δ[0] : SSet.{u}) ⟶ nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
        simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) := by
    rw [Iso.comp_inv_eq]
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, Category.assoc, faceSquareShapeIso]
    dsimp only [Iso.trans_hom, Functor.mapIso_hom]
    simp only [Iso.prod_hom, Iso.refl_hom, Category.assoc]
    rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.assoc,
      simplicialJoinInr_horn22LeftConeIsoSquare]
    apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
  have h01 : (SSet.const (squareShapeVertex (0 : Fin 2) 1) :
        (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ faceSquareShapeIso.{u}.inv =
      (SSet.const (nerveVertex (AsSmall.up.obj WalkingCospan.right)) :
        (Δ[0] : SSet.{u}) ⟶ nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
        simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) := by
    rw [Iso.comp_inv_eq]
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, Category.assoc, faceSquareShapeIso]
    dsimp only [Iso.trans_hom, Functor.mapIso_hom]
    simp only [Iso.prod_hom, Iso.refl_hom, Category.assoc]
    rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.assoc,
      simplicialJoinInr_horn22LeftConeIsoSquare]
    apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
  have h11 : (SSet.const (squareShapeVertex (1 : Fin 2) 1) :
        (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ faceSquareShapeIso.{u}.inv =
      (SSet.const (nerveVertex (AsSmall.up.obj WalkingCospan.one)) :
        (Δ[0] : SSet.{u}) ⟶ nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
        simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) := by
    rw [Iso.comp_inv_eq]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact faceSquareShapeIso_hom_corner.symm
  have hSrc0 : s₀ = SSet.yonedaEquiv (V.forget.degree 1) := by
    change (arrowEndpoint X 0).app (op ⦋0⦌) (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
    rw [hEndpoint 0 0, show σ = faceSquareShapeIso.inv ≫ augmentationPullbackSquare V from rfl,
      ← Category.assoc, h00, augmentationPullbackSquare, ← Category.assoc,
      augmentationPullbackSquareIndex_inl, AugmentedSimplicialObjectIn.forget_degree]
    rfl
  have hTgt0 : t₀ = t := by
    change (arrowEndpoint X 1).app (op ⦋0⦌) (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = t
    rw [hEndpoint 1 0, show σ = faceSquareShapeIso.inv ≫ augmentationPullbackSquare V from rfl,
      ← Category.assoc, h10, Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact (hCorner _).trans (by
      rw [← hV₀, AugmentedSimplicialObjectIn.forget_degree, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]; rfl)
  have hSrc1 : s₁ = t := by
    change (arrowEndpoint X 0).app (op ⦋0⦌) (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = t
    rw [hEndpoint 0 1, show σ = faceSquareShapeIso.inv ≫ augmentationPullbackSquare V from rfl,
      ← Category.assoc, h01, Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact (hCorner _).trans (by
      rw [← hV₀, AugmentedSimplicialObjectIn.forget_degree, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]; rfl)
  have hTgt1 : t₁ = z := by
    change (arrowEndpoint X 1).app (op ⦋0⦌) (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = z
    rw [hEndpoint 1 1, show σ = faceSquareShapeIso.inv ≫ augmentationPullbackSquare V from rfl,
      ← Category.assoc, h11, Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact (hCorner _).trans (by
      rw [← hVneg]
      change V.app (op ⦋0⦌) _ = SSet.yonedaEquiv (SSet.const augmentedEmptyVertex ≫ V)
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]; rfl)
  have he₁ : IsTruncatedMorphism k e₁ :=
    isTruncatedMorphism_of_isFinal_of_isTruncatedObject_succ hk (hSrc1.symm ▸ ht) (hTgt1.symm ▸ hz) e₁
  have he₀ : IsTruncatedMorphism k e₀ := hFlim.isTruncatedMorphism_of_pullback he₁
  have hTgt0_trunc : IsTruncatedObject k t₀ :=
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (hTgt0.symm ▸ ht)).mono (by omega)
  exact hSrc0 ▸ (isTruncatedObject_source_iff_isTruncatedMorphism hTgt0_trunc e₀).2 he₀

set_option backward.isDefEq.respectTransparency false in
/-- **Čech Delooping Lemma.** Let `F : Y ⟶ X` be a fully faithful left exact functor between
quasicategories such that `Y` admits finite limits and simplicial colimits and `F` preserves
simplicial colimits. If `p : Edge c d` is an effective epimorphism in `X` with Čech nerve `V`
whose degree-`0` and degree-`1` terms lie in the essential image of `F`, then `d` lies in the
essential image of `F`. -/
theorem SimplicialMap.IsFullyFaithful.mem_essImage_of_isEffectiveEpimorphism
    [Y.Quasicategory] [X.Quasicategory] {F : Y ⟶ X} (hF : SimplicialMap.IsFullyFaithful F)
    (hYLim : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y),
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Y,
        simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = d ∧ IsLimitDiagram q)
    (hYColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ Y,
      ∃ c : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ Y,
        simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ c = d ∧
          IsColimitDiagram c)
    (hLex : IsLeftExact F)
    (hPresColim : ∀ c : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ Y,
      IsColimitDiagram c → IsColimitDiagram (c ≫ F))
    {c d : X _⦋0⦌} {p : Edge c d} (hp : IsEffectiveEpimorphism p)
    {V : AugmentedSimplicialObjectIn X} (hV : IsCechNerveOf V p)
    (h0 : (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree 0))))
    (h1 : (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree 1)))) :
    (SSet.mapHomotopyCategory F).essImage (SSet.HomotopyCategory.mk d) := by
  have hGpd : IsGroupoidObject V.forget := ((isCechNerve_iff V).1 hV.1).1
  have hRes : IsColimitDiagram (augmentedSimplicialObjectConeEquiv X V) :=
    hp.isSimplicialResolution hV
  -- Prove by induction on `n : ℕ` that `V.forget.degree n` lies in `essImage F`.
  have hDeg : ∀ n : ℕ, (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree n))) := by
    intro n
    induction n with
    | zero => exact h0
    | succ m ih =>
      cases m with
      | zero => exact h1
      | succ r =>
        -- Decompose `[r + 2]` as `S = {0, ..., r + 1}` and `T = {r + 1, r + 2}` intersecting at `r + 1`.
        let s : Fin (r + 3) := Fin.castSucc (Fin.last (r + 1))
        let top : Fin (r + 3) := Fin.last (r + 2)
        have hsNe : s ≠ top := Fin.ne_of_lt (Fin.castSucc_lt_last _)
        let S : Finset (Fin (r + 3)) := Finset.univ.erase top
        let T : Finset (Fin (r + 3)) := {s, top}
        have hUnion : S ∪ T = Finset.univ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_insert, Finset.mem_singleton, iff_true, S, T]
          by_cases hx : x = top
          · right; right; exact hx
          · left; exact hx
        have hInter : S ∩ T = {s} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_insert, Finset.mem_singleton, S, T]
          constructor
          · rintro ⟨hxTop, rfl | rfl⟩
            · rfl
            · exact absurd rfl hxTop
          · rintro rfl
            exact ⟨hsNe, Or.inl rfl⟩
        have hCardS : S.card - 1 = r + 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        have hCardT : T.card - 1 = 1 := by
          rw [Finset.card_pair hsNe]
        have hLimSq : IsLimitDiagram (SimplicialObjectRestriction.faceSquareDiagram
            V.forget S T s hInter) := hGpd (r + 2) S T s hUnion hInter
        let : (nerve SimplicialObjectRestriction.FaceCospan.{u}).Finite :=
          SimplicialObjectRestriction.finite_nerve_faceCospan
        -- Compute the apex and the 3 cospan vertices of `faceSquareDiagram V.forget S T s hInter`.
        have hSq := SimplicialMap.IsFullyFaithful.mem_essImage_of_isLimitDiagram hF
          (hYLim (nerve SimplicialObjectRestriction.FaceCospan.{u}))
          (fun c hc ↦ hLex.isLimitDiagram_postcomp
            (K := nerve SimplicialObjectRestriction.FaceCospan.{u}) (q := c) inferInstance hc)
          (SimplicialObjectRestriction.faceSquareDiagram V.forget S T s hInter) hLimSq ?_
        · -- Identify the apex of `faceSquareDiagram` with `V.forget.degree (r + 2)`.
          have hApex : SSet.yonedaEquiv
              (simplicialJoinInl (Δ[0] : SSet.{u}) _ ≫
                SimplicialObjectRestriction.faceSquareDiagram V.forget S T s hInter) =
              SSet.yonedaEquiv (V.forget.degree (r + 2)) := by
            rw [SimplicialObjectIn.yonedaEquiv_degree]
            have hInl : simplicialJoinInl (Δ[0] : SSet.{u})
                (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
                SimplicialObjectRestriction.squareShapeIso.{u}.hom =
                (stdSimplex.isoNerve 0).hom ≫
                  nerveMap (Join.inclLeft SimplicialObjectRestriction.Point.{u}
                    SimplicialObjectRestriction.FaceCospan.{u}) := by
              rw [SimplicialObjectRestriction.squareShapeIso, Iso.trans_hom, ← Category.assoc]
              change (simplicialJoinInl Δ[0] (nerve SimplicialObjectRestriction.FaceCospan) ≫
                simplicialJoinBifunctor.map
                  ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 _)) ≫
                  (LeanFormalizations.Quasicategories.nerveJoinIso
                    SimplicialObjectRestriction.Point SimplicialObjectRestriction.FaceCospan).inv = _
              rw [simplicialJoinInl_naturality, Category.assoc]
              congr 1
              exact LeanFormalizations.Quasicategories.nerveJoinIso_inl
                SimplicialObjectRestriction.Point SimplicialObjectRestriction.FaceCospan
            have key : simplicialJoinInl (Δ[0] : SSet.{u}) _ ≫
                SimplicialObjectRestriction.faceSquareDiagram V.forget S T s hInter =
                (stdSimplex.isoNerve 0).hom ≫
                  nerveMap (Join.inclLeft SimplicialObjectRestriction.Point.{u}
                    SimplicialObjectRestriction.FaceCospan.{u}) ≫
                  (SimplicialObjectRestriction.nerveOppositeIso
                    SimplicialObjectRestriction.FaceSquare.{u}).hom ≫
                  SSet.opFunctor.map (nerveMap (SimplicialObjectRestriction.squareData S T s
                    (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
                    (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2)) ≫
                  SimplicialObjectRestriction.diagram V.forget Δ[r + 2] := by
              simp only [SimplicialObjectRestriction.faceSquareDiagram,
                SimplicialObjectRestriction.squareIndexMap, Iso.trans_hom, Category.assoc]
              rw [← Category.assoc (simplicialJoinInl _ _), hInl, Category.assoc]
            have hc := congrArg SSet.yonedaEquiv key
            refine hc.trans ?_
            have hw : (SimplicialObjectRestriction.nerveOppositeIso
                SimplicialObjectRestriction.FaceSquare.{u}).hom.app (op ⦋0⦌)
                ((nerveMap (Join.inclLeft SimplicialObjectRestriction.Point.{u}
                  SimplicialObjectRestriction.FaceCospan.{u})).app (op ⦋0⦌)
                  (SSet.yonedaEquiv (stdSimplex.isoNerve 0).hom)) =
                SSet.opObjEquiv.symm
                  (nerveVertex (op (Join.left (ULift.up (0 : Fin 1))) :
                    SimplicialObjectRestriction.FaceSquare.{u}ᵒᵖ)) := by
              apply SSet.opObjEquiv.injective; apply ComposableArrows.ext₀
              exact nerveOpIso_hom_app_obj _ _ 0
            change V.forget.app (op ⦋0⦌) ((SimplicialObjectRestriction.projection Δ[r + 2]).app
              (op ⦋0⦌) ((SSet.opFunctor.map (nerveMap _)).app (op ⦋0⦌)
                ((SimplicialObjectRestriction.nerveOppositeIso _).hom.app (op ⦋0⦌)
                  ((nerveMap _).app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.isoNerve 0).hom))))) = _
            rw [hw]
            refine congrArg (V.forget.app (op ⦋0⦌)) ?_
            apply SSet.opObjEquiv.injective; apply ComposableArrows.ext₀
            change AsSmall.up.obj ⦋((SimplicialObjectRestriction.squareData S T s
              (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
              (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2).obj
              (op (Join.left (ULift.up (0 : Fin 1))))).dim⦌ = AsSmall.up.obj ⦋r + 2⦌
            rw [SimplicialObjectRestriction.simplexFaceDiagram_obj_dim]
            change AsSmall.up.obj ⦋(Finset.univ : Finset (Fin (r + 3))).card - 1⦌ =
              AsSmall.up.obj ⦋r + 2⦌
            rw [Finset.card_univ, Fintype.card_fin]
            rfl
          rwa [hApex] at hSq
        · intro k
          have hk_eq : k = nerveVertex (k.obj 0) := ComposableArrows.ext₀ rfl
          rcases hc : k.obj 0 with ⟨c⟩
          have hVal (w : SimplicialObjectRestriction.FaceCospan.{u}) :
              (simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫
                SimplicialObjectRestriction.faceSquareDiagram V.forget S T s hInter).app (op ⦋0⦌)
                (nerveVertex w) =
              V.forget.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj
                ⦋((SimplicialObjectRestriction.squareData S T s
                  (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
                  (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2).obj
                  (op (Join.right w))).dim⦌))) := by
            have key : simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫
                SimplicialObjectRestriction.faceSquareDiagram V.forget S T s hInter =
                nerveMap SimplicialObjectRestriction.cospanInclusion.{u} ≫
                  (SimplicialObjectRestriction.nerveOppositeIso
                    SimplicialObjectRestriction.FaceSquare.{u}).hom ≫
                  SSet.opFunctor.map (nerveMap (SimplicialObjectRestriction.squareData S T s
                    (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
                    (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2)) ≫
                  SimplicialObjectRestriction.diagram V.forget Δ[r + 2] := by
              simp only [SimplicialObjectRestriction.faceSquareDiagram,
                SimplicialObjectRestriction.squareIndexMap, Iso.trans_hom, Category.assoc]
              rw [← Category.assoc (simplicialJoinInr _ _),
                SimplicialObjectRestriction.squareShapeIso_inr]
            have hc := ConcreteCategory.congr_hom (congr_app key (op ⦋0⦌)) (nerveVertex w)
            refine hc.trans ?_
            have hw : (SimplicialObjectRestriction.nerveOppositeIso
                SimplicialObjectRestriction.FaceSquare.{u}).hom.app (op ⦋0⦌)
                ((nerveMap SimplicialObjectRestriction.cospanInclusion.{u}).app (op ⦋0⦌)
                  (nerveVertex w)) =
                SSet.opObjEquiv.symm
                  (nerveVertex (op (Join.right w) :
                    SimplicialObjectRestriction.FaceSquare.{u}ᵒᵖ)) := by
              apply SSet.opObjEquiv.injective; apply ComposableArrows.ext₀
              exact nerveOpIso_hom_app_obj _ _ 0
            change V.forget.app (op ⦋0⦌) ((SimplicialObjectRestriction.projection Δ[r + 2]).app
              (op ⦋0⦌) ((SSet.opFunctor.map (nerveMap _)).app (op ⦋0⦌)
                ((SimplicialObjectRestriction.nerveOppositeIso _).hom.app (op ⦋0⦌)
                  ((nerveMap _).app (op ⦋0⦌) (nerveVertex w))))) = _
            rw [hw]
            refine congrArg (V.forget.app (op ⦋0⦌)) ?_
            apply SSet.opObjEquiv.injective; apply ComposableArrows.ext₀
            rfl
          rw [hk_eq, hc, hVal]
          have hdim : ((SimplicialObjectRestriction.squareData S T s
              (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
              (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2).obj
              (op (Join.right (AsSmall.up.obj c)))).dim =
              (SimplicialObjectRestriction.faceLabel S T s c).card - 1 :=
            SimplicialObjectRestriction.simplexFaceDiagram_obj_dim _ _ _ _ _ _
          have hDegEq (m : ℕ) : V.forget.app (op ⦋0⦌)
              (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋m⦌))) =
              SSet.yonedaEquiv (V.forget.degree m) :=
            (SimplicialObjectIn.yonedaEquiv_degree V.forget m).symm
          change (SSet.mapHomotopyCategory F).essImage (SSet.HomotopyCategory.mk
            (V.forget.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj
              ⦋((SimplicialObjectRestriction.squareData S T s
                (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
                (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2).obj
                (op (Join.right (AsSmall.up.obj c)))).dim⦌)))))
          rw [hdim, hDegEq]
          cases c with
          | none =>
            change (SSet.mapHomotopyCategory F).essImage
              (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree (({s} : Finset _).card - 1))))
            rw [Finset.card_singleton]
            exact h0
          | some b =>
            cases b with
            | left =>
              change (SSet.mapHomotopyCategory F).essImage
                (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree (S.card - 1))))
              rw [hCardS]
              exact ih
            | right =>
              change (SSet.mapHomotopyCategory F).essImage
                (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree (T.card - 1))))
              rw [hCardT]
              exact h1
  -- Apply `mem_essImage_of_isColimitDiagram` to the Čech simplicial resolution `V`.
  have hColim := SimplicialMap.IsFullyFaithful.mem_essImage_of_isColimitDiagram hF
    hYColim hPresColim (augmentedSimplicialObjectConeEquiv X V) hRes (fun k ↦ by
      rw [augmentedSimplicialObjectConeEquiv_inl]
      obtain ⟨n, hn⟩ : ∃ n : ℕ, k = SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋n⦌)) := by
        rcases hm : (SSet.opObjEquiv k).obj 0 with ⟨m⟩
        refine ⟨m.len, ?_⟩
        apply SSet.opObjEquiv.injective
        change SSet.opObjEquiv k = SSet.opObjEquiv (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋m.len⦌)))
        rw [Equiv.apply_symm_apply]
        exact ComposableArrows.ext₀ hm
      rw [hn]
      have hDegEq := SimplicialObjectIn.yonedaEquiv_degree V.forget n
      exact hDegEq ▸ hDeg n)
  rw [augmentedSimplicialObjectConeEquiv_inr] at hColim
  have hAug : SSet.yonedaEquiv V.augmentationVertex = d := by
    change SSet.yonedaEquiv (SSet.const augmentedEmptyVertex ≫ V) = d
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, hV.augmentation]
  rwa [hAug] at hColim

/-- **Pointed `1`-connective delooping.** Under the hypotheses of the Čech Delooping Lemma plus
`ConnectivityAmbient X`, if `F` is essentially surjective on `(k - 1)`-truncated objects (`1 ≤ k`),
then every pointed `1`-connective `k`-truncated object of `X` lies in the essential image of `F`. -/
theorem SimplicialMap.IsFullyFaithful.mem_essImage_of_pointed_oneConnective
    [Y.Quasicategory] (hX : ConnectivityAmbient X) {F : Y ⟶ X} (hF : SimplicialMap.IsFullyFaithful F)
    (hYLim : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y),
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Y,
        simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = d ∧ IsLimitDiagram q)
    (hYColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ Y,
      ∃ c : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ Y,
        simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ c = d ∧
          IsColimitDiagram c)
    (hLex : IsLeftExact F)
    (hPresColim : ∀ c : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ Y,
      IsColimitDiagram c → IsColimitDiagram (c ≫ F))
    {k : ℤ} (hk : 1 ≤ k)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject (k - 1) x →
      (SSet.mapHomotopyCategory F).essImage (SSet.HomotopyCategory.mk x))
    {t z : X _⦋0⦌} (ht : IsFinal X t) {s : Edge z t}
    (hs : IsNConnective (1 : WithBot (WithTop ℕ)) s) (p : Edge t z)
    (hz : IsTruncatedObject k z) :
    (SSet.mapHomotopyCategory F).essImage (SSet.HomotopyCategory.mk z) := by
  let := hX.quasicategory
  have hp : IsEffectiveEpimorphism p :=
    (isNConnective_zero_iff p).1 (isNConnective_point_of_isFinal hX ht 0 hs p)
  rcases hp with ⟨V, hV, hRes⟩
  have h0 : (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree 0))) := by
    rw [hV.degree_zero]
    exact hEss t (((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (by omega))
  have h1 : (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree 1))) := by
    apply hEss
    have hz' : IsTruncatedObject ((k - 1) + 1) z := by simpa only [sub_add_cancel] using hz
    exact hV.isTruncatedObject_degree_one (by omega) ht hz'
  exact SimplicialMap.IsFullyFaithful.mem_essImage_of_isEffectiveEpimorphism hF
    hYLim hYColim hLex hPresColim ⟨V, hV, hRes⟩ hV h0 h1

/-! ### Section 4: Higher connectivity base change and pointed `2`-connective delooping -/

section PointedTwoConnective

private theorem horn22_hom_ext {C : SSet.{u}} {f g : (Λ[2, 2] : SSet.{u}) ⟶ C}
    (h₀₂ : SSet.horn₂₂.ι₀₂ ≫ f = SSet.horn₂₂.ι₀₂ ≫ g)
    (h₁₂ : SSet.horn₂₂.ι₁₂ ≫ f = SSet.horn₂₂.ι₁₂ ≫ g) : f = g :=
  SSet.horn₂₂.isPushout.hom_ext h₀₂ h₁₂

private theorem horn22_ι₀₂_comp_horn22LeftConeIsoSquare :
    SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      horn22LeftConeIsoSquare.hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) := by
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  rw [Category.assoc, Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare]
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i <;> rfl

private theorem horn22_ι₁₂_comp_horn22LeftConeIsoSquare :
    SSet.horn₂₂.ι₁₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      horn22LeftConeIsoSquare.hom =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  rw [Category.assoc, Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare]
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i <;> rfl

private theorem horn22_leftLeg_comp_horn22LeftConeIsoSquare :
    (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)) ≫
      horn22LeftConeIsoSquare.hom =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i
  · have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        ((simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.{u}.hom) =
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
        squareIsoNerve.{u}.hom) := by
      rw [← Category.assoc, ← Category.assoc, h1, simplicialJoinInl_naturality, Category.id_comp,
        simplicialJoinInl_horn22LeftConeIsoSquare]
      apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
    have h3 := congrArg SSet.yonedaEquiv h2
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] at h3
    exact h3
  · have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        ((simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.{u}.hom) =
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
        squareIsoNerve.{u}.hom) := by
      rw [← Category.assoc, ← Category.assoc, h1, simplicialJoinInr_naturality,
        Category.assoc, Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare]
      apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
    have h3 := congrArg SSet.yonedaEquiv h2
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] at h3
    exact h3

private theorem horn22_topLeg_comp_horn22LeftConeIsoSquare :
    (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)) ≫
      horn22LeftConeIsoSquare.hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) := by
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i
  · have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        ((simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.{u}.hom) =
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
        squareIsoNerve.{u}.hom) := by
      rw [← Category.assoc, ← Category.assoc, h1, simplicialJoinInl_naturality, Category.id_comp,
        simplicialJoinInl_horn22LeftConeIsoSquare]
      apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
    have h3 := congrArg SSet.yonedaEquiv h2
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] at h3
    exact h3
  · have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        ((simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.{u}.hom) =
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
        squareIsoNerve.{u}.hom) := by
      rw [← Category.assoc, ← Category.assoc, h1, simplicialJoinInr_naturality,
        Category.assoc, Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare]
      apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
    have h3 := congrArg SSet.yonedaEquiv h2
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] at h3
    exact h3

set_option backward.isDefEq.respectTransparency false in
/-- **Pointed `2`-connective delooping.** Under the hypotheses of the Čech Delooping Lemma plus
`ConnectivityAmbient X`, if `F` is essentially surjective on `(k - 1)`-truncated objects (`1 ≤ k`),
then every pointed `2`-connective `(k + 1)`-truncated object of `X` lies in the essential image of
`F`. -/
theorem SimplicialMap.IsFullyFaithful.mem_essImage_of_pointed_twoConnective
    [Y.Quasicategory] (hX : ConnectivityAmbient X) {F : Y ⟶ X} (hF : SimplicialMap.IsFullyFaithful F)
    (hYLim : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y),
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Y,
        simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = d ∧ IsLimitDiagram q)
    (hYColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ Y,
      ∃ c : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ Y,
        simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ c = d ∧
          IsColimitDiagram c)
    (hLex : IsLeftExact F)
    (hPresColim : ∀ c : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ Y,
      IsColimitDiagram c → IsColimitDiagram (c ≫ F))
    {k : ℤ} (hk : 1 ≤ k)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject (k - 1) x →
      (SSet.mapHomotopyCategory F).essImage (SSet.HomotopyCategory.mk x))
    {t w : X _⦋0⦌} (ht : IsFinal X t) {s : Edge w t}
    (hs : IsNConnective (2 : WithBot (WithTop ℕ)) s) (p : Edge t w)
    (hw : IsTruncatedObject (k + 1) w) :
    (SSet.mapHomotopyCategory F).essImage (SSet.HomotopyCategory.mk w) := by
  let := hX.quasicategory
  -- Since `w → t` is `2`-connective, `p : t → w` is `1`-connective, hence an effective epimorphism.
  have hp1 : IsNConnective (1 : WithBot (WithTop ℕ)) p :=
    isNConnective_point_of_isFinal hX ht 1 hs p
  have hp : IsEffectiveEpimorphism p := hp1.1
  rcases hp with ⟨V, hV, hRes⟩
  have h0 : (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree 0))) := by
    rw [hV.degree_zero]
    exact hEss t (((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (by omega))
  -- Show `V₁` is pointed, `1`-connective, and `k`-truncated, hence in `essImage F`!
  have h1 : (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree 1))) := by
    have hV1_trunc : IsTruncatedObject k (SSet.yonedaEquiv (V.forget.degree 1)) :=
      hV.isTruncatedObject_degree_one (by omega) ht hw
    -- Pullback `p : t → w` along `p : t → w` using `SlicePullback`, which equals `V₁`!
    obtain ⟨P⟩ := nonempty_slicePullback hX.isCartesianFibration p
    let vp := overcategoryVertex p
    have hvp : (overVertexEdgeStruct w vp).edge = p.edge :=
      overVertexEdgeStruct_overcategoryVertex p
    have hvp1 : IsNConnective (1 : WithBot (WithTop ℕ)) (overVertexEdgeStruct w vp) :=
      (isNConnective_iff_of_edge_eq hvp _).2 hp1
    let x₁ := (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ X)).app
      (op ⦋0⦌) (P.functor.app (op ⦋0⦌) vp)
    let s₁ : Edge x₁ t := overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) vp)
    have hs₁ : IsNConnective (1 : WithBot (WithTop ℕ)) s₁ := hX.isNConnective_functor P vp hvp1
    -- Construct a point `q₁ : Edge t x₁` via `P.exists_hom_object`!
    obtain ⟨χ, -, -⟩ := P.exists_hom_object vp (𝟙 (SSet.HomotopyCategory.mk t))
      (overIso p).inv.left (by
        rw [Category.id_comp]
        exact (Over.w (overIso p).inv).symm)
    obtain ⟨q₁, -⟩ := exists_edge_of_homotopyCategory_hom χ
    -- Compare `x₁` with `V.forget.degree 1`: both are limits of `t → w ← t`!
    have hlimV : IsLimitDiagram (augmentationPullbackSquare V) := ((isCechNerve_iff V).1 hV.1).2
    let σV : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X := faceSquareShapeIso.inv ≫ augmentationPullbackSquare V
    have hpbV : IsPullbackSquare σV := (isLimitDiagram_iff_isPullbackSquare _).1 hlimV
    have hIsoV1 : Nonempty (SSet.HomotopyCategory.mk x₁ ≅
        SSet.HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree 1))) := by
      let qP : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ X :=
        horn22LeftConeIsoSquare.hom ≫ P.objectSquare vp
      let qV : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ X :=
        horn22LeftConeIsoSquare.hom ≫ σV
      have hbase : simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ qP =
          simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ qV := by
        apply horn22_hom_ext
        · dsimp only [qP, qV]
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
            Category.assoc SSet.horn₂₂.ι₀₂, horn22_ι₀₂_comp_horn22LeftConeIsoSquare,
            P.objectSquare_one vp]
          have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
              faceSquareShapeIso.{u}.inv =
              SSet.horn₂₂.ι₀₂ ≫ nerveFaceCospanIsoHorn.inv ≫
                simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) := by
            rw [Iso.comp_inv_eq]
            dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
            simp only [Iso.prod_hom, Iso.refl_hom, Category.assoc]
            rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
              Category.assoc, ← Category.assoc nerveFaceCospanIsoHorn.inv, Iso.inv_hom_id,
              Category.id_comp, horn22_ι₀₂_comp_horn22LeftConeIsoSquare]
          rw [show σV = faceSquareShapeIso.inv ≫ augmentationPullbackSquare V from rfl,
            ← Category.assoc, h1, Category.assoc, Category.assoc,
            augmentationPullbackSquare, ← Category.assoc (simplicialJoinInr _ _),
            augmentationPullbackSquareIndex_inr]
          have hEdgeL : SSet.horn₂₂.ι₀₂ ≫ nerveFaceCospanIsoHorn.{u}.inv ≫
              nerveMap augmentationCospanFunctor.{u} = augmentationEdgeMap.{u} := by
            apply SSet.yonedaEquiv.injective
            apply ComposableArrows.ext₁ <;> rfl
          have hEdgeLV := congrArg (· ≫ V) hEdgeL
          rw [augmentationEdgeMap_comp, hV.2] at hEdgeLV
          simpa only [Category.assoc] using hEdgeLV.symm
        · dsimp only [qP, qV]
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
            Category.assoc SSet.horn₂₂.ι₁₂, horn22_ι₁₂_comp_horn22LeftConeIsoSquare,
            ← P.yonedaEquiv_symm_overVertexEdgeStruct vp, hvp]
          have h1 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
              faceSquareShapeIso.{u}.inv =
              SSet.horn₂₂.ι₁₂ ≫ nerveFaceCospanIsoHorn.inv ≫
                simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) := by
            rw [Iso.comp_inv_eq]
            dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
            simp only [Iso.prod_hom, Iso.refl_hom, Category.assoc]
            rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
              Category.assoc, ← Category.assoc nerveFaceCospanIsoHorn.inv, Iso.inv_hom_id,
              Category.id_comp, horn22_ι₁₂_comp_horn22LeftConeIsoSquare]
          rw [show σV = faceSquareShapeIso.inv ≫ augmentationPullbackSquare V from rfl,
            ← Category.assoc, h1, Category.assoc, Category.assoc,
            augmentationPullbackSquare, ← Category.assoc (simplicialJoinInr _ _),
            augmentationPullbackSquareIndex_inr]
          have hEdgeR : SSet.horn₂₂.ι₁₂ ≫ nerveFaceCospanIsoHorn.{u}.inv ≫
              nerveMap augmentationCospanFunctor.{u} = augmentationEdgeMap.{u} := by
            apply SSet.yonedaEquiv.injective
            apply ComposableArrows.ext₁ <;> rfl
          have hEdgeRV := congrArg (· ≫ V) hEdgeR
          rw [augmentationEdgeMap_comp, hV.2] at hEdgeRV
          simpa only [Category.assoc] using hEdgeRV.symm
      obtain ⟨iso⟩ := IsLimitDiagram.iso_apex (P.isPullbackSquare_objectSquare vp) hpbV hbase
      have hapexP : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ qP) =
          x₁ := by
        have h : simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
            horn22LeftConeIsoSquare.hom =
            stdSimplex.δ (1 : Fin 2) ≫
              lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
          apply (cancel_mono squareIsoNerve.{u}.hom).1
          rw [Category.assoc, simplicialJoinInl_horn22LeftConeIsoSquare]
          apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
        rw [show qP = horn22LeftConeIsoSquare.hom ≫ P.objectSquare vp from rfl, ← Category.assoc,
          h, Category.assoc, ← P.yonedaEquiv_symm_overVertexEdgeStruct_functor vp,
          s₁.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
      have hapexV : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ qV) =
          SSet.yonedaEquiv (V.forget.degree 1) := by
        have h : simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
            horn22LeftConeIsoSquare.hom ≫ faceSquareShapeIso.inv =
            simplicialJoinInl (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) := by
          rw [← Category.assoc, Iso.comp_inv_eq]
          dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
          rw [Iso.prod_hom, Iso.refl_hom, ← Category.assoc, simplicialJoinInl_naturality,
            Category.id_comp]
        rw [show qV = horn22LeftConeIsoSquare.hom ≫ faceSquareShapeIso.inv ≫
          augmentationPullbackSquare V from rfl, ← Category.assoc, ← Category.assoc,
          Category.assoc (simplicialJoinInl _ _), h,
          augmentationPullbackSquare, ← Category.assoc, augmentationPullbackSquareIndex_inl,
          AugmentedSimplicialObjectIn.forget_degree]
        rfl
      exact ⟨(eqToIso (congrArg SSet.HomotopyCategory.mk hapexP.symm)) ≪≫ iso ≪≫
        (eqToIso (congrArg SSet.HomotopyCategory.mk hapexV))⟩
    obtain ⟨isoV1⟩ := hIsoV1
    have hx₁_trunc : IsTruncatedObject k x₁ := (isTruncatedObject_iff_of_iso isoV1 k).2 hV1_trunc
    have hx₁_ess : (SSet.mapHomotopyCategory F).essImage (SSet.HomotopyCategory.mk x₁) :=
      SimplicialMap.IsFullyFaithful.mem_essImage_of_pointed_oneConnective hX hF hYLim hYColim
        hLex hPresColim hk hEss ht hs₁ q₁ hx₁_trunc
    exact Functor.essImage.ofIso isoV1 hx₁_ess
  exact SimplicialMap.IsFullyFaithful.mem_essImage_of_isEffectiveEpimorphism hF
    hYLim hYColim hLex hPresColim ⟨V, hV, hRes⟩ hV h0 h1

/-- **Gerbe pullback lifting.** If an object `x` of `X` sits in a pullback square
`x → t₁ ← t₂ → w` with `t₁, t₂` final and `w` pointed `2`-connective `(k + 1)`-truncated (`1 ≤ k`),
and `F : Y ⟶ X` satisfies the delooping hypotheses and is essentially surjective on
`(k - 1)`-truncated objects, then `x` lies in the essential image of `F`. -/
theorem SimplicialMap.IsFullyFaithful.mem_essImage_of_gerbe_pullback
    [Y.Quasicategory] (hX : ConnectivityAmbient X) {F : Y ⟶ X} (hF : SimplicialMap.IsFullyFaithful F)
    (hYLim : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y),
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Y,
        simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = d ∧ IsLimitDiagram q)
    (hYColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ Y,
      ∃ c : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ Y,
        simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ c = d ∧
          IsColimitDiagram c)
    (hLex : IsLeftExact F)
    (hPresColim : ∀ c : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ Y,
      IsColimitDiagram c → IsColimitDiagram (c ≫ F))
    {k : ℤ} (hk : 1 ≤ k)
    (hEss : ∀ y : X _⦋0⦌, IsTruncatedObject (k - 1) y →
      (SSet.mapHomotopyCategory F).essImage (SSet.HomotopyCategory.mk y))
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ)
    (ht₁ : IsFinal X (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (ht₂ : IsFinal X (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)))
    {s : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))}
    (hs : IsNConnective (2 : WithBot (WithTop ℕ)) s)
    (hw : IsTruncatedObject (k + 1) (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) :
    (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
  let := hX.quasicategory
  let p : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))
      (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ σ))
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have h : stdSimplex.δ (1 : Fin 2) ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) =
            SSet.const (squareShapeVertex 1 0) := by
          apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
          apply DFunLike.ext; intro j; fin_cases j; rfl
        rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have h : stdSimplex.δ (0 : Fin 2) ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) =
            SSet.const (squareShapeVertex 1 1) := by
          apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
          apply DFunLike.ext; intro j; fin_cases j; rfl
        rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
  have hCornerEq (i j : Fin 2) :
      SSet.yonedaEquiv (lift (stdSimplex.δ i) (stdSimplex.δ j) ≫ σ) =
        σ.app (op ⦋0⦌) (squareShapeVertex (if i = 1 then 0 else 1) (if j = 1 then 0 else 1)) := by
    have h : lift (stdSimplex.δ i) (stdSimplex.δ j) =
        (SSet.const (squareShapeVertex (if i = 1 then 0 else 1) (if j = 1 then 0 else 1)) :
          (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) := by
      apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro m; fin_cases i <;> fin_cases j <;> fin_cases m <;> rfl
    rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have h01 : (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (lift (stdSimplex.δ 1) (stdSimplex.δ 0) ≫ σ))) := by
    rw [hCornerEq 1 0]
    exact hEss _ (((isTruncatedObject_neg_two_iff_isFinal _).2 ht₂).mono (by omega))
  have h10 : (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (lift (stdSimplex.δ 0) (stdSimplex.δ 1) ≫ σ))) := by
    rw [hCornerEq 0 1]
    exact hEss _ (((isTruncatedObject_neg_two_iff_isFinal _).2 ht₁).mono (by omega))
  have h11 : (SSet.mapHomotopyCategory F).essImage
      (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (lift (stdSimplex.δ 0) (stdSimplex.δ 0) ≫ σ))) := by
    rw [hCornerEq 0 0]
    exact SimplicialMap.IsFullyFaithful.mem_essImage_of_pointed_twoConnective hX hF hYLim hYColim
      hLex hPresColim hk hEss ht₁ hs p hw
  have h00 := SimplicialMap.IsFullyFaithful.mem_essImage_of_isPullbackSquare hF hYLim hLex σ hσ
    h01 h10 h11
  change (SSet.mapHomotopyCategory F).essImage
    (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (lift (stdSimplex.δ 1) (stdSimplex.δ 1) ≫ σ))) at h00
  rwa [hCornerEq 1 1] at h00

end PointedTwoConnective

end CechDelooping

end

end HigherToposTheory
