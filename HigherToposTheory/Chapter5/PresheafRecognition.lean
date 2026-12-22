module

public import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
public import HigherToposTheory.Chapter5.FreeCocompletionProperty
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.YonedaColimitGeneration

import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import LeanFormalizations.Quasicategories.CoherentCylinder
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty

/-!
# Recognition of presheaf ∞-categories

Let `A` be a small quasicategory and let `C` have small colimits. A colimit-preserving functor
`F : 𝒫(A) ⟶ C` is an equivalence if its restriction to the representable presheaves is fully
faithful with completely compact values which generate `C` under small colimits
(`categoricalEquivalences_presheafFunctor`). Accordingly, a fully faithful functor `g : A ⟶ C` with
these properties extends to an equivalence `𝒫(A) ⟶ C` (`exists_presheafEquivalence`).

This is the sufficient direction of
[HTT Corollary 5.1.6.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=351), stated for the
presheaves in an arbitrary ambient universe, which is the form needed for ∞-topoi. The full
criterion and the slices of HTT Corollary 5.1.6.12 are being formalized independently elsewhere in
the Book.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- Two colimit cones on the same diagram have equivalent apexes. -/
theorem nonempty_iso_colimitConeApex {I C : SSet.{v}} [C.Quasicategory]
    {q r : simplicialRightCone I ⟶ C} (hq : IsColimitDiagram q) (hr : IsColimitDiagram r)
    (hb : simplicialRightConeDiagram.app I ≫ q = simplicialRightConeDiagram.app I ≫ r) :
    Nonempty (SSet.HomotopyCategory.mk (colimitConeApex q) ≅
      SSet.HomotopyCategory.mk (colimitConeApex r)) :=
  isomorphic_colimitConeApex_of_same_base hq hr hb

/-- A fully faithful and essentially surjective functor is a categorical equivalence. -/
theorem categoricalEquivalences_of_isFullyFaithful {X Y : SSet.{u}}
    {f : X ⟶ Y} (hf : SimplicialMap.IsFullyFaithful f)
    (h : (SSet.mapHomotopyCategory f).EssSurj) : categoricalEquivalences f :=
  SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
    ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hf, h⟩)

/-- The corestriction of a fully faithful functor to its essential image is an equivalence. -/
theorem categoricalEquivalences_toEssentialImage {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {f : X ⟶ Y} (hf : SimplicialMap.IsFullyFaithful f) :
    SSet.categoricalEquivalences (toEssentialImage f) :=
  (toEssentialImage_isCategoricalEquivalence f hf).categoricalEquivalences

/-- The essential image of a fully faithful functor which preserves small colimits is closed under
small colimits, if the source has small colimits. -/
theorem isStableUnderSmallColimits_essentialImageProperty {B C : SSet.{v}} [B.Quasicategory]
    [C.Quasicategory] {F : B ⟶ C} (hB : AdmitsSmallColimits.{u} B)
    (hF : PreservesSmallColimits.{u} F) (hff : SimplicialMap.IsFullyFaithful F) :
    IsStableUnderSmallColimits.{u} (essentialImageProperty F) := by
  intro K _ p c hp hc
  have hE := categoricalEquivalences_toEssentialImage hff
  obtain ⟨q, hq, hcolim⟩ := AdmitsColimitsIndexedBy.of_categoricalEquivalences
    (𝒦 := smallShapes.{u, v}) hE (fun {K} hK d ↦ @hB K hK d) ‹_› p
  have hι : PreservesColimitsIndexedBy (smallShapes.{u, v}) (essentialImageSubcategory F).ι :=
    (preservesColimitsIndexedBy_comp_iff hE _).1 fun {K} hK q hq ↦ by
      rw [toEssentialImage_ι]
      exact @hF K hK q hq
  obtain ⟨e⟩ := nonempty_iso_colimitConeApex (hι ‹_› q hcolim) hc
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hq).trans hp.symm))
  have hmem : ∀ x, essentialImageProperty F (HomotopyCategory.mk (c.app (op ⦋0⦌) x)) := by
    intro x
    rcases simplicialJoin_vertex_mem_range K Δ[0] x with ⟨k, rfl⟩ | ⟨y, rfl⟩
    · have h := ConcreteCategory.congr_hom (congr_app hp (op ⦋0⦌)) k
      exact (congrArg (fun z ↦ essentialImageProperty F (HomotopyCategory.mk z)) h).mpr
        ((mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) k).2)
    · have hy : c.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) y) = colimitConeApex c :=
        congrArg (fun z ↦ (simplicialJoinInr K Δ[0] ≫ c).app (op ⦋0⦌) z)
          (stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)))
      rw [hy]
      exact (essentialImageProperty F).prop_of_iso e ((mem_fullSubcategory_obj_zero _ _).1
        (colimitConeApex q).2)
  exact ⟨Subcomplex.lift c (range_le_fullSubcategory_of_vertices _ _ hmem), by
    rw [← cancel_mono (essentialImageSubcategory F).ι, Category.assoc, Subcomplex.lift_ι, hp],
    Subcomplex.lift_ι _ _⟩

open CartesianMonoidalCategory (fst snd lift) in
/-- Full faithfulness only depends on the functor up to homotopy. -/
theorem isFullyFaithful_of_areHomotopic {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {f g : X ⟶ Y} (h : AreHomotopic f g) (hf : SimplicialMap.IsFullyFaithful f) :
    SimplicialMap.IsFullyFaithful g := by
  let := coherentIso_kanComplex.{u}
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  let i₀ : X ⟶ X ⊗ SSet.coherentIso := lift (𝟙 X) (SSet.const SSet.coherentIso.x₀)
  let i₁ : X ⟶ X ⊗ SSet.coherentIso := lift (𝟙 X) (SSet.const SSet.coherentIso.x₁)
  have hi₀ : categoricalEquivalences i₀ :=
    SSet.coherentIso.categoricalEquivalence_cylinder_endpoint _ _
  have hi₁ : categoricalEquivalences i₁ :=
    SSet.coherentIso.categoricalEquivalence_cylinder_endpoint _ _
  let W := essentialImageProperty f
  have hW (z : (X ⊗ SSet.coherentIso.{u}) _⦋0⦌) :
      W (HomotopyCategory.mk (H.app (op ⦋0⦌) z)) := by
    have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      hi₀).isEquivalence_mapHomotopyCategory
    obtain ⟨x, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
      (F := mapHomotopyCategory i₀) (HomotopyCategory.mk z)
    refine ⟨x, ⟨?_ ≪≫ (mapHomotopyCategory H).mapIso e⟩⟩
    exact eqToIso (Functor.congr_obj ((congrArg mapHomotopyCategory h₀).symm.trans
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp i₀ H))) x)
  let K : X ⊗ SSet.coherentIso.{u} ⟶ (essentialImageSubcategory f : SSet.{u}) :=
    Subcomplex.lift H (range_le_fullSubcategory_of_vertices W H hW)
  have hK : K ≫ (essentialImageSubcategory f).ι = H := Subcomplex.lift_ι _ _
  have hf₀ : i₀ ≫ K = toEssentialImage f := by
    rw [← cancel_mono (essentialImageSubcategory f).ι, Category.assoc, hK, toEssentialImage_ι]
    exact h₀
  have hKe : categoricalEquivalences K := categoricalEquivalences.of_precomp i₀ K hi₀
    (hf₀ ▸ categoricalEquivalences_toEssentialImage hf)
  have hg : g = (i₁ ≫ K) ≫ (essentialImageSubcategory f).ι := by
    rw [Category.assoc, hK]
    exact h₁.symm
  rw [hg]
  exact SimplicialMap.IsFullyFaithful.comp ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences.comp_mem _ _ hi₁ hKe))).1 (isFullyFaithful_fullSubcategory_ι _)

/-- Homotopic functors have isomorphic values. -/
theorem AreHomotopic.nonempty_iso_app {X Y : SSet.{u}} [Y.Quasicategory] {f g : X ⟶ Y}
    (h : AreHomotopic f g) (x : X _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (g.app (op ⦋0⦌) x)) := by
  obtain ⟨e⟩ := h.nonempty_mapHomotopyCategory_iso
  exact ⟨e.app (HomotopyCategory.mk x)⟩

/-- **HTT Corollary 5.1.6.11**, the sufficient condition. A functor from presheaves which preserves
small colimits is an equivalence if its restriction to the representable presheaves is fully
faithful with completely compact values which generate the target under small colimits. -/
theorem categoricalEquivalences_presheafFunctor (A : SSet.{u}) {C : SSet.{max (u + 1) w}}
    [C.Quasicategory] {F : PresheafAmbient.presheaves.{u, w} A ⟶ C}
    (hF : PreservesSmallColimits.{u} F)
    (hf : SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u, w} A ≫ F))
    (hcompact : ∀ a, IsCompletelyCompact.{u}
      ((PresheafAmbient.yoneda.{u, w} A ≫ F).app (op ⦋0⦌) a))
    (hgen : MapGeneratesUnderSmallColimits.{u} (PresheafAmbient.yoneda.{u, w} A ≫ F)) :
    categoricalEquivalences F := by
  have hff := isFullyFaithful_presheafFunctor A F hF hf fun a ↦ hcompact _
  refine categoricalEquivalences_of_isFullyFaithful hff ⟨fun y ↦ ?_⟩
  have h := hgen (essentialImageProperty F) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨HomotopyCategory.mk ((PresheafAmbient.yoneda.{u, w} A).app (op ⦋0⦌) a), ⟨Iso.refl _⟩⟩)
    (isStableUnderSmallColimits_essentialImageProperty
      (fun {K} hK d ↦ admitsColimitsIndexedBy_presheaves A hK d) hF hff)
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  refine (mem_fullSubcategory_obj_zero (essentialImageProperty F) y).1 ?_
  rw [h]
  trivial

/-- **Recognition of presheaves.** Let `C` have small colimits and let `g` be a fully faithful
functor from a small quasicategory to `C`, with completely compact values which generate `C` under
small colimits. Then the extension of `g` to presheaves which preserves small colimits is an
equivalence. This is HTT Corollary 5.1.6.11 with the functor given on representables. -/
theorem exists_presheafEquivalence (A : SSet.{u}) [A.Quasicategory] {C : SSet.{max (u + 1) w}}
    [C.Quasicategory] (hC : AdmitsSmallColimits.{u} C)
    {g : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ C}
    (hg : SimplicialMap.IsFullyFaithful g) (hcompact : ∀ a, IsCompletelyCompact.{u} (g.app _ a))
    (hgen : MapGeneratesUnderSmallColimits.{u} g) :
    ∃ F : PresheafAmbient.presheaves.{u, w} A ⟶ C, PreservesSmallColimits.{u} F ∧
      categoricalEquivalences F ∧ AreHomotopic (PresheafAmbient.yoneda.{u, w} A ≫ F) g := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj A).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff A).2 inferInstance
  have : (PresheafAmbient.ambientLift.{u, w}.obj
      ((SSet.uliftFunctor.{u + 1, u}).obj A)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨F, hF, hFg⟩ := (isFreeCocompletion_yoneda.{u, w} A).exists_extension
    (D := C) (fun {K} hK d ↦ @hC K hK d) (g := g) (fun _ _ h ↦ (Set.notMem_empty _ h).elim)
  refine ⟨F, fun {K} hK ↦ hF hK, categoricalEquivalences_presheafFunctor A
    (fun {K} hK ↦ hF hK) (isFullyFaithful_of_areHomotopic hFg.symm hg) (fun a ↦ ?_) ?_, hFg⟩
  · obtain ⟨e⟩ := hFg.nonempty_iso_app a
    exact (isCompletelyCompact_iff_of_iso e).2 (hcompact a)
  · intro P hP hstable
    refine hgen P ?_ hstable
    rintro _ ⟨a, rfl⟩
    obtain ⟨e⟩ := hFg.nonempty_iso_app a
    exact hstable.mem_of_iso e (hP _ ⟨a, rfl⟩)

end

end HigherToposTheory
