module

public import HigherToposTheory.Chapter5.SiftedCocompletion
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import all HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.ProductPreservingLocalization
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# `P_Σ(C)` adjoins all small colimits subject to the finite coproducts of `C`

[HTT Remark 5.5.8.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=529), case (3), April
2017, printed p. 511, in the notation of
[Definition 5.3.6.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=433).

Let `𝒦 ⊆ 𝒦'` be collections of shapes. HTT writes `P_𝒦^{𝒦'}(C)` for the ∞-category obtained from
`C` by freely adjoining the colimits indexed by `𝒦'`, subject to the relation that the colimit
diagrams of `C` indexed by `𝒦` remain colimit diagrams. In the Book this is the property
`IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C) j` of a functor `j : C ⟶ P`.

* `isFreeCocompletion_productPreservingYoneda_finiteDiscreteShapes`, Remark 5.5.8.16 (3): the Yoneda
  embedding `j : C ⟶ P_Σ(C)` has this property when `𝒦` consists of the finite discrete simplicial
  sets and `𝒦'` of all small simplicial sets.
* `admitsColimitsIndexedBy_smallShapes_productPreservingPresheaves`: `P_Σ(C)` has small colimits.
* `IsFreeCocompletion.of_iff`: a free cocompletion without relations is also one for a larger
  collection of shapes, with those relations which characterize preservation of the new colimits.

The last statement reduces case (3) to case (1) and HTT Proposition 5.5.8.15 (3).
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ## Relations given by the colimit diagrams of certain shapes -/

/-- The colimit diagrams in `C` whose shapes belong to `𝒦`. This is the collection of relations in
HTT Definition 5.3.6.5. -/
@[expose] def colimitDiagramsIndexedBy (𝒦 : ObjectProperty SSet.{v}) (C : SSet.{v}) :
    DiagramCollection C :=
  {p | 𝒦 p.1 ∧ IsColimitDiagram p.2}

/-- A functor carries the colimit diagrams of `C` with shapes in `𝒦` to colimit diagrams exactly
when it preserves the colimits indexed by `𝒦`. -/
theorem carriesToColimits_colimitDiagramsIndexedBy {𝒦 : ObjectProperty SSet.{v}} {C D : SSet.{v}}
    {f : C ⟶ D} :
    CarriesToColimits (colimitDiagramsIndexedBy 𝒦 C) f ↔ PreservesColimitsIndexedBy 𝒦 f :=
  ⟨fun h _ hK q hq ↦ h q ⟨hK, hq⟩, fun h _ q hq ↦ h hq.1 q hq.2⟩

/-- The functors which carry the colimit diagrams of `C` with shapes in `𝒦` to colimit diagrams
form the full subcategory of the functors which preserve the colimits indexed by `𝒦`. -/
theorem functorsCarryingToColimits_colimitDiagramsIndexedBy (𝒦 : ObjectProperty SSet.{v})
    (C D : SSet.{v}) :
    functorsCarryingToColimits (colimitDiagramsIndexedBy 𝒦 C) D =
      functorsPreservingColimits 𝒦 C D := by
  ext d x
  simp only [functorsCarryingToColimits, functorsPreservingColimits, mem_fullSubcategory_obj,
    carriesToColimits_colimitDiagramsIndexedBy]

/-- The finite discrete simplicial sets. -/
@[expose] def finiteDiscreteShapes : ObjectProperty SSet.{v} := fun K ↦
  ∃ (A : Type v) (_ : Finite A), Nonempty (K ≅ nerve (Discrete A))

/-- The functors which preserve the colimits indexed by finite discrete simplicial sets are those
which preserve finite coproducts. -/
theorem preservesColimitsIndexedBy_finiteDiscreteShapes_iff {C D : SSet.{v}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} :
    PreservesColimitsIndexedBy finiteDiscreteShapes f ↔
      ∀ (A : Type v) [Finite A] (q : simplicialRightCone (nerve (Discrete A)) ⟶ C),
        IsCoproductDiagram q → IsCoproductDiagram (q ≫ f) := by
  refine ⟨fun h A _ q hq ↦ h ⟨A, inferInstance, ⟨Iso.refl _⟩⟩ q hq, ?_⟩
  rintro h K ⟨A, _, ⟨e⟩⟩ q hq
  have hinv := isCofinal_of_isIso e.inv
  refine (hinv.isColimitDiagram_reindex_iff _).1 ?_
  have := h A _ ((hinv.isColimitDiagram_reindex_iff q).2 hq)
  exact (congrArg (IsColimitDiagram (K := nerve (Discrete A))) (Category.assoc _ q f)).mp this

/-! ## Enlarging the collection of shapes -/

/-- A functor to a full subcategory is an equivalence when the inclusion makes it fully faithful and
the full subcategory consists of the objects isomorphic to its values. -/
private theorem categoricalEquivalences_of_essentialImage {A Y : SSet.{v}} [A.Quasicategory]
    [Y.Quasicategory] {Q : ObjectProperty Y.HomotopyCategory} {f : A ⟶ Y}
    (hf : SimplicialMap.IsFullyFaithful f) (hQ : essentialImageProperty f = Q)
    {r : A ⟶ (fullSubcategory Y Q : SSet.{v})} (hr : r ≫ (fullSubcategory Y Q).ι = f) :
    categoricalEquivalences r := by
  subst hQ
  obtain rfl : r = toEssentialImage f :=
    (cancel_mono (fullSubcategory Y (essentialImageProperty f)).ι).1
      (hr.trans (toEssentialImage_ι f).symm)
  exact (toEssentialImage_isCategoricalEquivalence f hf).categoricalEquivalences

namespace IsFreeCocompletion

variable {𝒦 𝒦' : ObjectProperty SSet.{v}} {C P : SSet.{v}} {R : DiagramCollection C} {j : C ⟶ P}

/-- Let `j : C ⟶ P` freely adjoin the colimits indexed by `𝒦`, without relations. Let `𝒦'` be a
larger collection of shapes whose colimits exist in `P`. Suppose that a functor `g` on `P` which
preserves the colimits indexed by `𝒦` preserves those indexed by `𝒦'` exactly when `j ≫ g` carries
the diagrams in `R` to colimit diagrams. Then `j` freely adjoins the colimits indexed by `𝒦'`
subject to the relations `R`. -/
theorem of_iff (h : IsFreeCocompletion 𝒦 ∅ j) (h𝒦 : 𝒦 ≤ 𝒦') (hP : AdmitsColimitsIndexedBy 𝒦' P)
    (hR : ∀ (D : SSet.{v}) [D.Quasicategory] (g : P ⟶ D), AdmitsColimitsIndexedBy 𝒦' D →
      PreservesColimitsIndexedBy 𝒦 g →
        (PreservesColimitsIndexedBy 𝒦' g ↔ CarriesToColimits R (j ≫ g))) :
    IsFreeCocompletion 𝒦' R j := by
  have hPq := h.quasicategory
  refine ⟨h.quasicategory, hP, fun D _ hD ↦ ?_⟩
  have hD' : AdmitsColimitsIndexedBy 𝒦 D := fun K hK ↦ hD (h𝒦 K hK)
  let : ((ihom P).obj D).Quasicategory := functorSimplicialSet_quasicategory P D
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  let X := functorsPreservingColimits 𝒦 P D
  let X' := functorsPreservingColimits 𝒦' P D
  let Y := functorsCarryingToColimits R D
  let : (X : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  let : (X' : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  let φ := (pre j).app D
  have hmem (a : (X' : SSet.{v}) _⦋0⦌) :
      ∃ g : P ⟶ D, functionSpaceVertexEquiv P D g = a.val ∧ PreservesColimitsIndexedBy 𝒦' g := by
    obtain ⟨g, hg⟩ := (functionSpaceVertexEquiv P D).surjective a.val
    refine ⟨g, hg, (functionSpaceVertexEquiv_mem_functorsPreservingColimits g).1 ?_⟩
    rw [hg]
    exact a.property
  have hle : X' ≤ X := by
    have h₁ : Subcomplex.range X'.ι ≤ X := range_le_fullSubcategory_of_vertices _ _ fun a ↦ by
      obtain ⟨g, hg, hg'⟩ := hmem a
      change PreservesColimitsIndexedBy 𝒦 ((functionSpaceVertexEquiv P D).symm a.val)
      rw [← hg, Equiv.symm_apply_apply]
      exact fun K hK ↦ hg' (h𝒦 K hK)
    exact fun d x hx ↦ h₁ d ⟨⟨x, hx⟩, rfl⟩
  have hφ : categoricalEquivalences (X.ι ≫ φ) := (empty_iff.1 h).2.2 D hD'
  let m : (X' : SSet.{v}) ⟶ X := Subcomplex.homOfLE hle
  have hm : m ≫ X.ι = X'.ι := Subcomplex.homOfLE_ι hle
  have hmf : SimplicialMap.IsFullyFaithful m := .of_comp
    (hm ▸ isFullyFaithful_fullSubcategory_ι _) (isFullyFaithful_fullSubcategory_ι _)
  have hf : SimplicialMap.IsFullyFaithful (X'.ι ≫ φ) := by
    rw [← hm, Category.assoc]
    exact isFullyFaithful_comp hmf ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hφ)).1
  have hval (g : P ⟶ D) : φ.app (op ⦋0⦌) (functionSpaceVertexEquiv P D g) =
      functionSpaceVertexEquiv C D (j ≫ g) := functionSpaceVertexEquiv_pre _ _
  have hr : Subcomplex.range (X'.ι ≫ φ) ≤ Y := range_le_fullSubcategory_of_vertices _ _ fun a ↦ by
    obtain ⟨g, hg, hg'⟩ := hmem a
    change CarriesToColimits R ((functionSpaceVertexEquiv C D).symm (φ.app (op ⦋0⦌) a.val))
    rw [← hg, hval, Equiv.symm_apply_apply]
    exact (hR D g hD fun K hK ↦ hg' (h𝒦 K hK)).1 hg'
  refine ⟨Subcomplex.lift _ hr, Subcomplex.lift_ι _ hr,
    categoricalEquivalences_of_essentialImage hf ?_ (Subcomplex.lift_ι _ hr)⟩
  ext y
  obtain ⟨g₀, hg₀⟩ := (functionSpaceVertexEquiv C D).surjective (HomotopyCategory.objEquiv y)
  obtain rfl : HomotopyCategory.mk (functionSpaceVertexEquiv C D g₀) = y :=
    HomotopyCategory.objEquiv.injective hg₀
  have hY : CarriesToColimits R ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv
      (HomotopyCategory.mk (functionSpaceVertexEquiv C D g₀)))) ↔ CarriesToColimits R g₀ :=
    iff_of_eq (congrArg (CarriesToColimits R) (Equiv.symm_apply_apply _ g₀))
  refine Iff.trans ?_ hY.symm
  constructor
  · rintro ⟨a, ⟨e⟩⟩
    obtain ⟨g, hg, hg'⟩ := hmem (HomotopyCategory.objEquiv a)
    refine ((hR D g hD fun K hK ↦ hg' (h𝒦 K hK)).1 hg').of_areHomotopic
      ((areHomotopic_iff_nonempty_iso _ _).2 ⟨eqToIso (congrArg HomotopyCategory.mk ?_) ≪≫ e⟩)
    rw [← hval, hg]
    rfl
  · intro hg₀
    obtain ⟨g, hg, hgg⟩ := h.exists_extension hD' (g := g₀) fun _ _ h ↦ h.elim
    have hg' := (hR D g hD hg).2 (hg₀.of_areHomotopic hgg.symm)
    obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hgg
    refine ⟨HomotopyCategory.mk ⟨functionSpaceVertexEquiv P D g,
      (functionSpaceVertexEquiv_mem_functorsPreservingColimits g).2 hg'⟩,
      ⟨eqToIso (congrArg HomotopyCategory.mk (hval g)) ≪≫ e⟩⟩

end IsFreeCocompletion

section

variable {C : SSet.{u}} [C.Quasicategory]

/-- `P_Σ(C)` has small colimits: they are the reflections of the colimits of presheaves. -/
theorem admitsColimitsIndexedBy_smallShapes_productPreservingPresheaves
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u}) :
    AdmitsColimitsIndexedBy smallShapes.{u, u + 1}
      (productPreservingPresheaves C : SSet.{u + 1}) := by
  let P := productPreservingPresheaves C
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  let : (P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  intro K hK d
  have hK' : FunctorToTypes.Small.{u} K := hK
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  obtain ⟨R, hR⟩ := isReflectiveSubcategory_productPreservingPresheafObjects hC
  obtain ⟨t, ht, htc⟩ := ProductPreservingLocalization.admitsSmallColimits (K := K) (d ≫ P.ι)
  have h₁ : AreHomotopic (simplicialRightConeDiagram.app K ≫ t ≫ R) d := by
    rw [← Category.assoc, ht]
    simpa only [Category.assoc, Category.comp_id] using
      (areHomotopic_ι_comp_reflector hR).comp_left d
  obtain ⟨q, hq, hqt⟩ := exists_homotopic_extension (simplicialRightConeDiagram.app K) (t ≫ R) h₁
  exact ⟨q, hq, (isColimitDiagram_iff_of_areHomotopic hqt).1 (hR.isColimitDiagram_comp t htc)⟩

/-- **HTT Remark 5.5.8.16 (3).** Let `C` be a small ∞-category with finite coproducts. The
∞-category `P_Σ(C)` is obtained from `C` by freely adjoining all small colimits, subject to the
relation that the finite coproducts of `C` remain coproducts. -/
theorem isFreeCocompletion_productPreservingYoneda_finiteDiscreteShapes
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u}) :
    IsFreeCocompletion smallShapes.{u, u + 1}
      (colimitDiagramsIndexedBy finiteDiscreteShapes ((SSet.uliftFunctor.{u + 1, u}).obj C))
      (productPreservingYoneda C) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  refine (isFreeCocompletion_productPreservingYoneda hC le_rfl
    filteredOrRealizationShapes_le).of_iff
    (fun K hK ↦ (filteredOrRealizationShapes_le K hK).1)
    (admitsColimitsIndexedBy_smallShapes_productPreservingPresheaves hC) fun D _ g _ hg ↦ ?_
  rw [carriesToColimits_colimitDiagramsIndexedBy,
    preservesColimitsIndexedBy_finiteDiscreteShapes_iff]
  exact preservesSmallColimits_iff_preservesFiniteCoproducts hC hg

end

end

end HigherToposTheory
