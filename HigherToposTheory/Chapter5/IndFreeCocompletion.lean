module

public import HigherToposTheory.Chapter5.FilteredSimplicialSets
public import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
public import HigherToposTheory.Chapter5.IndKanExtension
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter5.ContinuousFunctorLimits
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import all HigherToposTheory.Chapter5.PresheafUniversalProperty

/-!
# Ind-objects as a free cocompletion under filtered colimits

[HTT Example 5.3.6.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=433), April 2017, printed
p. 415.

Let `C` be a small `∞`-category and `κ` a regular cardinal. The Yoneda embedding
`C ⟶ Ind_κ(C)` freely adjoins the colimits indexed by the small `κ`-filtered simplicial sets, with
no relations: in the notation of HTT Definition 5.3.6.5, `Ind_κ(C)` is `P^{𝒦'}_{𝒦}(C)` for `𝒦 = ∅`
and `𝒦'` the class of small `κ`-filtered simplicial sets.

* `isFreeCocompletion_indYonedaEmbedding` is the universal property.
* `isFreeCocompletion_smallFilteredShapes_iff_exists_categoricalEquivalence` compares any other map
  with the same universal property with the Yoneda embedding into `Ind_κ(C)`.
* `categoricalEquivalences_kappaContinuous_restriction` is the equivalence on which this rests,
  between the `κ`-continuous functors out of `Ind_κ(C)` and the functors out of `C`.

As in HTT Remark 5.3.1.13, a simplicial set which is not an `∞`-category is `κ`-filtered if it is
categorically equivalent to a `κ`-filtered `∞`-category. Admitting or preserving the colimits
indexed by all small `κ`-filtered simplicial sets is the same as admitting or preserving those
indexed by small `κ`-filtered `∞`-categories (`admitsColimitsIndexedBy_smallFilteredShapes_iff`,
`preservesColimitsIndexedBy_smallFilteredShapes_iff`).

The category `C` lies in `SSet.{u}`, while `Ind_κ(C)` and the targets of the universal property lie
in `SSet.{u + 1}`. The proof combines HTT Lemma 5.3.5.8 with HTT Proposition 4.3.2.15.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Small filtered simplicial sets as shapes -/

/-- The `u`-small `κ`-filtered simplicial sets inside the ambient universe. A shape need not be an
`∞`-category. -/
@[expose] def smallFilteredShapes (κ : Cardinal.{w}) : ObjectProperty SSet.{v} :=
  fun K ↦ smallShapes.{u, v} K ∧ IsKappaFilteredSimplicialSet K κ

/-- Every small `κ`-filtered simplicial set is categorically equivalent to a small `κ`-filtered
`∞`-category. -/
private theorem exists_filteredReplacement {K : SSet.{u + 1}} {κ : Cardinal.{w}}
    (hK : smallFilteredShapes.{u, u + 1, w} κ K) :
    ∃ (L : SSet.{u + 1}) (f : K ⟶ L), categoricalEquivalences f ∧ FunctorToTypes.Small.{u} L ∧
      IsKappaFiltered L κ := by
  have : FunctorToTypes.Small.{u} K := hK.1
  let e := IndAmbient.shrinkLiftIso.{u, u + 1} K
  let J := FunctorToTypes.shrink.{u} K
  let f : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (quasicategoryReplacement.obj J) :=
    e.inv ≫ (SSet.uliftFunctor.{u + 1, u}).map (quasicategoryReplacementUnit.app J)
  have hf : categoricalEquivalences f :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_uliftFunctor_map
        (innerAnodyneExtensions_quasicategoryReplacementUnit J).categoricalEquivalence)
  have : ((SSet.uliftFunctor.{u + 1, u}).obj (quasicategoryReplacement.obj J)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact ⟨_, f, hf, fun d ↦ small_of_injective ULift.down_injective,
    (isKappaFilteredSimplicialSet_iff_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _ hf)).1 hK.2⟩

private theorem smallFilteredShapes_of_isKappaFiltered {K : SSet.{v}} [FunctorToTypes.Small.{u} K]
    {κ : Cardinal.{w}} (hK : IsKappaFiltered K κ) : smallFilteredShapes.{u, v, w} κ K :=
  ⟨‹_›, K, 𝟙 K, .of_categoricalEquivalences _ (categoricalEquivalences.of_isIso _), hK⟩

/-- A diagram extends up to homotopy along a categorical equivalence of its shape. -/
private theorem exists_extension_up_to_homotopy {K L D : SSet.{v}} [D.Quasicategory] {f : K ⟶ L}
    (hf : categoricalEquivalences f) (d : K ⟶ D) : ∃ d' : L ⟶ D, AreHomotopic (f ≫ d') d := by
  obtain ⟨h, -⟩ := (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1
    ((SSet.categoricalEquivalences_iff_pre f).1 hf D)
  obtain ⟨x, ⟨i⟩⟩ := h.mem_essImage (HomotopyCategory.mk (functionSpaceVertexEquiv K D d))
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨d', rfl⟩ := (functionSpaceVertexEquiv L D).surjective x
  refine ⟨d', (areHomotopic_iff_nonempty_iso _ _).2 ⟨?_⟩⟩
  rw [← functionSpaceVertexEquiv_pre]
  exact i

/-- A colimit cone on `L` restricts along a categorical equivalence `f : K ⟶ L` to a colimit cone
on every diagram homotopic to the restricted one. -/
private theorem exists_restricted_colimitCone {K L D : SSet.{v}} [D.Quasicategory] {f : K ⟶ L}
    (hf : categoricalEquivalences f) {c : simplicialRightCone L ⟶ D} (hc : IsColimitDiagram c)
    {d : K ⟶ D} (h : AreHomotopic (f ≫ simplicialRightConeDiagram.app L ≫ c) d) :
    ∃ q : simplicialRightCone K ⟶ D, simplicialRightConeDiagram.app K ≫ q = d ∧
      IsColimitDiagram q ∧ AreHomotopic (simplicialRightConeFunctor.map f ≫ c) q := by
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_inl _ _
  have hb : simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map f ≫ c =
      f ≫ simplicialRightConeDiagram.app L ≫ c := by
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map, Category.assoc]
  obtain ⟨q, hq, hh⟩ := exists_homotopic_extension_of_base (simplicialRightConeDiagram.app K)
    (simplicialRightConeFunctor.map f ≫ c) (hb ▸ h)
  exact ⟨q, hq, (isColimitDiagram_iff_of_areHomotopic hh).1 ((isColimitDiagram_restrict_iff
    (isCofinal_of_isCategoricalEquivalence (.of_categoricalEquivalences _ hf)) c).1 hc), hh⟩

variable {κ : Cardinal.{w}}

/-- An `∞`-category admits the colimits indexed by all small `κ`-filtered simplicial sets if and
only if it admits those indexed by small `κ`-filtered `∞`-categories. -/
theorem admitsColimitsIndexedBy_smallFilteredShapes_iff (hκ : κ.IsRegular) {D : SSet.{u + 1}}
    [D.Quasicategory] : AdmitsColimitsIndexedBy (smallFilteredShapes.{u, u + 1, w} κ) D ↔
      HasSmallKappaFilteredColimits.{u + 1, w, u} D κ := by
  refine ⟨fun h ↦ ⟨inferInstance, hκ, fun hK d ↦ h (smallFilteredShapes_of_isKappaFiltered hK) d⟩,
    fun h K hK d ↦ ?_⟩
  obtain ⟨L, f, hf, _, hL⟩ := exists_filteredReplacement hK
  obtain ⟨d', hd'⟩ := exists_extension_up_to_homotopy hf d
  obtain ⟨c, hbase, hc⟩ := h.exists_colimit hL d'
  obtain ⟨q, hq, hqc, -⟩ := exists_restricted_colimitCone hf hc (hbase.symm ▸ hd')
  exact ⟨q, hq, hqc⟩

/-- Let `X` have small `κ`-filtered colimits. A functor out of `X` preserves the colimits indexed by
all small `κ`-filtered simplicial sets if and only if it is `κ`-continuous. -/
theorem preservesColimitsIndexedBy_smallFilteredShapes_iff {X D : SSet.{u + 1}}
    [D.Quasicategory] (hX : HasSmallKappaFilteredColimits.{u + 1, w, u} X κ) (g : X ⟶ D) :
    PreservesColimitsIndexedBy (smallFilteredShapes.{u, u + 1, w} κ) g ↔
      IsSmallKappaContinuous.{u + 1, w, u} g κ := by
  have := hX.quasicategory
  refine ⟨fun h ↦ ⟨hX, inferInstance, fun hK c hc ↦
    h (smallFilteredShapes_of_isKappaFiltered hK) c hc⟩, fun h K hK c hc ↦ ?_⟩
  obtain ⟨L, f, hf, _, hL⟩ := exists_filteredReplacement hK
  obtain ⟨d', hd'⟩ := exists_extension_up_to_homotopy hf (simplicialRightConeDiagram.app K ≫ c)
  obtain ⟨c', hbase, hc'⟩ := hX.exists_colimit hL d'
  obtain ⟨q, hq, hqc, hh⟩ := exists_restricted_colimitCone hf hc' (hbase.symm ▸ hd')
  have hqc' : AreHomotopic (simplicialRightConeFunctor.map f ≫ c') c :=
    hh.trans (areHomotopic_of_isColimitDiagram_same_base hqc hc hq)
  refine (isColimitDiagram_iff_of_areHomotopic (hqc'.comp_right g)).1 ?_
  rw [Category.assoc]
  exact (isColimitDiagram_restrict_iff (isCofinal_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ hf)) (c' ≫ g)).1 (h.preserves_colimit hL c' hc')

/-! ### The universal property -/

variable (C : SSet.{u}) [C.Quasicategory]

/-- `Ind_κ(C)` admits the colimits indexed by the small `κ`-filtered simplicial sets. -/
theorem admitsColimitsIndexedBy_indObjects (hκ : κ.IsRegular) :
    AdmitsColimitsIndexedBy (smallFilteredShapes.{u, u + 1, w} κ) (indObjects C κ : SSet.{u + 1}) :=
  (admitsColimitsIndexedBy_smallFilteredShapes_iff hκ).2
    (hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hκ)

/-- Let `D` have small `κ`-filtered colimits. Composition with the Yoneda embedding `C ⟶ Ind_κ(C)`
is an equivalence from the `κ`-continuous functors `Ind_κ(C) ⟶ D` to all functors `C ⟶ D`. -/
theorem categoricalEquivalences_kappaContinuous_restriction (hκ : κ.IsRegular) {D : SSet.{u + 1}}
    (hD : HasSmallKappaFilteredColimits.{u + 1, w, u} D κ) :
    categoricalEquivalences ((functorsPreservingColimits (smallFilteredShapes.{u, u + 1, w} κ)
      (indObjects C κ : SSet.{u + 1}) D).ι ≫ (pre (indYonedaEmbedding C κ hκ)).app D) := by
  have := hD.quasicategory
  have hX := hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hκ
  refine PresheafUniversalProperty.categoricalEquivalences_restriction_of_pointwiseLeftKan
    (indYonedaEmbedding C κ hκ) (fullVertexImage_equivalence _
      (indYonedaEmbedding_isFullyFaithful C κ hκ)).categoricalEquivalences
    (PreservesColimitsIndexedBy (smallFilteredShapes.{u, u + 1, w} κ))
    (fun g ↦ (isPointwiseLeftKan_indYonedaRepresentables_iff_isSmallKappaContinuous C hκ g).trans
      (preservesColimitsIndexedBy_smallFilteredShapes_iff hX g).symm) fun g₀ _ ↦ ?_
  obtain ⟨g, hg, hK⟩ := exists_isPointwiseLeftKan_indYonedaRepresentables C hκ hD g₀
  exact ⟨g, hg, terminalIsTerminal.hom_ext _ _,
    fun x ↦ (FullInclusionKanExtension.absolute_iff_relative _).2 (hK x)⟩

/-- **HTT Example 5.3.6.7.** Let `C` be a small `∞`-category and `κ` a regular cardinal. The Yoneda
embedding `C ⟶ Ind_κ(C)` freely adjoins the colimits indexed by all small `κ`-filtered simplicial
sets. In the notation of HTT Definition 5.3.6.5 it exhibits `Ind_κ(C)` as `P^{𝒦'}_{𝒦}(C)` for
`𝒦 = ∅`, for which the collection of prescribed colimit diagrams in `C` is empty. -/
theorem isFreeCocompletion_indYonedaEmbedding (hκ : κ.IsRegular) :
    IsFreeCocompletion (smallFilteredShapes.{u, u + 1, w} κ) ∅ (indYonedaEmbedding C κ hκ) :=
  IsFreeCocompletion.empty_iff.2 ⟨inferInstance, admitsColimitsIndexedBy_indObjects C hκ,
    fun _ _ hD ↦ categoricalEquivalences_kappaContinuous_restriction C hκ
      ((admitsColimitsIndexedBy_smallFilteredShapes_iff hκ).1 hD)⟩

/-- **HTT Example 5.3.6.7**, the canonical equivalence. A map from `C` to an `∞`-category `P` freely
adjoins the small `κ`-filtered colimits if and only if there is an equivalence `Ind_κ(C) ⟶ P` under
`C`, up to homotopy. -/
theorem isFreeCocompletion_smallFilteredShapes_iff_exists_categoricalEquivalence (hκ : κ.IsRegular)
    {P : SSet.{u + 1}} [P.Quasicategory] (j : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ P) :
    IsFreeCocompletion (smallFilteredShapes.{u, u + 1, w} κ) ∅ j ↔
      ∃ e : (indObjects C κ : SSet.{u + 1}) ⟶ P, categoricalEquivalences e ∧
        AreHomotopic (indYonedaEmbedding C κ hκ ≫ e) j :=
  (isFreeCocompletion_indYonedaEmbedding C hκ).iff_exists_categoricalEquivalence j

end

end HigherToposTheory
