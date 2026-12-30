module

public import HigherToposTheory.Chapter3.EnrichedModel.FilteredStageCofibrancy
public import HigherToposTheory.Chapter3.EnrichedModel.GrothendieckStageEquivalence

/-!
# The localized Grothendieck construction computes the homotopy colimit

[HTT Lemma A.3.5.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=914), April 2017,
printed p. 896.

For a diagram `p : A ⥤ EnrichedCat_V` indexed by a partially ordered set, HTT Lemma A.3.5.13
identifies `Groth(p)[W(p)⁻¹]` with the homotopy colimit of `p` in `hCat_S`. The source combines
Lemma A.3.5.12 (each `π̄_a : Groth(p)≤a[W(p)_a⁻¹] ⟶ C_a` is a weak equivalence) with
Proposition A.3.5.10.

`grothLocalization_homotopyColimit` takes Lemma A.3.5.12 as the named hypothesis `h12`, in its
printed form, for the model structure of Proposition A.3.2.4 given through its generators.
Proposition A.3.5.10 (`FilteredResolution.isHomotopyColimit_localizedCocone`) gives a projectively
cofibrant replacement `Q` of `χ(p) = (a ↦ Groth(p)≤a[W(p)_a⁻¹])` whose comparison map
`colim Q ⟶ Groth(p)[W(p)⁻¹]` is a weak equivalence. It applies because every member of `W(p)` lies
in the stage of its target (`rank_grothW_source_le`). Composing `Q ⟶ χ(p)` with the pointwise weak
equivalence `χ(p) ⟶ p` gives a projectively cofibrant replacement of `p` with the same diagram
(`ProjectiveCofibrantReplacement.postcomp`). So `colim Q` is a homotopy colimit of `p`, and it is
weakly equivalent to `Groth(p)[W(p)⁻¹]` by the canonical comparison map.

`IsExcellentModelCategory.grothLocalization_homotopyColimit` is the lemma for every excellent
model category, with `h12` supplied by `IsExcellentModelCategory.weakEquivalence_grothProjLocalized`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory

universe v u' w'

section Postcomp

variable {J : Type w'} [Category J] {M : Type u'} [Category.{v} M] [ModelCategory M]
  {F G : J ⥤ M}

/-- A projectively cofibrant replacement of `F`, followed by a pointwise weak equivalence
`F ⟶ G`, is a projectively cofibrant replacement of `G` with the same diagram. -/
def ProjectiveCofibrantReplacement.postcomp (R : ProjectiveCofibrantReplacement F) (t : F ⟶ G)
    (ht : diagramWeakEquivalences J M t) : ProjectiveCofibrantReplacement G where
  diagram := R.diagram
  hom := R.hom ≫ t
  weakEquivalence := (diagramWeakEquivalences_iff _).2 fun j ↦ by
    have := (diagramWeakEquivalences_iff _).1 R.weakEquivalence j
    have := (diagramWeakEquivalences_iff _).1 ht j
    rw [NatTrans.comp_app]
    infer_instance
  cofibrant := R.cofibrant

@[simp]
theorem ProjectiveCofibrantReplacement.postcomp_diagram (R : ProjectiveCofibrantReplacement F)
    (t : F ⟶ G) (ht : diagramWeakEquivalences J M t) : (R.postcomp t ht).diagram = R.diagram :=
  rfl

@[simp]
theorem ProjectiveCofibrantReplacement.postcomp_hom (R : ProjectiveCofibrantReplacement F)
    (t : F ⟶ G) (ht : diagramWeakEquivalences J M t) : (R.postcomp t ht).hom = R.hom ≫ t :=
  rfl

end Postcomp

end HigherToposTheory

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

section Diagram

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  {A : Type w} [PartialOrder A] (p : A ⥤ EnrichedCat.{w,u,w} V)

/-- Every member of `W(p)` lies in the stage of its target. -/
theorem rank_grothW_source_le (q : GrothWIndex p) :
    (grothFiltration p).rank ((grothW p q).obj EnrichedFiltration.arrowSource) ≤
      (grothFiltration p).rank ((grothW p q).obj EnrichedFiltration.arrowTarget) :=
  q.2

variable {p} [ModelCategory (EnrichedCat.{w,u,w} V)]
  [HasPushouts (EnrichedCat.{w,u,w} V)]
  {E : EnrichedCat.{w,u,w} V} {j : walkingArrow (𝟙_ V) ⟶ E}
  (e : E ⟶ walkingIsomorphism V) (he : j ≫ e = walkingArrowToIsomorphism V)

/-- HTT Lemma A.3.5.12 gives a pointwise weak equivalence of diagrams `χ(p) ⟶ p`. -/
theorem diagramWeakEquivalences_grothProjTrans
    (h12 : ∀ a, WeakEquivalence (grothProjLocalized p e he a)) :
    diagramWeakEquivalences A (EnrichedCat.{w,u,w} V) (grothProjTrans p j e he) :=
  (diagramWeakEquivalences_iff _).2 h12

end Diagram

section Grothendieck

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory V] [ModelCategory (EnrichedCat.{w,u,w} V)]
  [IsLocallyPresentable.{w} V] [HasColimitsOfSize.{w,w} V]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorRight Z)]
  {I : Type w} {S T : I → V} (i : ∀ k, S k ⟶ T k)
  (hI : weakSaturation.{w} (ofHoms i) = cofibrations V)
  (hC : cofibrations (EnrichedCat.{w,u,w} V) =
    weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} S T i)))
  [IsCofibrant (𝟙_ V)]
  [HasPushouts (EnrichedCat.{w,u,w} V)]
  {E : EnrichedCat.{w,u,w} V} {j : walkingArrow (𝟙_ V) ⟶ E}
  (e : E ⟶ walkingIsomorphism V) (he : j ≫ e = walkingArrowToIsomorphism V)
  [(weakEquivalences V).IsMonoidal]
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
  (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) [Cofibration j]
  {A : Type w} [PartialOrder A] [HasColimitsOfShape A (EnrichedCat.{w,u,w} V)]
  {p : A ⥤ EnrichedCat.{w,u,w} V}

include hI hC hW hProper in
/-- HTT Lemma A.3.5.13, from the printed statement of HTT Lemma A.3.5.12 (the hypothesis `h12`).
There is a projectively cofibrant replacement `Q` of `χ(p)` such that the comparison map
`colim Q ⟶ Groth(p)[W(p)⁻¹]` is a weak equivalence, and `Q ⟶ χ(p) ⟶ p` is a projectively
cofibrant replacement of `p`. So `Groth(p)[W(p)⁻¹]` is isomorphic in `hCat_S` to the
homotopy colimit `colim Q` of `p`. -/
theorem grothLocalization_homotopyColimit
    (h12 : ∀ a, WeakEquivalence (grothProjLocalized p e he a)) :
    ∃ Q : ProjectiveCofibrantReplacement ((grothFiltration p).localizedStageFunctor j (grothW p)),
      WeakEquivalence (Q.comparison ((grothFiltration p).localizedCocone j (grothW p))) ∧
        diagramWeakEquivalences A (EnrichedCat.{w,u,w} V) (Q.hom ≫ grothProjTrans p j e he) := by
  obtain ⟨Q, hQ⟩ := FilteredResolution.isHomotopyColimit_localizedCocone i hI hC
    (grothFiltration p) (grothW p) (rank_grothW_source_le p) j hW hProper
  exact ⟨Q, hQ,
    (Q.postcomp _ (diagramWeakEquivalences_grothProjTrans e he h12)).weakEquivalence⟩

end Grothendieck

/-- Small colimits of categories enriched in an excellent model category exist. -/
theorem IsExcellentModelCategory.hasColimitsOfSize_enrichedCat {V : Type u} [Category.{w} V]
    [MonoidalCategory V] [SymmetricCategory V] [ModelCategory V]
    (h : IsExcellentModelCategory V) : HasColimitsOfSize.{w, w} (EnrichedCat.{w, u, w} V) := by
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  have : IsLocallyPresentable.{w} (EnrichedCat.{w, u, w} V) :=
    EnrichedCocompleteness.locallyPresentable
  infer_instance

/-- HTT Lemma A.3.5.13. Let `S` be an excellent model category, `A` a partially ordered set and
`p : A ⥤ Cat_S` a diagram. There is a projectively cofibrant replacement `Q` of the diagram
`χ(p) = (a ↦ Groth(p)≤a[W(p)_a⁻¹])` such that the canonical comparison map
`colim Q ⟶ Groth(p)[W(p)⁻¹]` is a weak equivalence, and `Q ⟶ χ(p) ⟶ p` is a projectively
cofibrant replacement of `p`. So `colim Q` is a homotopy colimit of `p`, and it is isomorphic to
`Groth(p)[W(p)⁻¹]` in `hCat_S` by the canonical comparison map. The localizations are formed
with any factorization of `[1] ⟶ [1]^≃` into a cofibration followed by a weak equivalence, as in
Notation A.3.5.1. -/
theorem IsExcellentModelCategory.grothLocalization_homotopyColimit {V : Type u}
    [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V] [SymmetricCategory V]
    [ModelCategory V] (h : IsExcellentModelCategory V)
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
    [(weakEquivalences V).IsMonoidal] :
    letI := h.enrichedModel
    haveI := h.hasColimitsOfSize_enrichedCat
    ∀ {A : Type w} [PartialOrder A] (p : A ⥤ EnrichedCat.{w, u, w} V)
      {E : EnrichedCat.{w, u, w} V} (j : walkingArrow (𝟙_ V) ⟶ E)
      (e : E ⟶ walkingIsomorphism V) (he : j ≫ e = walkingArrowToIsomorphism V)
      [Cofibration j] [WeakEquivalence e],
      ∃ Q : ProjectiveCofibrantReplacement
          ((grothFiltration p).localizedStageFunctor j (grothW p)),
        WeakEquivalence (Q.comparison ((grothFiltration p).localizedCocone j (grothW p))) ∧
          diagramWeakEquivalences A (EnrichedCat.{w, u, w} V) (Q.hom ≫ grothProjTrans p j e he) := by
  let := h.enrichedModel
  have := h.hasColimitsOfSize_enrichedCat
  intro A _ p E j e he _ _
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  have := h.allCofibrant (𝟙_ V)
  obtain ⟨I, S, T, k, _, _, hI, _⟩ := h.exists_generators
  exact EnrichedModel.grothLocalization_homotopyColimit k hI
    (h.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations k hI).symm) e he
    h.enrichedModel_weakEquivalences h.enrichedModel_isLeftProper
    (h.weakEquivalence_grothProjLocalized p j e he)

end

end HigherToposTheory.EnrichedModel
