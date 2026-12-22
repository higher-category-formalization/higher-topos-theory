module

public import HigherToposTheory.Chapter4.StrictEnrichedChunkEvaluation

/-!
# Descent of product representatives for localized evaluation

Surjectivity reduces to descending projective weak-equivalence classes along
the literal Bergner replacement of the product while retaining their values
in the original chunk.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedChunkPathObject
open HigherToposTheory.SimplicialCategoryProduct HigherToposTheory.JoyalBergner

universe s a h

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] [IsLocallyPresentable.{s} A] [LocallySmall.{s} A]
  {U : ObjectProperty A} [Small.{s} U.FullSubcategory]
  {C D : SmallSimplicialCategory.{s}} [ModelCategory SmallSimplicialCategory.{s}]
  (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A) (hT : T.IsModelCompatible)
  (M : ProjectiveModel C T) (N : ProjectiveModel (SimplicialCategoryProduct.obj C D) T)
  (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
  (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
  (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
  (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences)

local notation "P" => bifibrantDiagrams C U
local notation "Q" => bifibrantObjects U
local notation "E" => smallModel (P).FullSubcategory
local notation "B" => smallModel (Q).FullSubcategory
local notation "L" => MorphismProperty.Q bergnerWeakEquivalences
local notation "Product" => SimplicialCategoryProduct.obj C D
local notation "Source" => (CofibrantObject.HoCat.resolutionObj (Product : SmallSimplicialCategory) : SmallSimplicialCategory)
local notation "replacement" => CofibrantObject.HoCat.pResolutionObj (Product : SmallSimplicialCategory)

/-- The specified chunk supports representatives downstairs for the literal
projective restriction along the chosen Bergner cofibrant replacement. -/
def hasChunkRepresentativesAfterReplacement (X : SmallSimplicialCategory.{s})
    (U : ObjectProperty A) : Prop :=
  let X' : SmallSimplicialCategory.{s} := CofibrantObject.HoCat.resolutionObj X
  let p : X' ⟶ X := CofibrantObject.HoCat.pResolutionObj X
  letI := (projectiveModel X' T R hT I J hI hJ).model
  let Qs := (weakEquivalences (EnrichedFunctorCategory SSet X' A)).Q
  ∀ G : EnrichedFunctor SSet.{s} X' (BifibrantChunk U),
    ∃ F : EnrichedFunctorCategory SSet X A, diagramsIn X U F ∧
      Nonempty (Qs.obj ((EnrichedFunctorCategory.restriction A p).obj F) ≅
        Qs.obj (underlyingDiagram G))

include hC hW N in
/-- Surjectivity of the actual localized evaluation follows from descent of
supported representatives along the actual Bergner product resolution. The
comparison in the descent hypothesis is in the projective localization of
that resolution and uses literal restriction. -/
theorem presentedLocalizedEvaluation_surjective_of_descent
    (K₀ : SimplicialChunk U)
    (K : letI := M.model; SimplicialChunk (diagramsIn C U))
    (hSmall : letI := M.model; Small.{s} (P).FullSubcategory)
    (hdesc : hasChunkRepresentativesAfterReplacement T R hT I J hI hJ Product U) :
    letI := M.model
    letI := hSmall
    let hPQ : ∀ (G : (P).FullSubcategory) (x : C), (Q) (G.obj.toEnrichedFunctor.obj x) :=
      fun G x ↦ ⟨G.property.1 x, ProjectiveModel.bifibrant_evaluation C T R M G.obj
        G.property.2.1 G.property.2.2 x⟩
    Function.Surjective (presentedLocalizedEvaluation C P Q hPQ D) := by
  let := M.model
  let := N.model
  let := hSmall
  let Ms := projectiveModel Source T R hT I J hI hJ
  let := Ms.model
  let (x y : B) : (x ⟶[SSet.{s}] y).KanComplex := by
    let : IsCofibrant (originalObject (BifibrantChunk U) x).obj :=
      (originalObject (BifibrantChunk U) x).property.2.1
    let : IsFibrant (originalObject (BifibrantChunk U) y).obj :=
      (originalObject (BifibrantChunk U) y).property.2.2
    exact T.kanComplex_hom R hT _ _
  let := isFibrant_of_locallyKan B hC hW
  let : (L).IsLocalization (weakEquivalences SmallSimplicialCategory.{s}) := by
    rw [hW]
    infer_instance
  let : IsIso ((L).map (replacement : Source ⟶ Product)) :=
    Localization.inverts L (weakEquivalences SmallSimplicialCategory.{s}) _
      (mem_weakEquivalences _)
  intro hPQ z
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization L Source B ((L).map replacement ≫ z)
  let G := g.comp SSet.{s} (toOriginal (BifibrantChunk U))
  obtain ⟨F, hF, ⟨e⟩⟩ := hdesc G
  obtain ⟨H, Z, _, _, ⟨l, hl⟩, ⟨r, hr⟩⟩ := exists_bifibrantEvaluationSpan T R M N K F hF hPQ
  let H' := evaluate C P Q hPQ ((π₂ C D).comp SSet.{s} H) (π₁ C D)
  let Qp := (weakEquivalences (EnrichedFunctorCategory SSet Product A)).Q
  let : IsIso (Qp.map l) := Localization.inverts Qp _ _ ((weakEquivalence_iff _).1 hl)
  let : IsIso (Qp.map r) := Localization.inverts Qp _ _ ((weakEquivalence_iff _).1 hr)
  have e' := (bergnerCofibrantReplacement_diagramIso_iff T R Product hC hT I J hI hJ
    Ms N (underlyingDiagram H') F).2 ⟨(asIso (Qp.map l)).symm ≪≫ asIso (Qp.map r)⟩
  obtain ⟨e'⟩ := e'
  have h := localized_eq_of_projective_diagrams_iso T R hT I J hI hJ hC hW K₀
    ((replacement : Source ⟶ Product).comp SSet.{s} H') G ⟨e' ≪≫ e⟩
  refine ⟨(L).map (shrinkTarget H), ?_⟩
  rw [presentedLocalizedEvaluation_map, presentedEvaluation_map_shrinkTarget]
  apply (cancel_epi ((L).map (replacement : Source ⟶ Product))).1
  rw [← Functor.map_comp, ← shrinkTarget_precomp]
  exact (h.trans (congrArg (L).map (toOriginal_shrinkTarget g))).trans hg

omit [Small.{s} U.FullSubcategory] [LocallySmall.{s} A] in
include hC N in
/-- When the full subcategory is closed under isomorphism in the ambient
model localization, projective descent preserves its object support. -/
theorem exists_supportedProjectiveDiagram_of_saturation
    (hU : ∀ X Y, U X →
      Nonempty ((weakEquivalences A).Q.obj X ≅ (weakEquivalences A).Q.obj Y) → U Y) :
    hasChunkRepresentativesAfterReplacement T R hT I J hI hJ Product U := by
  let Ms := projectiveModel Source T R hT I J hI hJ
  let := Ms.model
  unfold hasChunkRepresentativesAfterReplacement
  intro X' p Qs G
  obtain ⟨F, ⟨e⟩⟩ := exists_projectiveDiagram_of_bergnerCofibrantReplacement
    T R Product hC hT I J hI hJ Ms N (underlyingDiagram G)
  refine ⟨F, ?_, ⟨e⟩⟩
  have hp : bergnerGenerators.rlp (replacement : Source ⟶ Product) := by
    rw [← rlp_weakSaturation.{s}, ← hC, cofibrations_rlp]
    exact mem_trivialFibrations _
  have hs := ((bergnerGenerators_rlp_iff _).1 hp).1
  intro x
  obtain ⟨y, rfl⟩ := hs x
  let Q₀ := (weakEquivalences A).Q
  let ev := evaluation (V := SSet.{s}) (C := Source) (A := A) y
  have hi : (weakEquivalences _).IsInvertedBy (ev ⋙ Q₀) := by
    intro X Y f hf
    apply Localization.inverts Q₀ (weakEquivalences A)
    exact (Ms.weakEquivalences_eq ▸ hf : EnrichedFunctorCategory.diagramWeakEquivalences f) y
  let φ := Localization.lift (ev ⋙ Q₀) hi Qs
  let j := Localization.fac (ev ⋙ Q₀) hi Qs
  exact hU (G.obj y).obj _ (G.obj y).property.1
    ⟨(j.app (underlyingDiagram G)).symm ≪≫ φ.mapIso e.symm ≪≫ j.app _⟩

include hT hC hW hI hJ in
/-- Injectivity holds for all test shapes. Passing to a cofibrant test
compares the two original evaluations by naturality in the test. -/
theorem presentedLocalizedEvaluation_injective_of_replacement
    (K₀ : SimplicialChunk U)
    (K : letI := M.model; SimplicialChunk (diagramsIn C U))
    (hSmall : letI := M.model; Small.{s} (P).FullSubcategory) :
    letI := M.model
    letI := hSmall
    let hPQ : ∀ (G : (P).FullSubcategory) (x : C), (Q) (G.obj.toEnrichedFunctor.obj x) :=
      fun G x ↦ ⟨G.property.1 x, ProjectiveModel.bifibrant_evaluation C T R M G.obj
        G.property.2.1 G.property.2.2 x⟩
    Function.Injective (presentedLocalizedEvaluation C P Q hPQ D) := by
  let := M.model
  let := hSmall
  let D' : SmallSimplicialCategory.{s} := CofibrantObject.HoCat.resolutionObj D
  let t : D' ⟶ D := CofibrantObject.HoCat.pResolutionObj D
  let N' := projectiveModel (SimplicialCategoryProduct.obj C D') T R hT I J hI hJ
  let : IsIso ((L).map t) := Localization.inverts L bergnerWeakEquivalences _
    (hW ▸ mem_weakEquivalences t)
  intro hPQ x y he
  apply (cancel_epi ((L).map t)).1
  apply presentedLocalizedEvaluation_injective T R hT M N' I J hI hJ hC hW K₀ K hSmall
  rw [presentedLocalizedEvaluation_precomp, presentedLocalizedEvaluation_precomp, he]

omit [LocallySmall.{s} A] in
include hC hW in
/-- For a cofibrant test, surjectivity of the actual localized evaluation
forces descent with original chunk support. This uses strict representatives
on the left and detects their evaluation on the actual product resolution. -/
theorem hasChunkRepresentativesAfterReplacement_of_surjective [IsCofibrant D]
    (K₀ : SimplicialChunk U)
    (hSmall : letI := M.model; Small.{s} (P).FullSubcategory)
    (heval : letI := M.model
      letI := hSmall
      let hPQ : ∀ (G : (P).FullSubcategory) (x : C), (Q) (G.obj.toEnrichedFunctor.obj x) :=
        fun G x ↦ ⟨G.property.1 x, ProjectiveModel.bifibrant_evaluation C T R M G.obj
          G.property.2.1 G.property.2.2 x⟩
      Function.Surjective (presentedLocalizedEvaluation C P Q hPQ D)) :
    hasChunkRepresentativesAfterReplacement T R hT I J hI hJ Product U := by
  let := M.model
  let := hSmall
  let Ms := projectiveModel Source T R hT I J hI hJ
  let := Ms.model
  let hPQ : ∀ (G : (P).FullSubcategory) (x : C), (Q) (G.obj.toEnrichedFunctor.obj x) :=
    fun G x ↦ ⟨G.property.1 x, ProjectiveModel.bifibrant_evaluation C T R M G.obj
      G.property.2.1 G.property.2.2 x⟩
  let (F G : E) : (F ⟶[SSet.{s}] G).KanComplex := by
    let : IsCofibrant (originalObject (P).FullSubcategory F).obj :=
      (originalObject (P).FullSubcategory F).property.2.1
    let : IsFibrant (originalObject (P).FullSubcategory G).obj :=
      (originalObject (P).FullSubcategory G).property.2.2
    exact (diagramTensors T).kanComplex_hom (diagramCotensors R) M.compatible _ _
  let := isFibrant_of_locallyKan E hC hW
  let : (L).IsLocalization (weakEquivalences SmallSimplicialCategory.{s}) := by
    rw [hW]
    infer_instance
  let : IsIso ((L).map (replacement : Source ⟶ Product)) :=
    Localization.inverts L (weakEquivalences SmallSimplicialCategory.{s}) _
      (mem_weakEquivalences _)
  unfold hasChunkRepresentativesAfterReplacement
  intro X' p Qs G
  let z := inv ((L).map (replacement : Source ⟶ Product)) ≫ (L).map (shrinkTarget G)
  obtain ⟨x, hx⟩ := heval z
  obtain ⟨f, rfl⟩ := map_surjective_of_isLocalization L D E x
  let F := f.comp SSet.{s} (toOriginal (P).FullSubcategory)
  have hf : shrinkTarget F = f := toOriginal_shrinkTarget f
  rw [← hf, presentedLocalizedEvaluation_map, presentedEvaluation_map_shrinkTarget] at hx
  let H := evaluate C P Q hPQ ((π₂ C D).comp SSet.{s} F) (π₁ C D)
  refine ⟨underlyingDiagram H, (fun q ↦ (H.obj q).property.1), ?_⟩
  have he : (L).map (shrinkTarget ((replacement : Source ⟶ Product).comp SSet.{s} H)) =
      (L).map (shrinkTarget G) := by
    rw [shrinkTarget_precomp, Functor.map_comp]
    rw [hx]
    exact IsIso.hom_inv_id_assoc _ _
  exact projective_diagrams_iso_of_localized_eq_of_isCofibrant Ms R hT K₀ hC hW _ _ he

end

end HigherToposTheory.StrictSimplicialDiagrams
