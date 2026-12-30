module

public import HigherToposTheory.Chapter4.StrictEnrichedChunkFamilies
public import HigherToposTheory.Chapter4.StrictEnrichedChunkPresentations
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramUncurrying
public import HigherToposTheory.Chapter4.EnrichedChunkLocalizedClasses

/-!
# Localized evaluation of strict representatives

An original strict product representative can be lifted to a family of
projectively bifibrant diagrams. The enriched replacement is carried out
inside the given diagram chunk, and the good path compares the two
evaluations in the original ambient chunk.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty Limits
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedChunkPathObject
open HigherToposTheory.SimplicialCategoryProduct

universe s a h

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] {U : ObjectProperty A} [Small.{s} U.FullSubcategory]
  {C D : SmallSimplicialCategory.{s}}
  (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
  (hT : T.IsModelCompatible)
  (M : ProjectiveModel C T) (N : ProjectiveModel (SimplicialCategoryProduct.obj C D) T)

local notation "Diagram" => EnrichedFunctorCategory SSet C A
local notation "P" => bifibrantDiagrams C U
local notation "Q" => bifibrantObjects U
local notation "E" => smallModel (P).FullSubcategory
local notation "B" => smallModel (Q).FullSubcategory
local notation "L" => MorphismProperty.Q JoyalBergner.bergnerWeakEquivalences

local notation "Product" => SimplicialCategoryProduct.obj C D
local notation "ProductDiagrams" => EnrichedFunctorCategory SSet Product A

include R in
private theorem isCofibrant_projectiveValue (F : Diagram) (d : C) :
    letI := M.model
    IsCofibrant F → IsCofibrant (F.toEnrichedFunctor.obj d) := by
  let := M.model
  intro hF
  let := hF
  let (Y : A) : ((eHomFunctor SSet.{s} A).flip.obj Y).IsRightAdjoint :=
    (R.cotensorParameterAdjunction Y).isRightAdjoint
  let ev : Diagram ⥤ A := evaluation d
  let := evaluation_preservesColimitsOfShape (V := SSet.{s}) (A := A) (J := Discrete PEmpty.{1}) d
  exact (isCofibrant_iff_of_isInitial (ev.map (initial.to F))
    (IsInitial.isInitialObj ev _ initialIsInitial)).2
    ((cofibration_iff _).2 (M.cofibrations_le (initial.to F) (mem_cofibrations _) d))

omit [Small.{s} U.FullSubcategory] in
include R N in
/-- A product diagram valued in the original chunk admits a pointwise
cofibrant weak-equivalence span to the evaluation of a projectively
bifibrant family in the original diagram chunk. -/
theorem exists_bifibrantEvaluationSpan
    (K : letI := M.model; SimplicialChunk (diagramsIn C U))
    (F : ProductDiagrams) (hF : diagramsIn Product U F) :
    letI := M.model
    letI := N.model
    ∀ hPQ : ∀ (G : (P).FullSubcategory) (x : C), (Q) (G.obj.toEnrichedFunctor.obj x),
    ∃ (G : EnrichedFunctor SSet.{s} D (P).FullSubcategory) (Z : ProductDiagrams),
      diagramsIn Product U Z ∧ (∀ q, IsCofibrant (Z.toEnrichedFunctor.obj q)) ∧
      (∃ l : Z ⟶ underlyingDiagram (evaluate C P Q hPQ ((π₂ C D).comp SSet.{s} G) (π₁ C D)),
        WeakEquivalence l) ∧
      (∃ r : Z ⟶ F, WeakEquivalence r) := by
  let := M.model
  let := N.model
  intro hPQ
  let X := curryEnrichedDiagrams.obj F
  have hX (d : D) : diagramsIn C U (X.toEnrichedFunctor.obj d) := fun x ↦ hF (x, d)
  obtain ⟨Z, G, hZ, hG, ⟨p, hp⟩, ⟨i, hi⟩⟩ :=
    K.exists_bifibrantFamily (diagramTensors T) (diagramCotensors R) X hX
  let G' : EnrichedFunctor SSet.{s} D (P).FullSubcategory :=
    { obj d := ⟨G.toEnrichedFunctor.obj d, hG d⟩
      map := G.toEnrichedFunctor.map
      map_id := G.toEnrichedFunctor.map_id
      map_comp := G.toEnrichedFunctor.map_comp }
  let H := evaluate C P Q hPQ ((π₂ C D).comp SSet.{s} G') (π₁ C D)
  have hp' : of (uncurryEnriched X.toEnrichedFunctor) = F :=
    congrArg of (uncurryEnriched_curryEnriched F.toEnrichedFunctor)
  have hi' : of (uncurryEnriched G.toEnrichedFunctor) = underlyingDiagram H := by
    apply congrArg of
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact Category.comp_id _
  let l := uncurryTransformation i ≫ eqToHom hi'
  let r := uncurryTransformation p ≫ eqToHom hp'
  have hw {Y Y' : EnrichedFunctorCategory SSet D Diagram} (g : Y ⟶ Y')
      (hg : ∀ d, weakEquivalences Diagram (component g d)) :
      WeakEquivalence (uncurryTransformation g) := by
    apply (weakEquivalence_iff _).2
    rw [N.weakEquivalences_eq]
    intro q
    rw [uncurryEnrichedDiagrams_map_component]
    exact (M.weakEquivalences_eq ▸ hg q.2 : EnrichedFunctorCategory.diagramWeakEquivalences (component g q.2)) q.1
  let : WeakEquivalence (uncurryTransformation p) := hw p (fun d ↦ (hp d).2)
  let : WeakEquivalence (uncurryTransformation i) := hw i (fun d ↦ (hi d).2)
  exact ⟨G', of (uncurryEnriched Z.toEnrichedFunctor), fun q ↦ (hZ q.2).1 q.1,
    fun q ↦ isCofibrant_projectiveValue T R M _ q.1 (hZ q.2).2,
    ⟨l, inferInstanceAs (WeakEquivalence (uncurryTransformation i ≫ eqToHom hi'))⟩,
    ⟨r, inferInstanceAs (WeakEquivalence (uncurryTransformation p ≫ eqToHom hp'))⟩⟩

include hT R N in
/-- A strict representative of a localized product class lifts to the actual
bifibrant diagram chunk. The formula computes the image under the original
evaluation, with precisely its small target presentations. -/
theorem exists_presentedLocalizedEvaluation_eq_map
    (K₀ : SimplicialChunk U)
    (K : letI := M.model; SimplicialChunk (diagramsIn C U))
    (hSmall : letI := M.model; Small.{s} (P).FullSubcategory)
    (F : EnrichedFunctor SSet.{s} (SimplicialCategoryProduct.obj C D) (BifibrantChunk U)) :
    letI := M.model
    letI := hSmall
    let hPQ : ∀ (G : (P).FullSubcategory) (x : C), Q (G.obj.toEnrichedFunctor.obj x) :=
      fun G x ↦ ⟨G.property.1 x, ProjectiveModel.bifibrant_evaluation C T R M G.obj
        G.property.2.1 G.property.2.2 x⟩
    ∃ z : (L).obj D ⟶ (L).obj E,
      presentedLocalizedEvaluation C P Q hPQ D z = (L).map (shrinkTarget F) := by
  let := M.model
  let := N.model
  let := hSmall
  intro hPQ
  obtain ⟨G, Z, hZ, hZc, ⟨l, hl⟩, ⟨r, hr⟩⟩ :=
    exists_bifibrantEvaluationSpan T R M N K (underlyingDiagram F) (fun q ↦ (F.obj q).property.1) hPQ
  refine ⟨(L).map (shrinkTarget G), ?_⟩
  rw [presentedLocalizedEvaluation_map, presentedEvaluation_map_shrinkTarget]
  let := hl
  let := hr
  exact localized_eq_of_diagramSpan T R hT (SimplicialChunk.pathProductFactorization T K₀)
    N.weakEquivalences_eq _ F Z hZ hZc l r

omit [Small.{s} U.FullSubcategory] in
/-- Evaluating a bifibrant family and then forgetting bifibrancy is the
original uncurrying functor on that family. -/
theorem underlyingDiagram_evaluateFamily
    [ModelCategory Diagram] (hPQ : ∀ (F : (P).FullSubcategory) (x : C),
      (Q) (F.obj.toEnrichedFunctor.obj x))
    (F : EnrichedFunctor SSet.{s} D (P).FullSubcategory) :
    underlyingDiagram (evaluate C P Q hPQ ((π₂ C D).comp SSet.{s} F) (π₁ C D)) =
      of (uncurryEnriched (underlyingDiagram F).toEnrichedFunctor) := by
  apply congrArg of
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ ?_)
  exact Category.comp_id _

/-- An isomorphism in the projective localization of the strict product
diagrams gives an isomorphism of the original curried diagrams. -/
theorem projective_diagrams_iso_curry
    (M' : letI := M.model; ProjectiveModel D (diagramTensors (C := C) T)) (F G :
      EnrichedFunctorCategory SSet (SimplicialCategoryProduct.obj C D) A) :
    letI := M.model
    letI := M'.model
    letI := N.model
    let Qp := (weakEquivalences (EnrichedFunctorCategory SSet (SimplicialCategoryProduct.obj C D) A)).Q
    let Qd := (weakEquivalences (EnrichedFunctorCategory SSet D Diagram)).Q
    Nonempty (Qp.obj F ≅ Qp.obj G) →
      Nonempty (Qd.obj (curryEnrichedDiagrams.obj F) ≅ Qd.obj (curryEnrichedDiagrams.obj G)) := by
  let := M.model
  let := M'.model
  let := N.model
  intro Qp Qd ⟨e⟩
  let curry : EnrichedFunctorCategory SSet (SimplicialCategoryProduct.obj C D) A ⥤
      EnrichedFunctorCategory SSet D Diagram := curryEnrichedDiagrams
  have hinv : (weakEquivalences _).IsInvertedBy (curry ⋙ Qd) := by
    intro X Y f hf
    apply Localization.inverts Qd (weakEquivalences _)
    rw [M'.weakEquivalences_eq]
    apply (curryEnrichedDiagrams_weakEquivalences_iff M f).2
    exact N.weakEquivalences_eq ▸ hf
  let liftCurry := Localization.lift (curry ⋙ Qd) hinv Qp
  let i := Localization.fac (curry ⋙ Qd) hinv Qp
  exact ⟨(i.app F).symm ≪≫ liftCurry.mapIso e ≪≫ i.app G⟩

section Injectivity

variable [IsLocallyPresentable.{s} A] [LocallySmall.{s} A]
  [ModelCategory SmallSimplicialCategory.{s}] [IsCofibrant D]
  (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
  (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
  (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} JoyalBergner.bergnerGenerators)
  (hW : weakEquivalences SmallSimplicialCategory.{s} = JoyalBergner.bergnerWeakEquivalences)

include hT hC hW N hI hJ in
/-- The localized evaluation on the two original bifibrant chunks is
injective on cofibrant tests. The product index is handled by literal
Bergner replacement, without a cofibrancy requirement on the product. -/
theorem presentedLocalizedEvaluation_injective
    (K₀ : SimplicialChunk U)
    (K : letI := M.model; SimplicialChunk (diagramsIn C U))
    (hSmall : letI := M.model; Small.{s} (P).FullSubcategory) :
    letI := M.model
    letI := hSmall
    let hPQ : ∀ (F : (P).FullSubcategory) (x : C), (Q) (F.obj.toEnrichedFunctor.obj x) :=
      fun F x ↦ ⟨F.property.1 x, ProjectiveModel.bifibrant_evaluation C T R M F.obj
        F.property.2.1 F.property.2.2 x⟩
    Function.Injective (presentedLocalizedEvaluation C P Q hPQ D) := by
  let := M.model
  let := hSmall
  intro hPQ f g he
  let Td := diagramTensors (C := C) T
  let Rd := diagramCotensors (C := C) R
  let : IsLocallyPresentable.{s} Diagram := EnrichedFunctorCategory.isLocallyPresentable C T R
  let FI := evaluationGenerators (fun x : C ↦ T.freeEvaluation x) I
  let FJ := evaluationGenerators (fun x : C ↦ T.freeEvaluation x) J
  have hFI : FI.rlp = trivialFibrations Diagram := by
    rw [evaluationGenerators_rlp _ (fun x ↦ T.freeEvaluationAdjunction x), hI]
    change componentwise (fibrations A ⊓ weakEquivalences A) = fibrations Diagram ⊓ weakEquivalences Diagram
    rw [M.fibrations_eq, M.weakEquivalences_eq, componentwise_inf]
  have hFJ : FJ.rlp = fibrations Diagram := by
    rw [evaluationGenerators_rlp _ (fun x ↦ T.freeEvaluationAdjunction x), hJ, M.fibrations_eq]
  let : Small.{s} (Subtype (diagramsIn C U)) := smallStrictDiagramsWithValues U
  let : Small.{s} (diagramsIn C U).FullSubcategory := small_of_injective
    (f := fun x : (diagramsIn C U).FullSubcategory ↦ (⟨x.obj, x.property⟩ : Subtype (diagramsIn C U)))
    (fun _ _ e ↦ ObjectProperty.FullSubcategory.ext (congrArg Subtype.val e))
  let M' := projectiveModel D Td Rd M.compatible FI FJ hFI hFJ
  let (F G : E) : (F ⟶[SSet.{s}] G).KanComplex := by
    let : IsCofibrant (originalObject ((P).FullSubcategory) F).obj :=
      (originalObject ((P).FullSubcategory) F).property.2.1
    let : IsFibrant (originalObject ((P).FullSubcategory) G).obj :=
      (originalObject ((P).FullSubcategory) G).property.2.2
    exact Td.kanComplex_hom Rd M.compatible _ _
  let := isFibrant_of_locallyKan E hC hW
  let : (L).IsLocalization (weakEquivalences SmallSimplicialCategory.{s}) := by
    rw [hW]
    infer_instance
  obtain ⟨f₀, rfl⟩ := map_surjective_of_isLocalization L D E f
  obtain ⟨g₀, rfl⟩ := map_surjective_of_isLocalization L D E g
  let F := f₀.comp SSet.{s} (toOriginal ((P).FullSubcategory))
  let G := g₀.comp SSet.{s} (toOriginal ((P).FullSubcategory))
  have hf : shrinkTarget F = f₀ := toOriginal_shrinkTarget f₀
  have hg : shrinkTarget G = g₀ := toOriginal_shrinkTarget g₀
  rw [← hf, ← hg, presentedLocalizedEvaluation_map, presentedLocalizedEvaluation_map,
    presentedEvaluation_map_shrinkTarget, presentedEvaluation_map_shrinkTarget] at he
  have hFG := projective_diagrams_iso_of_localized_eq T R N hT hC hW I J hI hJ K₀ _ _ he
  rw [underlyingDiagram_evaluateFamily hPQ F, underlyingDiagram_evaluateFamily hPQ G] at hFG
  have hFG' := projective_diagrams_iso_curry T M N M' _ _ hFG
  rw [← hf, ← hg]
  apply localized_eq_of_projective_diagrams_iso Td Rd M.compatible FI FJ hFI hFJ hC hW K F G
  have hcurry (Y : EnrichedFunctorCategory SSet D Diagram) :
      curryEnrichedDiagrams.obj (of (uncurryEnriched Y.toEnrichedFunctor)) = Y := by
    change of (curryEnriched (uncurryEnriched Y.toEnrichedFunctor)) = Y
    rw [curryEnriched_uncurryEnriched]
    rfl
  simpa only [hcurry] using hFG'

end Injectivity

end

end HigherToposTheory.StrictSimplicialDiagrams
