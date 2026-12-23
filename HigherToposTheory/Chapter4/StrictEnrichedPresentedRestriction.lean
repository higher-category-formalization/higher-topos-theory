module

public import HigherToposTheory.Chapter4.StrictEnrichedChunkIndexDescent
public import HigherToposTheory.Chapter4.StrictEnrichedDerivedRestriction
public import HigherToposTheory.Chapter4.StrictEnrichedRestrictionFiltered
import all HigherToposTheory.Chapter4.StrictEnrichedDerivedRestriction
import HigherToposTheory.Chapter4.GeometricUniverseLift

/-!
# The literal restriction on small presentations

The localized Hom tests use the original enriched evaluation. The resulting
comparison transports back to the original restriction along the supplied
coherent-realization functor, including its lifted shape.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalCategory MonoidalClosed
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedChunkPathObject
open HigherToposTheory.JoyalBergner
open scoped Simplicial

universe s a h

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

section Mate

attribute [local instance] joyalModelCategory

variable [ModelCategory SmallSimplicialCategory.{s}]
  (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
  (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences)
  (C : SmallSimplicialCategory.{s}) {A : Type a} [Category.{h} A]
  [EnrichedOrdinaryCategory SSet.{s} A]
  (P : ObjectProperty (EnrichedFunctorCategory SSet.{s} C A)) (Q : ObjectProperty A)
  [Small.{s} P.FullSubcategory] [Small.{s} Q.FullSubcategory]
  (hPQ : ∀ (F : P.FullSubcategory) (x : C), Q (F.obj.toEnrichedFunctor.obj x))

local notation "E" => smallModel P.FullSubcategory
local notation "B" => smallModel Q.FullSubcategory
local notation "N" => simplicialNerveFunctor
local notation "R" => coherentRealization
local notation "L" => MorphismProperty.Q bergnerWeakEquivalences
local notation "JQ" => joyalQ

include hC hW in
/-- Bijectivity for the actual presented evaluation identifies the literal
restriction on the small nerves as a categorical equivalence. -/
theorem presentedRestriction_isCategoricalEquivalence
    [IsFibrant E] [IsFibrant B] {S : SSet.{s}} (f : (R).obj S ⟶ C)
    (hf : bergnerWeakEquivalences f)
    (heval : ∀ K : SSet.{s},
      Function.Bijective (presentedLocalizedEvaluation C P Q hPQ ((R).obj K))) :
    SimplicialMap.IsCategoricalEquivalence (presentedRestriction C P Q hPQ f) := by
  let r := presentedRestriction C P Q hPQ f
  let Y := (ihom S).obj ((N).obj B)
  let : ((N).obj B).Quasicategory := by
    let (x y : B) : (x ⟶[SSet.{s}] y).KanComplex := locallyKan_of_isFibrant hC hW B x y
    exact SimplicialNerve.quasicategory (ForgetEnrichment SSet B)
  let : Y.Quasicategory := quasicategory_ihom S _
  let : IsFibrant Y := joyalFibrant _
  let : ((N).obj E).Quasicategory := by
    let (x y : E) : (x ⟶[SSet.{s}] y).KanComplex := locallyKan_of_isFibrant hC hW E x y
    exact SimplicialNerve.quasicategory (ForgetEnrichment SSet E)
  let : IsFibrant ((N).obj E) := joyalFibrant _
  let : IsFibrant ((N).obj B) := joyalFibrant _
  apply (joyalModelCategory_weakEquivalences_iff r).1
  rw [← weakEquivalence_iff, weakEquivalence_iff_localization_isIso, isIso_iff_yoneda_map_bijective]
  intro X
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (weakEquivalences SSet.{s})).surjective X
  let := joyal_isCofibrant K
  let e₁ := coherentAdjunctEquiv hW hC K E
  let e₂ := (localizedAdjunct (productQuillen S) K ((N).obj B)).trans
    (coherentAdjunctEquiv hW hC (S ⊗ K) B)
  let cmp := coherentRealizationProductComparison S K ≫ SimplicialCategoryProduct.map f (𝟙 ((R).obj K))
  have hcmp : bergnerWeakEquivalences cmp :=
    bergnerWeakEquivalences.comp_mem _ _
      ((bergnerWeakEquivalences_iff _).2 (isGeometricEquivalence_coherentRealizationProductComparison S K))
      (SimplicialCategoryProduct.map_bergnerWeakEquivalences _ _ hf (bergnerWeakEquivalences.id_mem _))
  let : IsIso ((L).map cmp) := Localization.inverts L bergnerWeakEquivalences _ hcmp
  let e₃ := Iso.homCongr (asIso ((L).map cmp)).symm (Iso.refl ((L).obj B))
  have he (z : (JQ).obj K ⟶ (JQ).obj ((N).obj E)) :
      e₂ (z ≫ (JQ).map r) = e₃ (presentedLocalizedEvaluation C P Q hPQ ((R).obj K) (e₁ z)) := by
    obtain ⟨g, rfl⟩ := map_surjective_of_isLocalization JQ K ((N).obj E) z
    rw [← (JQ).map_comp]
    change coherentAdjunctEquiv hW hC (S ⊗ K) B
        (localizedAdjunct (productQuillen S) K ((N).obj B) ((JQ).map (g ≫ r))) = _
    rw [localizedAdjunct_map, coherentAdjunctEquiv_map]
    change (L).map ((coherentRealizationAdjunction.homEquiv _ B).symm
      (uncurry (g ≫ presentedRestriction C P Q hPQ f))) =
        (L).map cmp ≫ presentedLocalizedEvaluation C P Q hPQ _
          (coherentAdjunctEquiv hW hC K E ((JQ).map g)) ≫ 𝟙 _
    rw [presentedRestriction_adjunct, coherentAdjunctEquiv_map, presentedLocalizedEvaluation_map,
      Category.comp_id, ← Functor.map_comp]
    let g' := (coherentRealizationAdjunction.homEquiv K E).symm g
    have hmap : SimplicialCategoryProduct.map f (𝟙 ((R).obj K)) ≫
        SimplicialCategoryProduct.map (𝟙 C) g' = SimplicialCategoryProduct.map f g' := by
      rw [SimplicialCategoryProduct.map_comp_map, Category.comp_id, Category.id_comp]
    rw [← hmap]
    simp only [cmp, Category.assoc]
    rfl
  apply (e₂.bijective.of_comp_iff' _).1
  change Function.Bijective (fun z ↦ e₂ (z ≫ (JQ).map r))
  exact (congrArg Function.Bijective (funext he)).mpr
    (e₃.bijective.comp ((heval K).comp e₁.bijective))

include hC hW in
/-- The small presentations and the lifted exponential recover the literal
restriction on the original nerves in the ambient universe. -/
theorem restriction_isCategoricalEquivalence_of_presentedLocalizedEvaluation
    [IsFibrant E] [IsFibrant B] {S : SSet.{s}} (f : (R).obj S ⟶ C)
    (hf : bergnerWeakEquivalences f)
    (heval : ∀ K : SSet.{s},
      Function.Bijective (presentedLocalizedEvaluation C P Q hPQ ((R).obj K))) :
    SimplicialMap.IsCategoricalEquivalence (restriction C P Q hPQ f) := by
  let e := smallDiagramChunkNerveIso C P
  let Lf := SSet.uliftFunctor.{a, s}
  let := isIso_simplicialULiftExpComparison.{s, a} S ((N).obj B)
  let r := presentedRestriction C P Q hPQ f
  let h := presentedRestriction_comm C P Q hPQ f
  have hr : SSet.categoricalEquivalences (Lf.map r) :=
    categoricalEquivalences_uliftFunctor_map
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
        (presentedRestriction_isCategoricalEquivalence hC hW C P Q hPQ f hf heval))
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  apply SSet.categoricalEquivalences.of_precomp e.hom _ (SSet.categoricalEquivalences.of_isIso _)
  rw [h]
  exact SSet.categoricalEquivalences.comp_mem _ _ hr (SSet.categoricalEquivalences.of_isIso _)

end Mate

section OriginalRestriction

attribute [local instance] kanQuillenModelCategory

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] [IsLocallyPresentable.{s} A] [LocallySmall.{s} A]
  (C : SmallSimplicialCategory.{s}) [ModelCategory SmallSimplicialCategory.{s}]
  (T : EnrichedTensors SSet.{s} A) (R₀ : EnrichedCotensors SSet.{s} A) (hT : T.IsModelCompatible)
  (M : ProjectiveModel C T)
  (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
  (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
  (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
  (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences)
  {S : SSet.{s}} (f : coherentRealization.obj S ⟶ C) (hf : bergnerWeakEquivalences f)

include hC hW hf in
/-- The literal restriction on the original bifibrant chunks follows once
the Bergner replacements of the product tests descend with original
chunk support. -/
theorem projectiveBifibrantRestriction_isCategoricalEquivalence_of_chunkRepresentatives
    (U : ObjectProperty A) [Small.{s} U.FullSubcategory]
    (K₀ : SimplicialChunk U)
    (KC : letI := M.model; SimplicialChunk (diagramsIn C U))
    (hdesc : ∀ K : SSet.{s}, hasChunkRepresentativesAfterReplacement T R₀ hT I J hI hJ
      (SimplicialCategoryProduct.obj C (coherentRealization.obj K)) U) :
    SimplicialMap.IsCategoricalEquivalence (projectiveBifibrantRestriction C T R₀ M U f) := by
  let := M.model
  let P := bifibrantDiagrams C U
  let Q := bifibrantObjects U
  let : Small.{s} (Subtype (diagramsIn C U)) := smallStrictDiagramsWithValues U
  let : Small.{s} P.FullSubcategory := small_of_injective
    (f := fun F : P.FullSubcategory ↦ (⟨F.obj, F.property.1⟩ : Subtype (diagramsIn C U)))
    (fun _ _ e ↦ ObjectProperty.FullSubcategory.ext (congrArg Subtype.val e))
  let hPQ : ∀ (F : P.FullSubcategory) (x : C), Q (F.obj.toEnrichedFunctor.obj x) :=
    fun F x ↦ ⟨F.property.1 x, ProjectiveModel.bifibrant_evaluation C T R₀ M F.obj
      F.property.2.1 F.property.2.2 x⟩
  let E := smallModel P.FullSubcategory
  let B := smallModel Q.FullSubcategory
  let (F G : E) : (F ⟶[SSet.{s}] G).KanComplex := by
    let : IsCofibrant (originalObject P.FullSubcategory F).obj :=
      (originalObject P.FullSubcategory F).property.2.1
    let : IsFibrant (originalObject P.FullSubcategory G).obj :=
      (originalObject P.FullSubcategory G).property.2.2
    exact (diagramTensors T).kanComplex_hom (diagramCotensors R₀) M.compatible _ _
  let (x y : B) : (x ⟶[SSet.{s}] y).KanComplex := by
    let : IsCofibrant (originalObject Q.FullSubcategory x).obj :=
      (originalObject Q.FullSubcategory x).property.2.1
    let : IsFibrant (originalObject Q.FullSubcategory y).obj :=
      (originalObject Q.FullSubcategory y).property.2.2
    exact T.kanComplex_hom R₀ hT _ _
  let := isFibrant_of_locallyKan E hC hW
  let := isFibrant_of_locallyKan B hC hW
  change SimplicialMap.IsCategoricalEquivalence (restriction C P Q hPQ f)
  apply restriction_isCategoricalEquivalence_of_presentedLocalizedEvaluation hC hW C P Q hPQ f hf
  intro K
  let D := coherentRealization.obj K
  let N := projectiveModel (SimplicialCategoryProduct.obj C D) T R₀ hT I J hI hJ
  exact ⟨presentedLocalizedEvaluation_injective_of_replacement T R₀ hT M I J hI hJ hC hW K₀ KC inferInstance,
    presentedLocalizedEvaluation_surjective_of_descent T R₀ hT M N I J hI hJ hC hW K₀ KC
      inferInstance (hdesc K)⟩

include hT hI hJ hC hW hf in
/-- A small chunk closed under ambient localized isomorphism satisfies the
support condition for every product test. The conclusion concerns the actual
projective restriction on its original bifibrant objects. -/
theorem projectiveBifibrantRestriction_isCategoricalEquivalence_of_saturation
    (U : ObjectProperty A) [Small.{s} U.FullSubcategory]
    (K₀ : SimplicialChunk U)
    (KC : letI := M.model; SimplicialChunk (diagramsIn C U))
    (hU : ∀ X Y, U X →
      Nonempty ((weakEquivalences A).Q.obj X ≅ (weakEquivalences A).Q.obj Y) → U Y) :
    SimplicialMap.IsCategoricalEquivalence (projectiveBifibrantRestriction C T R₀ M U f) := by
  refine projectiveBifibrantRestriction_isCategoricalEquivalence_of_chunkRepresentatives
    C T R₀ hT M I J hI hJ hC hW f hf U K₀ KC (fun K ↦ ?_)
  let N := projectiveModel (SimplicialCategoryProduct.obj C (coherentRealization.obj K))
    T R₀ hT I J hI hJ
  exact exists_supportedProjectiveDiagram_of_saturation T R₀ hT N I J hI hJ hC hU

include hC hW hf in
/-- The filtered reduction uses the literal stage maps once each stage has
supported representatives on its product tests. -/
theorem projectiveBifibrantRestriction_isCategoricalEquivalence_of_chunkCover
    {ι : Type (max a s)} [Preorder ι] {κ : Cardinal.{max a s}} [Fact κ.IsRegular]
    [IsCardinalFiltered ι κ]
    (U : ObjectProperty A) (V : ι → ObjectProperty A)
    (hV : Monotone V) (hVU : ∀ i, V i ≤ U) (hcover : ∀ x, U x → ∃ i, V i x)
    (hSmall : ∀ i, Small.{s} (V i).FullSubcategory)
    (K₀ : ∀ i, SimplicialChunk (V i))
    (KC : letI := M.model; ∀ i, SimplicialChunk (diagramsIn C (V i)))
    (hIndex : HasCardinalLT C κ)
    (hShape : ∀ n : SimplexCategory,
      HasCardinalLT (((SSet.uliftFunctor.{a, s}).obj S ⊗ Δ[n.len]).obj (Opposite.op ⦋0⦌)) κ)
    (hdesc : ∀ i (K : SSet.{s}), hasChunkRepresentativesAfterReplacement T R₀ hT I J hI hJ
      (SimplicialCategoryProduct.obj C (coherentRealization.obj K)) (V i)) :
    SimplicialMap.IsCategoricalEquivalence (projectiveBifibrantRestriction C T R₀ M U f) := by
  let := M.model
  apply bifibrantRestriction_isCategoricalEquivalence_of_cover C
    (ProjectiveModel.bifibrant_evaluation C T R₀ M) f V hV U hVU hcover hIndex hShape
  intro i
  let := hSmall i
  exact projectiveBifibrantRestriction_isCategoricalEquivalence_of_chunkRepresentatives
    C T R₀ hT M I J hI hJ hC hW f hf (V i) (K₀ i) (KC i) (hdesc i)

include hC hW hf in
/-- The literal comparison follows from supported descent at the original
index. Each coherent test is cofibrant and its product support follows
from the original index alone. -/
theorem projectiveBifibrantRestriction_isCategoricalEquivalence_of_indexRepresentatives
    (U : ObjectProperty A) [Small.{s} U.FullSubcategory]
    (K₀ : SimplicialChunk U)
    (KC : letI := M.model; SimplicialChunk (diagramsIn C U))
    (hdesc : hasChunkRepresentativesAfterReplacement T R₀ hT I J hI hJ C U) :
    SimplicialMap.IsCategoricalEquivalence (projectiveBifibrantRestriction C T R₀ M U f) := by
  refine projectiveBifibrantRestriction_isCategoricalEquivalence_of_chunkRepresentatives
    C T R₀ hT M I J hI hJ hC hW f hf U K₀ KC (fun K ↦ ?_)
  let D := coherentRealization.obj K
  let N := projectiveModel (SimplicialCategoryProduct.obj C D) T R₀ hT I J hI hJ
  have hc : IsCofibrant D := by
    let := joyalModelCategory.{s}
    let := joyal_isCofibrant K
    let : PreservesColimits coherentRealization.{s} :=
      coherentRealizationAdjunction.leftAdjoint_preservesColimits
    exact (isCofibrant_iff_of_isInitial (coherentRealization.map (initial.to K))
      (IsInitial.isInitialObj coherentRealization _ initialIsInitial)).2
      ((cofibration_iff _).2 ((isQuillenAdjunction_coherentRealization hC hW).map_cofibration
        (initial.to K) (mem_cofibrations _)))
  let := hc
  exact hasChunkRepresentativesAfterReplacement_product C T R₀ hT I J hI hJ hC hW
    D M N KC hdesc

include hT hI hJ hC hW hf in
/-- The original projective restriction on a small chunk is a categorical
equivalence at a cofibrant index. The chunk need only satisfy the original
two enriched closure conditions. -/
theorem projectiveBifibrantRestriction_isCategoricalEquivalence_of_cofibrantIndex_smallChunk
    [IsCofibrant C] (U : ObjectProperty A) [Small.{s} U.FullSubcategory]
    (K₀ : SimplicialChunk U)
    (KC : letI := M.model; SimplicialChunk (diagramsIn C U)) :
    SimplicialMap.IsCategoricalEquivalence (projectiveBifibrantRestriction C T R₀ M U f) :=
  projectiveBifibrantRestriction_isCategoricalEquivalence_of_indexRepresentatives
    C T R₀ hT M I J hI hJ hC hW f hf U K₀ KC
    (hasChunkRepresentativesAfterReplacement_of_isCofibrant C T R₀ hT I J hI hJ hC hW K₀)

include hT hI hJ hC hW hf in
/-- The original ambient restriction at a cofibrant index is a categorical
equivalence when the supplied filtered system of small chunks covers the
index and vertex supports. -/
theorem projectiveBifibrantRestriction_isCategoricalEquivalence_of_cofibrantIndex_chunkCover
    [IsCofibrant C] {ι : Type (max a s)} [Preorder ι] {κ : Cardinal.{max a s}} [Fact κ.IsRegular]
    [IsCardinalFiltered ι κ]
    (U : ObjectProperty A) (V : ι → ObjectProperty A)
    (hV : Monotone V) (hVU : ∀ i, V i ≤ U) (hcover : ∀ x, U x → ∃ i, V i x)
    (hSmall : ∀ i, Small.{s} (V i).FullSubcategory)
    (K₀ : ∀ i, SimplicialChunk (V i))
    (KC : letI := M.model; ∀ i, SimplicialChunk (diagramsIn C (V i)))
    (hIndex : HasCardinalLT C κ)
    (hShape : ∀ n : SimplexCategory,
      HasCardinalLT (((SSet.uliftFunctor.{a, s}).obj S ⊗ Δ[n.len]).obj (Opposite.op ⦋0⦌)) κ) :
    SimplicialMap.IsCategoricalEquivalence (projectiveBifibrantRestriction C T R₀ M U f) := by
  let := M.model
  apply bifibrantRestriction_isCategoricalEquivalence_of_cover C
    (ProjectiveModel.bifibrant_evaluation C T R₀ M) f V hV U hVU hcover hIndex hShape
  intro i
  let := hSmall i
  exact projectiveBifibrantRestriction_isCategoricalEquivalence_of_cofibrantIndex_smallChunk
    C T R₀ hT M I J hI hJ hC hW f hf (V i) (K₀ i) (KC i)

include hT hI hJ hC hW hf in
/-- At a cofibrant index, close small stages under the two given chunk
factorizations and apply the literal restriction comparison on their
filtered cover. -/
private theorem projectiveBifibrantRestriction_of_cardinalBounds
    [IsCofibrant C] (U : ObjectProperty A) (K₀ : SimplicialChunk U)
    (KC : letI := M.model; SimplicialChunk (diagramsIn C U))
    {κ : Cardinal.{s}} [Fact κ.IsRegular]
    (hUnit : HasCardinalLT (Option ℕ × Unit) κ) (hIndex : HasCardinalLT (Option ℕ × C) κ)
    (hShape : ∀ n : SimplexCategory,
      HasCardinalLT (((SSet.uliftFunctor.{a, s}).obj S ⊗ Δ[n.len]).obj (Opposite.op ⦋0⦌))
        (Cardinal.lift.{a} κ)) :
    SimplicialMap.IsCategoricalEquivalence (projectiveBifibrantRestriction C T R₀ M U f) := by
  let := M.model
  let indices : Unit → SmallSimplicialCategory.{s} := fun _ ↦ C
  let models : ∀ t, ProjectiveModel (indices t) T := fun _ ↦ M
  let factorizations := fun t ↦ let := (models t).model; KC.factorizations.toChunkFactorizations
  let step := simultaneousChunkStep indices models K₀.factorizations.toChunkFactorizations factorizations
  let Stage := {B : Set A // B ⊆ Set.ofPred U ∧ Small.{s} B ∧ step B ⊆ B}
  obtain ⟨hFilt, hU, hK⟩ :=
    small_simultaneous_chunk_cover indices models U K₀ (fun _ ↦ KC) hUnit (fun _ ↦ hIndex)
  let : IsCardinalFiltered Stage κ := hFilt
  let : Fact (Cardinal.lift.{a} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let : IsCardinalFiltered (ULift.{s} Stage) (Cardinal.lift.{a} κ) := by
    constructor
    intro _ _ F hF
    let g := ULift.down ∘ F.obj
    have hg := (hasCardinalLT_lift_iff _ κ).mp (hasCardinalLT_of_hasCardinalLT_arrow hF)
    refine ⟨{ pt := ULift.up (IsCardinalFiltered.max g hg)
              ι.app x := homOfLE ?_ }⟩
    change g x ≤ IsCardinalFiltered.max g hg
    exact leOfHom (IsCardinalFiltered.toMax g hg x)
  let V (B : ULift.{s} Stage) : ObjectProperty A := fun x ↦ x ∈ B.down.val
  have hSmall (B : ULift.{s} Stage) : Small.{s} (V B).FullSubcategory := by
    let : Small.{s} B.down.val := B.down.property.2.1
    exact small_of_injective (f := fun x : (V B).FullSubcategory ↦
      (⟨x.obj, x.property⟩ : B.down.val))
      (fun _ _ e ↦ ObjectProperty.FullSubcategory.ext (congrArg Subtype.val e))
  have hCover (x : A) (hx : U x) : ∃ i, V i x := by
    have hx' : x ∈ ⋃ B : Stage, B.val := hU.symm ▸ hx
    obtain ⟨B, hB⟩ := Set.mem_iUnion.1 hx'
    exact ⟨ULift.up B, hB⟩
  have hIndex' : HasCardinalLT C (Cardinal.lift.{a} κ) :=
    (hasCardinalLT_lift_iff _ κ).2
      (hIndex.of_injective (fun x : C ↦ (none, x)) (fun _ _ e ↦ congrArg Prod.snd e))
  exact projectiveBifibrantRestriction_isCategoricalEquivalence_of_cofibrantIndex_chunkCover
    C T R₀ hT M I J hI hJ hC hW f hf U V (fun _ _ h ↦ h)
      (fun B ↦ B.down.property.1) hCover hSmall
      (fun B ↦ Classical.choice (hK B.down).1)
      (fun B ↦ Classical.choice ((hK B.down).2 ())) hIndex' hShape

include hT hI hJ hC hW hf in
/-- The literal projective comparison of corrected HTT Proposition 4.2.4.4
at a Bergner-cofibrant index for an arbitrary `C`-chunk. The enriched
factorization choices generate the filtered cover inside the given chunk.
See [Hub erratum #3400](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400). -/
theorem projectiveBifibrantRestriction_isCategoricalEquivalence_of_cofibrantIndex
    [IsCofibrant C] (U : ObjectProperty A) (K₀ : SimplicialChunk U)
    (KC : letI := M.model; SimplicialChunk (diagramsIn C U)) :
    SimplicialMap.IsCategoricalEquivalence (projectiveBifibrantRestriction C T R₀ M U f) := by
  let Support := Option ℕ × ((Unit ⊕ C) ⊕ S.obj (Opposite.op ⦋0⦌))
  obtain ⟨κ, hκ, hSupport⟩ := HasCardinalLT.exists_regular_cardinal.{s} Support
  let : Fact κ.IsRegular := ⟨hκ⟩
  have hUnit : HasCardinalLT (Option ℕ × Unit) κ :=
    hSupport.of_injective (fun x ↦ (x.1, Sum.inl (Sum.inl x.2)))
      (fun _ _ e ↦ Prod.ext (congrArg (fun z : Support ↦ z.1) e) (Sum.inl.inj (Sum.inl.inj (congrArg (fun z : Support ↦ z.2) e))))
  have hIndex : HasCardinalLT (Option ℕ × C) κ :=
    hSupport.of_injective (fun x ↦ (x.1, Sum.inl (Sum.inr x.2)))
      (fun _ _ e ↦ Prod.ext (congrArg (fun z : Support ↦ z.1) e) (Sum.inr.inj (Sum.inl.inj (congrArg (fun z : Support ↦ z.2) e))))
  refine projectiveBifibrantRestriction_of_cardinalBounds
    C T R₀ hT M I J hI hJ hC hW f hf U K₀ KC hUnit hIndex (fun n ↦ ?_)
  apply (hasCardinalLT_lift_iff _ κ).2
  change HasCardinalLT
    (ULift.{a} (S.obj (Opposite.op ⦋0⦌)) × (Δ[n.len] : SSet.{max a s}).obj (Opposite.op ⦋0⦌)) κ
  apply hSupport.of_injective
    (fun x ↦ (some (SSet.stdSimplex.obj₀Equiv x.2).val, Sum.inr x.1.down))
  intro x y e
  exact Prod.ext (ULift.ext (Sum.inr.inj (congrArg (fun z : Support ↦ z.2) e)))
    (SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (Option.some.inj (congrArg (fun z : Support ↦ z.1) e))))

end OriginalRestriction

end

end HigherToposTheory.StrictSimplicialDiagrams
