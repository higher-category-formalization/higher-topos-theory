module

public import HigherToposTheory.Chapter4.StrictEnrichedSupportedChunkCover
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.Presheaves
public import HigherToposTheory.Chapter2.SimplicialPresheafProjectiveModel
public import HigherToposTheory.Chapter3.OrdinaryNerveAttachmentComparison
public import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
public import Mathlib.CategoryTheory.Presentable.Presheaf

/-!
# The projective comparison `θ` for simplicial presheaves

[HTT Proposition 6.5.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=688), printed
p. 670, uses the categorical equivalence `θ : N(A'°) → P(N(C))` of
[HTT Proposition 4.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276). The
printed statement of 4.2.4.4 is refuted in general
([Hub erratum #3400](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400)),
and its corrected form for the whole ambient category is
`projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient`. This file specializes the
corrected form to the Kan–Quillen model structure on `SSet` and the discrete simplicial category
on `Cᵒᵖ` for an ordinary small category `C`, with the original coherent realization
`C[N(Cᵒᵖ)] → Cᵒᵖ`, and identifies its target with `P(N(C))`.

* `projectivePresheafRestriction_isCategoricalEquivalence`: the literal restriction from the
  coherent nerve of projectively bifibrant simplicial presheaves to
  `Fun(N(Cᵒᵖ), N(Kan))` is a categorical equivalence, for every projective model.
* `bifibrantObjects_top_eq`, `kanBifibrantNerveIso`: the bifibrant simplicial sets for the
  Kan–Quillen structure are the Kan complexes, so `N((SSet)°)` is the ∞-category `S` of spaces.
* `projectivePresheafTargetIso`: `Fun(N(Cᵒᵖ), N((SSet)°)) ≅ P(N(C))`.
* `projectivePresheafComparison`, `projectivePresheafComparison_categoricalEquivalence`: the
  composite `θ` for the projective structure into `P(N(C))`, a categorical equivalence.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet MonoidalClosed
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.JoyalBergner
open scoped Simplicial SimplicialSelfEnrichment

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

variable (C : Type u) [SmallCategory C]

/-- The discrete simplicial category on `Cᵒᵖ`, the index of simplicial presheaves on `C`. -/
abbrev presheafIndex : SmallSimplicialCategory.{u} := discreteSimplicialCategory (Cat.of Cᵒᵖ)

/-- The projective model structure on simplicial presheaves on `C`, as strict enriched
diagrams on `presheafIndex C` with values in Kan–Quillen `SSet`. -/
def presheafProjectiveModel : ProjectiveModel (presheafIndex C) simplicialEnrichedTensors.{u} :=
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  projectiveModel (presheafIndex C) simplicialEnrichedTensors simplicialEnrichedCotensors
    simplicialEnrichedTensors_isModelCompatible SSet.modelCategoryQuillen.I
    SSet.modelCategoryQuillen.J
    (by rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq,
      cofibrations_rlp])
    SSet.modelCategoryQuillen.fibrations_eq.symm

/-- Corrected HTT Proposition 4.2.4.4 for simplicial presheaves on an ordinary small category:
for every projective model `M`, the literal restriction along the original coherent
realization `C[N(Cᵒᵖ)] → Cᵒᵖ` from the coherent nerve of the projectively bifibrant
simplicial presheaves to `Fun(N(Cᵒᵖ), N((SSet)°))` is a categorical equivalence. -/
theorem projectivePresheafRestriction_isCategoricalEquivalence
    (M : ProjectiveModel (presheafIndex C) simplicialEnrichedTensors.{u}) :
    SimplicialMap.IsCategoricalEquivalence
      (projectiveBifibrantRestriction (presheafIndex C) simplicialEnrichedTensors.{u}
        simplicialEnrichedCotensors.{u} M (⊤ : ObjectProperty SSet.{u})
        (coherentRealizationOrdinaryAugmentation Cᵒᵖ)) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  have hJ : SSet.modelCategoryQuillen.J.rlp = fibrations SSet.{u} :=
    SSet.modelCategoryQuillen.fibrations_eq.symm
  obtain ⟨B, -, hC, hW, -⟩ := exists_bergnerModelCategory_quillenEquivalence.{u}
  let := B
  exact projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient
    (presheafIndex C) simplicialEnrichedTensors simplicialEnrichedCotensors
    simplicialEnrichedTensors_isModelCompatible M SSet.modelCategoryQuillen.I
    SSet.modelCategoryQuillen.J hI hJ hC hW _
    (coherentRealizationOrdinaryAugmentation_weakEquivalence (Cat.of Cᵒᵖ))

/-- For the Kan–Quillen structure every simplicial set is cofibrant, so the bifibrant
simplicial sets are the Kan complexes. -/
theorem bifibrantObjects_top_eq :
    bifibrantObjects (⊤ : ObjectProperty SSet.{u}) = fun X ↦ SSet.KanComplex X := by
  funext X
  apply propext
  have hc : IsCofibrant X := (SSet.modelCategoryQuillen.cofibration_iff _).2 (by infer_instance)
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨trivial, hc, h⟩⟩

/-- The coherent nerve of the bifibrant simplicial sets is the ∞-category `S` of spaces. -/
def kanBifibrantNerveIso :
    enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory ≅ spaces.{u} :=
  eqToIso ((congrArg (fun P : ObjectProperty SSet.{u} ↦ enrichedNerve P.FullSubcategory)
    bifibrantObjects_top_eq).trans (by with_unfolding_all rfl))

/-- Functor simplicial sets are functorial in isomorphisms of both arguments. -/
def functorSimplicialSetIso {K K' X X' : SSet.{u}} (i : K ≅ K') (e : X ≅ X') :
    functorSimplicialSet K X ≅ functorSimplicialSet K' X' :=
  (internalHom.mapIso i.symm.op).app X ≪≫ (ihom K').mapIso e

/-- The target of the projective comparison is `P(N(C))`, through `N(Cᵒᵖ) ≅ N(C)ᵒᵖ` and
`N((SSet)°) ≅ S`. -/
def projectivePresheafTargetIso :
    functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ))
        (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) ≅
      presheaves (nerve C) :=
  functorSimplicialSetIso (SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)) kanBifibrantNerveIso

/-- The comparison `θ` for the projective structure: restriction along `C[N(Cᵒᵖ)] → Cᵒᵖ`
followed by the identification of the target with `P(N(C))`. -/
def projectivePresheafComparison
    (M : ProjectiveModel (presheafIndex C) simplicialEnrichedTensors.{u}) :
    letI := M.model
    enrichedNerve (bifibrantDiagrams (presheafIndex C) (⊤ : ObjectProperty SSet.{u})).FullSubcategory ⟶
      presheaves (nerve C) :=
  projectiveBifibrantRestriction (presheafIndex C) simplicialEnrichedTensors.{u}
      simplicialEnrichedCotensors.{u} M (⊤ : ObjectProperty SSet.{u})
      (coherentRealizationOrdinaryAugmentation Cᵒᵖ) ≫
    (projectivePresheafTargetIso C).hom

/-- The projective comparison `θ` into `P(N(C))` is a categorical equivalence. -/
theorem projectivePresheafComparison_categoricalEquivalence
    (M : ProjectiveModel (presheafIndex C) simplicialEnrichedTensors.{u}) :
    categoricalEquivalences (projectivePresheafComparison C M) := by
  have h := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    (projectivePresheafRestriction_isCategoricalEquivalence C M)
  exact categoricalEquivalences.comp_mem _ _ h
    (categoricalEquivalences.of_isIso _)

end

end HigherToposTheory.LocalModelStructure
