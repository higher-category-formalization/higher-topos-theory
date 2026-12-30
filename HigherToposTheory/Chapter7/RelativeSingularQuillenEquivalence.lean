module

public import HigherToposTheory.Chapter1.BousfieldLocalizationDerived
public import HigherToposTheory.Chapter1.BousfieldLocalizationExistence
public import HigherToposTheory.Chapter1.QuillenAdjunctionLocalization
public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
public import HigherToposTheory.Chapter5.BifibrantCollageUniverse
public import HigherToposTheory.Chapter7.PresheafRectificationFullyFaithful
public import HigherToposTheory.Chapter7.RelativeSingularSheafification

import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.LocalEquivalenceMappingFibrations
import HigherToposTheory.Chapter1.ProperDiagramModelCategories
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter1.SimplicialTensorMate
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter7.RelativeSingularSheafificationMapping

/-!
# HTT Remark 7.1.4.5: Quillen equivalence between `Top_{/X}` and sheaf-localized simplicial presheaves

Formalization of [HTT Remark 7.1.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=721)
(April 9, 2017, printed p. 703).

For a paracompact Hausdorff space `X` and its canonical basis `B = paracompactOpens X` of open
`F_σ` subsets, we construct the left Bousfield localization `sheafLocalizedProjectiveModelCategory X`
of the projective Kan–Quillen model structure on `Bᵒᵖ ⥤ SSet.{u}` at the small set of
covering-sieve inclusions (`coveringSieveInclusions`), and prove that the original relative
realization / relative singular adjunction `|-|_X ⊣ Sing_X` is a simplicial Quillen equivalence
between this localized model structure and the model structure `spacesOverBaseModelCategory X B` on
`Over X` (HTT Proposition 7.1.2.1).

## Main results

- `projectiveKanQuillenModelCategory_combinatorial`,
  `isLeftProper_projectiveKanQuillenModelCategory`: combinatoriality and left properness of the
  projective Kan–Quillen model structure on `J ⥤ SSet.{u}`.
- `OpenBasisCover`, `CoveringSieveIndex`, `coveringSieveInclusions`,
  `sheafLocalizedProjectiveModelCategory`: the left Bousfield localization of
  `projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ` at the small family of covering-sieve
  inclusions (`HTT A.3.7.3`), retaining the original projective cofibrations
  (`sheafLocalizedProjectiveModelCategory_cofibrations`, **HTT Remark 7.1.4.5(1)**), original
  simplicial enrichment, combinatoriality, and left properness.
- `isStrictBasisSheaf_iff_isSimplicialPresheafSheaf`,
  `modelIsFibrant_sheafLocalizedProjective_iff`,
  `modelIsFibrant_sheafLocalizedProjective_iff_basisOpensCover`: the localized fibrant objects are
  precisely the projectively fibrant simplicial sheaves on `paracompactOpens X` (under both
  `IsStrictBasisSheaf X` and `IsSimplicialPresheafSheaf (basisOpensCover)`).
- `coveringSieveInclusions_le_sheafLocalizedProjective_weakEquivalences`,
  `projective_weakEquivalences_le_sheafLocalizedProjective_weakEquivalences`,
  `projectiveWeakEquivalence_of_sheafLocalized_of_fibrant`: covering-sieve inclusions and
  projective weak equivalences are localized weak equivalences, and a localized weak equivalence
  between localized fibrant objects is a projective weak equivalence.
- `sheafLocalizedProjective_weakEquivalences_eq_leftDerivedInverted`: the localized weak
  equivalences coincide with the maps inverted by the total left derived functor of `|-|_X`.
- `relativeRealization_isQuillenAdjunction_localized`,
  `relativeRealization_leftDerived_isEquivalence_localized`,
  `relativeRealization_rightDerived_isEquivalence_localized`,
  `relativeRealization_weakEquivalenceCriterion_localized`: `|-|_X ⊣ Sing_X` is a simplicial
  Quillen equivalence between the sheaf-localized projective model structure and `Over X`
  (**HTT Remark 7.1.4.5**).
- `sheafLocalizedProjective_weakEquivalence_iff_singSheaf`,
  `exists_basisPresheafSheafification`,
  `exists_projectiveBifibrantReplacement`,
  `sheafLocalizedProjective_weakEquivalence_iff_isIso_sheafification`: **HTT Remark 7.1.4.5(2)**,
  identifying the localized weak equivalences with the maps inducing equivalences in the
  `∞`-category `Shv(X)` (both via Corollary 7.1.4.4's `singSheafFunctor X` on cofibrant
  replacements and directly via any sheafification left adjoint
  `Fun(N(Bᵒᵖ), spaces) ⟶ Shv(X)` on any projective bifibrant-replacement zig-zag, which exists
  unconditionally for every morphism by `exists_projectiveBifibrantReplacement`).

## Attribution

The provider architecture (using `exists_bousfieldLocalization` at the small family of
covering-sieve inclusions, identifying localized fibrant objects via
`isLocalAtCoveringSieve_iff_of_cofibrant`, equating localized weak equivalences with
`leftDerivedInverted` via equal replete right-derived essential images without assuming
combinatoriality of `Over X`, and discharging the `Shv(X)` equivalence criterion via
`strictPresheafNerveComparison` and `singSheafFunctor`) follows the design laid out by Yonoha on
[Hub #4076](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4076)
(specifically the
[#4076 issue body](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4076)
and
[#4076#issuecomment-8031287952](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4076#issuecomment-8031287952)).
-/

public section

open CategoryTheory CategoryTheory.Functor HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open TopologicalSpace HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.RelativeSingularSheafification
open HigherToposTheory.SplitUniverseQuillen
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeSingularQuillenEquivalence

noncomputable section

/-! ### Section 1: Combinatoriality and left properness of the projective Kan–Quillen model -/

private theorem kanQuillen_trivialFibrations_eq_boundaryRlp :
    letI := kanQuillenModelCategory.{u}
    SSet.modelCategoryQuillen.I.{u}.rlp = trivialFibrations SSet.{u} := by
  let _ := kanQuillenModelCategory.{u}
  rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]

private theorem kanQuillen_fibrations_eq_hornRlp :
    letI := kanQuillenModelCategory.{u}
    SSet.modelCategoryQuillen.J.{u}.rlp = fibrations SSet.{u} :=
  SSet.modelCategoryQuillen.fibrations_eq.symm

/-- The projective Kan–Quillen model structure on `J ⥤ SSet.{u}` is locally presentable and
generated by the small free diagram families on the Kan–Quillen boundaries and horns. -/
theorem projectiveKanQuillenModelCategory_combinatorial (J : Type u) [SmallCategory J] :
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory J
    IsLocallyPresentable.{u} (J ⥤ SSet.{u}) ∧
      IsSmall.{u} (projectiveGenerators J SSet.modelCategoryQuillen.I.{u}) ∧
      IsSmall.{u} (projectiveGenerators J SSet.modelCategoryQuillen.J.{u}) ∧
      cofibrations (J ⥤ SSet.{u}) =
        weakSaturation.{u} (projectiveGenerators J SSet.modelCategoryQuillen.I.{u}) ∧
      trivialCofibrations (J ⥤ SSet.{u}) =
        weakSaturation.{u} (projectiveGenerators J SSet.modelCategoryQuillen.J.{u}) := by
  let _ := kanQuillenModelCategory.{u}
  have hcomb := KanModelStructure.combinatorial.{u}
  let _ : IsLocallyPresentable.{u} SSet.{u} := hcomb.1
  let _ : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := hcomb.2.1
  let _ : IsSmall.{u} SSet.modelCategoryQuillen.J.{u} := hcomb.2.2.1
  have hcls := projectiveDiagramModelCategory_classes (J := J) (A := SSet.{u})
    SSet.modelCategoryQuillen.I.{u} SSet.modelCategoryQuillen.J.{u}
    kanQuillen_trivialFibrations_eq_boundaryRlp kanQuillen_fibrations_eq_hornRlp
  have hgen := projectiveDiagramModelCategory_generators (J := J) (A := SSet.{u})
    SSet.modelCategoryQuillen.I.{u} SSet.modelCategoryQuillen.J.{u}
    kanQuillen_trivialFibrations_eq_boundaryRlp kanQuillen_fibrations_eq_hornRlp
  refine ⟨projectiveDiagram_isLocallyPresentable J SSet.{u}, inferInstance, inferInstance, ?_, ?_⟩
  · rw [projectiveKanQuillenModelCategory_cofibrations J, ← hcls.2.2]
    exact hgen.1
  · change (letI := projectiveKanQuillenModelCategory J;
        cofibrations (J ⥤ SSet.{u}) ⊓ weakEquivalences (J ⥤ SSet.{u})) = _
    rw [projectiveKanQuillenModelCategory_cofibrations J,
      projectiveKanQuillenModelCategory_weakEquivalences J, ← hcls.2.2, ← hcls.2.1]
    exact hgen.2

/-- The projective Kan–Quillen model structure on `J ⥤ SSet.{u}` is left proper. -/
theorem isLeftProper_projectiveKanQuillenModelCategory (J : Type u) [SmallCategory J] :
    letI := projectiveKanQuillenModelCategory J
    IsLeftProper (J ⥤ SSet.{u}) := by
  let _ := kanQuillenModelCategory.{u}
  have hcomb := KanModelStructure.combinatorial.{u}
  let _ : IsLocallyPresentable.{u} SSet.{u} := hcomb.1
  let _ : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := hcomb.2.1
  let _ : IsSmall.{u} SSet.modelCategoryQuillen.J.{u} := hcomb.2.2.1
  obtain ⟨_, M, _, _, _, _, _, _, hM⟩ :=
    exists_diagramModelStructures (J := J) (A := SSet.{u})
      SSet.modelCategoryQuillen.I.{u} SSet.modelCategoryQuillen.J.{u}
      kanQuillen_trivialFibrations_eq_boundaryRlp kanQuillen_fibrations_eq_hornRlp
  have hP : letI := projectiveKanQuillenModelCategory J
      cofibrations (J ⥤ SSet.{u}) = projectiveCofibrations J SSet.{u} ∧
        weakEquivalences (J ⥤ SSet.{u}) = diagramWeakEquivalences J SSet.{u} ∧
        fibrations (J ⥤ SSet.{u}) = projectiveFibrations J SSet.{u} :=
    ⟨projectiveKanQuillenModelCategory_cofibrations J,
      projectiveKanQuillenModelCategory_weakEquivalences J,
      projectiveKanQuillenModelCategory_fibrations J⟩
  have hprop := diagramModelStructures_proper (J := J) (A := SSet.{u})
    (projectiveKanQuillenModelCategory J) M hP ⟨hM.1, hM.2.1, hM.2.2.1⟩
  exact (hprop.1 KanModelStructure.leftProper).1

/-! ### Section 2: Covering-sieve generators and the sheaf-localized projective model structure -/

/-- Exposed open-cover predicate on a basis `B` of opens of `X`: `S ⊆ B` covers `U ∈ B` when
every point of `U` lies in some `V ∈ S`. On `B = paracompactOpens X`, this is definitionally
`paracompactCovers X`. -/
abbrev OpenBasisCover {X : TopCat.{u}} (B : Set (Opens X)) (U : B) (S : Set B) : Prop :=
  ∀ x : U.1, ∃ V ∈ S, x.1 ∈ (V.1 : Set X)

/-- Index type for all covering sieves on a basis `B` of opens of `X`. -/
abbrev CoveringSieveIndex (X : TopCat.{u}) (B : Set (Opens X)) : Type u :=
  { t : B × Set B //
    IsLowerSet t.2 ∧ (∀ V ∈ t.2, V ≤ t.1) ∧ OpenBasisCover B t.1 t.2 }

/-- The small class of covering-sieve inclusions `χ_S ⟶ yU` for `U ∈ B` and covering sieves
`S ⊆ ↓U` on `B`. -/
@[expose] def coveringSieveInclusions (X : TopCat.{u}) (B : Set (Opens X)) :
    MorphismProperty (Bᵒᵖ ⥤ SSet.{u}) :=
  MorphismProperty.ofHoms fun t : CoveringSieveIndex X B ↦
    sieveInclusion t.2.1 t.2.2.1

instance isSmall_coveringSieveInclusions (X : TopCat.{u}) (B : Set (Opens X)) :
    IsSmall.{u} (coveringSieveInclusions X B) := by
  unfold coveringSieveInclusions
  infer_instance

private theorem exists_sheafLocalizedProjectiveModelCategory
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    ∃ M : ModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}),
      modelCofibrations M =
        modelCofibrations (projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ) ∧
      modelWeakEquivalences M =
        bousfieldWeakEquivalences (A := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ)
          (simplicialPresheafSimplicialTensorCotensor (paracompactOpens X))
          (projectiveKanQuillen_isModelCompatible (paracompactOpens X))
          (coveringSieveInclusions X (paracompactOpens X)) ∧
      (∃ (I' : MorphismProperty ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})) (_ : IsSmall.{u} I'),
        modelCofibrations M = weakSaturation.{u} I') ∧
      (∃ (J' : MorphismProperty ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})) (_ : IsSmall.{u} J'),
        modelCofibrations M ⊓ modelWeakEquivalences M = weakSaturation.{u} J') ∧
      (letI := M; (simplicialPresheafSimplicialTensorCotensor (paracompactOpens X)).IsModelCompatible) ∧
      (letI := M; IsLeftProper ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})) ∧
      ∀ Z : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u},
        modelIsFibrant M Z ↔
          modelIsFibrant (projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ) Z ∧
            bousfieldLocalObjects (A := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ)
              (simplicialPresheafSimplicialTensorCotensor (paracompactOpens X))
              (projectiveKanQuillen_isModelCompatible (paracompactOpens X))
              (coveringSieveInclusions X (paracompactOpens X))
              ((modelWeakEquivalences (projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ)).Q.obj Z) := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := kanQuillenModelCategory.{u}
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  obtain ⟨hLP, hI_small, hJ_small, hI, hJ⟩ :=
    projectiveKanQuillenModelCategory_combinatorial (paracompactOpens X)ᵒᵖ
  exact exists_bousfieldLocalization
    (simplicialPresheafSimplicialTensorCotensor (paracompactOpens X))
    (projectiveKanQuillen_isModelCompatible (paracompactOpens X))
    (isLeftProper_projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ)
    (projectiveGenerators (paracompactOpens X)ᵒᵖ SSet.modelCategoryQuillen.I.{u})
    (projectiveGenerators (paracompactOpens X)ᵒᵖ SSet.modelCategoryQuillen.J.{u})
    hI hJ (coveringSieveInclusions X (paracompactOpens X))

/-- **HTT Remark 7.1.4.5 (localized projective model structure)**: the left Bousfield localization
of the projective Kan–Quillen model structure on `(paracompactOpens X)ᵒᵖ ⥤ SSet.{u}` at the
covering-sieve inclusions. -/
@[instance_reducible]
def sheafLocalizedProjectiveModelCategory (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    ModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) :=
  Classical.choose (exists_sheafLocalizedProjectiveModelCategory X)

/-- **HTT Remark 7.1.4.5(1)**: a map in `(paracompactOpens X)ᵒᵖ ⥤ SSet.{u}` is a cofibration in
the sheaf-localized model structure if and only if it is a projective cofibration. -/
theorem sheafLocalizedProjectiveModelCategory_cofibrations
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    modelCofibrations (sheafLocalizedProjectiveModelCategory X) =
      modelCofibrations (projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ) :=
  (Classical.choose_spec (exists_sheafLocalizedProjectiveModelCategory X)).1

/-- The weak equivalences of `sheafLocalizedProjectiveModelCategory X` are the Bousfield local
equivalences with respect to the covering-sieve inclusions. -/
theorem sheafLocalizedProjectiveModelCategory_weakEquivalences
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) =
      bousfieldWeakEquivalences (A := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ)
        (simplicialPresheafSimplicialTensorCotensor (paracompactOpens X))
        (projectiveKanQuillen_isModelCompatible (paracompactOpens X))
        (coveringSieveInclusions X (paracompactOpens X)) :=
  (Classical.choose_spec (exists_sheafLocalizedProjectiveModelCategory X)).2.1

/-- `sheafLocalizedProjectiveModelCategory X` is combinatorial. -/
theorem sheafLocalizedProjectiveModelCategory_combinatorial
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    IsLocallyPresentable.{u} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) ∧
      (∃ (I' : MorphismProperty ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})) (_ : IsSmall.{u} I'),
        modelCofibrations (sheafLocalizedProjectiveModelCategory X) = weakSaturation.{u} I') ∧
      (∃ (J' : MorphismProperty ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})) (_ : IsSmall.{u} J'),
        modelCofibrations (sheafLocalizedProjectiveModelCategory X) ⊓
          modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) = weakSaturation.{u} J') :=
  ⟨(projectiveKanQuillenModelCategory_combinatorial (paracompactOpens X)ᵒᵖ).1,
    (Classical.choose_spec (exists_sheafLocalizedProjectiveModelCategory X)).2.2.1,
    (Classical.choose_spec (exists_sheafLocalizedProjectiveModelCategory X)).2.2.2.1⟩

/-- `sheafLocalizedProjectiveModelCategory X` is a simplicial model structure for the original
enrichment, tensors, and cotensors. -/
theorem sheafLocalizedProjectiveModelCategory_isModelCompatible
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := sheafLocalizedProjectiveModelCategory X
    (simplicialPresheafSimplicialTensorCotensor (paracompactOpens X)).IsModelCompatible :=
  (Classical.choose_spec (exists_sheafLocalizedProjectiveModelCategory X)).2.2.2.2.1

/-- `sheafLocalizedProjectiveModelCategory X` is left proper. -/
theorem sheafLocalizedProjectiveModelCategory_isLeftProper
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    letI := sheafLocalizedProjectiveModelCategory X
    IsLeftProper ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) :=
  (Classical.choose_spec (exists_sheafLocalizedProjectiveModelCategory X)).2.2.2.2.2.1

/-- Package `sheafLocalizedProjectiveModelCategory X` as a `LeftBousfieldLocalization` of
`projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ`. -/
def sheafLocalizedProjective_leftBousfieldLocalization
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    LeftBousfieldLocalization ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) :=
  letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  { model := sheafLocalizedProjectiveModelCategory X
    cofibrations_eq := sheafLocalizedProjectiveModelCategory_cofibrations X
    weakEquivalences_le := by
      rw [sheafLocalizedProjectiveModelCategory_weakEquivalences X]
      exact weakEquivalences_le_bousfieldWeakEquivalences
        (simplicialPresheafSimplicialTensorCotensor (paracompactOpens X))
        (projectiveKanQuillen_isModelCompatible (paracompactOpens X))
        (coveringSieveInclusions X (paracompactOpens X)) }

/-! ### Section 3: Localized fibrant objects are projectively fibrant simplicial sheaves -/

/-- In `simplicialPresheafEnrichedOrdinaryCategory B`, enriched precomposition agrees literally
with `simplicialPresheafMappingPrecomp`. -/
private theorem eHomWhiskerRight_eq_simplicialPresheafMappingPrecomp
    {B : Type u} [Preorder B] {P Q : Bᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) (Z : Bᵒᵖ ⥤ SSet.{u}) :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    eHomWhiskerRight SSet.{u} f Z = simplicialPresheafMappingPrecomp Z f := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  ext ⟨n⟩ a
  rfl

/-- For a projectively fibrant presheaf `Z` on a finite-intersection basis `B`, derived mapping
locality at `coveringSieveInclusions X B` is literally `IsSimplicialPresheafSheaf (OpenBasisCover B) Z`
(which for `B = paracompactOpens X` is definitionally `IsStrictBasisSheaf X Z`). -/
theorem isFibrantMappingLocal_coveringSieveInclusions_iff
    {X : TopCat.{u}} {B : Set (Opens X)}
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (Z : Bᵒᵖ ⥤ SSet.{u})
    [hZ : letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsFibrant Z] :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    IsFibrantMappingLocal
      (simplicialPresheafSimplicialTensorCotensor B)
      (projectiveKanQuillen_isModelCompatible B)
      (bousfieldGenerators (coveringSieveInclusions X B)) Z ↔
      IsSimplicialPresheafSheaf (OpenBasisCover B) Z := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  let _ := projectiveKanQuillenModelCategory Bᵒᵖ
  let _ : SemilatticeInf B := basisOpensSemilatticeInf hInter
  let T := simplicialPresheafSimplicialTensorCotensor B
  let hT := projectiveKanQuillen_isModelCompatible B
  rw [isFibrantMappingLocal_bousfieldGenerators_iff T hT (coveringSieveInclusions X B) Z]
  constructor
  · intro h U S hS hU hcov
    have hmem : coveringSieveInclusions X B (sieveInclusion hS hU) :=
      MorphismProperty.ofHoms.mk (⟨(U, S), hS, hU, hcov⟩ : CoveringSieveIndex X B)
    have hiso : IsIso ((derivedMappingInto T hT Z).map
        ((MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))).map (sieveInclusion hS hU)).op) :=
      h (sieveInclusion hS hU) hmem
    intro R r hR hr
    let _ : IsCofibrant R := hR
    let _ : IsCofibrant (representableSimplicialPresheaf U) :=
      isProjectivelyCofibrant_representableSimplicialPresheaf U
    have hrWeq : WeakEquivalence r := ((mem_trivialFibrations_iff r).1 hr).2
    have hQrIso : IsIso ((MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))).map r) :=
      Localization.inverts _ _ r (mem_weakEquivalences r)
    have hcompIso : IsIso ((derivedMappingInto T hT Z).map
        ((MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))).map
          (r ≫ sieveInclusion hS hU)).op) := by
      rw [Functor.map_comp, op_comp, Functor.map_comp]
      infer_instance
    rw [← eHomWhiskerRight_eq_simplicialPresheafMappingPrecomp]
    exact (isIso_derivedMappingInto_map_iff T hT Z (r ≫ sieveInclusion hS hU)).1 hcompIso
  · intro hSheaf P Q i hi
    rcases hi with ⟨⟨⟨U, S⟩, hS, hU, hcov⟩⟩
    let d := factorizationData (cofibrations (Bᵒᵖ ⥤ SSet.{u}))
      (trivialFibrations (Bᵒᵖ ⥤ SSet.{u})) (initial.to (sieveSimplicialPresheaf S hS))
    let _ : IsCofibrant d.Z :=
      (isCofibrant_iff_of_isInitial d.i initialIsInitial).2 ((cofibration_iff _).2 d.hi)
    let _ : IsCofibrant (representableSimplicialPresheaf U) :=
      isProjectivelyCofibrant_representableSimplicialPresheaf U
    have hpWeq : WeakEquivalence d.p := ((mem_trivialFibrations_iff d.p).1 d.hp).2
    have hQpIso : IsIso ((MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))).map d.p) :=
      Localization.inverts _ _ d.p (mem_weakEquivalences d.p)
    have hweq : simplicialGeometricWeakEquivalences
        (simplicialPresheafMappingPrecomp Z (d.p ≫ sieveInclusion hS hU)) :=
      hSheaf U S hS hU hcov d.Z d.p inferInstance d.hp
    rw [← eHomWhiskerRight_eq_simplicialPresheafMappingPrecomp] at hweq
    have hcompIso : IsIso ((derivedMappingInto T hT Z).map
        ((MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))).map
          (d.p ≫ sieveInclusion hS hU)).op) :=
      (isIso_derivedMappingInto_map_iff T hT Z (d.p ≫ sieveInclusion hS hU)).2 hweq
    rw [Functor.map_comp, op_comp, Functor.map_comp] at hcompIso
    exact (isIso_comp_right_iff _ ((derivedMappingInto T hT Z).map
      ((MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))).map d.p).op)).1 hcompIso

/-- For any projectively bifibrant presheaf `Z` on `paracompactOpens X`, the two public sheaf
predicates `IsStrictBasisSheaf X Z` (over `paracompactCovers X`) and
`IsSimplicialPresheafSheaf (basisOpensCover) Z` agree. -/
private theorem isStrictBasisSheaf_iff_isSimplicialPresheafSheaf_of_bifibrant
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]
    (Z : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    [hZc : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant Z]
    [hZf : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsFibrant Z] :
    IsStrictBasisSheaf X Z ↔
      IsSimplicialPresheafSheaf (basisOpensCover (B := paracompactOpens X)) Z := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := kanQuillenModelCategory.{u}
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let _ : SemilatticeInf (paracompactOpens X) :=
    basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  have hZkan : ∀ V, (Z.obj V).KanComplex := (isProjectivelyFibrant_iff_kanValues Z).1 hZf
  let η : Z ⟶ relativeSingularBasisPresheaf (paracompactOpens X) (RelativeRealization.obj Z) :=
    (relativeRealizationAdjunction X (paracompactOpens X)).unit.app Z
  have hSingKan : ∀ V, ((relativeSingularBasisPresheaf (paracompactOpens X)
      (RelativeRealization.obj Z)).obj V).KanComplex :=
    fun V ↦ relativeSingularSet_kanComplex (RelativeRealization.obj Z) V.unop.1
  constructor
  · intro hStrict
    have hη := relativeSheafUnitWeakEquivalence X Z inferInstance inferInstance hStrict
    have hSingSheaf : IsSimplicialPresheafSheaf (basisOpensCover (B := paracompactOpens X))
        (relativeSingularBasisPresheaf (paracompactOpens X) (RelativeRealization.obj Z)) :=
      isSimplicialPresheafSheaf_relativeSingular
        (isTopologicalBasis_paracompactOpens X) (intersection_mem_paracompactOpens X)
        (fun W ↦ paracompactSpace_of_mem_paracompactOpenBasis W.2) (RelativeRealization.obj Z)
    have hSingHom : IsHomotopySheaf (basisOpensCover (B := paracompactOpens X))
        (relativeSingularBasisPresheaf (paracompactOpens X) (RelativeRealization.obj Z)) :=
      (isHomotopySheaf_iff_of_kanValues _ _ hSingKan).2 hSingSheaf
    have hZHom : IsHomotopySheaf (basisOpensCover (B := paracompactOpens X)) Z :=
      (isHomotopySheaf_iff_of_weakEquivalence _ η hη).2 hSingHom
    exact (isHomotopySheaf_iff_of_kanValues _ Z hZkan).1 hZHom
  · intro hSheaf
    have hZHom : IsHomotopySheaf (basisOpensCover (B := paracompactOpens X)) Z :=
      (isHomotopySheaf_iff_of_kanValues _ Z hZkan).2 hSheaf
    have hηWeq : WeakEquivalence η :=
      isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf_paracompactOpens Z hZHom
    have hη : ∀ V, simplicialGeometricWeakEquivalences (η.app V) := by
      have hw := (weakEquivalence_iff η).1 hηWeq
      rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hw
      exact hw
    have hSingStrict : IsStrictBasisSheaf X
        (relativeSingularBasisPresheaf (paracompactOpens X) (RelativeRealization.obj Z)) :=
      (isStrictBasisSheaf_iff_isBasisSheaf X _ hSingKan).2
        (isBasisSheaf_relativeSingularBasisDiagram (RelativeRealization.obj Z))
    exact (isStrictBasisSheaf_iff_of_weakEquiv X hZkan hSingKan η hη).2 hSingStrict

/-- For any projectively fibrant presheaf `Z` on `paracompactOpens X`, `IsStrictBasisSheaf X Z`
agrees with `IsSimplicialPresheafSheaf (basisOpensCover) Z`. -/
theorem isStrictBasisSheaf_iff_isSimplicialPresheafSheaf
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]
    (Z : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    [hZf : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsFibrant Z] :
    IsStrictBasisSheaf X Z ↔
      IsSimplicialPresheafSheaf (basisOpensCover (B := paracompactOpens X)) Z := by
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let _ : SemilatticeInf (paracompactOpens X) :=
    basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  let Z' := CofibrantObject.HoCat.resolutionObj Z
  let qZ : Z' ⟶ Z := CofibrantObject.HoCat.pResolutionObj Z
  let _ : IsFibrant Z' := isFibrant_of_fibration qZ
  have hZkan : ∀ V, (Z.obj V).KanComplex := (isProjectivelyFibrant_iff_kanValues Z).1 hZf
  have hZ'kan : ∀ V, (Z'.obj V).KanComplex := (isProjectivelyFibrant_iff_kanValues Z').1 inferInstance
  have hqZ : ∀ V, simplicialGeometricWeakEquivalences (qZ.app V) := by
    have hw := mem_weakEquivalences qZ
    rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hw
    exact hw
  calc IsStrictBasisSheaf X Z
      ↔ IsStrictBasisSheaf X Z' :=
        (isStrictBasisSheaf_iff_of_weakEquiv X hZ'kan hZkan qZ hqZ).symm
    _ ↔ IsSimplicialPresheafSheaf (basisOpensCover (B := paracompactOpens X)) Z' :=
        isStrictBasisSheaf_iff_isSimplicialPresheafSheaf_of_bifibrant X Z'
    _ ↔ IsHomotopySheaf (basisOpensCover (B := paracompactOpens X)) Z' :=
        (isHomotopySheaf_iff_of_kanValues _ Z' hZ'kan).symm
    _ ↔ IsHomotopySheaf (basisOpensCover (B := paracompactOpens X)) Z :=
        isHomotopySheaf_iff_of_weakEquivalence _ qZ hqZ
    _ ↔ IsSimplicialPresheafSheaf (basisOpensCover (B := paracompactOpens X)) Z :=
        isHomotopySheaf_iff_of_kanValues _ Z hZkan

/-- An object of `(paracompactOpens X)ᵒᵖ ⥤ SSet.{u}` is fibrant in the sheaf-localized projective
model structure if and only if it is projectively fibrant and a strict simplicial basis sheaf
(`IsStrictBasisSheaf X Z`). -/
theorem modelIsFibrant_sheafLocalizedProjective_iff
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]
    (Z : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) :
    modelIsFibrant (sheafLocalizedProjectiveModelCategory X) Z ↔
      modelIsFibrant (projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ) Z ∧
        IsStrictBasisSheaf X Z := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  rw [(Classical.choose_spec (exists_sheafLocalizedProjectiveModelCategory X)).2.2.2.2.2.2 Z]
  refine and_congr_right fun hZ ↦ ?_
  let _ : IsFibrant Z := hZ
  have hbo := bousfieldLocalObjects_obj_iff
    (simplicialPresheafSimplicialTensorCotensor (paracompactOpens X))
    (projectiveKanQuillen_isModelCompatible (paracompactOpens X))
    (coveringSieveInclusions X (paracompactOpens X)) Z
  exact hbo.trans (isFibrantMappingLocal_coveringSieveInclusions_iff
    (intersection_mem_paracompactOpens X) Z)

/-- Equivalent formulation of `modelIsFibrant_sheafLocalizedProjective_iff` in terms of
`IsSimplicialPresheafSheaf (basisOpensCover)`. -/
theorem modelIsFibrant_sheafLocalizedProjective_iff_basisOpensCover
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]
    (Z : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) :
    modelIsFibrant (sheafLocalizedProjectiveModelCategory X) Z ↔
      modelIsFibrant (projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ) Z ∧
        IsSimplicialPresheafSheaf (basisOpensCover (B := paracompactOpens X)) Z := by
  rw [modelIsFibrant_sheafLocalizedProjective_iff X Z]
  refine and_congr_right fun hZ ↦ ?_
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let _ : IsFibrant Z := hZ
  exact isStrictBasisSheaf_iff_isSimplicialPresheafSheaf X Z

/-- Every covering-sieve inclusion on `paracompactOpens X` is a weak equivalence in
`sheafLocalizedProjectiveModelCategory X`. -/
theorem coveringSieveInclusions_le_sheafLocalizedProjective_weakEquivalences
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    coveringSieveInclusions X (paracompactOpens X) ≤
      modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  rw [sheafLocalizedProjectiveModelCategory_weakEquivalences X]
  exact le_bousfieldWeakEquivalences
    (simplicialPresheafSimplicialTensorCotensor (paracompactOpens X))
    (projectiveKanQuillen_isModelCompatible (paracompactOpens X))
    (coveringSieveInclusions X (paracompactOpens X))

/-- Every projective weak equivalence is a weak equivalence in
`sheafLocalizedProjectiveModelCategory X`. -/
theorem projective_weakEquivalences_le_sheafLocalizedProjective_weakEquivalences
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    modelWeakEquivalences (projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ) ≤
      modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) := by
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  exact (sheafLocalizedProjective_leftBousfieldLocalization X).weakEquivalences_le

/-- A localized weak equivalence between localized fibrant simplicial presheaves is a projective
weak equivalence. -/
theorem projectiveWeakEquivalence_of_sheafLocalized_of_fibrant
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]
    {F G : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G)
    (hF : modelIsFibrant (sheafLocalizedProjectiveModelCategory X) F)
    (hG : modelIsFibrant (sheafLocalizedProjectiveModelCategory X) G)
    (hf : modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) f) :
    modelWeakEquivalences (projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ) f := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  obtain ⟨hFfib, hFsheaf⟩ := (modelIsFibrant_sheafLocalizedProjective_iff X F).1 hF
  obtain ⟨hGfib, hGsheaf⟩ := (modelIsFibrant_sheafLocalizedProjective_iff X G).1 hG
  let _ : IsFibrant F := hFfib
  let _ : IsFibrant G := hGfib
  have hFloc := (isFibrantMappingLocal_coveringSieveInclusions_iff
    (intersection_mem_paracompactOpens X) F).2 hFsheaf
  have hGloc := (isFibrantMappingLocal_coveringSieveInclusions_iff
    (intersection_mem_paracompactOpens X) G).2 hGsheaf
  rw [sheafLocalizedProjectiveModelCategory_weakEquivalences X] at hf
  exact (weakEquivalence_iff f).1 (weakEquivalence_of_bousfieldWeakEquivalences
    (simplicialPresheafSimplicialTensorCotensor (paracompactOpens X))
    (projectiveKanQuillen_isModelCompatible (paracompactOpens X))
    (coveringSieveInclusions X (paracompactOpens X))
    (isLeftProper_projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ)
    hFloc hGloc f hf)

/-! ### Section 4: Weak-equivalence identification and Quillen equivalence (`|-|_X ⊣ Sing_X`) -/

private theorem isIso_iff_bijective_precomp {C : Type*} [Category C] {A B : C} (f : A ⟶ B) :
    IsIso f ↔ ∀ Z : C, Function.Bijective (fun g : B ⟶ Z ↦ f ≫ g) := by
  constructor
  · intro _ Z
    exact ⟨fun g₁ g₂ h ↦ (cancel_epi f).1 h, fun h ↦ ⟨inv f ≫ h, by simp⟩⟩
  · intro h
    obtain ⟨g, hg⟩ := (h A).2 (𝟙 A)
    change f ≫ g = 𝟙 A at hg
    have hgf : g ≫ f = 𝟙 B := (h B).1 (by
      change f ≫ (g ≫ f) = f ≫ 𝟙 B
      rw [← Category.assoc, hg, Category.id_comp, Category.comp_id])
    exact ⟨⟨g, hg, hgf⟩⟩

private theorem bijective_precomp_adjunction_iff
    {C : Type*} [Category C] {D : Type*} [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {A B : C} (f : A ⟶ B) :
    (∀ Z : D, Function.Bijective (fun g : L.obj B ⟶ Z ↦ L.map f ≫ g)) ↔
      (∀ Y : C, R.essImage Y → Function.Bijective (fun g : B ⟶ Y ↦ f ≫ g)) := by
  constructor
  · intro h Y ⟨Z, ⟨e⟩⟩
    let postE : (B ⟶ R.obj Z) ≃ (B ⟶ Y) :=
      { toFun := fun k ↦ k ≫ e.hom
        invFun := fun k ↦ k ≫ e.inv
        left_inv := fun k ↦ by simp [Category.assoc]
        right_inv := fun k ↦ by simp [Category.assoc] }
    let postE' : (A ⟶ R.obj Z) ≃ (A ⟶ Y) :=
      { toFun := fun k ↦ k ≫ e.hom
        invFun := fun k ↦ k ≫ e.inv
        left_inv := fun k ↦ by simp [Category.assoc]
        right_inv := fun k ↦ by simp [Category.assoc] }
    have hfac : (fun g : B ⟶ Y ↦ f ≫ g) =
        postE' ∘ (adj.homEquiv A Z) ∘
          (fun g : L.obj B ⟶ Z ↦ L.map f ≫ g) ∘
          (adj.homEquiv B Z).symm ∘ postE.symm := by
      funext g
      dsimp only [Function.comp_apply, postE, postE', Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply, Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hfac]
    exact postE'.bijective.comp ((adj.homEquiv A Z).bijective.comp
      ((h Z).comp ((adj.homEquiv B Z).symm.bijective.comp postE.symm.bijective)))
  · intro h Z
    have hRZ := h (R.obj Z) (R.obj_mem_essImage Z)
    have hfac : (fun g : L.obj B ⟶ Z ↦ L.map f ≫ g) =
        (adj.homEquiv A Z).symm ∘
          (fun g : B ⟶ R.obj Z ↦ f ≫ g) ∘
          (adj.homEquiv B Z) := by
      funext g
      dsimp only [Function.comp_apply]
      exact (congrArg (L.map f ≫ ·) ((adj.homEquiv B Z).symm_apply_apply g).symm).trans
        (adj.homEquiv_naturality_left_symm f ((adj.homEquiv B Z) g)).symm
    rw [hfac]
    exact (adj.homEquiv A Z).symm.bijective.comp (hRZ.comp (adj.homEquiv B Z).bijective)

private theorem essImage_rightDerivedIdentity_eq_essImage_rightDerived_relativeRealization
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]
    (Y : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
      (weakEquivalences ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).Localization) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    (sheafLocalizedProjective_leftBousfieldLocalization X).rightDerivedIdentity.essImage Y ↔
      (relativeRealization_isQuillenAdjunction X (paracompactOpens X)).rightDerived.essImage Y := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := kanQuillenModelCategory.{u}
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let _ : SemilatticeInf (paracompactOpens X) :=
    basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  let Q₀ := (weakEquivalences ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).Q
  let hQ := relativeRealization_isQuillenAdjunction X (paracompactOpens X)
  let loc := sheafLocalizedProjective_leftBousfieldLocalization X
  rw [loc.rightDerivedIdentity_essImage_iff]
  constructor
  · rintro ⟨Z, hZloc, ⟨e⟩⟩
    obtain ⟨hZfib, hZsheaf⟩ := (modelIsFibrant_sheafLocalizedProjective_iff_basisOpensCover X Z).1 hZloc
    have hZhom : IsHomotopySheaf (basisOpensCover (B := paracompactOpens X)) Z :=
      (isHomotopySheaf_iff_of_kanValues _ Z
        ((isProjectivelyFibrant_iff_kanValues Z).1 hZfib)).2 hZsheaf
    obtain ⟨W, ⟨eW⟩⟩ := (mem_essImage_rightDerived_iff_isHomotopySheaf
      (isTopologicalBasis_paracompactOpens X) (intersection_mem_paracompactOpens X)
      empty_mem_paracompactOpenBasis
      (fun W ↦ paracompactSpace_of_mem_paracompactOpenBasis W.2) Z).2 hZhom
    exact ⟨W, ⟨eW ≪≫ e⟩⟩
  · rintro ⟨W, ⟨eW⟩⟩
    let F := Q₀.objPreimage Y
    let eF : Q₀.obj F ≅ Y := Q₀.objObjPreimageIso Y
    have hMemF : hQ.rightDerived.essImage (Q₀.obj F) := ⟨W, ⟨eW ≪≫ eF.symm⟩⟩
    have hFhom : IsHomotopySheaf (basisOpensCover (B := paracompactOpens X)) F :=
      (mem_essImage_rightDerived_iff_isHomotopySheaf
        (isTopologicalBasis_paracompactOpens X) (intersection_mem_paracompactOpens X)
        empty_mem_paracompactOpenBasis
        (fun W ↦ paracompactSpace_of_mem_paracompactOpenBasis W.2) F).1 hMemF
    let Z := FibrantObject.HoCat.resolutionObj F
    let i : F ⟶ Z := FibrantObject.HoCat.iResolutionObj F
    have hiIso : IsIso (Q₀.map i) := Localization.inverts Q₀ _ i (mem_weakEquivalences i)
    have hZhom : IsHomotopySheaf (basisOpensCover (B := paracompactOpens X)) Z :=
      (isHomotopySheaf_iff_of_localizationIso _ (asIso (Q₀.map i))).1 hFhom
    have hZsheaf : IsSimplicialPresheafSheaf (basisOpensCover (B := paracompactOpens X)) Z :=
      (isHomotopySheaf_iff_of_kanValues _ Z
        ((isProjectivelyFibrant_iff_kanValues Z).1 inferInstance)).1 hZhom
    have hZloc : modelIsFibrant (sheafLocalizedProjectiveModelCategory X) Z :=
      (modelIsFibrant_sheafLocalizedProjective_iff_basisOpensCover X Z).2 ⟨inferInstance, hZsheaf⟩
    exact ⟨Z, hZloc, ⟨(asIso (Q₀.map i)).symm ≪≫ eF⟩⟩

/-- The weak equivalences of `sheafLocalizedProjectiveModelCategory X` coincide with the maps
inverted by the total left derived functor of `|-|_X`. -/
theorem sheafLocalizedProjective_weakEquivalences_eq_leftDerivedInverted
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) =
      (relativeRealization_isQuillenAdjunction X (paracompactOpens X)).leftDerivedInverted := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let Q₀ := (weakEquivalences ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).Q
  let hQ := relativeRealization_isQuillenAdjunction X (paracompactOpens X)
  let loc := sheafLocalizedProjective_leftBousfieldLocalization X
  ext F F' f
  change modelWeakEquivalences loc.model f ↔ IsIso (hQ.leftDerived.map (Q₀.map f))
  have hLocIso : modelWeakEquivalences loc.model f ↔
      IsIso (loc.leftDerivedIdentity.map (Q₀.map f)) := by
    have hnat : loc.leftDerivedIdentity.map (Q₀.map f) ≫ loc.leftDerivedIdentityIso.hom.app F' =
        loc.leftDerivedIdentityIso.hom.app F ≫ loc.toLocal.map f :=
      loc.leftDerivedIdentityIso.hom.naturality f
    have h1 : IsIso (loc.leftDerivedIdentity.map (Q₀.map f)) ↔ IsIso (loc.toLocal.map f) := by
      rw [← isIso_comp_right_iff _ (loc.leftDerivedIdentityIso.hom.app F'), hnat,
        isIso_comp_left_iff]
    let _ := loc.model
    exact (weakEquivalence_iff f).symm.trans ((weakEquivalence_iff_localization_isIso f).trans h1.symm)
  rw [hLocIso, isIso_iff_bijective_precomp, isIso_iff_bijective_precomp,
    bijective_precomp_adjunction_iff loc.derivedIdentityAdjunction,
    bijective_precomp_adjunction_iff hQ.derivedAdjunction]
  exact forall_congr' fun Y ↦ imp_congr
    (essImage_rightDerivedIdentity_eq_essImage_rightDerived_relativeRealization X Y) Iff.rfl

/-- **HTT Remark 7.1.4.5 (Quillen adjunction)**: the original relative realization / relative
singular adjunction `|-|_X ⊣ Sing_X` is a Quillen adjunction from the sheaf-localized projective
model structure on `(paracompactOpens X)ᵒᵖ ⥤ SSet.{u}` to `Over X` with the model structure of
Proposition 7.1.2.1. Together with `sheafLocalizedProjectiveModelCategory_isModelCompatible`,
`spacesOverBase_isModelCompatible`, and `relativeRealization_isIso_enrichedAdjunctionHom`, it is
a simplicial Quillen adjunction. -/
theorem relativeRealization_isQuillenAdjunction_localized
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    @IsQuillenAdjunction _ _ _ _
      (sheafLocalizedProjectiveModelCategory X)
      (spacesOverBaseModelCategory X (paracompactOpens X))
      (relativeRealizationFunctor X (paracompactOpens X))
      (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X)))
      (relativeRealizationAdjunction X (paracompactOpens X)) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  exact (relativeRealization_isQuillenAdjunction X (paracompactOpens X)).of_le_leftDerivedInverted
    (sheafLocalizedProjective_leftBousfieldLocalization X)
    (isLeftProper_projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ)
    (sheafLocalizedProjective_weakEquivalences_eq_leftDerivedInverted X).le

/-- **HTT Remark 7.1.4.5 (Quillen equivalence — left derived functor)**: the total left derived
functor of `|-|_X` from the sheaf-localized projective model structure to `Over X` is an
equivalence of homotopy categories. -/
theorem relativeRealization_leftDerived_isEquivalence_localized
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    (@IsQuillenAdjunction.leftDerived _ _ _ _
      (sheafLocalizedProjectiveModelCategory X)
      (spacesOverBaseModelCategory X (paracompactOpens X))
      (relativeRealizationFunctor X (paracompactOpens X))
      (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X)))
      (relativeRealizationAdjunction X (paracompactOpens X))
      (relativeRealization_isQuillenAdjunction_localized X)).IsEquivalence := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := kanQuillenModelCategory.{u}
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let hFF := fullyFaithful_rightDerived_relativeRealization
    (isTopologicalBasis_paracompactOpens X) (intersection_mem_paracompactOpens X)
    empty_mem_paracompactOpenBasis (fun W ↦ paracompactSpace_of_mem_paracompactOpenBasis W.2)
  have _ : (relativeRealization_isQuillenAdjunction X (paracompactOpens X)).rightDerived.Full :=
    hFF.full
  have _ : (relativeRealization_isQuillenAdjunction X (paracompactOpens X)).rightDerived.Faithful :=
    hFF.faithful
  exact (relativeRealization_isQuillenAdjunction X
      (paracompactOpens X)).isEquivalence_leftDerived_of_eq_leftDerivedInverted
    (sheafLocalizedProjective_leftBousfieldLocalization X)
    (sheafLocalizedProjective_weakEquivalences_eq_leftDerivedInverted X)
    (relativeRealization_isQuillenAdjunction_localized X)

/-- **HTT Remark 7.1.4.5 (Quillen equivalence — right derived functor)**: the total right derived
functor of `Sing_X` into the sheaf-localized projective model structure is an equivalence of
homotopy categories. -/
theorem relativeRealization_rightDerived_isEquivalence_localized
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    (@IsQuillenAdjunction.rightDerived _ _ _ _
      (sheafLocalizedProjectiveModelCategory X)
      (spacesOverBaseModelCategory X (paracompactOpens X))
      (relativeRealizationFunctor X (paracompactOpens X))
      (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X)))
      (relativeRealizationAdjunction X (paracompactOpens X))
      (relativeRealization_isQuillenAdjunction_localized X)).IsEquivalence := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  exact (@IsQuillenAdjunction.left_isEquivalence_iff_right _ _ _ _
    (sheafLocalizedProjectiveModelCategory X)
    (spacesOverBaseModelCategory X (paracompactOpens X))
    (relativeRealizationFunctor X (paracompactOpens X))
    (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X)))
    (relativeRealizationAdjunction X (paracompactOpens X))
    (relativeRealization_isQuillenAdjunction_localized X)).1
    (relativeRealization_leftDerived_isEquivalence_localized X)

/-- **HTT Remark 7.1.4.5 (point-set Quillen equivalence criterion)**: for every projectively
cofibrant simplicial presheaf `F` on `paracompactOpens X` and every space `Y : Over X`, a map
`f : F ⟶ Sing_X(Y)` is a localized weak equivalence if and only if its adjoint `|F|_X ⟶ Y` is a
weak equivalence in `Over X` (Proposition 7.1.2.1). -/
theorem relativeRealization_weakEquivalenceCriterion_localized
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    @IsQuillenAdjunction.WeakEquivalenceCriterion _ _ _ _
      (sheafLocalizedProjectiveModelCategory X)
      (spacesOverBaseModelCategory X (paracompactOpens X))
      (relativeRealizationFunctor X (paracompactOpens X))
      (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X)))
      (relativeRealizationAdjunction X (paracompactOpens X))
      (relativeRealization_isQuillenAdjunction_localized X) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  exact (@IsQuillenAdjunction.left_isEquivalence_iff_criterion _ _ _ _
    (sheafLocalizedProjectiveModelCategory X)
    (spacesOverBaseModelCategory X (paracompactOpens X))
    (relativeRealizationFunctor X (paracompactOpens X))
    (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X)))
    (relativeRealizationAdjunction X (paracompactOpens X))
    (relativeRealization_isQuillenAdjunction_localized X)).1
    (relativeRealization_leftDerived_isEquivalence_localized X)

/-! ### Section 5: Characterization of localized weak equivalences in `Shv(X)` (HTT 7.1.4.5(2)) -/

section SimplicialNerveBridge

set_option backward.isDefEq.respectTransparency false

variable {A : Type (u + 1)} [Category.{u} A] [EnrichedOrdinaryCategory SSet.{u} A]
  [ModelCategory A]

/-- Turn a morphism `f : p.val ⟶ q.val` between bifibrant objects of `A` into a morphism in
`ForgetEnrichment SSet.{u} (BifibrantCategory A)`. -/
@[expose] def bifibrantForgetHom
    {p q : letI := forgetEnrichmentModelCategory A; BifibrantCategory A}
    (f : p.val ⟶ q.val) :
    letI := forgetEnrichmentModelCategory A
    ForgetEnrichment.of SSet.{u} p ⟶ ForgetEnrichment.of SSet.{u} q :=
  letI := forgetEnrichmentModelCategory A
  ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} f)

private theorem bifibrantForgetHom_comp
    {p q r : letI := forgetEnrichmentModelCategory A; BifibrantCategory A}
    (f : p.val ⟶ q.val) (g : q.val ⟶ r.val) :
    letI := forgetEnrichmentModelCategory A
    bifibrantForgetHom f ≫ bifibrantForgetHom g = bifibrantForgetHom (f ≫ g) := by
  let _ := forgetEnrichmentModelCategory A
  change ForgetEnrichment.homOf SSet.{u} _ = ForgetEnrichment.homOf SSet.{u} _
  congr 1
  exact (eHomEquiv_comp SSet.{u} f g).symm

private theorem bifibrantForgetHom_id
    (p : letI := forgetEnrichmentModelCategory A; BifibrantCategory A) :
    letI := forgetEnrichmentModelCategory A
    bifibrantForgetHom (𝟙 p.val) = 𝟙 (ForgetEnrichment.of SSet.{u} p) := by
  let _ := forgetEnrichmentModelCategory A
  change ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (𝟙 p.val)) =
    ForgetEnrichment.homOf SSet.{u} (eId SSet.{u} p.val)
  congr 1
  exact eHomEquiv_id SSet.{u} p.val

private theorem isCofibrant_of_bifibrantCategory
    (p : letI := forgetEnrichmentModelCategory A; BifibrantCategory A) :
    IsCofibrant p.val :=
  ((bifibrant_forgetEnrichment_iff A p.val).1 p.2).1

private theorem isFibrant_of_bifibrantCategory
    (p : letI := forgetEnrichmentModelCategory A; BifibrantCategory A) :
    IsFibrant p.val :=
  ((bifibrant_forgetEnrichment_iff A p.val).1 p.2).2

/-- Between bifibrant objects of a simplicial model category, two morphisms represent the same
morphism in the homotopy category of `originalNerve (BifibrantCategory A)` if and only if they
agree in the model-category homotopy category `(weakEquivalences A).Localization`. -/
private theorem homMk_simplicialNerveEdge_eq_iff_localization_map_eq
    (T : SimplicialTensorCotensor (C := A)) (hT : T.IsModelCompatible)
    {p q : letI := forgetEnrichmentModelCategory A; BifibrantCategory A}
    (f g : p.val ⟶ q.val) :
    letI := forgetEnrichmentModelCategory A
    SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom f)) =
      SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom g)) ↔
      (weakEquivalences A).Q.map f = (weakEquivalences A).Q.map g := by
  let _ := forgetEnrichmentModelCategory A
  let _ := kanQuillenModelCategory.{u}
  let _ : IsCofibrant p.val := isCofibrant_of_bifibrantCategory p
  let _ : IsFibrant q.val := isFibrant_of_bifibrantCategory q
  let _ : IsCofibrant (𝟙_ SSet.{u}) := by
    rw [isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
    infer_instance
  let M := T.enrichedModelTensors hT
  have h1 := homMk_simplicialNerveEdge_eq_iff (bifibrantForgetHom f) (bifibrantForgetHom g)
  rw [h1]
  change π₀.mk ((eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit) =
      π₀.mk ((eHomEquiv SSet.{u} g).app (op ⦋0⦌) PUnit.unit) ↔ _
  let L := simplicialGeometricWeakEquivalences.{u}.Q
  have _ : L.IsLocalization (weakEquivalences SSet.{u}) := by
    change L.IsLocalization simplicialGeometricWeakEquivalences.{u}
    infer_instance
  let e0 := stdSimplex.isTerminalObj₀.uniqueUpToIso
    (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u}))
  have hpt (k : p.val ⟶ q.val) :
      SSet.yonedaEquiv.symm ((eHomEquiv SSet.{u} k).app (op ⦋0⦌) PUnit.unit) =
        e0.hom ≫ eHomEquiv SSet.{u} k := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [← (localizedSimplexEquiv L ⦋0⦌ (p.val ⟶[SSet.{u}] q.val)).injective.eq_iff,
    localizedSimplexEquiv_vertex, localizedSimplexEquiv_vertex, hpt, hpt,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    show L.map e0.hom = (L.mapIso e0).hom from rfl, Iso.cancel_iso_hom_left]
  change (weakEquivalences SSet.{u}).Q.map (eHomEquiv SSet.{u} f) =
      (weakEquivalences SSet.{u}).Q.map (eHomEquiv SSet.{u} g) ↔ _
  rw [← M.unitLocalizedHomEquiv_map f, ← M.unitLocalizedHomEquiv_map g]
  exact (M.unitLocalizedHomEquiv p.val q.val).injective.eq_iff

private theorem bifibrantForgetHom_surjective
    {p q : letI := forgetEnrichmentModelCategory A; BifibrantCategory A}
    (α : letI := forgetEnrichmentModelCategory A
      ForgetEnrichment.of SSet.{u} p ⟶ ForgetEnrichment.of SSet.{u} q) :
    letI := forgetEnrichmentModelCategory A
    ∃ f : p.val ⟶ q.val, bifibrantForgetHom f = α := by
  let _ := forgetEnrichmentModelCategory A
  let a : 𝟙_ SSet.{u} ⟶ (p.val ⟶[SSet.{u}] q.val) := ForgetEnrichment.homTo SSet.{u} α
  refine ⟨(eHomEquiv SSet.{u}).symm a, ?_⟩
  have ha : eHomEquiv SSet.{u} ((eHomEquiv SSet.{u}).symm a) = a :=
    (eHomEquiv SSet.{u}).apply_symm_apply a
  exact congrArg (ForgetEnrichment.homOf SSet.{u}) ha

private theorem homMk_simplicialNerveEdge_surjective_of_bifibrant
    (p q : letI := forgetEnrichmentModelCategory A; BifibrantCategory A) :
    letI := forgetEnrichmentModelCategory A
    ∀ m : SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} p)) ⟶
        SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} q)),
      ∃ f : p.val ⟶ q.val,
        SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom f)) = m := by
  let _ := forgetEnrichmentModelCategory A
  intro m
  obtain ⟨α, rfl⟩ := homMk_simplicialNerveEdge_surjective
    (ForgetEnrichment.of SSet.{u} p) (ForgetEnrichment.of SSet.{u} q) m
  obtain ⟨f, hf⟩ := bifibrantForgetHom_surjective α
  exact ⟨f, by rw [hf]⟩

/-- Between bifibrant objects of a simplicial model category, `HomotopyCategory.homMk
(simplicialNerveEdge (bifibrantForgetHom f))` corresponds bijectively to `(weakEquivalences A).Q.map f`. -/
private def bifibrantNerveHomEquivLocalization
    (T : SimplicialTensorCotensor (C := A)) (hT : T.IsModelCompatible)
    (p q : letI := forgetEnrichmentModelCategory A; BifibrantCategory A) :
    letI := forgetEnrichmentModelCategory A
    (SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} p)) ⟶
      SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} q))) ≃
      ((weakEquivalences A).Q.obj p.val ⟶ (weakEquivalences A).Q.obj q.val) :=
  letI := forgetEnrichmentModelCategory A
  letI : IsCofibrant p.val := isCofibrant_of_bifibrantCategory p
  letI : IsFibrant q.val := isFibrant_of_bifibrantCategory q
  { toFun := fun m ↦
      (weakEquivalences A).Q.map
        (Classical.choose (homMk_simplicialNerveEdge_surjective_of_bifibrant p q m))
    invFun := fun k ↦
      SSet.HomotopyCategory.homMk (simplicialNerveEdge
        (bifibrantForgetHom (Classical.choose
          (map_surjective_of_isLocalization (weakEquivalences A).Q p.val q.val k))))
    left_inv := fun m ↦ by
      refine ((homMk_simplicialNerveEdge_eq_iff_localization_map_eq T hT _ _).2 ?_).trans
        (Classical.choose_spec (homMk_simplicialNerveEdge_surjective_of_bifibrant p q m))
      exact Classical.choose_spec (map_surjective_of_isLocalization (weakEquivalences A).Q p.val q.val
        ((weakEquivalences A).Q.map
          (Classical.choose (homMk_simplicialNerveEdge_surjective_of_bifibrant p q m))))
    right_inv := fun k ↦ by
      have h1 := Classical.choose_spec (homMk_simplicialNerveEdge_surjective_of_bifibrant p q
        (SSet.HomotopyCategory.homMk (simplicialNerveEdge
          (bifibrantForgetHom (Classical.choose
            (map_surjective_of_isLocalization (weakEquivalences A).Q p.val q.val k))))))
      exact ((homMk_simplicialNerveEdge_eq_iff_localization_map_eq T hT _ _).1 h1).trans
        (Classical.choose_spec (map_surjective_of_isLocalization (weakEquivalences A).Q p.val q.val k)) }

private theorem bifibrantNerveHomEquivLocalization_apply
    (T : SimplicialTensorCotensor (C := A)) (hT : T.IsModelCompatible)
    {p q : letI := forgetEnrichmentModelCategory A; BifibrantCategory A}
    (f : p.val ⟶ q.val) :
    letI := forgetEnrichmentModelCategory A
    bifibrantNerveHomEquivLocalization T hT p q
      (SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom f))) =
      (weakEquivalences A).Q.map f := by
  let _ := forgetEnrichmentModelCategory A
  let _ : IsCofibrant p.val := isCofibrant_of_bifibrantCategory p
  let _ : IsFibrant q.val := isFibrant_of_bifibrantCategory q
  apply (bifibrantNerveHomEquivLocalization T hT p q).symm.injective
  rw [Equiv.symm_apply_apply]
  change SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom f)) =
    SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom _))
  exact (homMk_simplicialNerveEdge_eq_iff_localization_map_eq T hT _ _).2
    (Classical.choose_spec (map_surjective_of_isLocalization (weakEquivalences A).Q p.val q.val
      ((weakEquivalences A).Q.map f))).symm

private theorem bifibrantNerveHomEquivLocalization_comp
    (T : SimplicialTensorCotensor (C := A)) (hT : T.IsModelCompatible)
    {p q r : letI := forgetEnrichmentModelCategory A; BifibrantCategory A}
    (f : p.val ⟶ q.val)
    (m : letI := forgetEnrichmentModelCategory A
      SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} q)) ⟶
      SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} r))) :
    letI := forgetEnrichmentModelCategory A
    bifibrantNerveHomEquivLocalization T hT p r
      (SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom f)) ≫ m) =
      (weakEquivalences A).Q.map f ≫ bifibrantNerveHomEquivLocalization T hT q r m := by
  let _ := forgetEnrichmentModelCategory A
  obtain ⟨g, rfl⟩ := homMk_simplicialNerveEdge_surjective_of_bifibrant q r m
  rw [homMk_simplicialNerveEdge_comp, bifibrantForgetHom_comp,
    bifibrantNerveHomEquivLocalization_apply, bifibrantNerveHomEquivLocalization_apply,
    CategoryTheory.Functor.map_comp]

private theorem isIso_homMk_simplicialNerveEdge_iff_weakEquivalence
    (T : SimplicialTensorCotensor (C := A)) (hT : T.IsModelCompatible)
    {p q : letI := forgetEnrichmentModelCategory A; BifibrantCategory A}
    (f : p.val ⟶ q.val) :
    letI := forgetEnrichmentModelCategory A
    IsIso (SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom f))) ↔
      WeakEquivalence f := by
  let _ := forgetEnrichmentModelCategory A
  rw [weakEquivalence_iff_localization_isIso]
  constructor
  · intro h
    let invM := inv (SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom f)))
    let k := bifibrantNerveHomEquivLocalization T hT q p invM
    refine ⟨⟨k, ?_, ?_⟩⟩
    · have h1 := bifibrantNerveHomEquivLocalization_comp T hT f invM
      rw [IsIso.hom_inv_id] at h1
      rw [← h1]
      have hid : 𝟙 (SSet.HomotopyCategory.mk
          (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} p))) =
          SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom (𝟙 p.val))) := by
        rw [bifibrantForgetHom_id, simplicialNerveEdge_id, SSet.HomotopyCategory.homMk_id]
      rw [hid, bifibrantNerveHomEquivLocalization_apply, CategoryTheory.Functor.map_id]
    · obtain ⟨g, hg⟩ := homMk_simplicialNerveEdge_surjective_of_bifibrant q p invM
      have hinv : invM = SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom g)) :=
        hg.symm
      have hk : k = (weakEquivalences A).Q.map g := by
        dsimp only [k]; rw [hinv, bifibrantNerveHomEquivLocalization_apply]
      rw [hk, ← CategoryTheory.Functor.map_comp, ← bifibrantNerveHomEquivLocalization_apply T hT (g ≫ f),
        ← bifibrantForgetHom_comp, ← homMk_simplicialNerveEdge_comp, ← hinv, IsIso.inv_hom_id]
      have hid : 𝟙 (SSet.HomotopyCategory.mk
          (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} q))) =
          SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom (𝟙 q.val))) := by
        rw [bifibrantForgetHom_id, simplicialNerveEdge_id, SSet.HomotopyCategory.homMk_id]
      rw [hid, bifibrantNerveHomEquivLocalization_apply, CategoryTheory.Functor.map_id]
  · intro h
    let g := (bifibrantNerveHomEquivLocalization T hT q p).symm (inv ((weakEquivalences A).Q.map f))
    refine ⟨⟨g, ?_, ?_⟩⟩
    · apply (bifibrantNerveHomEquivLocalization T hT p p).injective
      rw [bifibrantNerveHomEquivLocalization_comp, Equiv.apply_symm_apply, IsIso.hom_inv_id]
      have hid : 𝟙 (SSet.HomotopyCategory.mk
          (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} p))) =
          SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom (𝟙 p.val))) := by
        rw [bifibrantForgetHom_id, simplicialNerveEdge_id, SSet.HomotopyCategory.homMk_id]
      rw [hid, bifibrantNerveHomEquivLocalization_apply, CategoryTheory.Functor.map_id]
    · obtain ⟨g', hg'⟩ := homMk_simplicialNerveEdge_surjective_of_bifibrant q p g
      have hgEq : g = SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom g')) :=
        hg'.symm
      apply (bifibrantNerveHomEquivLocalization T hT q q).injective
      rw [hgEq, bifibrantNerveHomEquivLocalization_comp,
        bifibrantNerveHomEquivLocalization_apply]
      have hQg' : (weakEquivalences A).Q.map g' = inv ((weakEquivalences A).Q.map f) := by
        rw [← bifibrantNerveHomEquivLocalization_apply T hT g', ← hgEq, Equiv.apply_symm_apply]
      rw [hQg', IsIso.inv_hom_id]
      have hid : 𝟙 (SSet.HomotopyCategory.mk
          (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} q))) =
          SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom (𝟙 q.val))) := by
        rw [bifibrantForgetHom_id, simplicialNerveEdge_id, SSet.HomotopyCategory.homMk_id]
      rw [hid, bifibrantNerveHomEquivLocalization_apply, CategoryTheory.Functor.map_id]

end SimplicialNerveBridge

/-- **HTT Remark 7.1.4.5(2) via Corollary 7.1.4.4's `singSheafFunctor X`**: a morphism `f : F ⟶ F'`
of simplicial presheaves on `paracompactOpens X` is a weak equivalence in
`sheafLocalizedProjectiveModelCategory X` if and only if, for any projectively cofibrant
replacement `(Q, Q', p, p', fQ)` of `f`, the induced morphism `singSheafFunctor X (|fQ|_X)` is an
equivalence in the `∞`-category `Shv(X)`. -/
theorem sheafLocalizedProjective_weakEquivalence_iff_singSheaf
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]
    {F F' Q Q' : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
    (f : F ⟶ F') (p : Q ⟶ F) (p' : Q' ⟶ F') (fQ : Q ⟶ Q')
    [hQ : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant Q]
    [hQ' : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant Q']
    [hp : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; WeakEquivalence p]
    [hp' : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; WeakEquivalence p']
    (hsq : fQ ≫ p' = p ≫ f) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    letI := forgetEnrichmentModelCategory (Over X)
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    let qObj : BifibrantCategory (Over X) :=
      ⟨(relativeRealizationFunctor X (paracompactOpens X)).obj Q,
        (bifibrant_forgetEnrichment_iff (Over X) _).2
          ⟨(relativeRealization_isQuillenAdjunction X (paracompactOpens X)).isCofibrant_obj Q,
            isFibrant_spacesOverBaseModelCategory X (paracompactOpens X) _⟩⟩
    let qObj' : BifibrantCategory (Over X) :=
      ⟨(relativeRealizationFunctor X (paracompactOpens X)).obj Q',
        (bifibrant_forgetEnrichment_iff (Over X) _).2
          ⟨(relativeRealization_isQuillenAdjunction X (paracompactOpens X)).isCofibrant_obj Q',
            isFibrant_spacesOverBaseModelCategory X (paracompactOpens X) _⟩⟩
    modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) f ↔
      IsIso ((SSet.mapHomotopyCategory (singSheafFunctor X)).map
        (SSet.HomotopyCategory.homMk
          (simplicialNerveEdge
            (bifibrantForgetHom (p := qObj) (q := qObj')
              ((relativeRealizationFunctor X (paracompactOpens X)).map fQ))))) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let _ := forgetEnrichmentModelCategory (Over X)
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  rw [sheafLocalizedProjective_weakEquivalences_eq_leftDerivedInverted X,
    ← (relativeRealization_isQuillenAdjunction X
      (paracompactOpens X)).leftDerivedInverted_iff_of_replacement p p' hsq,
    (relativeRealization_isQuillenAdjunction X
      (paracompactOpens X)).leftDerivedInverted_iff_of_cofibrant fQ]
  let qObj : BifibrantCategory (Over X) :=
    ⟨(relativeRealizationFunctor X (paracompactOpens X)).obj Q,
      (bifibrant_forgetEnrichment_iff (Over X) _).2
        ⟨(relativeRealization_isQuillenAdjunction X (paracompactOpens X)).isCofibrant_obj Q,
          isFibrant_spacesOverBaseModelCategory X (paracompactOpens X) _⟩⟩
  let qObj' : BifibrantCategory (Over X) :=
    ⟨(relativeRealizationFunctor X (paracompactOpens X)).obj Q',
      (bifibrant_forgetEnrichment_iff (Over X) _).2
        ⟨(relativeRealization_isQuillenAdjunction X (paracompactOpens X)).isCofibrant_obj Q',
          isFibrant_spacesOverBaseModelCategory X (paracompactOpens X) _⟩⟩
  have h1 := (isIso_homMk_simplicialNerveEdge_iff_weakEquivalence
    (spacesOverBaseSimplicialTensorCotensor X)
    (spacesOverBase_isModelCompatible X (paracompactOpens X))
    (p := qObj) (q := qObj')
    ((relativeRealizationFunctor X (paracompactOpens X)).map fQ)).symm
  have : (SSet.mapHomotopyCategory (singSheafFunctor X)).IsEquivalence :=
    (isCategoricalEquivalence_singSheafFunctor_of_paracompact X).isEquivalence_mapHomotopyCategory
  exact h1.trans (isIso_iff_of_reflects_iso _ (SSet.mapHomotopyCategory (singSheafFunctor X))).symm

private theorem isIso_paracompactNerveReindex (X : TopCat.{u}) :
    IsIso (paracompactNerveReindex X) := by
  let e := nerveOpLiftIso (liftedParacompactOpensIso X)
  refine ⟨⟨(pre e.inv).app spaces.{u}, ?_, ?_⟩⟩
  · change (pre e.hom).app spaces.{u} ≫ (pre e.inv).app spaces.{u} = 𝟙 _
    rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id, NatTrans.id_app]
  · change (pre e.inv).app spaces.{u} ≫ (pre e.hom).app spaces.{u} = 𝟙 _
    rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id, NatTrans.id_app]

/-- Existence of a sheafification left adjoint `Fun(N(Bᵒᵖ), spaces) ⟶ Shv(X)` to the basis
restriction `Shv(X) ⟶ Fun(N(Bᵒᵖ), spaces)`. -/
theorem exists_basisPresheafSheafification
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    ∃ L : (ihom (nerve (liftedParacompactOpens X)ᵒᵖ)).obj spaces.{u} ⟶
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L
        (paracompactSheafBasisRestriction X ≫ (paracompactBasisSheaves X).ι) := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let _ := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
  let _ := forgetEnrichmentModelCategory (Over X)
  let _ : IsIso (paracompactNerveReindex X) := isIso_paracompactNerveReindex X
  let Ψ := strictPresheafNerveComparison (paracompactOpens X) ≫ paracompactNerveReindex X
  have hΨ : SimplicialMap.IsCategoricalEquivalence Ψ :=
    (PresheafRectification.isCategoricalEquivalence_strictPresheafNerveComparison
      (paracompactOpens X)).comp (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
  obtain ⟨gΨ, hΨg, hgΨ⟩ := (SSet.categoricalEquivalences_iff_exists_inverse Ψ).1
    hΨ.categoricalEquivalences
  have hAdjΨ : IsQuasicategoryLeftAdjoint gΨ Ψ :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgΨ)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hΨg)
  have hS := isCategoricalEquivalence_singSheafFunctor_of_paracompact X
  obtain ⟨gS, hSg, hgS⟩ := (SSet.categoricalEquivalences_iff_exists_inverse (singSheafFunctor X)).1
    hS.categoricalEquivalences
  have hAdjS : IsQuasicategoryLeftAdjoint (singSheafFunctor X) gS :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hSg)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgS)
  let M_adj := relativeDerivedAdjunction X (paracompactOpens X)
  obtain ⟨L₀, hL₀⟩ := M_adj.exists_isAssociatedLeft M_adj.cocartesian
  obtain ⟨R₀, hR₀⟩ := M_adj.exists_isAssociatedRight M_adj.cartesian
  have hAdj₀ : IsQuasicategoryLeftAdjoint L₀ R₀ := ⟨M_adj, hL₀, hR₀⟩
  have hComp := isQuasicategoryLeftAdjoint_comp gΨ (L₀ ≫ singSheafFunctor X) Ψ (gS ≫ R₀)
    hAdjΨ (isQuasicategoryLeftAdjoint_comp L₀ (singSheafFunctor X) R₀ gS hAdj₀ hAdjS)
  have hR₀Ψ : AreHomotopic (R₀ ≫ Ψ) (singSheafFunctor X ≫
      (paracompactSheafBasisRestriction X ≫ (paracompactBasisSheaves X).ι)) := by
    have h1 := (areHomotopic_derivedRight_comp_strictPresheafNerveComparison X
      (paracompactOpens X) hR₀).comp_right (paracompactNerveReindex X)
    simpa only [Ψ, Category.assoc, singBasisFunctor_ι, singSheafFunctor_comp_restriction_assoc]
      using h1
  have hHomR : AreHomotopic ((gS ≫ R₀) ≫ Ψ)
      (paracompactSheafBasisRestriction X ≫ (paracompactBasisSheaves X).ι) := by
    rw [Category.assoc]
    have h1 := hR₀Ψ.comp_left gS
    have h2 : AreHomotopic (gS ≫ singSheafFunctor X ≫
        (paracompactSheafBasisRestriction X ≫ (paracompactBasisSheaves X).ι))
        (𝟙 _ ≫ (paracompactSheafBasisRestriction X ≫ (paracompactBasisSheaves X).ι)) := by
      rw [← Category.assoc]
      exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgS).comp_right _
    rw [Category.id_comp] at h2
    exact h1.trans h2
  exact ⟨gΨ ≫ L₀ ≫ singSheafFunctor X, hComp.of_areHomotopic_right hHomR⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every morphism `f : F ⟶ F'` of simplicial presheaves on `paracompactOpens X` admits a
projective bifibrant-replacement zig-zag `F ⟵[p] C ⟶[i] Q.val`, `F' ⟵[p'] C' ⟶[i'] Q'.val` with
`Q, Q'` projectively bifibrant, `p, p', i, i'` projective weak equivalences, and commuting squares
`fC ≫ p' = p ≫ f` and `i ≫ fQ = fC ≫ i'`. -/
theorem exists_projectiveBifibrantReplacement
    (X : TopCat.{u})
    {F F' : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
    (f : F ⟶ F') :
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    letI := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    ∃ (C C' : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
      (Q Q' : BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}))
      (p : C ⟶ F) (p' : C' ⟶ F')
      (i : C ⟶ Q.val) (i' : C' ⟶ Q'.val)
      (fC : C ⟶ C') (fQ : Q.val ⟶ Q'.val),
      WeakEquivalence p ∧ WeakEquivalence p' ∧
      WeakEquivalence i ∧ WeakEquivalence i' ∧
      fC ≫ p' = p ≫ f ∧ i ≫ fQ = fC ≫ i' := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let _ := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
  let C := CofibrantObject.HoCat.resolutionObj F
  let C' := CofibrantObject.HoCat.resolutionObj F'
  let p : C ⟶ F := CofibrantObject.HoCat.pResolutionObj F
  let p' : C' ⟶ F' := CofibrantObject.HoCat.pResolutionObj F'
  have sq₁ : CommSq (initial.to C') (initial.to C) p' (p ≫ f) := ⟨initial.hom_ext _ _⟩
  let fC : C ⟶ C' := sq₁.lift
  let Q₀ := FibrantObject.HoCat.resolutionObj C
  let Q₀' := FibrantObject.HoCat.resolutionObj C'
  let i : C ⟶ Q₀ := FibrantObject.HoCat.iResolutionObj C
  let i' : C' ⟶ Q₀' := FibrantObject.HoCat.iResolutionObj C'
  have hQcof : IsCofibrant Q₀ := isCofibrant_of_cofibration i
  have hQ'cof : IsCofibrant Q₀' := isCofibrant_of_cofibration i'
  let Q : BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) :=
    ⟨Q₀, (bifibrant_forgetEnrichment_iff _ Q₀).2 ⟨hQcof, inferInstance⟩⟩
  let Q' : BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) :=
    ⟨Q₀', (bifibrant_forgetEnrichment_iff _ Q₀').2 ⟨hQ'cof, inferInstance⟩⟩
  have sq₂ : CommSq (fC ≫ i') i (terminal.from Q₀') (terminal.from Q₀) := ⟨terminal.hom_ext _ _⟩
  let fQ : Q.val ⟶ Q'.val := sq₂.lift
  exact ⟨C, C', Q, Q', p, p', i, i', fC, fQ,
    inferInstance, inferInstance, inferInstance, inferInstance, sq₁.fac_right, sq₂.fac_left⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 7.1.4.5(2) directly via `Shv(X)` sheafification**: for any morphism `f : F ⟶ F'`
of simplicial presheaves on `paracompactOpens X`, any projective bifibrant-replacement zig-zag
`F ⟵[p] C ⟶[i] Q.val`, `F' ⟵[p'] C' ⟶[i'] Q'.val` with `fC ≫ p' = p ≫ f` and `i ≫ fQ = fC ≫ i'`
(which always exists by `exists_projectiveBifibrantReplacement`), and any sheafification left
adjoint `L : Fun(N(Bᵒᵖ), spaces) ⟶ Shv(X)` to the basis restriction
`Shv(X) ⟶ Fun(N(Bᵒᵖ), spaces)` (which exists by `exists_basisPresheafSheafification`), `f` is a
weak equivalence in `sheafLocalizedProjectiveModelCategory X` if and only if `L` carries the
rectified edge `Ψ(fQ)` in `Fun(N(Bᵒᵖ), spaces)` to an equivalence in `Shv(X)`. -/
theorem sheafLocalizedProjective_weakEquivalence_iff_isIso_sheafification
    (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]
    {F F' C C' : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
    (f : F ⟶ F')
    {Q Q' : letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
      letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
      letI := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
      BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})}
    (p : C ⟶ F) (p' : C' ⟶ F')
    (i : C ⟶ Q.val) (i' : C' ⟶ Q'.val)
    (fC : C ⟶ C') (fQ : Q.val ⟶ Q'.val)
    [hp : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; WeakEquivalence p]
    [hp' : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; WeakEquivalence p']
    [hi : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; WeakEquivalence i]
    [hi' : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; WeakEquivalence i']
    (hsq₁ : fC ≫ p' = p ≫ f) (hsq₂ : i ≫ fQ = fC ≫ i')
    {L : (ihom (nerve (liftedParacompactOpens X)ᵒᵖ)).obj spaces.{u} ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L
      (paracompactSheafBasisRestriction X ≫ (paracompactBasisSheaves X).ι)) :
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    letI := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) f ↔
      IsIso ((SSet.mapHomotopyCategory L).map
        ((SSet.mapHomotopyCategory
          (strictPresheafNerveComparison (paracompactOpens X) ≫ paracompactNerveReindex X)).map
          (SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom fQ))))) := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let _ := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
  let _ : IsIso (paracompactNerveReindex X) := isIso_paracompactNerveReindex X
  let Ψ := strictPresheafNerveComparison (paracompactOpens X) ≫ paracompactNerveReindex X
  let R := paracompactSheafBasisRestriction X ≫ (paracompactBasisSheaves X).ι
  let T := simplicialPresheafSimplicialTensorCotensor (paracompactOpens X)
  let hT := projectiveKanQuillen_isModelCompatible (paracompactOpens X)
  let Q₀ := (weakEquivalences ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).Q
  let loc := sheafLocalizedProjective_leftBousfieldLocalization X
  let eQ := SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom fQ))
  -- Step 1: reduce `f` to `fC` via `p, p'` and `fC` to `fQ` via `i, i'`.
  have hRed : modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) f ↔
      modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) fQ := by
    have hpW0 : modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) p :=
      loc.weakEquivalences_le p (mem_weakEquivalences p)
    have hp'W0 : modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) p' :=
      loc.weakEquivalences_le p' (mem_weakEquivalences p')
    have hiW0 : modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) i :=
      loc.weakEquivalences_le i (mem_weakEquivalences i)
    have hi'W0 : modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) i' :=
      loc.weakEquivalences_le i' (mem_weakEquivalences i')
    let _ := sheafLocalizedProjectiveModelCategory X
    let W := weakEquivalences ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    have hpW : W p := hpW0
    have hp'W : W p' := hp'W0
    have hiW : W i := hiW0
    have hi'W : W i' := hi'W0
    have hfC : W f ↔ W fC :=
      ⟨fun hf ↦ W.of_postcomp fC p' hp'W (hsq₁ ▸ W.comp_mem _ _ hpW hf),
        fun hfc ↦ W.of_precomp p f hpW (hsq₁ ▸ W.comp_mem _ _ hfc hp'W)⟩
    have hfQ : W fC ↔ W fQ :=
      ⟨fun hfc ↦ W.of_precomp i fQ hiW (hsq₂ ▸ W.comp_mem _ _ hfc hi'W),
        fun hfq ↦ W.of_postcomp fC i' hi'W (hsq₂ ▸ W.comp_mem _ _ hiW hfq)⟩
    exact hfC.trans hfQ
  -- Step 2: characterize `modelWeakEquivalences loc.model fQ` by bijectivity into localized fibrants.
  have hLocBijective : modelWeakEquivalences loc.model fQ ↔
      ∀ Z : BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}),
        IsStrictBasisSheaf X Z.val →
        Function.Bijective (fun m :
            SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Q')) ⟶
            SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Z)) ↦
          eQ ≫ m) := by
    have hLocIso : modelWeakEquivalences loc.model fQ ↔
        IsIso (loc.leftDerivedIdentity.map (Q₀.map fQ)) := by
      have hnat : loc.leftDerivedIdentity.map (Q₀.map fQ) ≫
            loc.leftDerivedIdentityIso.hom.app Q'.val =
          loc.leftDerivedIdentityIso.hom.app Q.val ≫ loc.toLocal.map fQ :=
        loc.leftDerivedIdentityIso.hom.naturality fQ
      have h1 : IsIso (loc.leftDerivedIdentity.map (Q₀.map fQ)) ↔ IsIso (loc.toLocal.map fQ) := by
        rw [← isIso_comp_right_iff _ (loc.leftDerivedIdentityIso.hom.app Q'.val), hnat,
          isIso_comp_left_iff]
      let _ := loc.model
      exact (weakEquivalence_iff fQ).symm.trans
        ((weakEquivalence_iff_localization_isIso fQ).trans h1.symm)
    rw [hLocIso, isIso_iff_bijective_precomp,
      bijective_precomp_adjunction_iff loc.derivedIdentityAdjunction]
    constructor
    · intro h Z hZ
      let _ : IsFibrant Z.val := isFibrant_of_bifibrantCategory Z
      have hZloc : modelIsFibrant (sheafLocalizedProjectiveModelCategory X) Z.val :=
        (modelIsFibrant_sheafLocalizedProjective_iff X Z.val).2 ⟨inferInstance, hZ⟩
      have hMem : loc.rightDerivedIdentity.essImage (Q₀.obj Z.val) :=
        (loc.rightDerivedIdentity_essImage_iff _).2 ⟨Z.val, hZloc, ⟨Iso.refl _⟩⟩
      have hBij := h (Q₀.obj Z.val) hMem
      have hfac : (fun m :
            SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Q')) ⟶
            SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Z)) ↦
            eQ ≫ m) =
          (bifibrantNerveHomEquivLocalization T hT Q Z).symm ∘
            (fun k : Q₀.obj Q'.val ⟶ Q₀.obj Z.val ↦ Q₀.map fQ ≫ k) ∘
            (bifibrantNerveHomEquivLocalization T hT Q' Z) := by
        funext m
        apply (bifibrantNerveHomEquivLocalization T hT Q Z).injective
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
        exact bifibrantNerveHomEquivLocalization_comp T hT fQ m
      rw [hfac]
      exact (bifibrantNerveHomEquivLocalization T hT Q Z).symm.bijective.comp
        (hBij.comp (bifibrantNerveHomEquivLocalization T hT Q' Z).bijective)
    · intro h Y hY
      obtain ⟨Z, hZloc, ⟨eZ⟩⟩ := (loc.rightDerivedIdentity_essImage_iff Y).1 hY
      obtain ⟨hZfib, hZsheaf⟩ := (modelIsFibrant_sheafLocalizedProjective_iff X Z).1 hZloc
      let _ : IsFibrant Z := hZfib
      let Z' := CofibrantObject.HoCat.resolutionObj Z
      let qZ : Z' ⟶ Z := CofibrantObject.HoCat.pResolutionObj Z
      let _ : IsFibrant Z' := isFibrant_of_fibration qZ
      let _ : SemilatticeInf (paracompactOpens X) :=
        basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
      have hqZgeom : ∀ V, simplicialGeometricWeakEquivalences (qZ.app V) := by
        have hw := mem_weakEquivalences qZ
        rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hw
        exact hw
      have hZ'sheaf : IsStrictBasisSheaf X Z' :=
        (isStrictBasisSheaf_iff_of_weakEquiv X
          ((isProjectivelyFibrant_iff_kanValues Z').1 inferInstance)
          ((isProjectivelyFibrant_iff_kanValues Z).1 hZfib) qZ hqZgeom).2 hZsheaf
      let Z'Bif : BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) :=
        ⟨Z', (bifibrant_forgetEnrichment_iff _ Z').2 ⟨inferInstance, inferInstance⟩⟩
      have hBijNerve := h Z'Bif hZ'sheaf
      have hBijZ' : Function.Bijective (fun k : Q₀.obj Q'.val ⟶ Q₀.obj Z' ↦ Q₀.map fQ ≫ k) := by
        have hfac : (fun k : Q₀.obj Q'.val ⟶ Q₀.obj Z' ↦ Q₀.map fQ ≫ k) =
            (bifibrantNerveHomEquivLocalization T hT Q Z'Bif) ∘
              (fun m ↦ eQ ≫ m) ∘
              (bifibrantNerveHomEquivLocalization T hT Q' Z'Bif).symm := by
          funext k
          simp only [Function.comp_apply]
          rw [bifibrantNerveHomEquivLocalization_comp, Equiv.apply_symm_apply]
        rw [hfac]
        exact (bifibrantNerveHomEquivLocalization T hT Q Z'Bif).bijective.comp
          (hBijNerve.comp (bifibrantNerveHomEquivLocalization T hT Q' Z'Bif).symm.bijective)
      have hqZiso : IsIso (Q₀.map qZ) := Localization.inverts Q₀ _ qZ (mem_weakEquivalences qZ)
      let eTotal : Q₀.obj Z' ≅ Y := asIso (Q₀.map qZ) ≪≫ eZ
      let post1 : (Q₀.obj Q'.val ⟶ Q₀.obj Z') ≃ (Q₀.obj Q'.val ⟶ Y) :=
        { toFun := (· ≫ eTotal.hom), invFun := (· ≫ eTotal.inv),
          left_inv := fun _ ↦ by simp [Category.assoc],
          right_inv := fun _ ↦ by simp [Category.assoc] }
      let post2 : (Q₀.obj Q.val ⟶ Q₀.obj Z') ≃ (Q₀.obj Q.val ⟶ Y) :=
        { toFun := (· ≫ eTotal.hom), invFun := (· ≫ eTotal.inv),
          left_inv := fun _ ↦ by simp [Category.assoc],
          right_inv := fun _ ↦ by simp [Category.assoc] }
      have hfac : (fun k : Q₀.obj Q'.val ⟶ Y ↦ Q₀.map fQ ≫ k) =
          post2 ∘ (fun k : Q₀.obj Q'.val ⟶ Q₀.obj Z' ↦ Q₀.map fQ ≫ k) ∘ post1.symm := by
        funext k
        simp [post1, post2, Category.assoc]
      rw [hfac]
      exact post2.bijective.comp (hBijZ'.comp post1.symm.bijective)
  -- Step 3: characterize invertibility under `L` via `hL.nonempty_adjunction` and essential image of `R`.
  obtain ⟨adjHo⟩ := hL.nonempty_adjunction
  have hΨEq : (SSet.mapHomotopyCategory Ψ).IsEquivalence :=
    ((PresheafRectification.isCategoricalEquivalence_strictPresheafNerveComparison
      (paracompactOpens X)).comp
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).isEquivalence_mapHomotopyCategory
  have hResCE : SSet.categoricalEquivalences (paracompactSheafBasisRestriction X) := by
    have hExt := categoricalEquivalences_paracompactBasisSheafExtension X
    have hId : SSet.categoricalEquivalences
        (paracompactBasisSheafExtension X ≫ paracompactSheafBasisRestriction X) := by
      rw [paracompactBasisSheafExtension_comp_restriction X]
      exact SSet.categoricalEquivalences.id_mem _
    exact SSet.categoricalEquivalences.of_precomp _ _ hExt hId
  have hResEq : (SSet.mapHomotopyCategory (paracompactSheafBasisRestriction X)).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hResCE).isEquivalence_mapHomotopyCategory
  have hCompEq : (SSet.mapHomotopyCategory (strictBasisSheavesComparison X)).IsEquivalence :=
    (isCategoricalEquivalence_strictBasisSheavesComparison X
      (PresheafRectification.isFullyFaithful_strictPresheafNerveComparison
        (paracompactOpens X))).isEquivalence_mapHomotopyCategory
  -- Match the essential image of `mapHomotopyCategory R` with `mapHomotopyCategory Ψ` applied to
  -- strict basis sheaves `Z`.
  have hEssMatch : ∀ Y, (SSet.mapHomotopyCategory R).essImage Y ↔
      ∃ Z : BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}),
        IsStrictBasisSheaf X Z.val ∧
        Nonempty ((SSet.mapHomotopyCategory Ψ).obj
          (SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Z))) ≅ Y) := by
    intro Y
    constructor
    · rintro ⟨G, ⟨eG⟩⟩
      let y := (SSet.mapHomotopyCategory (paracompactSheafBasisRestriction X)).obj G
      have _ := hCompEq
      obtain ⟨x, ⟨ex⟩⟩ := Functor.EssSurj.mem_essImage
        (F := SSet.mapHomotopyCategory (strictBasisSheavesComparison X)) y
      induction x using SSet.HomotopyCategory.rec with | mk x =>
      obtain ⟨Z, hZeq⟩ := (simplicialNerveVertexEquiv
        (ForgetEnrichment SSet.{u} (BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})))).symm.surjective x.1
      have hZsheaf : IsStrictBasisSheaf X (ForgetEnrichment.to SSet.{u} Z).val := by
        have hmem := (mem_fullSubcategory_obj_zero (strictBasisSheafObjects X) x.1).1 x.2
        change IsStrictBasisSheaf X (ForgetEnrichment.to SSet.{u}
          (simplicialNerveVertexEquiv _ x.1)).val at hmem
        rw [← hZeq, Equiv.apply_symm_apply] at hmem
        exact hmem
      refine ⟨ForgetEnrichment.to SSet.{u} Z, hZsheaf, ⟨?_⟩⟩
      have hι1 : (SSet.mapHomotopyCategory ((strictBasisSheavesNerve X).ι ≫ Ψ)).obj
            (SSet.HomotopyCategory.mk x) ≅
          (SSet.mapHomotopyCategory (strictBasisSheavesComparison X ≫
            (paracompactBasisSheaves X).ι)).obj (SSet.HomotopyCategory.mk x) :=
        eqToIso (congrArg (fun φ ↦ (SSet.mapHomotopyCategory φ).obj (SSet.HomotopyCategory.mk x))
          (strictBasisSheavesComparison_ι X).symm)
      have hxVert : (SSet.mapHomotopyCategory (strictBasisSheavesNerve X).ι).obj
            (SSet.HomotopyCategory.mk x) =
          SSet.HomotopyCategory.mk (simplicialNerveVertex Z) :=
        congrArg SSet.HomotopyCategory.mk hZeq.symm
      refine (eqToIso (congrArg (SSet.mapHomotopyCategory Ψ).obj hxVert.symm)) ≪≫
        (IntervalCorrespondence.mapHomotopyCategoryCompIso (strictBasisSheavesNerve X).ι Ψ).symm.app _ ≪≫
        hι1 ≪≫ (IntervalCorrespondence.mapHomotopyCategoryCompIso (strictBasisSheavesComparison X)
          (paracompactBasisSheaves X).ι).app _ ≪≫
        (SSet.mapHomotopyCategory (paracompactBasisSheaves X).ι).mapIso ex ≪≫
        (IntervalCorrespondence.mapHomotopyCategoryCompIso (paracompactSheafBasisRestriction X)
          (paracompactBasisSheaves X).ι).symm.app G ≪≫ eG
    · rintro ⟨Z, hZsheaf, ⟨eZ⟩⟩
      have hxMem : simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Z) ∈
          (strictBasisSheavesNerve X).obj (op ⦋0⦌) := by
        apply (mem_fullSubcategory_obj_zero (strictBasisSheafObjects X)
          (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Z))).2
        change IsStrictBasisSheaf X (ForgetEnrichment.to SSet.{u}
          (simplicialNerveVertexEquiv _ (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Z)))).val
        rw [Equiv.apply_symm_apply]
        exact hZsheaf
      let x : (strictBasisSheavesNerve X : SSet.{u + 1}) _⦋0⦌ := ⟨_, hxMem⟩
      let y := (SSet.mapHomotopyCategory (strictBasisSheavesComparison X)).obj
        (SSet.HomotopyCategory.mk x)
      have _ := hResEq
      obtain ⟨G, ⟨eG⟩⟩ := Functor.EssSurj.mem_essImage
        (F := SSet.mapHomotopyCategory (paracompactSheafBasisRestriction X)) y
      refine ⟨G, ⟨?_⟩⟩
      have hι1 : (SSet.mapHomotopyCategory (strictBasisSheavesComparison X ≫
            (paracompactBasisSheaves X).ι)).obj (SSet.HomotopyCategory.mk x) ≅
          (SSet.mapHomotopyCategory ((strictBasisSheavesNerve X).ι ≫ Ψ)).obj
            (SSet.HomotopyCategory.mk x) :=
        eqToIso (congrArg (fun φ ↦ (SSet.mapHomotopyCategory φ).obj (SSet.HomotopyCategory.mk x))
          (strictBasisSheavesComparison_ι X))
      exact (IntervalCorrespondence.mapHomotopyCategoryCompIso (paracompactSheafBasisRestriction X)
          (paracompactBasisSheaves X).ι).app G ≪≫
        (SSet.mapHomotopyCategory (paracompactBasisSheaves X).ι).mapIso eG ≪≫
        (IntervalCorrespondence.mapHomotopyCategoryCompIso (strictBasisSheavesComparison X)
          (paracompactBasisSheaves X).ι).symm.app _ ≪≫
        hι1 ≪≫ (IntervalCorrespondence.mapHomotopyCategoryCompIso (strictBasisSheavesNerve X).ι Ψ).app _ ≪≫ eZ
  -- Step 4: combine Steps 1–3.
  rw [hRed]
  change modelWeakEquivalences loc.model fQ ↔ _
  rw [hLocBijective, isIso_iff_bijective_precomp,
    bijective_precomp_adjunction_iff adjHo]
  constructor
  · intro h Y hY
    obtain ⟨Z, hZsheaf, ⟨eZ⟩⟩ := (hEssMatch Y).1 hY
    have hBijZ := h Z hZsheaf
    let hFF := Functor.FullyFaithful.ofFullyFaithful (SSet.mapHomotopyCategory Ψ)
    let eHom1 :
        (SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Q')) ⟶
          SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Z))) ≃
        ((SSet.mapHomotopyCategory Ψ).obj _ ⟶ Y) :=
      (hFF.homEquiv).trans
        { toFun := (· ≫ eZ.hom), invFun := (· ≫ eZ.inv),
          left_inv := fun _ ↦ by simp [Category.assoc],
          right_inv := fun _ ↦ by simp [Category.assoc] }
    let eHom2 :
        (SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Q)) ⟶
          SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Z))) ≃
        ((SSet.mapHomotopyCategory Ψ).obj _ ⟶ Y) :=
      (hFF.homEquiv).trans
        { toFun := (· ≫ eZ.hom), invFun := (· ≫ eZ.inv),
          left_inv := fun _ ↦ by simp [Category.assoc],
          right_inv := fun _ ↦ by simp [Category.assoc] }
    have hfac : (fun g : (SSet.mapHomotopyCategory Ψ).obj _ ⟶ Y ↦
          (SSet.mapHomotopyCategory Ψ).map eQ ≫ g) =
        eHom2 ∘ (fun m ↦ eQ ≫ m) ∘ eHom1.symm := by
      funext g
      dsimp only [Function.comp_apply, eHom1, eHom2, Equiv.trans_apply, Equiv.coe_fn_mk,
        Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
      change _ = (SSet.mapHomotopyCategory Ψ).map (eQ ≫ hFF.preimage (g ≫ eZ.inv)) ≫ eZ.hom
      rw [CategoryTheory.Functor.map_comp, hFF.map_preimage, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [hfac]
    exact eHom2.bijective.comp (hBijZ.comp eHom1.symm.bijective)
  · intro h Z hZsheaf
    have hMem : (SSet.mapHomotopyCategory R).essImage
        ((SSet.mapHomotopyCategory Ψ).obj
          (SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Z)))) :=
      (hEssMatch _).2 ⟨Z, hZsheaf, ⟨Iso.refl _⟩⟩
    have hBijΨ := h _ hMem
    let hFF := Functor.FullyFaithful.ofFullyFaithful (SSet.mapHomotopyCategory Ψ)
    have hfac : (fun m :
          SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Q')) ⟶
          SSet.HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Z)) ↦
          eQ ≫ m) =
        hFF.homEquiv.symm ∘
          (fun g ↦ (SSet.mapHomotopyCategory Ψ).map eQ ≫ g) ∘
          hFF.homEquiv := by
      funext m
      dsimp only [Function.comp_apply]
      apply hFF.homEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact (SSet.mapHomotopyCategory Ψ).map_comp eQ m
    rw [hfac]
    exact hFF.homEquiv.symm.bijective.comp (hBijΨ.comp hFF.homEquiv.bijective)

end

end HigherToposTheory.RelativeSingularQuillenEquivalence
