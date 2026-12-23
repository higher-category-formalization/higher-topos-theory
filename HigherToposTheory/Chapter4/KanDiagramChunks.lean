module

public import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunks
public import HigherToposTheory.Chapter3.EnrichedModel.FullyFaithfulClasses
public import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
public import HigherToposTheory.Chapter4.EnrichedChunkHomotopyClasses
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
import Mathlib.Tactic.IntervalCases

/-!
# Diagram chunks over Kan complexes

[HTT Theorem A.3.2.24 (1), Theorem A.3.4.8 and Lemma A.3.4.10]
(https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=904), April 9, 2017, printed
pp. 875 and 886–889, for the excellent model category of Kan complexes.

The model structure of HTT Proposition A.3.2.4 on simplicial categories, obtained from
the excellence of the Kan–Quillen model structure, has the Bergner cofibrations and the
Bergner weak equivalences. Hence the Bergner results of Chapter 4 apply to it:

* `locallyFibrantIsFibrant_kan` discharges `LocallyFibrantIsFibrant`.
* `pathObjectTheorem_kan` discharges `PathObjectTheorem`. The chunk factorization of
  `FanShape 2`-families gives a binary product factorization of spans
  (`productFactorization`), and the category `P(U)` of Notation A.3.4.7 is isomorphic, by
  the identity on mapping objects, to the category of weak-equivalence spans used for the
  path object of the Bergner model structure (`toPaths`, `fromPaths`).
* `localized_eq_iff_diagram_iso_kan` is then Lemma A.3.4.10 with no further hypotheses.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.JoyalBergner

universe s a

namespace HigherToposTheory.EnrichedModel

noncomputable section

/-- The weak saturation of the Bergner generators is the class of maps with the left
lifting property against the maps with the right lifting property against them. -/
theorem weakSaturation_bergnerGenerators :
    weakSaturation.{s} bergnerGenerators.{s} = bergnerGenerators.{s}.rlp.llp := by
  obtain ⟨M, -, hC, -, -, -, -⟩ := exists_bergnerModelCategory_quillenEquivalence.{s}
  let := M
  have hr : (weakSaturation.{s} bergnerGenerators.{s}).rlp = bergnerGenerators.{s}.rlp :=
    le_antisymm (antitone_rlp (le_weakSaturation _))
      ((le_llp_iff_le_rlp _ _).1 (weakSaturation_le (le_llp_rlp _)))
  rw [← hr, ← hC, cofibrations_rlp, trivialFibrations_llp]

attribute [local instance] kanQuillenModelCategory isMonoidal_weakEquivalences_kan

/-- The cofibrations of the model structure of A.3.2.4 for Kan complexes are the
Bergner cofibrations. -/
theorem kan_enrichedModel_cofibrations :
    letI := isExcellentModelCategory_kan.{s}.enrichedModel
    cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators := by
  rw [weakSaturation_bergnerGenerators, ← enrichedCofibrations_kan]
  exact isExcellentModelCategory_kan.enrichedModel_cofibrations

/-- The weak equivalences of the model structure of A.3.2.4 for Kan complexes are the
Bergner weak equivalences. -/
theorem kan_enrichedModel_weakEquivalences :
    letI := isExcellentModelCategory_kan.{s}.enrichedModel
    weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences := by
  rw [← enrichedWeakEquivalences_kan]
  exact isExcellentModelCategory_kan.enrichedModel_weakEquivalences

/-- **HTT Theorem A.3.2.24 (1)**, the "if" direction, for simplicial sets: a simplicial
category with Kan mapping spaces is fibrant in the model structure of A.3.2.4. -/
theorem locallyFibrantIsFibrant_kan :
    LocallyFibrantIsFibrant.{s, s + 1} SSet.{s} isExcellentModelCategory_kan := by
  intro C hC
  let := isExcellentModelCategory_kan.{s}.enrichedModel
  let (x y : C) : (x ⟶[SSet.{s}] y).KanComplex := hC x y
  exact StrictSimplicialDiagrams.isFibrant_of_locallyKan C kan_enrichedModel_cofibrations
    kan_enrichedModel_weakEquivalences
/-! ### Product factorizations of spans from the chunk factorization -/

section Factorization

open EnrichedChunk EnrichedChunkPathObject
open scoped EnrichedChunk

variable {A : Type a} [Category.{s} A] [EnrichedOrdinaryCategory SSet.{s} A]
  {U : ObjectProperty A}

/-- The endpoints of a span, indexed by `Fin 2`. -/
abbrev spanEnds (X : Span U) : Fin 2 → A := ![X.left.obj, X.right.obj]

/-- The legs of a span, indexed by `Fin 2`. -/
def spanLeg (X : Span U) : ∀ i : Fin 2, X.apex.obj ⟶ spanEnds X i :=
  Fin.cases (motive := fun i ↦ X.apex.obj ⟶ spanEnds X i) X.l
    (Fin.cases (motive := fun i ↦ X.apex.obj ⟶ spanEnds X i.succ) X.r (fun i ↦ i.elim0))

/-- A span `B ← X → C` as a diagram indexed by `FanShape 2`. -/
def fanDiagram (X : Span U) : FanShape 2 ⥤ A :=
  WithInitial.lift (Discrete.functor (spanEnds X)) (fun i ↦ spanLeg X i.as)
    (by rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩; simp)

omit [EnrichedOrdinaryCategory SSet.{s} A] in
/-- The fan diagram sends the arrow to the first leaf to the left leg. -/
theorem fanDiagram_map_left (X : Span U) :
    (fanDiagram X).map (WithInitial.homTo (⟨0⟩ : Discrete (Fin 2))) = X.l :=
  rfl

omit [EnrichedOrdinaryCategory SSet.{s} A] in
/-- The fan diagram sends the arrow to the second leaf to the right leg. -/
theorem fanDiagram_map_right (X : Span U) :
    (fanDiagram X).map (WithInitial.homTo (⟨1⟩ : Discrete (Fin 2))) = X.r :=
  rfl

/-- A span of objects of `U` as a family of `U` indexed by `FanShape 2`. -/
def fanFamily (X : Span U) : Families U (FanShape 2) :=
  ⟨fanDiagram X, by
    rintro (⟨⟨i, hi⟩⟩ | _)
    · interval_cases i
      exacts [X.left.property, X.right.property]
    · exact X.apex.property⟩

/-- The hom component of a map of spans at an object of `FanShape 2`. -/
def fanHomπ (X Y : Span U) : ∀ j : FanShape 2,
    Span.Hom X Y ⟶ ((fanDiagram X).obj j ⟶[SSet.{s}] (fanDiagram Y).obj j)
  | .star => Span.apexMap X Y
  | .of ⟨⟨0, _⟩⟩ => Span.leftMap X Y
  | .of ⟨⟨1, _⟩⟩ => Span.rightMap X Y

theorem fanHomπ_condition (X Y : Span U) ⦃i j : FanShape 2⦄ (g : i ⟶ j) :
    fanHomπ X Y i ≫ eHomWhiskerLeft SSet.{s} ((fanDiagram X).obj i) ((fanDiagram Y).map g) =
      fanHomπ X Y j ≫ eHomWhiskerRight SSet.{s} ((fanDiagram X).map g) ((fanDiagram Y).obj j) := by
  rcases i with ⟨⟨⟨i, hi⟩⟩⟩ | _ <;> rcases j with ⟨⟨⟨j, hj⟩⟩⟩ | _
  · obtain ⟨⟨rfl⟩⟩ := g
    interval_cases i <;> simp [fanDiagram]
  · exact g.elim
  · interval_cases j
    · exact Span.comm_left X Y
    · exact Span.comm_right X Y
  · simp [fanDiagram]

variable (U) in
/-- Spans of objects of `U` as `FanShape 2`-families, with the original enriched homs. -/
def fanFunctor : EnrichedFunctor SSet.{s} (Span U) (Families U (FanShape 2)) where
  obj := fanFamily
  map X Y := end_.lift (fanHomπ X Y) (fanHomπ_condition X Y)
  map_id X := by
    apply end_.hom_ext
    rintro (⟨⟨⟨j, hj⟩⟩⟩ | _)
    · change _ = Enriched.FunctorCategory.enrichedId SSet.{s} _ ≫ _
      rw [Category.assoc]
      erw [end_.lift_π, Enriched.FunctorCategory.enrichedId_π]
      interval_cases j
      · exact Span.id_left X
      · exact Span.id_right X
    · change _ = Enriched.FunctorCategory.enrichedId SSet.{s} _ ≫ _
      rw [Category.assoc]
      erw [end_.lift_π, Enriched.FunctorCategory.enrichedId_π]
      exact Span.id_apex X
  map_comp X Y Z := by
    apply end_.hom_ext
    intro j
    simp only [Category.assoc]
    erw [Enriched.FunctorCategory.enrichedComp_π, tensorHom_comp_tensorHom_assoc, end_.lift_π,
      end_.lift_π, end_.lift_π]
    rcases j with ⟨⟨⟨j, hj⟩⟩⟩ | _
    · interval_cases j
      · exact Span.comp_left X Y Z
      · exact Span.comp_right X Y Z
    · exact Span.comp_apex X Y Z

@[reassoc (attr := simp)]
theorem fanFunctor_map_star (X Y : Span U) :
    (fanFunctor U).map X Y ≫ (EnrichedChunk.evaluation SSet.{s} U WithInitial.star).map _ _ =
      Span.apexMap X Y := by
  dsimp only [fanFunctor, EnrichedChunk.evaluation]
  exact end_.lift_π _ _ _

@[reassoc (attr := simp)]
theorem fanFunctor_map_left (X Y : Span U) :
    (fanFunctor U).map X Y ≫ (EnrichedChunk.evaluation SSet.{s} U (WithInitial.of ⟨0⟩)).map _ _ =
      Span.leftMap X Y := by
  dsimp only [fanFunctor, EnrichedChunk.evaluation]
  exact end_.lift_π _ _ _

@[reassoc (attr := simp)]
theorem fanFunctor_map_right (X Y : Span U) :
    (fanFunctor U).map X Y ≫ (EnrichedChunk.evaluation SSet.{s} U (WithInitial.of ⟨1⟩)).map _ _ =
      Span.rightMap X Y := by
  dsimp only [fanFunctor, EnrichedChunk.evaluation]
  exact end_.lift_π _ _ _

variable [ModelCategory A]

/-- The middle object of the factorization of a span. -/
abbrev fanApex (K : FanFactorization SSet.{s} U 2) :
    EnrichedFunctor SSet.{s} (Span U) U.FullSubcategory where
  obj X := ⟨K.middle.obj (fanFamily X), K.middle_mem _⟩
  map X Y := (fanFunctor U).map X Y ≫ K.middle.map _ _
  map_id X := by
    change eId SSet.{s} X ≫ ((fanFunctor U).map X X ≫
        K.middle.map ((fanFunctor U).obj X) ((fanFunctor U).obj X)) =
      eId SSet.{s} (K.middle.obj ((fanFunctor U).obj X))
    rw [← Category.assoc, (fanFunctor U).map_id, K.middle.map_id]
  map_comp X Y Z := by
    change eComp SSet.{s} X Y Z ≫ ((fanFunctor U).map X Z ≫
        K.middle.map ((fanFunctor U).obj X) ((fanFunctor U).obj Z)) =
      (((fanFunctor U).map X Y ≫ K.middle.map ((fanFunctor U).obj X) ((fanFunctor U).obj Y)) ⊗ₘ
        ((fanFunctor U).map Y Z ≫ K.middle.map ((fanFunctor U).obj Y) ((fanFunctor U).obj Z))) ≫
        eComp SSet.{s} (K.middle.obj ((fanFunctor U).obj X)) (K.middle.obj ((fanFunctor U).obj Y))
          (K.middle.obj ((fanFunctor U).obj Z))
    rw [← Category.assoc, (fanFunctor U).map_comp, Category.assoc, K.middle.map_comp,
      ← tensorHom_comp_tensorHom_assoc]

/-- The fibration of the factorization of a span, to the binary product. -/
def fanProj (K : FanFactorization SSet.{s} U 2) (X : Span U) :
    K.middle.obj (fanFamily X) ⟶ X.left.obj ⨯ X.right.obj :=
  Pi.lift (fun i ↦ (K.right i).component SSet.{s} (fanFamily X)) ≫ (piFinTwoIso _).hom

@[reassoc (attr := simp)]
theorem fanProj_fst (K : FanFactorization SSet.{s} U 2) (X : Span U) :
    fanProj K X ≫ prod.fst = (K.right 0).component SSet.{s} (fanFamily X) := by
  dsimp only [fanProj, piFinTwoIso]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (prod.lift_fst _ _)).trans (Pi.lift_comp_π _ _))

@[reassoc (attr := simp)]
theorem fanProj_snd (K : FanFactorization SSet.{s} U 2) (X : Span U) :
    fanProj K X ≫ prod.snd = (K.right 1).component SSet.{s} (fanFamily X) := by
  dsimp only [fanProj, piFinTwoIso]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (prod.lift_snd _ _)).trans (Pi.lift_comp_π _ _))

/-- The binary product factorization of spans of `HTT A.3.4.1(a)`, obtained from the
enriched functorial factorization of `FanShape 2`-families. -/
def productFactorization (K : FanFactorization SSet.{s} U 2) : ProductFactorization.{s} U where
  apex := fanApex K
  i X := K.left.component SSet.{s} (fanFamily X)
  p := fanProj K
  fac X := by
    apply prod.hom_ext
    · erw [Category.assoc, fanProj_fst, K.factors]
      exact (prod.lift_fst X.l X.r).symm
    · erw [Category.assoc, fanProj_snd, K.factors]
      exact (prod.lift_snd X.l X.r).symm
  trivial_i X := K.trivialCofibration _
  fibration_p X := by
    have := K.fibration (fanFamily X)
    exact (fibration_iff _).2 (MorphismProperty.comp_mem _ _ _ this (MorphismProperty.of_isIso _ _))
  natural_i X Y := by
    have h := leg_naturality K.left (fanFamily X) (fanFamily Y)
    have h' := (fanFunctor U).map X Y ≫= h
    erw [fanFunctor_map_star_assoc] at h'
    exact h'.trans (Category.assoc _ _ _).symm
  natural_left X Y := by
    erw [fanProj_fst, fanProj_fst]
    have h := leg_naturality (K.right 0) (fanFamily X) (fanFamily Y)
    have h' := (fanFunctor U).map X Y ≫= h
    erw [fanFunctor_map_left_assoc] at h'
    exact (Category.assoc _ _ _).trans h'
  natural_right X Y := by
    erw [fanProj_snd, fanProj_snd]
    have h := leg_naturality (K.right 1) (fanFamily X) (fanFamily Y)
    have h' := (fanFunctor U).map X Y ≫= h
    erw [fanFunctor_map_right_assoc] at h'
    exact (Category.assoc _ _ _).trans h'

end Factorization
/-! ### Comparison of the two categories of weak-equivalence spans -/

section Comparison

open EnrichedChunkPathObject

variable {A : Type a} [Category.{s} A] [EnrichedOrdinaryCategory SSet.{s} A] [ModelCategory A]
  {U : ObjectProperty A}

/-- An object of `P(U)` as a weak-equivalence span of objects of `U`. -/
abbrev toPathsObj (X : ChunkPaths SSet.{s} U) : Paths U :=
  ⟨⟨⟨X.val.apex, X.property.1.1⟩, ⟨X.val.left, X.property.2.1.1⟩,
      ⟨X.val.right, X.property.2.2.1.1⟩, X.val.l, X.val.r⟩,
    ⟨X.property.1.2, X.property.2.1.2, X.property.2.2.1.2, X.property.2.2.2⟩⟩

/-- A weak-equivalence span of objects of `U` as an object of `P(U)`. -/
abbrev fromPathsObj (X : Paths U) : ChunkPaths SSet.{s} U :=
  ⟨⟨X.val.apex.obj, X.val.left.obj, X.val.right.obj, X.val.l, X.val.r⟩,
    ⟨⟨X.val.apex.property, X.property.1⟩, ⟨X.val.left.property, X.property.2.1⟩,
      ⟨X.val.right.property, X.property.2.2.1⟩, X.property.2.2.2⟩⟩

variable (U) in
/-- The identity on mapping objects, from `P(U)` to the weak-equivalence spans. -/
def toPaths : EnrichedFunctor SSet.{s} (ChunkPaths SSet.{s} U) (Paths U) where
  obj := toPathsObj
  map X Y := Span.homLift (ChunkSpan.apexMap SSet.{s} X.val Y.val)
    (ChunkSpan.leftMap SSet.{s} X.val Y.val) (ChunkSpan.rightMap SSet.{s} X.val Y.val)
    (ChunkSpan.comm_left X.val Y.val) (ChunkSpan.comm_right X.val Y.val)
  map_id X := by
    change _ ≫ _ = Span.id _
    apply Span.hom_ext <;>
      simp only [Category.assoc, Span.homLift_apex, Span.homLift_left, Span.homLift_right,
        Span.id_apex, Span.id_left, Span.id_right, ChunkPaths.eId_apexMap,
        ChunkPaths.eId_leftMap, ChunkPaths.eId_rightMap]
  map_comp X Y Z := by
    change _ ≫ _ = (_ ⊗ₘ _) ≫ Span.comp _ _ _
    apply Span.hom_ext <;>
      simp only [Category.assoc, Span.homLift_apex, Span.homLift_left, Span.homLift_right,
        Span.comp_apex, Span.comp_left, Span.comp_right, tensorHom_comp_tensorHom_assoc,
        ChunkPaths.eComp_apexMap, ChunkPaths.eComp_leftMap, ChunkPaths.eComp_rightMap]

variable (U) in
/-- The identity on mapping objects, from the weak-equivalence spans to `P(U)`. -/
def fromPaths : EnrichedFunctor SSet.{s} (Paths U) (ChunkPaths SSet.{s} U) where
  obj := fromPathsObj
  map X Y := ChunkSpan.homLift (Span.apexMap X.val Y.val) (Span.leftMap X.val Y.val)
    (Span.rightMap X.val Y.val) (Span.comm_left X.val Y.val) (Span.comm_right X.val Y.val)
  map_id X := by
    change Span.id _ ≫ _ = ChunkSpan.id SSet.{s} (fromPathsObj X).val
    apply ChunkSpan.hom_ext <;>
      simp only [Category.assoc, ChunkSpan.homLift_apex, ChunkSpan.homLift_left,
        ChunkSpan.homLift_right, Span.id_apex, Span.id_left, Span.id_right,
        ChunkSpan.id_apex, ChunkSpan.id_left, ChunkSpan.id_right]
  map_comp X Y Z := by
    change Span.comp _ _ _ ≫ _ = (_ ⊗ₘ _) ≫ ChunkSpan.comp SSet.{s} (fromPathsObj X).val
      (fromPathsObj Y).val (fromPathsObj Z).val
    apply ChunkSpan.hom_ext <;>
      simp only [Category.assoc, ChunkSpan.homLift_apex, ChunkSpan.homLift_left,
        ChunkSpan.homLift_right, Span.comp_apex, Span.comp_left, Span.comp_right,
        tensorHom_comp_tensorHom_assoc, ChunkSpan.comp_apex, ChunkSpan.comp_left,
        ChunkSpan.comp_right]

theorem toPaths_comp_fromPaths :
    (toPaths U).comp SSet.{s} (fromPaths U) = EnrichedFunctor.id SSet.{s} _ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun X Y ↦ by
    refine (congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans ((Category.comp_id _).trans ?_)
    change (toPaths U).map X Y ≫ (fromPaths U).map _ _ = 𝟙 _
    dsimp only [toPaths, fromPaths]
    apply ChunkSpan.hom_ext <;>
      simp only [Category.assoc, ChunkSpan.homLift_apex, ChunkSpan.homLift_left,
        ChunkSpan.homLift_right, Span.homLift_apex, Span.homLift_left, Span.homLift_right,
        Category.id_comp])

theorem fromPaths_comp_toPaths :
    (fromPaths U).comp SSet.{s} (toPaths U) = EnrichedFunctor.id SSet.{s} _ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun X Y ↦ by
    refine (congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans ((Category.comp_id _).trans ?_)
    change (fromPaths U).map X Y ≫ (toPaths U).map _ _ = 𝟙 _
    dsimp only [toPaths, fromPaths]
    apply Span.hom_ext <;>
      simp only [Category.assoc, ChunkSpan.homLift_apex, ChunkSpan.homLift_left,
        ChunkSpan.homLift_right, Span.homLift_apex, Span.homLift_left, Span.homLift_right,
        Category.id_comp])

theorem toPaths_comp_leftEndpoint :
    (toPaths U).comp SSet.{s} leftEndpoint = pathLeft SSet.{s} U :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun X Y ↦ by
    refine (congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans ((Category.comp_id _).trans ?_)
    change (toPaths U).map X Y ≫ Span.leftMap _ _ = ChunkSpan.leftMap SSet.{s} X.val Y.val
    simp only [toPaths, Span.homLift_left])

theorem toPaths_comp_rightEndpoint :
    (toPaths U).comp SSet.{s} rightEndpoint = pathRight SSet.{s} U :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun X Y ↦ by
    refine (congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans ((Category.comp_id _).trans ?_)
    change (toPaths U).map X Y ≫ Span.rightMap _ _ = ChunkSpan.rightMap SSet.{s} X.val Y.val
    simp only [toPaths, Span.homLift_right])

end Comparison
/-! ### Theorem A.3.4.8 for Kan complexes -/

section PathObject

open EnrichedChunkPathObject

local instance : IsMonoidalModelCategory SSet.{s} := kanQuillen_isMonoidalModelCategory.{s}

local instance (X : SSet.{s}) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  have := isExcellentModelCategory_kan.{s}.preservesColimits_tensorLeft X
  preservesColimitsOfSize_shrink _

local instance (X : SSet.{s}) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  have := isExcellentModelCategory_kan.{s}.preservesColimits_tensorRight X
  preservesColimitsOfSize_shrink _

local instance : HasLimitsOfSize.{0, 0} SSet.{s} :=
  isExcellentModelCategory_kan.{s}.hasLimitsOfSize₀

/-- **HTT Theorem A.3.4.8** for the excellent model category of Kan complexes: for a chunk
`U` with a small set of objects of a combinatorial simplicial model category, the section
`τ : U° → P(U)` is a weak equivalence and `π × π' : P(U) → U° × U°` is a fibration in the
model structure of A.3.2.4 on simplicial categories. -/
theorem pathObjectTheorem_kan :
    PathObjectTheorem.{s, s + 1, a} SSet.{s} isExcellentModelCategory_kan := by
  intro A _ _ _ _ hAe U _ _ K
  let := isExcellentModelCategory_kan.{s}.enrichedModel
  obtain ⟨⟨R⟩, T, hT⟩ := isEnrichedModelCategory_iff_exists.1 hAe
  have hC := kan_enrichedModel_cofibrations.{s}
  have hW := kan_enrichedModel_weakEquivalences.{s}
  let F := productFactorization K
  let P := modelPathObject T R hT F hW
  have hP := modelPathObject_isGood T R hT F hC hW
  let e : smallModel SSet.{s} (ChunkPaths SSet.{s} U) ≅
      EnrichedChunkPathObject.smallModel (Paths U) :=
    { hom := smallMap (toPaths U)
      inv := smallMap (fromPaths U)
      hom_inv_id := by rw [smallMap_comp, toPaths_comp_fromPaths, smallMap_id]
      inv_hom_id := by rw [smallMap_comp, fromPaths_comp_toPaths, smallMap_id] }
  have h₀ : smallMap (pathLeft SSet.{s} U) = e.hom ≫ P.p₀ :=
    ((smallMap_comp (toPaths U) leftEndpoint).trans
      (congrArg smallMap toPaths_comp_leftEndpoint)).symm
  have h₁ : smallMap (pathRight SSet.{s} U) = e.hom ≫ P.p₁ :=
    ((smallMap_comp (toPaths U) rightEndpoint).trans
      (congrArg smallMap toPaths_comp_rightEndpoint)).symm
  have hp : prod.lift (smallMap (pathLeft SSet.{s} U)) (smallMap (pathRight SSet.{s} U)) =
      e.hom ≫ P.p := by
    apply prod.hom_ext
    · exact (prod.lift_fst _ _).trans
        (h₀.trans ((congrArg (e.hom ≫ ·) P.p_fst).symm.trans (Category.assoc _ _ _).symm))
    · exact (prod.lift_snd _ _).trans
        (h₁.trans ((congrArg (e.hom ≫ ·) P.p_snd).symm.trans (Category.assoc _ _ _).symm))
  have : WeakEquivalence P.p₀ := weakEquivalence_of_precomp_of_fac P.ι_p₀
  have : WeakEquivalence (smallMap (pathLeft SSet.{s} U)) := by
    rw [h₀]
    exact (weakEquivalence_iff _).2 (MorphismProperty.comp_mem _ _ _
      (@MorphismProperty.of_isIso _ _ _ _ _ _ _ e.hom e.isIso_hom) ((weakEquivalence_iff _).1 this))
  have hτ : smallMap (pathSection SSet.{s} U K) ≫ smallMap (pathLeft SSet.{s} U) = 𝟙 _ := by
    rw [smallMap_comp, pathSection_comp_pathLeft, smallMap_id]
  refine ⟨weakEquivalence_of_postcomp_of_fac hτ, ?_⟩
  have : Fibration P.p := inferInstance
  rw [hp]
  exact (fibration_iff _).2 (MorphismProperty.comp_mem _ _ _
    (@MorphismProperty.of_isIso _ _ _ _ _ _ _ e.hom e.isIso_hom)
    ((fibration_iff _).1 this))

/-- **HTT Lemma A.3.4.10** for simplicial categories and Kan complexes, with Theorem A.3.4.8
and Theorem A.3.2.24 (1) discharged: for a cofibrant simplicial category `C` and a `C`-chunk
`U` with a small set of objects, two maps `f, f' : C → U°` have the same image in the
homotopy category of simplicial categories exactly when the underlying diagrams are weakly
equivalent in `A^C`. -/
theorem localized_eq_iff_diagram_iso_kan
    {A : Type a} [Category.{s} A] [EnrichedOrdinaryCategory SSet.{s} A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{s} A) (hAe : IsEnrichedModelCategory SSet.{s} A)
    (C : EnrichedCat.{s, s + 1, s} SSet.{s})
    [ModelCategory (EnrichedFunctorCategory SSet.{s} C A)] (hP : IsProjectiveModel SSet.{s} C A)
    (hC : letI := isExcellentModelCategory_kan.{s}.enrichedModel; IsCofibrant C)
    (U : ObjectProperty A) [Small.{s} U.FullSubcategory] (hU : IsDiagramChunk SSet.{s} C U)
    (f f' : EnrichedFunctor SSet.{s} C (bifibrantPart U).FullSubcategory) :
    letI := isExcellentModelCategory_kan.{s}.enrichedModel
    (weakEquivalences (EnrichedCat.{s, s + 1, s} SSet.{s})).Q.map (shrinkTarget f) =
        (weakEquivalences (EnrichedCat.{s, s + 1, s} SSet.{s})).Q.map (shrinkTarget f') ↔
      Nonempty ((weakEquivalences (EnrichedFunctorCategory SSet.{s} C A)).Q.obj
          (underlyingDiagram SSet.{s} f) ≅
        (weakEquivalences (EnrichedFunctorCategory SSet.{s} C A)).Q.obj
          (underlyingDiagram SSet.{s} f')) :=
  localized_eq_iff_diagram_iso isExcellentModelCategory_kan pathObjectTheorem_kan
    locallyFibrantIsFibrant_kan hA hAe C hP hC U hU f f'

/-- **HTT Corollary A.3.4.11** for simplicial categories and Kan complexes, with Theorem A.3.4.8
and Theorem A.3.2.24 (1) discharged. A simplicial functor `f : C → C'` inducing weak
equivalences of mapping spaces induces, for every small simplicial category `D`, an injection
`Hom_{hCat_Δ}(D, C) → Hom_{hCat_Δ}(D, C')` whose image consists of the maps with essential image
in that of `hf`. Lemma A.3.4.15 enters as `ChunkEnlargement` and `DiagramChunkEnlargement`. -/
theorem fullyFaithful_classes_kan (hChunk : ChunkEnlargement SSet.{s})
    (h15 : DiagramChunkEnlargement.{s, s + 1, s + 1} SSet.{s} isExcellentModelCategory_kan)
    {C C' : EnrichedCat.{s, s + 1, s} SSet.{s}} (f : C ⟶ C')
    (hf : ∀ x y, WeakEquivalence (f.map x y)) (D : EnrichedCat.{s, s + 1, s} SSet.{s}) :
    letI := isExcellentModelCategory_kan.{s}.enrichedModel
    Function.Injective (fun φ : (toHoEnrichedCat SSet.{s}).obj D ⟶
        (toHoEnrichedCat SSet.{s}).obj C ↦ φ ≫ (toHoEnrichedCat SSet.{s}).map f) ∧
      ∀ g : (toHoEnrichedCat SSet.{s}).obj D ⟶ (toHoEnrichedCat SSet.{s}).obj C',
        (∃ φ, φ ≫ (toHoEnrichedCat SSet.{s}).map f = g) ↔
          (inducedHoFunctor isExcellentModelCategory_kan.enrichedModel_weakEquivalences
            g).essImage ≤ (forgetHo f).essImage :=
  fullyFaithful_classes isExcellentModelCategory_kan pathObjectTheorem_kan
    locallyFibrantIsFibrant_kan hChunk h15 f hf D

end PathObject

end

end HigherToposTheory.EnrichedModel
