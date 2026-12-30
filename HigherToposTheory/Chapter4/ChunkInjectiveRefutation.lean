module

public import HigherToposTheory.Chapter1.SimplicialNerve
public import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunks
public import HigherToposTheory.Chapter3.EnrichedModel.OrdinaryEnrichedDiagrams
public import HigherToposTheory.Chapter4.DiagramModelStructureComparison
public import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
public import HigherToposTheory.Chapter4.StrictEnrichedSupportedChunkCover
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.GroupTheory.FreeGroup.Basic

import HigherToposTheory.Chapter1.FilteredOrdinaryNerve
import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunkInclusion
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.MixedNerveInvariance
import HigherToposTheory.Chapter5.AccessibleFunctorPresentations
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.ModelNerveHomotopyCategory
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Category.Cat.Colimit
import Mathlib.CategoryTheory.Category.Cat.Limit
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf

/-!
# Formal refutation of the fixed-definition (mixed) `C`-chunk reading of HTT Remark 4.2.4.5 (Hub #3965)

[HTT Remark 4.2.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276)
(April 9, 2017, printed p. 258, PDF p. 276) asserts that in the statement of
Proposition 4.2.4.4, it makes no difference whether `A^C` is endowed with the projective
or the injective model structure.

Because the model structure on `A^C` enters Proposition 4.2.4.4 both through the
bifibrant subcategory `(W^C)°` and through the hypothesis that `W` is a `C`-chunk
(HTT Definition A.3.4.9, printed p. 888, which explicitly specifies the **projective**
model structure on `A^C`), three readings must be distinguished (see the maintainer
source-interpretation decision on Hub #3965,
[`#issuecomment-8131863681`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3965#issuecomment-8131863681),
following
[`#issuecomment-8131671365`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3965#issuecomment-8131671365)):

- **Fixed-definition (mixed) reading (adopted as the primary literal reading on Hub #3965;
  refuted in Lean here)**: `W` remains a `C`-chunk in the projective sense of Definition A.3.4.9
  (`EnrichedModel.IsDiagramChunk` for the projective model structure `P` on `A^C`), while only
  `(W^C)°` is switched from `P` to the injective model structure `I`. Adopting this as the
  primary reading does not claim certainty about the author's unique intended reading.
- **Uniform / both-chunk (and replacement-preserving) reading (proved on `main`)**: when `W^C`
  is a chunk of `A^C` for **both** the projective structure `P` and the injective structure `I`
  — and more generally for `W = A` or any full subcategory `W ⊆ A` whose diagram subcategory
  `W^C` contains both projective cofibrant replacements and injective fibrant replacements —
  the remark **holds** (`HigherToposTheory/Chapter4/DiagramModelStructureComparison.lean`,
  `HigherToposTheory/Chapter4/ModelStructureChange.lean`, and the explicit both-chunk boundary
  theorem `categoricalEquivalences_chunkEvaluationMap_projective_iff_injective_of_isChunk_both`
  below). Our counterexample `countableBC2^{BF}` is **not** a chunk of `FolkCat^{BF}` for the
  injective model structure (`not_isChunk_injective_countableBC2`).
- **Injective-only reading (neither proved nor refuted in Lean here)**: changing the diagram
  model structure to the injective structure throughout, with an injective-only chunk hypothesis
  on `W^C`. Separate paper-level counterexamples for this alternative reading are recorded on
  Hub #3965
  ([`#issuecomment-8131310147`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3965#issuecomment-8131310147),
  [`#issuecomment-8131671365`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3965#issuecomment-8131671365))
  and are not formalized in Lean.

This module formalizes a complete counterexample to the adopted fixed-definition (mixed)
`C`-chunk reading of HTT Remark 4.2.4.5, proving that:
1. `FolkCat` (small categories with the folk model structure and Rezk's simplicial
   enrichment `Map(X, Y) = nerve (Core (X ⥤ Y))`) is a combinatorial simplicial model
   category (`folk_isSimplicialModelCategory`, `folk_isCombinatorialModelCategory`).
2. For the countable-rank free group `F = FreeGroup ℕ`, `C_BF = BF` (enriched discretely via
   `UnitCopower.Index`), `S_BF = N(C_BF)`, and the Bergner counit equivalence
   `u_BF : ℭ[S_BF] ⟶ C_BF` (`bergnerWeakEquivalences_u_BF`), the full subcategory
   `countableBC2` of countable groupoids equivalent to `BC₂` is a `C_BF`-chunk in the
   projective sense of HTT Definition A.3.4.9 (`isDiagramChunk_countableBC2`), while
   `countableBC2^{BF}` is not a chunk for the injective model structure
   (`not_isChunk_injective_countableBC2`).
3. The projective comparison map `chunkEvaluationMap` for `(countableBC2, P)` **is** a
   categorical equivalence (`categoricalEquivalences_projectiveChunkEvaluationMap`).
4. No object of `countableBC2^{BF}` is injectively fibrant (`no_injectiveFibrant_in_countableBC2`),
   so the nerve of injectively bifibrant diagrams in `countableBC2^{BF}` is empty
   (`injectiveChunkNerve_isEmpty`) while both the nerve of projectively bifibrant diagrams
   (`projectiveChunkNerve_nonempty`) and `Fun(S_BF, N(countableBC2°))` are nonempty. Hence
   the injective comparison map is **not** a categorical equivalence
   (`not_categoricalEquivalences_injectiveChunkEvaluationMap`) and no categorical equivalence
   exists between the projective and injective bifibrant chunk nerves
   (`not_exists_categoricalEquivalence_projective_injective_chunk`), refuting both universal
   forms of the fixed-definition (mixed) reading of HTT Remark 4.2.4.5
   (`PrintedRemark4245ComparisonStatement`, `PrintedRemark4245NerveEquivalenceStatement`,
   `exists_counterexample_printedRemark4245`, `not_printedRemark4245ComparisonStatement`,
   `not_printedRemark4245NerveEquivalenceStatement`), while
   `categoricalEquivalences_chunkEvaluationMap_projective_iff_injective_of_isChunk_both` records
   the valid uniform / both-chunk boundary.

## Attribution and provenance

- The universe-`0` folk model category setup (`FolkCat`, `equivCat`, `IsIsofibration`, the three
  model classes, retract and two-out-of-three instances, `WalkingIso` — later isolated from
  `Bool` — both factorizations, `folkModelCategory`, and the `Core`-nerve simplicial enrichment
  skeleton) is adapted from `Examples/StrictChunkFolkModel.lean` (Hub #3400, commit
  `ccf0baf9c7779c84555eb85e550097805339f087`, authored by Ocha / `@ochachacha`), following
  [Charles Rezk, *A model category for categories*, §3 & §6](https://ncatlab.org/nlab/files/Rezk_ModelCategoryForCategories.pdf).
- The counterexample to HTT Remark 4.2.4.5 was first proposed by Émillie de Chanterive
  (`@windshower`, in an independent review)
  in [Hub #3965 comment 7999254879](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3965#issuecomment-7999254879).
- The complete verification of the enriched finite-fan chunk factorizations, the projective
  lifting lemma for free complementary object actions, the direct cardinal obstruction via
  strict equivariant cocycle functors `EF ⥤ X` without homotopy fixed-point identifications,
  and the projective equivalence / free-orbit strategy were supplied by Keima Akasaka
  (`@Yonoha`) in
  [Hub #3965 comment 8023965601](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3965#issuecomment-8023965601)
  and
  [Hub #3965 comment 8025858328](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3965#issuecomment-8025858328).
  For the projective categorical equivalence (Step 3), full faithfulness descends from the
  mounted ambient theorem `projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient`
  as noted in `#issuecomment-8025858328`, and essential surjectivity replaces any ambient
  projectively bifibrant lift `F` (whose value at the unique object of `BF` is equivalent to
  `BC₂`) by a countable free `F`-orbit resolution `orbitDiag F x₀ ⟶ F` in `countableBC2^{BF}`.
- The two boundary declarations (`not_isChunk_injective_countableBC2` and
  `categoricalEquivalences_chunkEvaluationMap_projective_iff_injective_of_isChunk_both`) follow
  the boundary probes contributed by `@dhsorens` in
  [Book #2294 review 6523907288](https://github.com/higher-category-formalization/higher-topos-theory/pull/2294#pullrequestreview-6523907288).
-/

public section

open CategoryTheory CategoryTheory.Limits EnrichedCategory HomotopicalAlgebra
open MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod

noncomputable section

namespace HigherToposTheory.ChunkInjectiveRefutation

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: The folk combinatorial simplicial model category `FolkCat` -/

/-- Bundled small categories in `Type 0`, carrying the folk model structure and Rezk's
`Core`-nerve simplicial enrichment. Morphisms `X ⟶ Y` are literal functors `X.Carrier ⥤ Y.Carrier`. -/
structure FolkCat : Type 1 where
  Carrier : Type 0
  [cat : SmallCategory Carrier]

attribute [instance] FolkCat.cat

namespace FolkCat

instance category : Category.{0} FolkCat where
  Hom X Y := X.Carrier ⥤ Y.Carrier
  id X := 𝟭 X.Carrier
  comp f g := f ⋙ g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev of (C : Type 0) [SmallCategory C] : FolkCat := ⟨C⟩

/-- Equivalence (in fact isomorphism) of categories between `FolkCat` and `Cat.{0, 0}`. -/
def equivCat : FolkCat ≌ Cat.{0, 0} where
  functor :=
    { obj X := Cat.of X.Carrier
      map f := f.toCatHom }
  inverse :=
    { obj C := ⟨C⟩
      map f := f.toFunctor }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance hasLimitsOfShape {J : Type*} [Category* J] [HasLimitsOfShape J Cat.{0, 0}] :
    HasLimitsOfShape J FolkCat :=
  Adjunction.hasLimitsOfShape_of_equivalence equivCat.functor

instance hasColimitsOfShape {J : Type*} [Category* J] [HasColimitsOfShape J Cat.{0, 0}] :
    HasColimitsOfShape J FolkCat :=
  Adjunction.hasColimitsOfShape_of_equivalence equivCat.functor

instance hasFiniteLimits : HasFiniteLimits FolkCat := ⟨fun _ ↦ inferInstance⟩
instance hasFiniteColimits : HasFiniteColimits FolkCat := ⟨fun _ ↦ inferInstance⟩

end FolkCat

open FolkCat

/-- A functor `P : C ⥤ D` is an isofibration if every isomorphism `P(c) ≅ d` lifts to an
isomorphism `c ≅ c'` with `P(c') = d`. -/
def IsIsofibration {C D : Type 0} [SmallCategory C] [SmallCategory D] (P : C ⥤ D) : Prop :=
  ∀ ⦃c : C⦄ ⦃d : D⦄ (e : P.obj c ≅ d),
    ∃ (c' : C) (hc' : P.obj c' = d) (u : c ≅ c'), P.mapIso u ≪≫ eqToIso hc' = e

theorem isIsofibration_of_surjective_ff {C D : Type 0} [SmallCategory C] [SmallCategory D]
    (P : C ⥤ D) [P.Full] [P.Faithful] (hSurj : Function.Surjective P.obj) :
    IsIsofibration P := by
  intro c d e
  obtain ⟨c', hc'⟩ := hSurj d
  let e' : P.obj c ≅ P.obj c' := e ≪≫ eqToIso hc'.symm
  refine ⟨c', hc', P.preimageIso e', Iso.ext ?_⟩
  change P.map (P.preimageIso e').hom ≫ eqToHom hc' = e.hom
  simp [e']

def folkWeakEquivalences : MorphismProperty FolkCat :=
  fun _ _ F ↦ F.IsEquivalence

def folkCofibrations : MorphismProperty FolkCat :=
  fun _ _ F ↦ Function.Injective F.obj

def folkFibrations : MorphismProperty FolkCat :=
  fun _ _ F ↦ IsIsofibration F

instance : CategoryWithWeakEquivalences FolkCat where
  weakEquivalences := folkWeakEquivalences

instance : CategoryWithCofibrations FolkCat where
  cofibrations := folkCofibrations

instance : CategoryWithFibrations FolkCat where
  fibrations := folkFibrations

/-- A morphism in `FolkCat` is a trivial fibration iff it is surjective on objects and fully
faithful. -/
theorem folkTrivialFibration_iff {X Y : FolkCat} (F : X ⟶ Y) :
    trivialFibrations FolkCat F ↔ Function.Surjective F.obj ∧ Nonempty F.FullyFaithful := by
  rw [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff]
  change (IsIsofibration F ∧ F.IsEquivalence) ↔ _
  constructor
  · rintro ⟨hIso, hEq⟩
    have : F.IsEquivalence := hEq
    refine ⟨fun y ↦ ?_, ⟨Functor.FullyFaithful.ofFullyFaithful F⟩⟩
    obtain ⟨x', hx', _, _⟩ := hIso (F.objObjPreimageIso y)
    exact ⟨x', hx'⟩
  · rintro ⟨hSurj, ⟨ff⟩⟩
    have : F.Full := ff.full
    have : F.Faithful := ff.faithful
    have : F.EssSurj := ⟨fun y ↦ let ⟨x, hx⟩ := hSurj y; ⟨x, ⟨eqToIso hx⟩⟩⟩
    exact ⟨isIsofibration_of_surjective_ff F hSurj, {}⟩

instance folkWeakEquivalences_multiplicative :
    (weakEquivalences FolkCat).IsMultiplicative where
  id_mem X := inferInstanceAs (𝟭 X.Carrier).IsEquivalence
  comp_mem F G hF hG := by
    have : F.IsEquivalence := hF
    have : G.IsEquivalence := hG
    exact inferInstanceAs (F ⋙ G).IsEquivalence

instance folkWeakEquivalences_twoOutOfThree :
    (weakEquivalences FolkCat).HasTwoOutOfThreeProperty where
  of_postcomp F G hG hFG := by
    have : G.IsEquivalence := hG
    have : (F ⋙ G).IsEquivalence := hFG
    exact Functor.isEquivalence_of_comp_right F G
  of_precomp F G hF hFG := by
    have : F.IsEquivalence := hF
    have : (F ⋙ G).IsEquivalence := hFG
    exact Functor.isEquivalence_of_comp_left F G

instance folkCofibrations_retract :
    (cofibrations FolkCat).IsStableUnderRetracts where
  of_retract {A B X Y i j} h hj a₁ a₂ ha := by
    let sL : A.Carrier ⥤ X.Carrier := h.i.left
    let rL : X.Carrier ⥤ A.Carrier := h.r.left
    let sR : B.Carrier ⥤ Y.Carrier := h.i.right
    have hcomm : i ⋙ sR = sL ⋙ j := h.i.w.symm
    have hret : sL ⋙ rL = 𝟭 A.Carrier := h.left.retract
    have hj_eq : j.obj (sL.obj a₁) = j.obj (sL.obj a₂) :=
      (Functor.congr_obj hcomm.symm a₁).trans
        ((congrArg sR.obj ha).trans (Functor.congr_obj hcomm a₂))
    exact (Functor.congr_obj hret a₁).symm.trans
      ((congrArg rL.obj (hj hj_eq)).trans (Functor.congr_obj hret a₂))

instance folkWeakEquivalences_retract :
    (weakEquivalences FolkCat).IsStableUnderRetracts where
  of_retract {A B X Y F W₀} h hw := by
    have : W₀.IsEquivalence := hw
    let sL : A.Carrier ⥤ X.Carrier := h.i.left
    let rL : X.Carrier ⥤ A.Carrier := h.r.left
    let sR : B.Carrier ⥤ Y.Carrier := h.i.right
    let rR : Y.Carrier ⥤ B.Carrier := h.r.right
    have hiw : sL ⋙ W₀ = F ⋙ sR := h.i.w
    have hrw : W₀ ⋙ rR = rL ⋙ F := h.r.w.symm
    have hL : sL ⋙ rL = 𝟭 A.Carrier := h.left.retract
    have hR : sR ⋙ rR = 𝟭 B.Carrier := h.right.retract
    have hFaith : F.Faithful :=
      { map_injective {a₁ a₂ g₁ g₂} hfg := by
          have hsR : (F ⋙ sR).map g₁ = (F ⋙ sR).map g₂ := congrArg sR.map hfg
          have hW : W₀.map (sL.map g₁) = W₀.map (sL.map g₂) := by
            have c₁ := Functor.congr_hom hiw g₁
            have c₂ := Functor.congr_hom hiw g₂
            change W₀.map (sL.map g₁) = _ at c₁
            change W₀.map (sL.map g₂) = _ at c₂
            rw [c₁, c₂, hsR]
          have hrL : (sL ⋙ rL).map g₁ = (sL ⋙ rL).map g₂ :=
            congrArg rL.map (W₀.map_injective hW)
          have d₁ := Functor.congr_hom hL g₁
          have d₂ := Functor.congr_hom hL g₂
          have e₁ : g₁ = eqToHom (Functor.congr_obj hL a₁).symm ≫ (sL ⋙ rL).map g₁ ≫
              eqToHom (Functor.congr_obj hL a₂) := by
            simpa [Category.assoc] using
              (eqToHom (Functor.congr_obj hL a₁).symm ≫= (d₁ =≫ eqToHom (Functor.congr_obj hL a₂))).symm
          have e₂ : g₂ = eqToHom (Functor.congr_obj hL a₁).symm ≫ (sL ⋙ rL).map g₂ ≫
              eqToHom (Functor.congr_obj hL a₂) := by
            simpa [Category.assoc] using
              (eqToHom (Functor.congr_obj hL a₁).symm ≫= (d₂ =≫ eqToHom (Functor.congr_obj hL a₂))).symm
          rw [e₁, e₂, hrL] }
    have hFull : F.Full :=
      { map_surjective {a₁ a₂} g := by
          let g' : W₀.obj (sL.obj a₁) ⟶ W₀.obj (sL.obj a₂) :=
            eqToHom (Functor.congr_obj hiw a₁) ≫ sR.map g ≫
              eqToHom (Functor.congr_obj hiw a₂).symm
          let u : sL.obj a₁ ⟶ sL.obj a₂ := W₀.preimage g'
          have hu : W₀.map u = g' := W₀.map_preimage g'
          let v : a₁ ⟶ a₂ :=
            eqToHom (Functor.congr_obj hL a₁).symm ≫ rL.map u ≫ eqToHom (Functor.congr_obj hL a₂)
          refine ⟨v, ?_⟩
          have c₁ := Functor.congr_hom hrw.symm u
          have c₂ := Functor.congr_hom hR g
          dsimp [v]
          rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
          change _ ≫ (rL ⋙ F).map u ≫ _ = g
          rw [c₁]
          change _ ≫ (_ ≫ rR.map (W₀.map u) ≫ _) ≫ _ = g
          rw [hu]
          dsimp [g']
          rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
          change _ ≫ (_ ≫ (_ ≫ (sR ⋙ rR).map g ≫ _) ≫ _) ≫ _ = g
          rw [c₂]
          simp }
    have hEss : F.EssSurj :=
      { mem_essImage b :=
          ⟨rL.obj (W₀.objPreimage (sR.obj b)),
            ⟨eqToIso (Functor.congr_obj hrw.symm (W₀.objPreimage (sR.obj b))) ≪≫
              rR.mapIso (W₀.objObjPreimageIso (sR.obj b)) ≪≫
              eqToIso (Functor.congr_obj hR b)⟩⟩ }
    exact ({ full := hFull, faithful := hFaith, essSurj := hEss } : F.IsEquivalence)

theorem folk_lifting_cof_trivFib {A B X Y : FolkCat} (I : A ⟶ B) (P : X ⟶ Y)
    (hi : cofibrations FolkCat I) (hp : trivialFibrations FolkCat P) :
    HasLiftingProperty I P := by
  obtain ⟨hSurj, ⟨ff⟩⟩ := (folkTrivialFibration_iff P).mp hp
  have : P.Full := ff.full
  have : P.Faithful := ff.faithful
  refine ⟨fun {U V} sq ↦ ⟨⟨?_⟩⟩⟩
  have hsq : U ⋙ P = I ⋙ V := sq.w
  open Classical in
  let lObj (b : B.Carrier) : X.Carrier :=
    if h : ∃ a : A.Carrier, I.obj a = b then U.obj h.choose else (hSurj (V.obj b)).choose
  have hq (b : B.Carrier) : P.obj (lObj b) = V.obj b := by
    open Classical in
    dsimp only [lObj]
    split
    · rename_i h
      exact (Functor.congr_obj hsq h.choose).trans (congrArg V.obj h.choose_spec)
    · exact (hSurj (V.obj b)).choose_spec
  let mapLift {b₁ b₂ : B.Carrier} (f : b₁ ⟶ b₂) : lObj b₁ ⟶ lObj b₂ :=
    ff.preimage (eqToHom (hq b₁) ≫ V.map f ≫ eqToHom (hq b₂).symm)
  have hmap {b₁ b₂ : B.Carrier} (f : b₁ ⟶ b₂) :
      P.map (mapLift f) = eqToHom (hq b₁) ≫ V.map f ≫ eqToHom (hq b₂).symm :=
    ff.map_preimage _
  let L : B.Carrier ⥤ X.Carrier :=
    { obj := lObj
      map := @mapLift
      map_id b := P.map_injective (by simp [hmap])
      map_comp f g := P.map_injective (by simp [hmap]) }
  have hLP : L ⋙ P = V :=
    CategoryTheory.Functor.ext hq (fun _ _ f ↦ by simpa [L] using hmap f)
  have hIL_obj (a : A.Carrier) : L.obj (I.obj a) = U.obj a := by
    open Classical in
    have hex : ∃ a' : A.Carrier, I.obj a' = I.obj a := ⟨a, rfl⟩
    change (if h : ∃ a' : A.Carrier, I.obj a' = I.obj a then U.obj h.choose else _) = U.obj a
    rw [dite_eq_left hex]
    exact congrArg U.obj (hi hex.choose_spec)
  have hIL : I ⋙ L = U := by
    refine CategoryTheory.Functor.ext hIL_obj (fun a₁ a₂ f ↦ P.map_injective ?_)
    have hc₁ := Functor.congr_hom hLP (I.map f)
    have hc₂ := Functor.congr_hom hsq f
    have heq₁ : P.map (L.map (I.map f)) =
        eqToHom (hq (I.obj a₁)) ≫ V.map (I.map f) ≫ eqToHom (hq (I.obj a₂)).symm := hc₁
    have heq₂ : P.map (U.map f) =
        eqToHom (Functor.congr_obj hsq a₁) ≫ V.map (I.map f) ≫
          eqToHom (Functor.congr_obj hsq a₂).symm := hc₂
    change P.map (L.map (I.map f)) = P.map (eqToHom (hIL_obj a₁) ≫ U.map f ≫ eqToHom (hIL_obj a₂).symm)
    rw [heq₁, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, heq₂]
    simp
  exact { l := L, fac_left := hIL, fac_right := hLP }

theorem folk_lifting_trivCof_fib {A B X Y : FolkCat} (I : A ⟶ B) (P : X ⟶ Y)
    (hi : trivialCofibrations FolkCat I) (hp : fibrations FolkCat P) :
    HasLiftingProperty I P := by
  rw [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff] at hi
  obtain ⟨hi_inj, hi_eq⟩ := hi
  have : I.IsEquivalence := hi_eq
  let E : A.Carrier ≌ B.Carrier := I.asEquivalence
  refine ⟨fun {U V} sq ↦ ⟨⟨?_⟩⟩⟩
  have hsq : U ⋙ P = I ⋙ V := sq.w
  have choiceAt (b : B.Carrier) :
      ∃ (x : X.Carrier) (hq : P.obj x = V.obj b) (ψ : U.obj (E.inverse.obj b) ≅ x),
        P.mapIso ψ ≪≫ eqToIso hq =
          eqToIso (Functor.congr_obj hsq (E.inverse.obj b)) ≪≫ V.mapIso (E.counitIso.app b) ∧
        ∀ (a : A.Carrier) (ha : I.obj a = b),
          ∃ hx : x = U.obj a,
            ψ = eqToIso (congrArg (fun z ↦ U.obj (E.inverse.obj z)) ha.symm) ≪≫
              U.mapIso (E.unitIso.app a).symm ≪≫ eqToIso hx.symm := by
    open Classical in
    by_cases h : ∃ a : A.Carrier, I.obj a = b
    · have onImg : ∀ (a₀ : A.Carrier) (b₀ : B.Carrier), I.obj a₀ = b₀ →
          ∃ (x : X.Carrier) (hq : P.obj x = V.obj b₀) (ψ : U.obj (E.inverse.obj b₀) ≅ x),
            P.mapIso ψ ≪≫ eqToIso hq =
              eqToIso (Functor.congr_obj hsq (E.inverse.obj b₀)) ≪≫
                V.mapIso (E.counitIso.app b₀) ∧
            ∀ (a : A.Carrier) (ha : I.obj a = b₀),
              ∃ hx : x = U.obj a,
                ψ = eqToIso (congrArg (fun z ↦ U.obj (E.inverse.obj z)) ha.symm) ≪≫
                  U.mapIso (E.unitIso.app a).symm ≪≫ eqToIso hx.symm := by
        rintro a₀ _ rfl
        let ψ₀ : U.obj (E.inverse.obj (I.obj a₀)) ≅ U.obj a₀ := U.mapIso (E.unitIso.app a₀).symm
        have htri : I.map (E.unitIso.inv.app a₀) = E.counitIso.hom.app (I.obj a₀) := by
          have t : I.map (E.unitIso.inv.app a₀) ≫ I.map (E.unitIso.hom.app a₀) ≫
              E.counitIso.hom.app (I.obj a₀) = I.map (E.unitIso.inv.app a₀) ≫ 𝟙 (I.obj a₀) :=
            I.map (E.unitIso.inv.app a₀) ≫= E.functor_unitIso_comp a₀
          simpa [← Category.assoc, ← I.map_comp] using t.symm
        refine ⟨U.obj a₀, Functor.congr_obj hsq a₀, ψ₀, Iso.ext ?_, fun a ha ↦ ?_⟩
        · have hc := Functor.congr_hom hsq (E.unitIso.inv.app a₀)
          dsimp [ψ₀]
          change (U ⋙ P).map (E.unitIso.inv.app a₀) ≫ eqToHom (Functor.congr_obj hsq a₀) = _
          rw [hc]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          change eqToHom _ ≫ V.map (I.map (E.unitIso.inv.app a₀)) = _
          rw [htri]
        · have ea : a = a₀ := hi_inj ha
          subst ea
          exact ⟨rfl, Iso.ext (by simp [ψ₀])⟩
      exact onImg h.choose b h.choose_spec
    · obtain ⟨x, hq, ψ, heq⟩ :=
        hp (eqToIso (Functor.congr_obj hsq (E.inverse.obj b)) ≪≫ V.mapIso (E.counitIso.app b))
      exact ⟨x, hq, ψ, heq, fun a ha ↦ False.elim (h ⟨a, ha⟩)⟩
  let lObj (b : B.Carrier) : X.Carrier := (choiceAt b).choose
  let hq (b : B.Carrier) : P.obj (lObj b) = V.obj b := (choiceAt b).choose_spec.choose
  let ψ (b : B.Carrier) : U.obj (E.inverse.obj b) ≅ lObj b :=
    (choiceAt b).choose_spec.choose_spec.choose
  have hψP (b : B.Carrier) :
      P.mapIso (ψ b) ≪≫ eqToIso (hq b) =
        eqToIso (Functor.congr_obj hsq (E.inverse.obj b)) ≪≫ V.mapIso (E.counitIso.app b) :=
    (choiceAt b).choose_spec.choose_spec.choose_spec.1
  have hψI (a : A.Carrier) :
      ∃ hx : lObj (I.obj a) = U.obj a,
        ψ (I.obj a) = U.mapIso (E.unitIso.app a).symm ≪≫ eqToIso hx.symm := by
    obtain ⟨hx, hIso⟩ := (choiceAt (I.obj a)).choose_spec.choose_spec.choose_spec.2 a rfl
    exact ⟨hx, by simpa using hIso⟩
  let L : B.Carrier ⥤ X.Carrier :=
    { obj := lObj
      map {b₁ b₂} f := (ψ b₁).inv ≫ U.map (E.inverse.map f) ≫ (ψ b₂).hom
      map_id _ := by simp
      map_comp _ _ := by simp }
  have hIL : I ⋙ L = U := by
    refine CategoryTheory.Functor.ext (fun a ↦ (hψI a).choose) (fun a₁ a₂ f ↦ ?_)
    have h₁ : (ψ (I.obj a₁)).inv =
        eqToHom (hψI a₁).choose ≫ U.map (E.unitIso.hom.app a₁) := by
      simpa using congrArg Iso.inv (hψI a₁).choose_spec
    have h₂ : (ψ (I.obj a₂)).hom =
        U.map (E.unitIso.inv.app a₂) ≫ eqToHom (hψI a₂).choose.symm := by
      simpa using congrArg Iso.hom (hψI a₂).choose_spec
    change (ψ (I.obj a₁)).inv ≫ U.map (E.inverse.map (I.map f)) ≫ (ψ (I.obj a₂)).hom =
      eqToHom (hψI a₁).choose ≫ U.map f ≫ eqToHom (hψI a₂).choose.symm
    rw [h₁, h₂]
    simp only [Category.assoc]
    have hnat : E.unitIso.hom.app a₁ ≫ E.inverse.map (I.map f) ≫ E.unitIso.inv.app a₂ = f := by
      have t : (f ≫ E.unitIso.hom.app a₂) ≫ E.unitIso.inv.app a₂ =
          (E.unitIso.hom.app a₁ ≫ E.inverse.map (I.map f)) ≫ E.unitIso.inv.app a₂ :=
        E.unitIso.hom.naturality f =≫ E.unitIso.inv.app a₂
      have hid : E.unitIso.hom.app a₂ ≫ E.unitIso.inv.app a₂ = 𝟙 a₂ := Iso.hom_inv_id_app _ _
      rw [Category.assoc, hid, Category.comp_id, Category.assoc] at t
      exact t.symm
    congr 1
    rw [← Category.assoc (U.map (E.inverse.map (I.map f))), ← Functor.map_comp,
      ← Category.assoc (U.map (E.unitIso.hom.app a₁)), ← Functor.map_comp, hnat]
  have hLP : L ⋙ P = V := by
    refine CategoryTheory.Functor.ext hq (fun b₁ b₂ f ↦ ?_)
    have hP_hom (b : B.Carrier) :
        P.map (ψ b).hom =
          eqToHom (Functor.congr_obj hsq (E.inverse.obj b)) ≫
            V.map (E.counitIso.hom.app b) ≫ eqToHom (hq b).symm := by
      simpa [Category.assoc] using (congrArg Iso.hom (hψP b) =≫ eqToHom (hq b).symm)
    have hP_inv (b : B.Carrier) :
        P.map (ψ b).inv =
          eqToHom (hq b) ≫ V.map (E.counitIso.inv.app b) ≫
            eqToHom (Functor.congr_obj hsq (E.inverse.obj b)).symm := by
      simpa [Category.assoc] using (eqToHom (hq b) ≫= congrArg Iso.inv (hψP b))
    have hUP : P.map (U.map (E.inverse.map f)) =
        eqToHom (Functor.congr_obj hsq (E.inverse.obj b₁)) ≫
          V.map (I.map (E.inverse.map f)) ≫
          eqToHom (Functor.congr_obj hsq (E.inverse.obj b₂)).symm :=
      Functor.congr_hom hsq (E.inverse.map f)
    have hnat : E.counitIso.inv.app b₁ ≫ I.map (E.inverse.map f) ≫ E.counitIso.hom.app b₂ = f := by
      have t : E.counitIso.inv.app b₁ ≫ I.map (E.inverse.map f) ≫ E.counitIso.hom.app b₂ =
          E.counitIso.inv.app b₁ ≫ E.counitIso.hom.app b₁ ≫ f :=
        E.counitIso.inv.app b₁ ≫= E.counitIso.hom.naturality f
      simpa [← Category.assoc] using t
    change P.map ((ψ b₁).inv ≫ U.map (E.inverse.map f) ≫ (ψ b₂).hom) =
      eqToHom (hq b₁) ≫ V.map f ≫ eqToHom (hq b₂).symm
    rw [Functor.map_comp, Functor.map_comp, hP_inv b₁, hP_hom b₂, hUP]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    conv_rhs => rw [← hnat]
    simp only [Functor.map_comp, Category.assoc]
  exact { l := L, fac_left := hIL, fac_right := hLP }

/-- Walking isomorphism: indiscrete two-object groupoid on a distinct carrier
(isolated from `Bool` so `walkingIsoGroupoid` cannot collide with `Preorder.smallCategory Bool`). -/
inductive WalkingIso : Type 0 where
  | zero
  | one
  deriving DecidableEq

instance walkingIsoGroupoid : Groupoid.{0} WalkingIso where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- Endpoint inclusion `• ↪ {zero ≅ one}` into the walking isomorphism. -/
def walkingIsoSource : FolkCat.of (Discrete PUnit.{1}) ⟶ FolkCat.of WalkingIso where
  obj _ := .zero
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

theorem walkingIsoSource_mem_trivCof : trivialCofibrations FolkCat walkingIsoSource := by
  rw [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff]
  refine ⟨fun x y _ ↦ by rcases x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; rfl, ?_⟩
  let eqv : Discrete PUnit.{1} ≌ WalkingIso :=
    { functor := walkingIsoSource
      inverse :=
        { obj _ := ⟨PUnit.unit⟩
          map _ := 𝟙 _
          map_id _ := rfl
          map_comp _ _ := (Category.id_comp _).symm }
      unitIso := Iso.refl _
      counitIso := NatIso.ofComponents (fun _ ↦ ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩) (fun _ ↦ rfl)
      functor_unitIso_comp _ := rfl }
  exact eqv.isEquivalence_functor

theorem folkFibrations_iff_rlp_walkingIso {X Y : FolkCat} (P : X ⟶ Y) :
    fibrations FolkCat P ↔ HasLiftingProperty walkingIsoSource P := by
  constructor
  · intro hp
    exact folk_lifting_trivCof_fib walkingIsoSource P walkingIsoSource_mem_trivCof hp
  · intro hlift k l e
    let U : FolkCat.of (Discrete PUnit.{1}) ⟶ X :=
      { obj _ := k, map _ := 𝟙 k, map_id _ := rfl, map_comp _ _ := (Category.id_comp _).symm }
    let vObj : WalkingIso → Y.Carrier := fun x ↦
      match x with
      | .zero => P.obj k
      | .one => l
    let vHom : ∀ a b : WalkingIso, vObj a ⟶ vObj b := fun a b ↦
      match a, b with
      | .zero, .zero => 𝟙 (P.obj k)
      | .zero, .one => e.hom
      | .one, .zero => e.inv
      | .one, .one => 𝟙 l
    let V : FolkCat.of WalkingIso ⟶ Y :=
      { obj := vObj
        map {a b} _ := vHom a b
        map_id a := by cases a <;> rfl
        map_comp {a b c} _ _ := by cases a <;> cases b <;> cases c <;> simp [vHom, vObj] }
    have sq : CommSq U walkingIsoSource P V :=
      ⟨CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
        change P.map (𝟙 k) = 𝟙 (P.obj k) ≫ 𝟙 (P.obj k) ≫ 𝟙 (P.obj k); simp)⟩
    have : sq.HasLift := hlift.sq_hasLift sq
    let L : WalkingIso ⥤ X.Carrier := sq.lift
    have hk : L.obj .zero = k := Functor.congr_obj sq.fac_left ⟨PUnit.unit⟩
    have hl : P.obj (L.obj .one) = l := Functor.congr_obj sq.fac_right .one
    let stepIso : L.obj .zero ≅ L.obj .one :=
      L.mapIso ⟨(PUnit.unit : (.zero : WalkingIso) ⟶ .one), PUnit.unit, rfl, rfl⟩
    let d : k ≅ L.obj .one := eqToIso hk.symm ≪≫ stepIso
    refine ⟨L.obj .one, hl, d, Iso.ext ?_⟩
    have hfac := Functor.congr_hom sq.fac_right (X := (.zero : WalkingIso)) (Y := .one) PUnit.unit
    dsimp [d, stepIso]
    rw [Functor.map_comp, eqToHom_map, Category.assoc]
    change eqToHom (congrArg P.obj hk.symm) ≫
      ((sq.lift ≫ P).map (PUnit.unit : (.zero : WalkingIso) ⟶ .one) ≫ eqToHom hl) = e.hom
    rw [hfac]
    simp [V, vHom]

instance folkFibrations_retract :
    (fibrations FolkCat).IsStableUnderRetracts := by
  have heq : fibrations FolkCat = (MorphismProperty.ofHoms (fun _ : Unit ↦ walkingIsoSource)).rlp := by
    ext X Y P
    rw [folkFibrations_iff_rlp_walkingIso]
    constructor
    · intro h A B f hf
      rcases hf with ⟨⟨⟩⟩
      exact h
    · intro h
      exact h walkingIsoSource ⟨()⟩
  rw [heq]
  infer_instance

private structure RawCofMiddle {X Y : FolkCat} (F : X ⟶ Y) where
  val : X.Carrier ⊕ Y.Carrier

private def rawCofProjObj {X Y : FolkCat} (F : X ⟶ Y) (z : RawCofMiddle F) : Y.Carrier :=
  match z with
  | ⟨.inl x⟩ => F.obj x
  | ⟨.inr y⟩ => y

private instance rawCofMiddleCategory {X Y : FolkCat} (F : X ⟶ Y) :
    SmallCategory (RawCofMiddle F) where
  Hom a b := rawCofProjObj F a ⟶ rawCofProjObj F b
  id a := 𝟙 (rawCofProjObj F a)
  comp g h := g ≫ h

instance folkHasFactorizationCofTrivFib :
    HasFactorization (cofibrations FolkCat) (trivialFibrations FolkCat) where
  nonempty_mapFactorizationData {X Y} F := by
    let Z : FolkCat := FolkCat.of (RawCofMiddle F)
    let i : X ⟶ Z := { obj x := ⟨.inl x⟩, map g := F.map g }
    let p : Z ⟶ Y := { obj z := rawCofProjObj F z, map g := g }
    have hi : cofibrations FolkCat i := fun _ _ h ↦ Sum.inl.inj (congrArg RawCofMiddle.val h)
    have hp : trivialFibrations FolkCat p :=
      (folkTrivialFibration_iff p).mpr
        ⟨fun y ↦ ⟨⟨.inr y⟩, rfl⟩, ⟨{ preimage g := g, map_preimage _ := rfl, preimage_map _ := rfl }⟩⟩
    exact ⟨{ Z := Z, i := i, p := p, fac := rfl, hi := hi, hp := hp }⟩

private structure RawTrivCofMiddle {X Y : FolkCat} (F : X ⟶ Y) where
  val : X.Carrier ⊕ (Σ (x : X.Carrier) (y : Y.Carrier), F.obj x ≅ y)

private def rawTrivCofBase {X Y : FolkCat} {F : X ⟶ Y} (z : RawTrivCofMiddle F) : X.Carrier :=
  match z with
  | ⟨.inl x⟩ => x
  | ⟨.inr ⟨x, _, _⟩⟩ => x

private def rawTrivCofTarget {X Y : FolkCat} {F : X ⟶ Y} (z : RawTrivCofMiddle F) : Y.Carrier :=
  match z with
  | ⟨.inl x⟩ => F.obj x
  | ⟨.inr ⟨_, y, _⟩⟩ => y

private def rawTrivCofIso {X Y : FolkCat} {F : X ⟶ Y} (z : RawTrivCofMiddle F) :
    F.obj (rawTrivCofBase z) ≅ rawTrivCofTarget z :=
  match z with
  | ⟨.inl x⟩ => Iso.refl (F.obj x)
  | ⟨.inr ⟨_, _, φ⟩⟩ => φ

private instance rawTrivCofMiddleCategory {X Y : FolkCat} (F : X ⟶ Y) :
    SmallCategory (RawTrivCofMiddle F) where
  Hom a b := rawTrivCofBase a ⟶ rawTrivCofBase b
  id a := 𝟙 (rawTrivCofBase a)
  comp g h := g ≫ h

instance folkHasFactorizationTrivCofFib :
    HasFactorization (trivialCofibrations FolkCat) (fibrations FolkCat) where
  nonempty_mapFactorizationData {X Y} F := by
    let Z : FolkCat := FolkCat.of (RawTrivCofMiddle F)
    let i : X ⟶ Z := { obj x := ⟨.inl x⟩, map g := g }
    let r : RawTrivCofMiddle F ⥤ X.Carrier := { obj z := rawTrivCofBase z, map g := g }
    let p : Z ⟶ Y :=
      { obj z := rawTrivCofTarget z
        map {a b} g := (rawTrivCofIso a).inv ≫ F.map g ≫ (rawTrivCofIso b).hom
        map_id a := by
          change (rawTrivCofIso a).inv ≫ F.map (𝟙 (rawTrivCofBase a)) ≫
            (rawTrivCofIso a).hom = 𝟙 (rawTrivCofTarget a)
          simp
        map_comp {a b c} g h := by
          change (rawTrivCofIso a).inv ≫ F.map (g ≫ h) ≫ (rawTrivCofIso c).hom =
            ((rawTrivCofIso a).inv ≫ F.map g ≫ (rawTrivCofIso b).hom) ≫
              ((rawTrivCofIso b).inv ≫ F.map h ≫ (rawTrivCofIso c).hom)
          simp }
    let eqv : X.Carrier ≌ RawTrivCofMiddle F :=
      { functor := i
        inverse := r
        unitIso := Iso.refl _
        counitIso := NatIso.ofComponents
          (fun z ↦
            { hom := (𝟙 (rawTrivCofBase z) : (⟨.inl (rawTrivCofBase z)⟩ : RawTrivCofMiddle F) ⟶ z)
              inv := (𝟙 (rawTrivCofBase z) : z ⟶ ⟨.inl (rawTrivCofBase z)⟩)
              hom_inv_id := Category.id_comp _
              inv_hom_id := Category.id_comp _ })
          (fun {a b} g ↦ (Category.comp_id (g : rawTrivCofBase a ⟶ rawTrivCofBase b)).trans
            (Category.id_comp _).symm)
        functor_unitIso_comp _ := Category.id_comp _ }
    have hi : trivialCofibrations FolkCat i := by
      rw [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff]
      exact ⟨fun _ _ h ↦ Sum.inl.inj (congrArg RawTrivCofMiddle.val h), eqv.isEquivalence_functor⟩
    have hp : fibrations FolkCat p := by
      intro z y e
      let z' : RawTrivCofMiddle F := ⟨.inr ⟨rawTrivCofBase z, y, rawTrivCofIso z ≪≫ e⟩⟩
      let d : z ≅ z' :=
        { hom := (𝟙 (rawTrivCofBase z) : z ⟶ z')
          inv := (𝟙 (rawTrivCofBase z) : z' ⟶ z)
          hom_inv_id := Category.id_comp _
          inv_hom_id := Category.id_comp _ }
      refine ⟨z', rfl, d, Iso.ext ?_⟩
      change ((rawTrivCofIso z).inv ≫ F.map (𝟙 (rawTrivCofBase z)) ≫
        (rawTrivCofIso z ≪≫ e).hom) ≫ 𝟙 y = e.hom
      simp
    have hfac : i ≫ p = F :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ g ↦ by
        change 𝟙 _ ≫ F.map g ≫ 𝟙 _ = 𝟙 _ ≫ F.map g ≫ 𝟙 _; rfl)
    exact ⟨{ Z := Z, i := i, p := p, fac := hfac, hi := hi, hp := hp }⟩

/-- The folk `ModelCategory` instance on `FolkCat`. -/
instance folkModelCategory : ModelCategory FolkCat where
  cm4a i p _ _ _ :=
    folk_lifting_trivCof_fib i p (mem_trivialCofibrations i) (fibration_iff p |>.mp inferInstance)
  cm4b i p _ _ _ :=
    folk_lifting_cof_trivFib i p (cofibration_iff i |>.mp inferInstance) (mem_trivialFibrations p)

/-- Weak equivalences in the folk model structure on `FolkCat` are equivalences of categories. -/
theorem folkWeakEquivalences_iff {X Y : FolkCat} (F : X ⟶ Y) :
    weakEquivalences FolkCat F ↔ F.IsEquivalence :=
  Iff.rfl

theorem folk_isCofibrant (X : FolkCat) : IsCofibrant X := by
  let initObj : FolkCat := FolkCat.of (Discrete PEmpty.{1})
  have hInit : IsInitial initObj :=
    IsInitial.ofUniqueHom
      (fun Y ↦
        { obj x := x.as.elim
          map {x _} _ := x.as.elim
          map_id x := x.as.elim
          map_comp {x _ _} _ _ := x.as.elim })
      (fun Y m ↦ CategoryTheory.Functor.ext (fun x ↦ x.as.elim) (fun x _ _ ↦ x.as.elim))
  rw [isCofibrant_iff_of_isInitial (hInit.to X) hInit, cofibration_iff]
  intro x
  exact x.as.elim

theorem folk_isFibrant (X : FolkCat) : IsFibrant X := by
  let termObj : FolkCat := FolkCat.of (Discrete PUnit.{1})
  have hSubHom : ∀ (a b : Discrete PUnit.{1}), Subsingleton (a ⟶ b) := by
    rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩
    exact ⟨fun a b ↦ by rcases a with ⟨⟨_⟩⟩; rcases b with ⟨⟨_⟩⟩; rfl⟩
  have hTerm : IsTerminal termObj :=
    IsTerminal.ofUniqueHom
      (fun Y ↦
        { obj _ := ⟨PUnit.unit⟩
          map _ := 𝟙 _
          map_id _ := rfl
          map_comp _ _ := (Category.id_comp _).symm })
      (fun Y m ↦ CategoryTheory.Functor.ext (fun x ↦ by cases m.obj x; rfl)
        (fun x y _ ↦ (hSubHom (m.obj x) (m.obj y)).elim _ _))
  rw [isFibrant_iff_of_isTerminal (hTerm.from X) hTerm, fibration_iff]
  intro x y e
  have hy : (hTerm.from X).obj x = y := by
    rcases (hTerm.from X).obj x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; rfl
  exact ⟨x, hy, Iso.refl x, Iso.ext ((hSubHom _ _).elim _ _)⟩

/-! #### Rezk's simplicial enrichment `Map(X, Y) = nerve (Core (X ⥤ Y))` -/

/-- Horizontal composition on functor cores. -/
def coreComp (X Y Z : FolkCat) :
    Core (X.Carrier ⥤ Y.Carrier) × Core (Y.Carrier ⥤ Z.Carrier) ⥤ Core (X.Carrier ⥤ Z.Carrier) where
  obj p := ⟨p.1.of ⋙ p.2.of⟩
  map a := ⟨NatIso.hcomp a.1.iso a.2.iso⟩
  map_id p := by
    apply Core.hom_ext
    apply NatTrans.ext
    funext x
    change (NatTrans.hcomp (𝟙 p.1.of) (𝟙 p.2.of)).app x = 𝟙 (p.2.of.obj (p.1.of.obj x))
    rw [NatTrans.hcomp_app]; simp
  map_comp {p q r} a b := by
    apply Core.hom_ext
    apply NatTrans.ext
    funext x
    change (NatTrans.hcomp (a.1.iso.hom ≫ b.1.iso.hom) (a.2.iso.hom ≫ b.2.iso.hom)).app x =
      (NatTrans.hcomp a.1.iso.hom a.2.iso.hom).app x ≫
        (NatTrans.hcomp b.1.iso.hom b.2.iso.hom).app x
    rw [NatTrans.hcomp_app, NatTrans.hcomp_app, NatTrans.hcomp_app]
    simp only [NatTrans.comp_app, Functor.map_comp, Category.assoc]
    rw [← Category.assoc (b.2.iso.hom.app (p.1.of.obj x)),
      ← b.2.iso.hom.naturality (a.1.iso.hom.app x), Category.assoc]

/-- Rezk's §6 simplicial category structure on `FolkCat`. -/
instance folkSimplicialCategory : SimplicialCategory FolkCat where
  Hom X Y := nerve (Core (X.Carrier ⥤ Y.Carrier))
  id X :=
    { app _ := ↾fun _ ↦ (CategoryTheory.Functor.const _).obj ⟨𝟭 X.Carrier⟩
      naturality _ _ _ := rfl }
  comp X Y Z :=
    { app _ := ↾fun p ↦ p.1.prod' p.2 ⋙ coreComp X Y Z
      naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; rfl }
  id_comp X Y := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro α
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    apply Core.hom_ext; apply NatTrans.ext; funext x
    change (NatTrans.hcomp (𝟙 (𝟭 X.Carrier)) (α.map f).iso.hom).app x = (α.map f).iso.hom.app x
    rw [NatTrans.hcomp_app]; simp
  comp_id X Y := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro α
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    apply Core.hom_ext; apply NatTrans.ext; funext x
    change (NatTrans.hcomp (α.map f).iso.hom (𝟙 (𝟭 Y.Carrier))).app x = (α.map f).iso.hom.app x
    rw [NatTrans.hcomp_app]; simp
  assoc W₀ X Y Z := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨α, β, γ⟩
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    apply Core.hom_ext; apply NatTrans.ext; funext x
    change (NatTrans.hcomp (NatTrans.hcomp (α.map f).iso.hom (β.map f).iso.hom) (γ.map f).iso.hom).app x =
      (NatTrans.hcomp (α.map f).iso.hom (NatTrans.hcomp (β.map f).iso.hom (γ.map f).iso.hom)).app x
    rw [NatTrans.hcomp_app, NatTrans.hcomp_app, NatTrans.hcomp_app, NatTrans.hcomp_app]; simp
  homEquiv {X Y} :=
    { toFun F :=
        { app _ := ↾fun _ ↦ (CategoryTheory.Functor.const _).obj ⟨F⟩
          naturality _ _ _ := rfl }
      invFun η := ((η.app (op ⦋0⦌) PUnit.unit).obj 0).of
      left_inv _ := rfl
      right_inv η := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟩
        have hDeg : η.app n PUnit.unit =
            (SimplexCategory.const n.unop ⦋0⦌ 0).toOrderHom.monotone.functor ⋙
              (η.app (op ⦋0⦌) PUnit.unit) := by
          exact ConcreteCategory.congr_hom
            (η.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) PUnit.unit
        rw [hDeg]
        refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
        apply Core.hom_ext
        have hmap : ((SimplexCategory.const n.unop ⦋0⦌ 0).toOrderHom.monotone.functor ⋙
            (η.app (op ⦋0⦌) PUnit.unit)).map f = 𝟙 ((η.app (op ⦋0⦌) PUnit.unit).obj 0) :=
          (η.app (op ⦋0⦌) PUnit.unit).map_id 0
        rw [hmap]; simp }
  homEquiv_id _ := rfl
  homEquiv_comp {X Y Z} F G := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j _ ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    apply Core.hom_ext; apply NatTrans.ext; funext x
    change 𝟙 (G.obj (F.obj x)) = (NatTrans.hcomp (NatTrans.id F) (NatTrans.id G)).app x
    rw [NatTrans.hcomp_app]; simp

/-! #### Simplicial tensors, cotensors, and SM7 on `FolkCat` -/

theorem nerve_kanComplex (G : Type 0) [Groupoid.{0} G] : (nerve G).KanComplex := by
  rw [LeanFormalizations.Quasicategories.kanComplex_iff_quasicategory_and_isGroupoid]
  refine ⟨inferInstance, ⟨fun {x y} f ↦ ?_⟩⟩
  let eqv : (nerve G).HomotopyCategory ≌ G :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of G))
  have : IsIso (eqv.functor.map f) := inferInstance
  exact isIso_of_reflects_iso f eqv.functor

instance folkHom_kanComplex (X Y : FolkCat) : (X ⟶[SSet.{0}] Y).KanComplex :=
  nerve_kanComplex (Core (X.Carrier ⥤ Y.Carrier))

/-- Auxiliary order map `⦋1⦌ ⟶ ⦋n⦌` sending `0 ↦ i` and `1 ↦ j` (for `i ≤ j`). -/
private def simplexEdgeMap {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun k ↦ if k = 0 then i else j, by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩

private def simplexTriangleMap {n : ℕ} {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    ⦋2⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun r ↦ if r = 0 then i else if r = 1 then j else k, by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [le_trans hij hjk]⟩

private theorem sset_map_map {K : SSet.{0}} {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (σ : K.obj (op c)) :
    K.map f.op (K.map g.op σ) = K.map (f ≫ g).op σ := by
  change (K.map g.op ≫ K.map f.op) σ = K.map (g.op ≫ f.op) σ
  rw [K.map_comp]

private theorem sset_map_map_congr {K : SSet.{0}} {a b c : SimplexCategory}
    (f : a ⟶ b) (g : b ⟶ c) {h : a ⟶ c} (heq : f ≫ g = h) (σ : K.obj (op c)) :
    K.map f.op (K.map g.op σ) = K.map h.op σ := by
  rw [sset_map_map, heq]

private theorem sset_map_map_id {K : SSet.{0}} {a b : SimplexCategory}
    (f : a ⟶ b) (g : b ⟶ a) (heq : f ≫ g = 𝟙 a) (σ : K.obj (op a)) :
    K.map f.op (K.map g.op σ) = σ := by
  rw [sset_map_map, heq, op_id, K.map_id]; rfl

private theorem sset_map_map_eq {K : SSet.{0}} {a b₁ b₂ c : SimplexCategory}
    (f₁ : a ⟶ b₁) (g₁ : b₁ ⟶ c) (f₂ : a ⟶ b₂) (g₂ : b₂ ⟶ c)
    (heq : f₁ ≫ g₁ = f₂ ≫ g₂) (σ : K.obj (op c)) :
    K.map f₁.op (K.map g₁.op σ) = K.map f₂.op (K.map g₂.op σ) := by
  rw [sset_map_map, sset_map_map, heq]

private def nerveGroupoidEdgeMap (K : SSet.{0}) (G : Type 0) [Groupoid.{0} G]
    (f : K ⟶ nerve G) {x y : K _⦋0⦌} (e : SSet.Edge x y) :
    (f.app (op ⦋0⦌) x).obj 0 ⟶ (f.app (op ⦋0⦌) y).obj 0 :=
  have h0 : (f.app (op ⦋0⦌) x).obj 0 = (f.app (op ⦋1⦌) e.edge).obj 0 := by
    have hn := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (1 : Fin 2)).op) e.edge
    change (f.app (op ⦋0⦌) (K.map (SimplexCategory.δ (1 : Fin 2)).op e.edge)) = _ at hn
    have hs : K.map (SimplexCategory.δ (1 : Fin 2)).op e.edge = x := e.src_eq
    rw [hs] at hn
    exact congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hn
  have h1 : (f.app (op ⦋1⦌) e.edge).obj 1 = (f.app (op ⦋0⦌) y).obj 0 := by
    have hn := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (0 : Fin 2)).op) e.edge
    change (f.app (op ⦋0⦌) (K.map (SimplexCategory.δ (0 : Fin 2)).op e.edge)) = _ at hn
    have ht : K.map (SimplexCategory.δ (0 : Fin 2)).op e.edge = y := e.tgt_eq
    rw [ht] at hn
    exact (congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hn).symm
  eqToHom h0 ≫ (f.app (op ⦋1⦌) e.edge).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
    eqToHom h1

private theorem nerveGroupoidEdgeMap_comp (K : SSet.{0}) (G : Type 0) [Groupoid.{0} G]
    (f : K ⟶ nerve G) {x₀ x₁ x₂ : K _⦋0⦌}
    {e₀₁ : SSet.Edge x₀ x₁} {e₁₂ : SSet.Edge x₁ x₂} {e₀₂ : SSet.Edge x₀ x₂}
    (hc : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    nerveGroupoidEdgeMap K G f e₀₁ ≫ nerveGroupoidEdgeMap K G f e₁₂ =
      nerveGroupoidEdgeMap K G f e₀₂ := by
  dsimp only [nerveGroupoidEdgeMap]
  let σ : ComposableArrows G 2 := f.app (op ⦋2⦌) hc.simplex
  have hd2 : f.app (op ⦋1⦌) e₀₁.edge =
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor ⋙ σ := by
    rw [← hc.d₂]
    exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (2 : Fin 3)).op) hc.simplex
  have hd0 : f.app (op ⦋1⦌) e₁₂.edge =
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor ⋙ σ := by
    rw [← hc.d₀]
    exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (0 : Fin 3)).op) hc.simplex
  have hd1 : f.app (op ⦋1⦌) e₀₂.edge =
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone.functor ⋙ σ := by
    rw [← hc.d₁]
    exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (1 : Fin 3)).op) hc.simplex
  have hcomp := σ.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    (homOfLE (by decide : (1 : Fin 3) ≤ 2))
  have h2' := Functor.congr_hom hd2 (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have h0' := Functor.congr_hom hd0 (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have h1' := Functor.congr_hom hd1 (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  rw [h2', h0', h1']
  simp only [Functor.comp_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hδ2 : (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor.map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = homOfLE (by decide : (0 : Fin 3) ≤ 1) := rfl
  have hδ0 : (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor.map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = homOfLE (by decide : (1 : Fin 3) ≤ 2) := rfl
  have hδ1 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone.functor.map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = homOfLE (by decide : (0 : Fin 3) ≤ 2) := rfl
  rw [hδ2, hδ0, hδ1]
  simp only [eqToHom_refl, Category.id_comp, ← Category.assoc]
  rw [Category.assoc (eqToHom _), ← hcomp]
  simp only [Category.assoc]
  rfl

private def nerveGroupoidToFunctor (K : SSet.{0}) (G : Type 0) [Groupoid.{0} G]
    (f : K ⟶ nerve G) : K.FundamentalGroupoid ⥤ G :=
  SSet.FundamentalGroupoid.desc
    (fun x ↦ (f.app (op ⦋0⦌) x).obj 0)
    (fun {_ _} e ↦ nerveGroupoidEdgeMap K G f e)
    (fun hc ↦ nerveGroupoidEdgeMap_comp K G f hc)

private theorem nerveGroupoidToFunctor_map_edge (K : SSet.{0}) (G : Type 0) [Groupoid.{0} G]
    (f : K ⟶ nerve G) {x y : K _⦋0⦌} (e : SSet.Edge x y) :
    (nerveGroupoidToFunctor K G f).map (SSet.FundamentalGroupoid.homMk e) =
      eqToHom (by
        have hn := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (1 : Fin 2)).op) e.edge
        change f.app (op ⦋0⦌) (K.map (SimplexCategory.δ (1 : Fin 2)).op e.edge) = _ at hn
        have hs : K.map (SimplexCategory.δ (1 : Fin 2)).op e.edge = x := e.src_eq
        rw [hs] at hn
        exact congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hn) ≫
      (f.app (op ⦋1⦌) e.edge).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
      eqToHom (by
        have hn := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (0 : Fin 2)).op) e.edge
        change f.app (op ⦋0⦌) (K.map (SimplexCategory.δ (0 : Fin 2)).op e.edge) = _ at hn
        have ht : K.map (SimplexCategory.δ (0 : Fin 2)).op e.edge = y := e.tgt_eq
        rw [ht] at hn
        exact (congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hn).symm) := by
  simp only [nerveGroupoidToFunctor, SSet.FundamentalGroupoid.desc_map_homMk, nerveGroupoidEdgeMap]

private def nerveGroupoidOfFunctor (K : SSet.{0}) (G : Type 0) [Groupoid.{0} G]
    (F : K.FundamentalGroupoid ⥤ G) : K ⟶ nerve G where
  app n := ↾fun σ ↦
    { obj i := F.obj (SSet.FundamentalGroupoid.mk
        (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ))
      map {i j} hij :=
        F.map (SSet.FundamentalGroupoid.homMk
          { edge := K.map (simplexEdgeMap hij.le).op σ
            src_eq := sset_map_map_congr _ _ (by ext r; fin_cases r; rfl) σ
            tgt_eq := sset_map_map_congr _ _ (by ext r; fin_cases r; rfl) σ })
      map_id i := by
        let e₀ : SSet.Edge
            (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ)
            (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ) :=
          { edge := K.map (simplexEdgeMap (le_refl i)).op σ
            src_eq := sset_map_map_congr _ _ (by ext r; fin_cases r; rfl) σ
            tgt_eq := sset_map_map_congr _ _ (by ext r; fin_cases r; rfl) σ }
        have he : e₀ = SSet.Edge.id (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ) := by
          apply SSet.Edge.ext
          exact (sset_map_map_congr (SimplexCategory.σ (0 : Fin 1))
            (SimplexCategory.const ⦋0⦌ n.unop i) (by ext r; fin_cases r <;> rfl) σ).symm
        change F.map (SSet.FundamentalGroupoid.homMk e₀) = _
        rw [he, SSet.FundamentalGroupoid.homMk_id, F.map_id]
      map_comp {i j k} hij hjk := by
        rw [← F.map_comp]
        congr 1
        exact (SSet.Edge.CompStruct.homMk_comp
          { simplex := K.map (simplexTriangleMap hij.le hjk.le).op σ
            d₂ := by
              change K.map (SimplexCategory.δ (2 : Fin 3)).op (K.map (simplexTriangleMap hij.le hjk.le).op σ) = _
              exact sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) σ
            d₀ := by
              change K.map (SimplexCategory.δ (0 : Fin 3)).op (K.map (simplexTriangleMap hij.le hjk.le).op σ) = _
              exact sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) σ
            d₁ := by
              change K.map (SimplexCategory.δ (1 : Fin 3)).op (K.map (simplexTriangleMap hij.le hjk.le).op σ) = _
              exact sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) σ }).symm }
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro σ
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · exact congrArg (fun x ↦ F.obj (SSet.FundamentalGroupoid.mk x))
        (sset_map_map_congr (SimplexCategory.const ⦋0⦌ m.unop i) θ.unop
          (by ext r; fin_cases r; rfl) σ)
    · have hobj : ∀ a : Fin (m.unop.len + 1),
          K.map (SimplexCategory.const ⦋0⦌ m.unop a).op (K.map θ.unop.op σ) =
            K.map (SimplexCategory.const ⦋0⦌ n.unop (θ.unop.toOrderHom a)).op σ :=
        fun a ↦ sset_map_map_congr _ _ (by ext r; fin_cases r; rfl) σ
      have hedge : K.map (simplexEdgeMap hij.le).op (K.map θ.unop.op σ) =
          K.map (simplexEdgeMap (θ.unop.toOrderHom.monotone hij.le)).op σ :=
        sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) σ
      have heq : ∀ {a₁ a₂ b₁ b₂ : K _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (e₁ : SSet.Edge a₁ b₁) (e₂ : SSet.Edge a₂ b₂), e₁.edge = e₂.edge →
          F.map (SSet.FundamentalGroupoid.homMk e₁) =
            eqToHom (congrArg (fun x ↦ F.obj (SSet.FundamentalGroupoid.mk x)) ha) ≫
            F.map (SSet.FundamentalGroupoid.homMk e₂) ≫
            eqToHom (congrArg (fun x ↦ F.obj (SSet.FundamentalGroupoid.mk x)) hb).symm := by
        rintro a₁ _ b₁ _ rfl rfl e₁ e₂ he
        have : e₁ = e₂ := SSet.Edge.ext he
        subst this; simp
      exact heq (hobj i) (hobj j) _ _ hedge

/-- Maps `K ⟶ nerve G` into the nerve of a small groupoid biject with functors
`K.FundamentalGroupoid ⥤ G`, with definitional action on vertices and edges. -/
private def nerveGroupoidHomEquiv (K : SSet.{0}) (G : Type 0) [Groupoid.{0} G] :
    (K ⟶ nerve G) ≃ (K.FundamentalGroupoid ⥤ G) where
  toFun := nerveGroupoidToFunctor K G
  invFun := nerveGroupoidOfFunctor K G
  left_inv f := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · have hn := ConcreteCategory.congr_hom
        (f.naturality (SimplexCategory.const ⦋0⦌ n.unop i).op) σ
      exact congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hn
    · have hn : f.app (op ⦋1⦌) (K.map (simplexEdgeMap hij.le).op σ) =
          (nerve G).map (simplexEdgeMap hij.le).op (f.app n σ) :=
        ConcreteCategory.congr_hom (f.naturality (simplexEdgeMap hij.le).op) σ
      have hm := Functor.congr_hom hn (homOfLE (by decide : (0 : Fin 2) ≤ 1))
      let eσ : SSet.Edge
          (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ)
          (K.map (SimplexCategory.const ⦋0⦌ n.unop j).op σ) :=
        { edge := K.map (simplexEdgeMap hij.le).op σ
          src_eq := sset_map_map_congr _ _ (by ext r; fin_cases r; rfl) σ
          tgt_eq := sset_map_map_congr _ _ (by ext r; fin_cases r; rfl) σ }
      change (nerveGroupoidToFunctor K G f).map (SSet.FundamentalGroupoid.homMk eσ) = _
      rw [nerveGroupoidToFunctor_map_edge]
      change eqToHom _ ≫ (f.app (op ⦋1⦌) (K.map (simplexEdgeMap hij.le).op σ)).map
          (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom _ = _
      rw [hm]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      rfl
  right_inv F := by
    refine SSet.FundamentalGroupoid.functor_ext (fun x ↦ ?_) (fun {x y} e ↦ ?_)
    · change F.obj (SSet.FundamentalGroupoid.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x)) = _
      have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
      rw [hc, op_id, K.map_id]; rfl
    · have h1 : simplexEdgeMap (by decide : (0 : Fin 2) ≤ 1) = 𝟙 ⦋1⦌ := by
        ext r; fin_cases r <;> rfl
      have h2 : ∀ {a₁ a₂ b₁ b₂ : K _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (e₁ : SSet.Edge a₁ b₁) (e₂ : SSet.Edge a₂ b₂), e₁.edge = e₂.edge →
          F.map (SSet.FundamentalGroupoid.homMk e₁) =
            eqToHom (congrArg (fun u ↦ F.obj (SSet.FundamentalGroupoid.mk u)) ha) ≫
            F.map (SSet.FundamentalGroupoid.homMk e₂) ≫
            eqToHom (congrArg (fun u ↦ F.obj (SSet.FundamentalGroupoid.mk u)) hb).symm := by
        rintro a₁ _ b₁ _ rfl rfl e₁ e₂ he
        have : e₁ = e₂ := SSet.Edge.ext he
        subst this; simp
      rw [nerveGroupoidToFunctor_map_edge]
      let e₁ : SSet.Edge
          (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge)
          (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge) :=
        { edge := K.map (simplexEdgeMap (by decide : (0 : Fin 2) ≤ 1)).op e.edge
          src_eq := sset_map_map_congr _ _ (by ext r; fin_cases r; rfl) e.edge
          tgt_eq := sset_map_map_congr _ _ (by ext r; fin_cases r; rfl) e.edge }
      have hedge : e₁.edge = e.edge := by
        change K.map (simplexEdgeMap (by decide : (0 : Fin 2) ≤ 1)).op e.edge = e.edge
        rw [h1, op_id, K.map_id]; rfl
      have hs : K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge = x := by
        have hconst : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
          ext r; fin_cases r; rfl
        rw [hconst]; exact e.src_eq
      have ht : K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge = y := by
        have hconst : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by
          ext r; fin_cases r; rfl
        rw [hconst]; exact e.tgt_eq
      change eqToHom _ ≫ F.map (SSet.FundamentalGroupoid.homMk e₁) ≫ eqToHom _ = _
      rw [h2 hs ht e₁ e hedge]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private theorem nerveGroupoidHomEquiv_obj (K : SSet.{0}) (G : Type 0) [Groupoid.{0} G]
    (f : K ⟶ nerve G) (x : K _⦋0⦌) :
    (nerveGroupoidHomEquiv K G f).obj (SSet.FundamentalGroupoid.mk x) =
      (f.app (op ⦋0⦌) x).obj 0 := rfl

private theorem nerveGroupoidHomEquiv_map_edge (K : SSet.{0}) (G : Type 0) [Groupoid.{0} G]
    (f : K ⟶ nerve G) {x y : K _⦋0⦌} (e : SSet.Edge x y) :
    (nerveGroupoidHomEquiv K G f).map (SSet.FundamentalGroupoid.homMk e) =
      eqToHom (by
        have hn := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (1 : Fin 2)).op) e.edge
        change f.app (op ⦋0⦌) (K.map (SimplexCategory.δ (1 : Fin 2)).op e.edge) = _ at hn
        have hs : K.map (SimplexCategory.δ (1 : Fin 2)).op e.edge = x := e.src_eq
        rw [hs] at hn
        exact congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hn) ≫
      (f.app (op ⦋1⦌) e.edge).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
      eqToHom (by
        have hn := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (0 : Fin 2)).op) e.edge
        change f.app (op ⦋0⦌) (K.map (SimplexCategory.δ (0 : Fin 2)).op e.edge) = _ at hn
        have ht : K.map (SimplexCategory.δ (0 : Fin 2)).op e.edge = y := e.tgt_eq
        rw [ht] at hn
        exact (congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hn).symm) :=
  nerveGroupoidToFunctor_map_edge K G f e

/-- Fundamental groupoid preserves binary products: forward functor `Π₁(K ⊗ L) ⥤ Π₁(K) × Π₁(L)`. -/
private def fundamentalGroupoidProdLeft (K L : SSet.{0}) :
    (K ⊗ L).FundamentalGroupoid ⥤ K.FundamentalGroupoid × L.FundamentalGroupoid :=
  (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L)).prod'
    (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L))

/-- Left leg `Π₁(K) ⥤ Π₁(K ⊗ L)` at fixed vertex `y : L _⦋0⦌`, with definitional vertex action. -/
private def fgInK {K L : SSet.{0}} (y : L _⦋0⦌) :
    K.FundamentalGroupoid ⥤ (K ⊗ L).FundamentalGroupoid :=
  SSet.FundamentalGroupoid.desc
    (fun x ↦ SSet.FundamentalGroupoid.mk (x, y))
    (fun {x₁ x₂} e ↦ SSet.FundamentalGroupoid.homMk
      { edge := (e.edge, L.map (SimplexCategory.σ (0 : Fin 1)).op y)
        src_eq := Prod.ext e.src_eq (sset_map_map_id _ _ (by ext r; fin_cases r; rfl) y)
        tgt_eq := Prod.ext e.tgt_eq (sset_map_map_id _ _ (by ext r; fin_cases r; rfl) y) })
    (fun {x₀ x₁ x₂ e₀₁ e₁₂ e₀₂} hc ↦
      SSet.Edge.CompStruct.homMk_comp
        { simplex := (hc.simplex, L.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op y)
          d₂ := Prod.ext hc.d₂ (sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) y)
          d₀ := Prod.ext hc.d₀ (sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) y)
          d₁ := Prod.ext hc.d₁ (sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) y) })

/-- Right leg `Π₁(L) ⥤ Π₁(K ⊗ L)` at fixed vertex `x : K _⦋0⦌`, with definitional vertex action. -/
private def fgInL {K L : SSet.{0}} (x : K _⦋0⦌) :
    L.FundamentalGroupoid ⥤ (K ⊗ L).FundamentalGroupoid :=
  SSet.FundamentalGroupoid.desc
    (fun y ↦ SSet.FundamentalGroupoid.mk (x, y))
    (fun {y₁ y₂} e ↦ SSet.FundamentalGroupoid.homMk
      { edge := (K.map (SimplexCategory.σ (0 : Fin 1)).op x, e.edge)
        src_eq := Prod.ext (sset_map_map_id _ _ (by ext r; fin_cases r; rfl) x) e.src_eq
        tgt_eq := Prod.ext (sset_map_map_id _ _ (by ext r; fin_cases r; rfl) x) e.tgt_eq })
    (fun {y₀ y₁ y₂ e₀₁ e₁₂ e₀₂} hc ↦
      SSet.Edge.CompStruct.homMk_comp
        { simplex := (K.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op x, hc.simplex)
          d₂ := Prod.ext (sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) x) hc.d₂
          d₀ := Prod.ext (sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) x) hc.d₀
          d₁ := Prod.ext (sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) x) hc.d₁ })

private theorem fgInK_map_homMk {K L : SSet.{0}} (y : L _⦋0⦌) {x₁ x₂ : K _⦋0⦌}
    (e : SSet.Edge x₁ x₂) :
    (fgInK y).map (SSet.FundamentalGroupoid.homMk e) =
      SSet.FundamentalGroupoid.homMk (X := K ⊗ L) (x := (x₁, y)) (y := (x₂, y))
        { edge := (e.edge, L.map (SimplexCategory.σ (0 : Fin 1)).op y)
          src_eq := Prod.ext e.src_eq (sset_map_map_id (SimplexCategory.δ (1 : Fin 2))
            (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) y)
          tgt_eq := Prod.ext e.tgt_eq (sset_map_map_id (SimplexCategory.δ (0 : Fin 2))
            (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) y) } := by
  unfold fgInK
  rw [SSet.FundamentalGroupoid.desc_map_homMk]
  intro x₀ x₁ x₂ e₀₁ e₁₂ e₀₂ hc
  exact SSet.Edge.CompStruct.homMk_comp
    { simplex := (hc.simplex, L.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op y)
      d₂ := Prod.ext hc.d₂ (sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) y)
      d₀ := Prod.ext hc.d₀ (sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) y)
      d₁ := Prod.ext hc.d₁ (sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) y) }

private theorem fgInL_map_homMk {K L : SSet.{0}} (x : K _⦋0⦌) {y₁ y₂ : L _⦋0⦌}
    (e : SSet.Edge y₁ y₂) :
    (fgInL x).map (SSet.FundamentalGroupoid.homMk e) =
      SSet.FundamentalGroupoid.homMk (X := K ⊗ L) (x := (x, y₁)) (y := (x, y₂))
        { edge := (K.map (SimplexCategory.σ (0 : Fin 1)).op x, e.edge)
          src_eq := Prod.ext (sset_map_map_id (SimplexCategory.δ (1 : Fin 2))
            (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) x) e.src_eq
          tgt_eq := Prod.ext (sset_map_map_id (SimplexCategory.δ (0 : Fin 2))
            (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) x) e.tgt_eq } := by
  unfold fgInL
  rw [SSet.FundamentalGroupoid.desc_map_homMk]
  intro y₀ y₁ y₂ e₀₁ e₁₂ e₀₂ hc
  exact SSet.Edge.CompStruct.homMk_comp
    { simplex := (K.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op x, hc.simplex)
      d₂ := Prod.ext (sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) x) hc.d₂
      d₀ := Prod.ext (sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) x) hc.d₀
      d₁ := Prod.ext (sset_map_map_congr _ _ (by ext r; fin_cases r <;> rfl) x) hc.d₁ }

/-- Product-preserving inverse functor `Π₁(K) × Π₁(L) ⥤ Π₁(K ⊗ L)`. -/
private def fundamentalGroupoidProdRight (K L : SSet.{0}) :
    K.FundamentalGroupoid × L.FundamentalGroupoid ⥤ (K ⊗ L).FundamentalGroupoid := by
  have hcomm : ∀ {x₁ x₂ : K.FundamentalGroupoid} {y₁ y₂ : L.FundamentalGroupoid}
      (f : x₁ ⟶ x₂) (g : y₁ ⟶ y₂),
      (fgInK y₁.pt).map f ≫ (fgInL x₂.pt).map g =
      (fgInL x₁.pt).map g ≫ (fgInK y₂.pt).map f := by
    intro x₁ x₂ y₁ y₂ f
    induction f using SSet.FundamentalGroupoid.hom_rec with
    | @homMk a₁ a₂ eK =>
      intro g
      induction g using SSet.FundamentalGroupoid.hom_rec with
      | @homMk b₁ b₂ eL =>
        let eKL : SSet.Edge (X := K ⊗ L) (a₁, b₁) (a₂, b₂) :=
          ⟨(eK.edge, eL.edge), Prod.ext eK.src_eq eL.src_eq, Prod.ext eK.tgt_eq eL.tgt_eq⟩
        let eK₁ : SSet.Edge (X := K ⊗ L) (a₁, b₁) (a₂, b₁) :=
          { edge := (eK.edge, L.map (SimplexCategory.σ (0 : Fin 1)).op b₁)
            src_eq := Prod.ext eK.src_eq (sset_map_map_id (SimplexCategory.δ (1 : Fin 2))
              (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) _)
            tgt_eq := Prod.ext eK.tgt_eq (sset_map_map_id (SimplexCategory.δ (0 : Fin 2))
              (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) _) }
        let eL₂ : SSet.Edge (X := K ⊗ L) (a₂, b₁) (a₂, b₂) :=
          { edge := (K.map (SimplexCategory.σ (0 : Fin 1)).op a₂, eL.edge)
            src_eq := Prod.ext (sset_map_map_id (SimplexCategory.δ (1 : Fin 2))
              (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) _) eL.src_eq
            tgt_eq := Prod.ext (sset_map_map_id (SimplexCategory.δ (0 : Fin 2))
              (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) _) eL.tgt_eq }
        let eL₁ : SSet.Edge (X := K ⊗ L) (a₁, b₁) (a₁, b₂) :=
          { edge := (K.map (SimplexCategory.σ (0 : Fin 1)).op a₁, eL.edge)
            src_eq := Prod.ext (sset_map_map_id (SimplexCategory.δ (1 : Fin 2))
              (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) _) eL.src_eq
            tgt_eq := Prod.ext (sset_map_map_id (SimplexCategory.δ (0 : Fin 2))
              (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) _) eL.tgt_eq }
        let eK₂ : SSet.Edge (X := K ⊗ L) (a₁, b₂) (a₂, b₂) :=
          { edge := (eK.edge, L.map (SimplexCategory.σ (0 : Fin 1)).op b₂)
            src_eq := Prod.ext eK.src_eq (sset_map_map_id (SimplexCategory.δ (1 : Fin 2))
              (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) _)
            tgt_eq := Prod.ext eK.tgt_eq (sset_map_map_id (SimplexCategory.δ (0 : Fin 2))
              (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) _) }
        have hc₁ : SSet.Edge.CompStruct eK₁ eL₂ eKL :=
          { simplex := (K.map (SimplexCategory.σ (1 : Fin 2)).op eK.edge,
                        L.map (SimplexCategory.σ (0 : Fin 2)).op eL.edge)
            d₂ := Prod.ext
              (sset_map_map_id (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.σ (1 : Fin 2))
                (by ext r; fin_cases r <;> rfl) _)
              ((sset_map_map_eq (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.σ (0 : Fin 2))
                  (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.δ (1 : Fin 2))
                  (by ext r; fin_cases r <;> rfl) eL.edge).trans
                (congrArg (L.map (SimplexCategory.σ (0 : Fin 1)).op) eL.src_eq))
            d₀ := Prod.ext
              ((sset_map_map_eq (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.σ (1 : Fin 2))
                  (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.δ (0 : Fin 2))
                  (by ext r; fin_cases r <;> rfl) eK.edge).trans
                (congrArg (K.map (SimplexCategory.σ (0 : Fin 1)).op) eK.tgt_eq))
              (sset_map_map_id (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.σ (0 : Fin 2))
                (by ext r; fin_cases r <;> rfl) _)
            d₁ := Prod.ext
              (sset_map_map_id (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.σ (1 : Fin 2))
                (by ext r; fin_cases r <;> rfl) _)
              (sset_map_map_id (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.σ (0 : Fin 2))
                (by ext r; fin_cases r <;> rfl) _) }
        have hc₂ : SSet.Edge.CompStruct eL₁ eK₂ eKL :=
          { simplex := (K.map (SimplexCategory.σ (0 : Fin 2)).op eK.edge,
                        L.map (SimplexCategory.σ (1 : Fin 2)).op eL.edge)
            d₂ := Prod.ext
              ((sset_map_map_eq (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.σ (0 : Fin 2))
                  (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.δ (1 : Fin 2))
                  (by ext r; fin_cases r <;> rfl) eK.edge).trans
                (congrArg (K.map (SimplexCategory.σ (0 : Fin 1)).op) eK.src_eq))
              (sset_map_map_id (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.σ (1 : Fin 2))
                (by ext r; fin_cases r <;> rfl) _)
            d₀ := Prod.ext
              (sset_map_map_id (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.σ (0 : Fin 2))
                (by ext r; fin_cases r <;> rfl) _)
              ((sset_map_map_eq (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.σ (1 : Fin 2))
                  (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.δ (0 : Fin 2))
                  (by ext r; fin_cases r <;> rfl) eL.edge).trans
                (congrArg (L.map (SimplexCategory.σ (0 : Fin 1)).op) eL.tgt_eq))
            d₁ := Prod.ext
              (sset_map_map_id (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.σ (0 : Fin 2))
                (by ext r; fin_cases r <;> rfl) _)
              (sset_map_map_id (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.σ (1 : Fin 2))
                (by ext r; fin_cases r <;> rfl) _) }
        change (fgInK b₁).map (SSet.FundamentalGroupoid.homMk eK) ≫
            (fgInL a₂).map (SSet.FundamentalGroupoid.homMk eL) =
          (fgInL a₁).map (SSet.FundamentalGroupoid.homMk eL) ≫
            (fgInK b₂).map (SSet.FundamentalGroupoid.homMk eK)
        rw [fgInK_map_homMk, fgInL_map_homMk, fgInL_map_homMk, fgInK_map_homMk]
        exact (hc₁.homMk_comp).trans (hc₂.homMk_comp).symm
      | inv g hg =>
        rw [Functor.map_inv, Functor.map_inv]
        apply (IsIso.comp_inv_eq _).2
        rw [Category.assoc, hg, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
      | comp g₁ g₂ hg₁ hg₂ =>
        rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, hg₁, Category.assoc, hg₂,
          Category.assoc]
    | inv f hf =>
      intro g
      rw [Functor.map_inv, Functor.map_inv]
      apply (IsIso.inv_comp_eq _).2
      rw [← Category.assoc, hf g, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    | comp f₁ f₂ hf₁ hf₂ =>
      intro g
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, hf₂ g, ← Category.assoc, hf₁ g,
        Category.assoc]
  exact
    { obj p := SSet.FundamentalGroupoid.mk (p.1.pt, p.2.pt)
      map {p q} f := (fgInK p.2.pt).map f.1 ≫ (fgInL q.1.pt).map f.2
      map_id p := by
        change (fgInK p.2.pt).map (𝟙 p.1) ≫ (fgInL p.1.pt).map (𝟙 p.2) = _
        rw [(fgInK p.2.pt).map_id, (fgInL p.1.pt).map_id]
        exact Category.id_comp _
      map_comp {p q r} f g := by
        change (fgInK p.2.pt).map (f.1 ≫ g.1) ≫ (fgInL r.1.pt).map (f.2 ≫ g.2) = _
        rw [(fgInK p.2.pt).map_comp, (fgInL r.1.pt).map_comp, Category.assoc,
          ← Category.assoc ((fgInK p.2.pt).map g.1), hcomm g.1 f.2]
        simp only [Category.assoc] }

private theorem fundamentalGroupoidProd_left_right (K L : SSet.{0}) :
    fundamentalGroupoidProdLeft K L ⋙ fundamentalGroupoidProdRight K L =
      𝟭 (K ⊗ L).FundamentalGroupoid := by
  refine SSet.FundamentalGroupoid.functor_ext (fun x ↦ rfl) (fun {x y} e ↦ ?_)
  dsimp only [Functor.comp_map, Functor.id_map, fundamentalGroupoidProdLeft,
    fundamentalGroupoidProdRight, Functor.prod'_map]
  rw [SSet.mapFundamentalGroupoid_map_homMk, SSet.mapFundamentalGroupoid_map_homMk]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  let eK : SSet.Edge (X := K) x.1 y.1 :=
    ⟨e.edge.1, congrArg Prod.fst e.src_eq, congrArg Prod.fst e.tgt_eq⟩
  let eL : SSet.Edge (X := L) x.2 y.2 :=
    ⟨e.edge.2, congrArg Prod.snd e.src_eq, congrArg Prod.snd e.tgt_eq⟩
  let eK₁ : SSet.Edge (X := K ⊗ L) (x.1, x.2) (y.1, x.2) :=
    { edge := (eK.edge, L.map (SimplexCategory.σ (0 : Fin 1)).op x.2)
      src_eq := Prod.ext eK.src_eq (sset_map_map_id (SimplexCategory.δ (1 : Fin 2))
        (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) _)
      tgt_eq := Prod.ext eK.tgt_eq (sset_map_map_id (SimplexCategory.δ (0 : Fin 2))
        (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) _) }
  let eL₂ : SSet.Edge (X := K ⊗ L) (y.1, x.2) (y.1, y.2) :=
    { edge := (K.map (SimplexCategory.σ (0 : Fin 1)).op y.1, eL.edge)
      src_eq := Prod.ext (sset_map_map_id (SimplexCategory.δ (1 : Fin 2))
        (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) _) eL.src_eq
      tgt_eq := Prod.ext (sset_map_map_id (SimplexCategory.δ (0 : Fin 2))
        (SimplexCategory.σ (0 : Fin 1)) (by ext r; fin_cases r; rfl) _) eL.tgt_eq }
  have h1 : (fgInK x.2).map (SSet.FundamentalGroupoid.homMk eK) =
      SSet.FundamentalGroupoid.homMk eK₁ := fgInK_map_homMk x.2 eK
  have h2 : (fgInL y.1).map (SSet.FundamentalGroupoid.homMk eL) =
      SSet.FundamentalGroupoid.homMk eL₂ := fgInL_map_homMk y.1 eL
  have hL : (fgInK x.2).map (SSet.FundamentalGroupoid.homMk eK) ≫
      (fgInL y.1).map (SSet.FundamentalGroupoid.homMk eL) =
    SSet.FundamentalGroupoid.homMk e := by
    rw [h1, h2]
    have hc : SSet.Edge.CompStruct eK₁ eL₂ e :=
      { simplex := (K.map (SimplexCategory.σ (1 : Fin 2)).op eK.edge,
                    L.map (SimplexCategory.σ (0 : Fin 2)).op eL.edge)
        d₂ := Prod.ext
          (sset_map_map_id (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.σ (1 : Fin 2))
            (by ext r; fin_cases r <;> rfl) _)
          ((sset_map_map_eq (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.σ (0 : Fin 2))
              (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.δ (1 : Fin 2))
              (by ext r; fin_cases r <;> rfl) eL.edge).trans
            (congrArg (L.map (SimplexCategory.σ (0 : Fin 1)).op) eL.src_eq))
        d₀ := Prod.ext
          ((sset_map_map_eq (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.σ (1 : Fin 2))
              (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.δ (0 : Fin 2))
              (by ext r; fin_cases r <;> rfl) eK.edge).trans
            (congrArg (K.map (SimplexCategory.σ (0 : Fin 1)).op) eK.tgt_eq))
          (sset_map_map_id (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.σ (0 : Fin 2))
            (by ext r; fin_cases r <;> rfl) _)
        d₁ := Prod.ext
          (sset_map_map_id (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.σ (1 : Fin 2))
            (by ext r; fin_cases r <;> rfl) _)
          (sset_map_map_id (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.σ (0 : Fin 2))
            (by ext r; fin_cases r <;> rfl) _) }
    exact hc.homMk_comp
  exact hL

private theorem fundamentalGroupoidProd_right_left (K L : SSet.{0}) :
    fundamentalGroupoidProdRight K L ⋙ fundamentalGroupoidProdLeft K L =
      𝟭 (K.FundamentalGroupoid × L.FundamentalGroupoid) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun p q f ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  apply Prod.ext
  · change (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L)).map
      ((fgInK p.2.pt).map f.1 ≫ (fgInL q.1.pt).map f.2) = f.1
    rw [Functor.map_comp]
    have h1 : fgInK p.2.pt ⋙ SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L) =
        𝟭 K.FundamentalGroupoid := by
      refine SSet.FundamentalGroupoid.functor_ext (fun _ ↦ rfl) (fun {x y} e ↦ ?_)
      rw [Functor.comp_map, fgInK_map_homMk, SSet.mapFundamentalGroupoid_map_homMk]
      simp only [Functor.id_map, eqToHom_refl, Category.comp_id, Category.id_comp]
      congr 1
    have h2 : fgInL q.1.pt ⋙ SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L) =
        (CategoryTheory.Functor.const _).obj q.1 := by
      refine SSet.FundamentalGroupoid.functor_ext (fun _ ↦ rfl) (fun {x y} e ↦ ?_)
      rw [Functor.comp_map, fgInL_map_homMk, SSet.mapFundamentalGroupoid_map_homMk]
      simp only [Functor.const_obj_map, eqToHom_refl, Category.comp_id, Category.id_comp]
      change SSet.FundamentalGroupoid.homMk _ = 𝟙 (SSet.FundamentalGroupoid.mk q.1.pt)
      rw [← SSet.FundamentalGroupoid.homMk_id]
      congr 1
    change (fgInK p.2.pt ⋙ SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L)).map f.1 ≫
      (fgInL q.1.pt ⋙ SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L)).map f.2 = f.1
    rw [Functor.congr_hom h1 f.1, Functor.congr_hom h2 f.2]
    simp only [Functor.id_map, Functor.const_obj_map, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact Category.comp_id _
  · change (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L)).map
      ((fgInK p.2.pt).map f.1 ≫ (fgInL q.1.pt).map f.2) = f.2
    rw [Functor.map_comp]
    have h1 : fgInK p.2.pt ⋙ SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L) =
        (CategoryTheory.Functor.const _).obj p.2 := by
      refine SSet.FundamentalGroupoid.functor_ext (fun _ ↦ rfl) (fun {x y} e ↦ ?_)
      rw [Functor.comp_map, fgInK_map_homMk, SSet.mapFundamentalGroupoid_map_homMk]
      simp only [Functor.const_obj_map, eqToHom_refl, Category.comp_id, Category.id_comp]
      change SSet.FundamentalGroupoid.homMk _ = 𝟙 (SSet.FundamentalGroupoid.mk p.2.pt)
      rw [← SSet.FundamentalGroupoid.homMk_id]
      congr 1
    have h2 : fgInL q.1.pt ⋙ SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L) =
        𝟭 L.FundamentalGroupoid := by
      refine SSet.FundamentalGroupoid.functor_ext (fun _ ↦ rfl) (fun {x y} e ↦ ?_)
      rw [Functor.comp_map, fgInL_map_homMk, SSet.mapFundamentalGroupoid_map_homMk]
      simp only [Functor.id_map, eqToHom_refl, Category.comp_id, Category.id_comp]
      congr 1
    change (fgInK p.2.pt ⋙ SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L)).map f.1 ≫
      (fgInL q.1.pt ⋙ SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L)).map f.2 = f.2
    rw [Functor.congr_hom h1 f.1, Functor.congr_hom h2 f.2]
    simp only [Functor.id_map, Functor.const_obj_map, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact Category.id_comp _

private theorem nerveGroupoidHomEquiv_tensor_eComp {X Y Z : FolkCat} {K L : SSet.{0}}
    (g : K ⟶ (X ⟶[SSet.{0}] Y)) (h : L ⟶ (Y ⟶[SSet.{0}] Z)) :
    nerveGroupoidHomEquiv (K ⊗ L) (Core (X.Carrier ⥤ Z.Carrier))
      ((g ⊗ₘ h) ≫ eComp SSet.{0} X Y Z) =
    fundamentalGroupoidProdLeft K L ⋙
      (nerveGroupoidHomEquiv K _ g).prod (nerveGroupoidHomEquiv L _ h) ⋙
      coreComp X Y Z := by
  refine SSet.FundamentalGroupoid.functor_ext (fun _ ↦ rfl) (fun {x y} e ↦ ?_)
  dsimp only [Functor.comp_map, fundamentalGroupoidProdLeft, Functor.prod'_map,
    Functor.prod_map]
  rw [SSet.mapFundamentalGroupoid_map_homMk, SSet.mapFundamentalGroupoid_map_homMk]
  change (nerveGroupoidHomEquiv (K ⊗ L) (Core (X.Carrier ⥤ Z.Carrier))
      ((g ⊗ₘ h) ≫ eComp SSet.{0} X Y Z)).map (SSet.FundamentalGroupoid.homMk e) =
    eqToHom rfl ≫ (coreComp X Y Z).map
      ((nerveGroupoidHomEquiv K (Core (X.Carrier ⥤ Y.Carrier)) g).map
          (SSet.FundamentalGroupoid.homMk _),
        (nerveGroupoidHomEquiv L (Core (Y.Carrier ⥤ Z.Carrier)) h).map
          (SSet.FundamentalGroupoid.homMk _)) ≫ eqToHom rfl
  rw [nerveGroupoidHomEquiv_map_edge, nerveGroupoidHomEquiv_map_edge,
    nerveGroupoidHomEquiv_map_edge]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  have hg0 : ((g.app (op ⦋0⦌) x.1).obj 0).of = ((g.app (op ⦋1⦌) e.edge.1).obj 0).of := by
    have hn : g.app (op ⦋0⦌) (K.map (SimplexCategory.δ (1 : Fin 2)).op e.edge.1) =
        (nerve (Core (X.Carrier ⥤ Y.Carrier))).map (SimplexCategory.δ (1 : Fin 2)).op
          (g.app (op ⦋1⦌) e.edge.1) :=
      ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ (1 : Fin 2)).op) e.edge.1
    have hs : K.map (SimplexCategory.δ (1 : Fin 2)).op e.edge.1 = x.1 := congrArg Prod.fst e.src_eq
    rw [hs] at hn
    exact congrArg (fun c : ComposableArrows (Core (X.Carrier ⥤ Y.Carrier)) 0 ↦ (c.obj 0).of) hn
  have hg1 : ((g.app (op ⦋1⦌) e.edge.1).obj 1).of = ((g.app (op ⦋0⦌) y.1).obj 0).of := by
    have hn : g.app (op ⦋0⦌) (K.map (SimplexCategory.δ (0 : Fin 2)).op e.edge.1) =
        (nerve (Core (X.Carrier ⥤ Y.Carrier))).map (SimplexCategory.δ (0 : Fin 2)).op
          (g.app (op ⦋1⦌) e.edge.1) :=
      ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ (0 : Fin 2)).op) e.edge.1
    have ht : K.map (SimplexCategory.δ (0 : Fin 2)).op e.edge.1 = y.1 := congrArg Prod.fst e.tgt_eq
    rw [ht] at hn
    exact (congrArg (fun c : ComposableArrows (Core (X.Carrier ⥤ Y.Carrier)) 0 ↦ (c.obj 0).of) hn).symm
  have hh0 : ((h.app (op ⦋0⦌) x.2).obj 0).of = ((h.app (op ⦋1⦌) e.edge.2).obj 0).of := by
    have hn : h.app (op ⦋0⦌) (L.map (SimplexCategory.δ (1 : Fin 2)).op e.edge.2) =
        (nerve (Core (Y.Carrier ⥤ Z.Carrier))).map (SimplexCategory.δ (1 : Fin 2)).op
          (h.app (op ⦋1⦌) e.edge.2) :=
      ConcreteCategory.congr_hom (h.naturality (SimplexCategory.δ (1 : Fin 2)).op) e.edge.2
    have hs : L.map (SimplexCategory.δ (1 : Fin 2)).op e.edge.2 = x.2 := congrArg Prod.snd e.src_eq
    rw [hs] at hn
    exact congrArg (fun c : ComposableArrows (Core (Y.Carrier ⥤ Z.Carrier)) 0 ↦ (c.obj 0).of) hn
  have hh1 : ((h.app (op ⦋1⦌) e.edge.2).obj 1).of = ((h.app (op ⦋0⦌) y.2).obj 0).of := by
    have hn : h.app (op ⦋0⦌) (L.map (SimplexCategory.δ (0 : Fin 2)).op e.edge.2) =
        (nerve (Core (Y.Carrier ⥤ Z.Carrier))).map (SimplexCategory.δ (0 : Fin 2)).op
          (h.app (op ⦋1⦌) e.edge.2) :=
      ConcreteCategory.congr_hom (h.naturality (SimplexCategory.δ (0 : Fin 2)).op) e.edge.2
    have ht : L.map (SimplexCategory.δ (0 : Fin 2)).op e.edge.2 = y.2 := congrArg Prod.snd e.tgt_eq
    rw [ht] at hn
    exact (congrArg (fun c : ComposableArrows (Core (Y.Carrier ⥤ Z.Carrier)) 0 ↦ (c.obj 0).of) hn).symm
  have hcomp_eq : ∀ {A₀ A₁ B₀ B₁ : Core (X.Carrier ⥤ Y.Carrier)}
      {C₀ C₁ D₀ D₁ : Core (Y.Carrier ⥤ Z.Carrier)}
      (hA0 : A₀ = A₁) (hB1 : B₁ = B₀) (hC0 : C₀ = C₁) (hD1 : D₁ = D₀)
      (u : A₁ ⟶ B₁) (v : C₁ ⟶ D₁),
      eqToHom (show (coreComp X Y Z).obj (A₀, C₀) = (coreComp X Y Z).obj (A₁, C₁) by
        rw [hA0, hC0]) ≫
        (coreComp X Y Z).map (u, v) ≫
        eqToHom (show (coreComp X Y Z).obj (B₁, D₁) = (coreComp X Y Z).obj (B₀, D₀) by
          rw [hB1, hD1]) =
      (coreComp X Y Z).map (eqToHom hA0 ≫ u ≫ eqToHom hB1, eqToHom hC0 ≫ v ≫ eqToHom hD1) := by
    rintro A₀ _ B₀ _ C₀ _ D₀ _ rfl rfl rfl rfl u v; simp
  exact hcomp_eq (congrArg Core.mk hg0) (congrArg Core.mk hg1)
    (congrArg Core.mk hh0) (congrArg Core.mk hh1)
    ((g.app (op ⦋1⦌) e.edge.1).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    ((h.app (op ⦋1⦌) e.edge.2).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

private theorem core_conj_eqToHom_app {C D : Type 0} [SmallCategory C] [SmallCategory D]
    {F₁ F₂ G₁ G₂ : Core (C ⥤ D)} (h₁ : F₁ = F₂) (h₂ : G₁ = G₂) (u : F₂ ⟶ G₁) (x : C) :
    (eqToHom h₁ ≫ u ≫ eqToHom h₂).iso.hom.app x =
      eqToHom (congrArg (fun a : Core (C ⥤ D) ↦ a.of.obj x) h₁) ≫ u.iso.hom.app x ≫
        eqToHom (congrArg (fun a : Core (C ⥤ D) ↦ a.of.obj x) h₂) := by
  subst h₁; subst h₂; simp

private def coreTensorCurryTo (G₁ G₂ : Type 0) [Groupoid.{0} G₁] [Groupoid.{0} G₂]
    (X Y : FolkCat) (F : G₂ ⥤ Core (G₁ × X.Carrier ⥤ Y.Carrier)) :
    G₁ × G₂ ⥤ Core (X.Carrier ⥤ Y.Carrier) where
  obj p := ⟨{ obj x := (F.obj p.2).of.obj (p.1, x)
              map f := (F.obj p.2).of.map ((𝟙 p.1, f) : (p.1, _) ⟶ (p.1, _))
              map_id x := (F.obj p.2).of.map_id (p.1, x)
              map_comp {x y z} f g := by
                rw [← (F.obj p.2).of.map_comp]
                exact congrArg (F.obj p.2).of.map (Prod.ext (Category.id_comp _).symm rfl) }⟩
  map {p q} α :=
    ⟨NatIso.ofComponents
      (fun x ↦
        { hom := (F.obj p.2).of.map ((α.1, 𝟙 x) : (p.1, x) ⟶ (q.1, x)) ≫
            (F.map α.2).iso.hom.app (q.1, x)
          inv := (F.map α.2).iso.inv.app (q.1, x) ≫
            (F.obj p.2).of.map ((inv α.1, 𝟙 x) : (q.1, x) ⟶ (p.1, x))
          hom_inv_id := by
            rw [Category.assoc, Iso.hom_inv_id_app_assoc, ← (F.obj p.2).of.map_comp]
            have h : ((α.1, 𝟙 x) : (p.1, x) ⟶ (q.1, x)) ≫ (inv α.1, 𝟙 x) = 𝟙 (p.1, x) :=
              Prod.ext (IsIso.hom_inv_id α.1) (Category.id_comp _)
            rw [h, (F.obj p.2).of.map_id]
          inv_hom_id := by
            rw [Category.assoc,
              ← Category.assoc ((F.obj p.2).of.map ((inv α.1, 𝟙 x) : (q.1, x) ⟶ (p.1, x))),
              ← (F.obj p.2).of.map_comp]
            have h : ((inv α.1, 𝟙 x) : (q.1, x) ⟶ (p.1, x)) ≫ (α.1, 𝟙 x) = 𝟙 (q.1, x) :=
              Prod.ext (IsIso.inv_hom_id α.1) (Category.id_comp _)
            rw [h, (F.obj p.2).of.map_id, Category.id_comp, Iso.inv_hom_id_app] })
      (fun {x y} g ↦ by
        change (F.obj p.2).of.map ((𝟙 p.1, g) : (p.1, x) ⟶ (p.1, y)) ≫
            ((F.obj p.2).of.map ((α.1, 𝟙 y) : (p.1, y) ⟶ (q.1, y)) ≫
              (F.map α.2).iso.hom.app (q.1, y)) =
          ((F.obj p.2).of.map ((α.1, 𝟙 x) : (p.1, x) ⟶ (q.1, x)) ≫
            (F.map α.2).iso.hom.app (q.1, x)) ≫
            (F.obj q.2).of.map ((𝟙 q.1, g) : (q.1, x) ⟶ (q.1, y))
        rw [← Category.assoc, ← (F.obj p.2).of.map_comp, Category.assoc,
          ← (F.map α.2).iso.hom.naturality ((𝟙 q.1, g) : (q.1, x) ⟶ (q.1, y)),
          ← Category.assoc, ← (F.obj p.2).of.map_comp]
        congr 2
        exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm))⟩
  map_id p := by
    apply Core.hom_ext; apply NatTrans.ext; funext x
    change (F.obj p.2).of.map (𝟙 (p.1, x)) ≫ (F.map (𝟙 p.2)).iso.hom.app (p.1, x) = _
    rw [(F.obj p.2).of.map_id, F.map_id]; exact Category.id_comp _
  map_comp {p q r} α β := by
    apply Core.hom_ext; apply NatTrans.ext; funext x
    change (F.obj p.2).of.map ((α.1 ≫ β.1, 𝟙 x) : (p.1, x) ⟶ (r.1, x)) ≫
        (F.map (α.2 ≫ β.2)).iso.hom.app (r.1, x) =
      ((F.obj p.2).of.map ((α.1, 𝟙 x) : (p.1, x) ⟶ (q.1, x)) ≫
        (F.map α.2).iso.hom.app (q.1, x)) ≫
      ((F.obj q.2).of.map ((β.1, 𝟙 x) : (q.1, x) ⟶ (r.1, x)) ≫
        (F.map β.2).iso.hom.app (r.1, x))
    rw [F.map_comp]
    change (F.obj p.2).of.map ((α.1 ≫ β.1, 𝟙 x) : (p.1, x) ⟶ (r.1, x)) ≫
        ((F.map α.2).iso.hom.app (r.1, x) ≫ (F.map β.2).iso.hom.app (r.1, x)) = _
    rw [Category.assoc, ← Category.assoc ((F.map α.2).iso.hom.app (q.1, x)),
      ← (F.map α.2).iso.hom.naturality ((β.1, 𝟙 x) : (q.1, x) ⟶ (r.1, x)),
      ← Category.assoc, ← Category.assoc, ← Category.assoc ((F.obj p.2).of.map _),
      ← (F.obj p.2).of.map_comp]
    let u : (p.1, x) ⟶ (q.1, x) := (α.1, 𝟙 x)
    let v : (q.1, x) ⟶ (r.1, x) := (β.1, 𝟙 x)
    have hcomp : u ≫ v = ((α.1 ≫ β.1, 𝟙 x) : (p.1, x) ⟶ (r.1, x)) := by ext <;> simp [u, v]
    change ((F.obj p.2).of.map ((α.1 ≫ β.1, 𝟙 x) : (p.1, x) ⟶ (r.1, x)) ≫
        (F.map α.2).iso.hom.app (r.1, x)) ≫ (F.map β.2).iso.hom.app (r.1, x) =
      ((F.obj p.2).of.map (u ≫ v) ≫ (F.map α.2).iso.hom.app (r.1, x)) ≫
        (F.map β.2).iso.hom.app (r.1, x)
    rw [hcomp]

private def coreTensorCurryInv (G₁ G₂ : Type 0) [Groupoid.{0} G₁] [Groupoid.{0} G₂]
    (X Y : FolkCat) (G : G₁ × G₂ ⥤ Core (X.Carrier ⥤ Y.Carrier)) :
    G₂ ⥤ Core (G₁ × X.Carrier ⥤ Y.Carrier) where
  obj l :=
    ⟨{ obj p := (G.obj (p.1, l)).of.obj p.2
       map {p q} f := (G.map ((f.1, 𝟙 l) : (p.1, l) ⟶ (q.1, l))).iso.hom.app p.2 ≫
         (G.obj (q.1, l)).of.map f.2
       map_id p := by
         change (G.map (𝟙 (p.1, l))).iso.hom.app p.2 ≫ (G.obj (p.1, l)).of.map (𝟙 p.2) = _
         rw [G.map_id, (G.obj (p.1, l)).of.map_id]; exact Category.id_comp _
       map_comp {p q r} f g := by
         let u : (p.1, l) ⟶ (q.1, l) := (f.1, 𝟙 l)
         let v : (q.1, l) ⟶ (r.1, l) := (g.1, 𝟙 l)
         have hid : u ≫ v = ((f.1 ≫ g.1, 𝟙 l) : (p.1, l) ⟶ (r.1, l)) := by ext <;> simp [u, v]
         have hcomp : (G.map ((f.1 ≫ g.1, 𝟙 l) : (p.1, l) ⟶ (r.1, l))).iso.hom.app p.2 =
             (G.map u).iso.hom.app p.2 ≫ (G.map v).iso.hom.app p.2 := by
           rw [← hid, G.map_comp]; rfl
         change (G.map ((f.1 ≫ g.1, 𝟙 l) : (p.1, l) ⟶ (r.1, l))).iso.hom.app p.2 ≫
             (G.obj (r.1, l)).of.map (f.2 ≫ g.2) = _
         rw [hcomp, (G.obj (r.1, l)).of.map_comp, Category.assoc, Category.assoc,
           ← Category.assoc ((G.map v).iso.hom.app p.2),
           ← (G.map v).iso.hom.naturality f.2,
           Category.assoc] }⟩
  map {l₁ l₂} β :=
    ⟨NatIso.ofComponents
      (fun p ↦ (G.map ((𝟙 p.1, β) : (p.1, l₁) ⟶ (p.1, l₂))).iso.app p.2)
      (fun {p q} f ↦ by
        let u₁ : (p.1, l₁) ⟶ (q.1, l₁) := (f.1, 𝟙 l₁)
        let v₁ : (q.1, l₁) ⟶ (q.1, l₂) := (𝟙 q.1, β)
        let u₂ : (p.1, l₁) ⟶ (p.1, l₂) := (𝟙 p.1, β)
        let v₂ : (p.1, l₂) ⟶ (q.1, l₂) := (f.1, 𝟙 l₂)
        change ((G.map u₁).iso.hom.app p.2 ≫ (G.obj (q.1, l₁)).of.map f.2) ≫
            (G.map v₁).iso.hom.app q.2 =
          (G.map u₂).iso.hom.app p.2 ≫
            ((G.map v₂).iso.hom.app p.2 ≫ (G.obj (q.1, l₂)).of.map f.2)
        rw [Category.assoc, (G.map v₁).iso.hom.naturality f.2, ← Category.assoc, ← Category.assoc]
        congr 1
        have h12 : u₁ ≫ v₁ = u₂ ≫ v₂ := by ext <;> simp [u₁, v₁, u₂, v₂]
        have h := congrArg (fun w ↦ (G.map w).iso.hom.app p.2) h12
        rw [G.map_comp, G.map_comp] at h; exact h)⟩
  map_id l := by
    apply Core.hom_ext; apply NatTrans.ext; funext p
    change (G.map (𝟙 (p.1, l))).iso.hom.app p.2 = 𝟙 _
    rw [G.map_id]; rfl
  map_comp {l₁ l₂ l₃} β₁ β₂ := by
    apply Core.hom_ext; apply NatTrans.ext; funext p
    let u : (p.1, l₁) ⟶ (p.1, l₂) := (𝟙 p.1, β₁)
    let v : (p.1, l₂) ⟶ (p.1, l₃) := (𝟙 p.1, β₂)
    have hid : u ≫ v = ((𝟙 p.1, β₁ ≫ β₂) : (p.1, l₁) ⟶ (p.1, l₃)) := by ext <;> simp [u, v]
    have h := congrArg (fun w ↦ (G.map w).iso.hom.app p.2) hid
    rw [G.map_comp] at h; exact h.symm

/-- Currying equivalence for `Core` functors used by `folkEnrichedTensors`. -/
private def coreTensorCurryEquiv (G₁ G₂ : Type 0) [Groupoid.{0} G₁] [Groupoid.{0} G₂]
    (X Y : FolkCat) :
    (G₂ ⥤ Core (G₁ × X.Carrier ⥤ Y.Carrier)) ≃ (G₁ × G₂ ⥤ Core (X.Carrier ⥤ Y.Carrier)) where
  toFun := coreTensorCurryTo G₁ G₂ X Y
  invFun := coreTensorCurryInv G₁ G₂ X Y
  left_inv F := by
    refine CategoryTheory.Functor.ext (fun l ↦ ?_) (fun l₁ l₂ β ↦ ?_)
    · apply congrArg Core.mk
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun p q f ↦ ?_)
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      change ((F.obj l).of.map ((f.1, 𝟙 p.2) : (p.1, p.2) ⟶ (q.1, p.2)) ≫
          (F.map (𝟙 l)).iso.hom.app (q.1, p.2)) ≫
        (F.obj l).of.map ((𝟙 q.1, f.2) : (q.1, p.2) ⟶ (q.1, q.2)) = (F.obj l).of.map f
      rw [F.map_id]
      change ((F.obj l).of.map ((f.1, 𝟙 p.2) : (p.1, p.2) ⟶ (q.1, p.2)) ≫ 𝟙 _) ≫ _ = _
      rw [Category.comp_id, ← (F.obj l).of.map_comp]
      exact congrArg (F.obj l).of.map (Prod.ext (Category.comp_id _) (Category.id_comp _))
    · apply Core.hom_ext; apply NatTrans.ext; funext p
      conv_rhs => rw [core_conj_eqToHom_app]
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      change (F.obj l₁).of.map (𝟙 p) ≫ (F.map β).iso.hom.app p = (F.map β).iso.hom.app p
      rw [(F.obj l₁).of.map_id, Category.id_comp]
  right_inv G := by
    refine CategoryTheory.Functor.ext (fun p ↦ ?_) (fun p q α ↦ ?_)
    · apply congrArg Core.mk
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y g ↦ ?_)
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      change (G.map (𝟙 p)).iso.hom.app x ≫ (G.obj p).of.map g = (G.obj p).of.map g
      rw [G.map_id]; exact Category.id_comp _
    · apply Core.hom_ext; apply NatTrans.ext; funext x
      conv_rhs => rw [core_conj_eqToHom_app]
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      change ((G.map ((α.1, 𝟙 p.2) : p ⟶ (q.1, p.2))).iso.hom.app x ≫
          (G.obj (q.1, p.2)).of.map (𝟙 x)) ≫
        (G.map ((𝟙 q.1, α.2) : (q.1, p.2) ⟶ q)).iso.hom.app x = (G.map α).iso.hom.app x
      rw [(G.obj (q.1, p.2)).of.map_id, Category.comp_id]
      have hα : (((α.1, 𝟙 p.2) : p ⟶ (q.1, p.2)) ≫ ((𝟙 q.1, α.2) : (q.1, p.2) ⟶ q)) = α :=
        Prod.ext (Category.comp_id _) (Category.id_comp _)
      have h := congrArg (fun u ↦ (G.map u).iso.hom.app x) hα
      rw [G.map_comp] at h; exact h

private def folkTensorUnitFunctor (X : FolkCat) (K : SSet.{0}) :
    K.FundamentalGroupoid ⥤ Core (X.Carrier ⥤ K.FundamentalGroupoid × X.Carrier) where
  obj k := ⟨{ obj x := (k, x), map f := (𝟙 k, f) }⟩
  map {k₁ k₂} α :=
    ⟨NatIso.ofComponents (fun x ↦ ⟨(α, 𝟙 x), (inv α, 𝟙 x), by simp, by simp⟩)
      (fun _ ↦ by simp)⟩
  map_id k := by apply Core.hom_ext; apply NatTrans.ext; funext x; rfl
  map_comp α β := by apply Core.hom_ext; apply NatTrans.ext; funext x; simp

/-- Enriched tensors `X ⊗ K = Π₁(K) × X` on `FolkCat`. -/
def folkEnrichedTensors : EnrichedTensors SSet.{0} FolkCat where
  tensor X K := FolkCat.of (K.FundamentalGroupoid × X.Carrier)
  unit X K := (nerveGroupoidHomEquiv K _).symm (folkTensorUnitFunctor X K)
  represents X Y K L := by
    let e₁ := nerveGroupoidHomEquiv L (Core (K.FundamentalGroupoid × X.Carrier ⥤ Y.Carrier))
    let e₂ := coreTensorCurryEquiv K.FundamentalGroupoid L.FundamentalGroupoid X Y
    let e₃ : (K.FundamentalGroupoid × L.FundamentalGroupoid ⥤ Core (X.Carrier ⥤ Y.Carrier)) ≃
        ((K ⊗ L).FundamentalGroupoid ⥤ Core (X.Carrier ⥤ Y.Carrier)) :=
      { toFun G := fundamentalGroupoidProdLeft K L ⋙ G
        invFun H := fundamentalGroupoidProdRight K L ⋙ H
        left_inv G := by
          change (fundamentalGroupoidProdRight K L ⋙ fundamentalGroupoidProdLeft K L) ⋙ G = G
          rw [fundamentalGroupoidProd_right_left]; rfl
        right_inv H := by
          change (fundamentalGroupoidProdLeft K L ⋙ fundamentalGroupoidProdRight K L) ⋙ H = H
          rw [fundamentalGroupoidProd_left_right]; rfl }
    let e₄ := (nerveGroupoidHomEquiv (K ⊗ L) (Core (X.Carrier ⥤ Y.Carrier))).symm
    have hEq : (fun f : L ⟶ (FolkCat.of (K.FundamentalGroupoid × X.Carrier) ⟶[SSet.{0}] Y) ↦
        ((nerveGroupoidHomEquiv K _).symm (folkTensorUnitFunctor X K) ⊗ₘ f) ≫
          eComp SSet.{0} X (FolkCat.of (K.FundamentalGroupoid × X.Carrier)) Y) =
        ⇑(e₁.trans (e₂.trans (e₃.trans e₄))) := by
      funext f
      apply (nerveGroupoidHomEquiv (K ⊗ L) (Core (X.Carrier ⥤ Y.Carrier))).injective
      change nerveGroupoidHomEquiv (K ⊗ L) _ _ =
        nerveGroupoidHomEquiv (K ⊗ L) _ (e₄ (e₃ (e₂ (e₁ f))))
      rw [Equiv.apply_symm_apply]
      have hE := nerveGroupoidHomEquiv_tensor_eComp
        (X := X) (Y := FolkCat.of (K.FundamentalGroupoid × X.Carrier)) (Z := Y)
        ((nerveGroupoidHomEquiv K _).symm (folkTensorUnitFunctor X K)) f
      rw [hE]
      change fundamentalGroupoidProdLeft K L ⋙ _ = fundamentalGroupoidProdLeft K L ⋙ e₂ (e₁ f)
      congr 1
      rw [Equiv.apply_symm_apply]
      refine CategoryTheory.Functor.ext (fun p ↦ rfl) (fun p q α ↦ ?_)
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      apply Core.hom_ext; apply NatTrans.ext; funext x
      change (NatTrans.hcomp _ _).app x = _
      rw [NatTrans.hcomp_app]
      exact (((e₁ f).map α.2).iso.hom.naturality ((α.1, 𝟙 x) : (p.1, x) ⟶ (q.1, x))).symm
    rw [hEq]
    exact (e₁.trans (e₂.trans (e₃.trans e₄))).bijective

private def coreCotensorCurryTo (G₁ G₂ : Type 0) [Groupoid.{0} G₁] [Groupoid.{0} G₂]
    (X Y : FolkCat) (F : G₁ ⥤ Core (X.Carrier ⥤ G₂ ⥤ Y.Carrier)) :
    G₁ × G₂ ⥤ Core (X.Carrier ⥤ Y.Carrier) where
  obj p := ⟨{ obj x := ((F.obj p.1).of.obj x).obj p.2
              map g := ((F.obj p.1).of.map g).app p.2 }⟩
  map {p q} α :=
    ⟨NatIso.ofComponents
      (fun x ↦
        { hom := ((F.map α.1).iso.hom.app x).app p.2 ≫
            ((F.obj q.1).of.obj x).map α.2
          inv := ((F.obj q.1).of.obj x).map (inv α.2) ≫
            ((F.map α.1).iso.inv.app x).app p.2
          hom_inv_id := by
            rw [Category.assoc, ← ((F.obj q.1).of.obj x).map_comp_assoc]
            simp
          inv_hom_id := by
            have h1 : ((F.map α.1).iso.inv.app x).app p.2 ≫
                ((F.map α.1).iso.hom.app x).app p.2 = 𝟙 _ :=
              congrArg (fun t : ((F.obj q.1).of.obj x) ⟶ ((F.obj q.1).of.obj x) ↦ t.app p.2)
                ((F.map α.1).iso.inv_hom_id_app x)
            rw [Category.assoc, ← Category.assoc (((F.map α.1).iso.inv.app x).app p.2),
              h1, Category.id_comp, ← ((F.obj q.1).of.obj x).map_comp,
              IsIso.inv_hom_id, ((F.obj q.1).of.obj x).map_id] })
      (fun {x y} g ↦ by
        change ((F.obj p.1).of.map g).app p.2 ≫
            (((F.map α.1).iso.hom.app y).app p.2 ≫ ((F.obj q.1).of.obj y).map α.2) =
          (((F.map α.1).iso.hom.app x).app p.2 ≫ ((F.obj q.1).of.obj x).map α.2) ≫
            ((F.obj q.1).of.map g).app q.2
        rw [Category.assoc, ((F.obj q.1).of.map g).naturality α.2, ← Category.assoc,
          ← Category.assoc]
        congr 1
        exact congrArg (fun t : ((F.obj p.1).of.obj x) ⟶ ((F.obj q.1).of.obj y) ↦ t.app p.2)
          ((F.map α.1).iso.hom.naturality g))⟩
  map_id p := by apply Core.hom_ext; apply NatTrans.ext; funext x; simp
  map_comp {p q r} α β := by
    apply Core.hom_ext; apply NatTrans.ext; funext x
    change ((F.map (α.1 ≫ β.1)).iso.hom.app x).app p.2 ≫
        ((F.obj r.1).of.obj x).map (α.2 ≫ β.2) =
      (((F.map α.1).iso.hom.app x).app p.2 ≫ ((F.obj q.1).of.obj x).map α.2) ≫
        (((F.map β.1).iso.hom.app x).app q.2 ≫ ((F.obj r.1).of.obj x).map β.2)
    rw [F.map_comp]
    change (((F.map α.1).iso.hom.app x).app p.2 ≫
        ((F.map β.1).iso.hom.app x).app p.2) ≫
        ((F.obj r.1).of.obj x).map (α.2 ≫ β.2) = _
    rw [Functor.map_comp, Category.assoc, Category.assoc,
      ← Category.assoc (((F.obj q.1).of.obj x).map α.2),
      ((F.map β.1).iso.hom.app x).naturality α.2, Category.assoc]

private def coreCotensorCurryInv (G₁ G₂ : Type 0) [Groupoid.{0} G₁] [Groupoid.{0} G₂]
    (X Y : FolkCat) (G : G₁ × G₂ ⥤ Core (X.Carrier ⥤ Y.Carrier)) :
    G₁ ⥤ Core (X.Carrier ⥤ G₂ ⥤ Y.Carrier) where
  obj l :=
    ⟨{ obj x :=
        { obj k := (G.obj (l, k)).of.obj x
          map {k₁ k₂} α := (G.map ((𝟙 l, α) : (l, k₁) ⟶ (l, k₂))).iso.hom.app x
          map_id k := by
            change (G.map (𝟙 (l, k))).iso.hom.app x = 𝟙 _
            rw [G.map_id]; rfl
          map_comp {k₁ k₂ k₃} α β := by
            let u : (l, k₁) ⟶ (l, k₂) := (𝟙 l, α)
            let v : (l, k₂) ⟶ (l, k₃) := (𝟙 l, β)
            have hid : u ≫ v = ((𝟙 l, α ≫ β) : (l, k₁) ⟶ (l, k₃)) :=
              Prod.ext (Category.id_comp _) rfl
            have h := congrArg (fun w ↦ (G.map w).iso.hom.app x) hid
            rw [G.map_comp] at h; exact h.symm }
       map {x y} g :=
        { app k := (G.obj (l, k)).of.map g
          naturality {k₁ k₂} α :=
            ((G.map ((𝟙 l, α) : (l, k₁) ⟶ (l, k₂))).iso.hom.naturality g).symm }
       map_id x := by ext k; exact (G.obj (l, k)).of.map_id x
       map_comp f g := by ext k; exact (G.obj (l, k)).of.map_comp f g }⟩
  map {l₁ l₂} γ :=
    ⟨NatIso.ofComponents
      (fun x ↦ NatIso.ofComponents
        (fun k ↦ (G.map ((γ, 𝟙 k) : (l₁, k) ⟶ (l₂, k))).iso.app x)
        (fun {k₁ k₂} α ↦ by
          let u₁ : (l₁, k₁) ⟶ (l₁, k₂) := (𝟙 l₁, α)
          let v₁ : (l₁, k₂) ⟶ (l₂, k₂) := (γ, 𝟙 k₂)
          let u₂ : (l₁, k₁) ⟶ (l₂, k₁) := (γ, 𝟙 k₁)
          let v₂ : (l₂, k₁) ⟶ (l₂, k₂) := (𝟙 l₂, α)
          have h12 : u₁ ≫ v₁ = u₂ ≫ v₂ :=
            Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
              ((Category.comp_id _).trans (Category.id_comp _).symm)
          have h := congrArg (fun u ↦ (G.map u).iso.hom.app x) h12
          rw [G.map_comp, G.map_comp] at h; exact h))
      (fun {x y} g ↦ by
        ext k; exact (G.map ((γ, 𝟙 k) : (l₁, k) ⟶ (l₂, k))).iso.hom.naturality g)⟩
  map_id l := by
    apply Core.hom_ext; apply NatTrans.ext; funext x; ext k
    change (G.map (𝟙 (l, k))).iso.hom.app x = 𝟙 _
    rw [G.map_id]; rfl
  map_comp {l₁ l₂ l₃} γ₁ γ₂ := by
    apply Core.hom_ext; apply NatTrans.ext; funext x; ext k
    let u : (l₁, k) ⟶ (l₂, k) := (γ₁, 𝟙 k)
    let v : (l₂, k) ⟶ (l₃, k) := (γ₂, 𝟙 k)
    have hid : u ≫ v = ((γ₁ ≫ γ₂, 𝟙 k) : (l₁, k) ⟶ (l₃, k)) :=
      Prod.ext rfl (Category.id_comp _)
    have h := congrArg (fun w ↦ (G.map w).iso.hom.app x) hid
    rw [G.map_comp] at h; exact h.symm

/-- Currying equivalence for `Core` functors used by `folkEnrichedCotensors`. -/
private def coreCotensorCurryEquiv (G₁ G₂ : Type 0) [Groupoid.{0} G₁] [Groupoid.{0} G₂]
    (X Y : FolkCat) :
    (G₁ ⥤ Core (X.Carrier ⥤ G₂ ⥤ Y.Carrier)) ≃ (G₁ × G₂ ⥤ Core (X.Carrier ⥤ Y.Carrier)) where
  toFun := coreCotensorCurryTo G₁ G₂ X Y
  invFun := coreCotensorCurryInv G₁ G₂ X Y
  left_inv F := by
    refine CategoryTheory.Functor.ext (fun l ↦ ?_) (fun l₁ l₂ γ ↦ ?_)
    · apply congrArg Core.mk
      refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y g ↦ ?_)
      · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun k₁ k₂ α ↦ ?_)
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        change ((F.map (𝟙 l)).iso.hom.app x).app k₁ ≫ ((F.obj l).of.obj x).map α = _
        rw [F.map_id]; exact Category.id_comp _
      · ext k; simp [eqToHom_app]; rfl
    · apply Core.hom_ext; apply NatTrans.ext; funext x
      conv_rhs => rw [core_conj_eqToHom_app]
      ext k
      simp only [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.comp_id, Category.id_comp]
      change ((F.map γ).iso.hom.app x).app k ≫ ((F.obj l₂).of.obj x).map (𝟙 k) = _
      rw [((F.obj l₂).of.obj x).map_id, Category.comp_id]
  right_inv G := by
    refine CategoryTheory.Functor.ext (fun p ↦ rfl) (fun p q α ↦ ?_)
    apply Core.hom_ext; apply NatTrans.ext; funext x
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    have hα : (((α.1, 𝟙 p.2) : p ⟶ (q.1, p.2)) ≫ ((𝟙 q.1, α.2) : (q.1, p.2) ⟶ q)) = α := by
      ext <;> simp
    have h := congrArg (fun u ↦ (G.map u).iso.hom.app x) hα
    rw [G.map_comp] at h; exact h

private def folkCotensorCounitFunctor (Y : FolkCat) (K : SSet.{0}) :
    K.FundamentalGroupoid ⥤ Core ((K.FundamentalGroupoid ⥤ Y.Carrier) ⥤ Y.Carrier) where
  obj k := ⟨{ obj F := F.obj k, map η := η.app k }⟩
  map {k₁ k₂} α :=
    ⟨NatIso.ofComponents (fun F ↦ F.mapIso (asIso α))
      (fun {F G} η ↦ (η.naturality α).symm)⟩
  map_id k := by apply Core.hom_ext; apply NatTrans.ext; funext F; exact F.map_id k
  map_comp α β := by apply Core.hom_ext; apply NatTrans.ext; funext F; exact F.map_comp α β

/-- Enriched cotensors `Y^K = (Π₁(K) ⥤ Y)` on `FolkCat`. -/
def folkEnrichedCotensors : EnrichedCotensors SSet.{0} FolkCat where
  cotensor Y K := FolkCat.of (K.FundamentalGroupoid ⥤ Y.Carrier)
  counit Y K := (nerveGroupoidHomEquiv K _).symm (folkCotensorCounitFunctor Y K)
  represents Y X K L := by
    let e₁ := nerveGroupoidHomEquiv L (Core (X.Carrier ⥤ K.FundamentalGroupoid ⥤ Y.Carrier))
    let e₂ := coreCotensorCurryEquiv L.FundamentalGroupoid K.FundamentalGroupoid X Y
    let e₃ : (L.FundamentalGroupoid × K.FundamentalGroupoid ⥤ Core (X.Carrier ⥤ Y.Carrier)) ≃
        ((L ⊗ K).FundamentalGroupoid ⥤ Core (X.Carrier ⥤ Y.Carrier)) :=
      { toFun G := fundamentalGroupoidProdLeft L K ⋙ G
        invFun H := fundamentalGroupoidProdRight L K ⋙ H
        left_inv G := by
          change (fundamentalGroupoidProdRight L K ⋙ fundamentalGroupoidProdLeft L K) ⋙ G = G
          rw [fundamentalGroupoidProd_right_left]; rfl
        right_inv H := by
          change (fundamentalGroupoidProdLeft L K ⋙ fundamentalGroupoidProdRight L K) ⋙ H = H
          rw [fundamentalGroupoidProd_left_right]; rfl }
    let e₄ := (nerveGroupoidHomEquiv (L ⊗ K) (Core (X.Carrier ⥤ Y.Carrier))).symm
    have hEq : (fun f : L ⟶ (X ⟶[SSet.{0}] FolkCat.of (K.FundamentalGroupoid ⥤ Y.Carrier)) ↦
        (f ⊗ₘ (nerveGroupoidHomEquiv K _).symm (folkCotensorCounitFunctor Y K)) ≫
          eComp SSet.{0} X (FolkCat.of (K.FundamentalGroupoid ⥤ Y.Carrier)) Y) =
        ⇑(e₁.trans (e₂.trans (e₃.trans e₄))) := by
      funext f
      apply (nerveGroupoidHomEquiv (L ⊗ K) (Core (X.Carrier ⥤ Y.Carrier))).injective
      change nerveGroupoidHomEquiv (L ⊗ K) _ _ =
        nerveGroupoidHomEquiv (L ⊗ K) _ (e₄ (e₃ (e₂ (e₁ f))))
      rw [Equiv.apply_symm_apply]
      have hE := nerveGroupoidHomEquiv_tensor_eComp
        (X := X) (Y := FolkCat.of (K.FundamentalGroupoid ⥤ Y.Carrier)) (Z := Y)
        f ((nerveGroupoidHomEquiv K _).symm (folkCotensorCounitFunctor Y K))
      rw [hE]
      change fundamentalGroupoidProdLeft L K ⋙ _ = fundamentalGroupoidProdLeft L K ⋙ e₂ (e₁ f)
      congr 1
      rw [Equiv.apply_symm_apply]
      refine CategoryTheory.Functor.ext (fun p ↦ rfl) (fun p q α ↦ ?_)
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      apply Core.hom_ext; apply NatTrans.ext; funext x
      change (NatTrans.hcomp _ _).app x = _
      rw [NatTrans.hcomp_app]
      exact (((e₁ f).map α.1).iso.hom.app x).naturality α.2
    rw [hEq]
    exact (e₁.trans (e₂.trans (e₃.trans e₄))).bijective

/-! ### Section 1c: SM7 (`folk_isSimplicialModelCategory`) -/

section SimplicialModel

private theorem nerveGroupoidHomEquiv_natural_right {K : SSet.{0}} {G H : Type 0}
    [Groupoid.{0} G] [Groupoid.{0} H] (Q : G ⥤ H) (f : K ⟶ nerve G) :
    nerveGroupoidHomEquiv K H (f ≫ nerveMap Q) = nerveGroupoidHomEquiv K G f ⋙ Q := by
  refine SSet.FundamentalGroupoid.functor_ext (fun _ ↦ rfl) (fun {x y} e ↦ ?_)
  rw [nerveGroupoidHomEquiv_map_edge, Functor.comp_map, nerveGroupoidHomEquiv_map_edge]
  simp only [Functor.map_comp, eqToHom_map, eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

private theorem nerveGroupoidHomEquiv_natural_left {K L : SSet.{0}} {G : Type 0}
    [Groupoid.{0} G] (j : K ⟶ L) (g : L ⟶ nerve G) :
    nerveGroupoidHomEquiv K G (j ≫ g) =
      SSet.mapFundamentalGroupoid j ⋙ nerveGroupoidHomEquiv L G g := by
  refine SSet.FundamentalGroupoid.functor_ext (fun _ ↦ rfl) (fun {x y} e ↦ ?_)
  rw [nerveGroupoidHomEquiv_map_edge, Functor.comp_map, SSet.mapFundamentalGroupoid_map_homMk,
    nerveGroupoidHomEquiv_map_edge]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

private theorem mapFundamentalGroupoid_cofibration {K L : SSet.{0}} (j : K ⟶ L) [Mono j] :
    cofibrations FolkCat
      (show FolkCat.of K.FundamentalGroupoid ⟶ FolkCat.of L.FundamentalGroupoid from
        SSet.mapFundamentalGroupoid j) := by
  intro x y h
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  have hmono : Mono (j.app (op ⦋0⦌)) := inferInstance
  have hinj : Function.Injective (j.app (op ⦋0⦌)) := (mono_iff_injective _).mp hmono
  exact congrArg SSet.FundamentalGroupoid.mk
    (hinj (congrArg SSet.Truncated.FundamentalGroupoid.pt h))

private theorem hasLiftingProperty_nerveMap_of_folk {K L : SSet.{0}} {G H : Type 0}
    [Groupoid.{0} G] [Groupoid.{0} H] (j : K ⟶ L) (Q : G ⥤ H)
    (hlift : HasLiftingProperty
      (show FolkCat.of K.FundamentalGroupoid ⟶ FolkCat.of L.FundamentalGroupoid from
        SSet.mapFundamentalGroupoid j)
      (show FolkCat.of G ⟶ FolkCat.of H from Q)) :
    HasLiftingProperty j (nerveMap Q) := by
  constructor
  intro f g sq
  have sqF : CommSq
      (show FolkCat.of K.FundamentalGroupoid ⟶ FolkCat.of G from nerveGroupoidHomEquiv K G f)
      (show FolkCat.of K.FundamentalGroupoid ⟶ FolkCat.of L.FundamentalGroupoid from
        SSet.mapFundamentalGroupoid j)
      (show FolkCat.of G ⟶ FolkCat.of H from Q)
      (show FolkCat.of L.FundamentalGroupoid ⟶ FolkCat.of H from nerveGroupoidHomEquiv L H g) := by
    constructor
    change nerveGroupoidHomEquiv K G f ⋙ Q =
      SSet.mapFundamentalGroupoid j ⋙ nerveGroupoidHomEquiv L H g
    rw [← nerveGroupoidHomEquiv_natural_right, ← nerveGroupoidHomEquiv_natural_left, sq.w]
  have : sqF.HasLift := hlift.sq_hasLift sqF
  refine ⟨⟨{ l := (nerveGroupoidHomEquiv L G).symm sqF.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (nerveGroupoidHomEquiv K G).injective
    rw [nerveGroupoidHomEquiv_natural_left, Equiv.apply_symm_apply]
    exact sqF.fac_left
  · apply (nerveGroupoidHomEquiv L H).injective
    rw [nerveGroupoidHomEquiv_natural_right, Equiv.apply_symm_apply]
    exact sqF.fac_right

/-- For any subcomplex `S` of `Δ[n]` containing a base vertex `i` such that every simplex
of `S` can be coned with `i` inside `S`, `S.FundamentalGroupoid` is nonempty, connected,
and thin (indiscrete). -/
private theorem subcomplex_fundamentalGroupoid_connected_thin {n : ℕ} (S : (Δ[n] : SSet.{0}).Subcomplex)
    (i : Fin (n + 1))
    (hi : SSet.stdSimplex.obj₀Equiv.symm i ∈ S.obj (op ⦋0⦌))
    (hcone : ∀ {d : ℕ} (s : Δ[n] _⦋d⦌), s ∈ S.obj (op ⦋d⦌) →
      ∀ {d' : ℕ} (t : Δ[n] _⦋d'⦌),
        (∀ r, t r = i ∨ ∃ q, s q = t r) → t ∈ S.obj (op ⦋d'⦌)) :
    Nonempty S.toSSet.FundamentalGroupoid ∧
      ∀ (x y : S.toSSet.FundamentalGroupoid), Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y) := by
  let v₀ : S.toSSet _⦋0⦌ := ⟨SSet.stdSimplex.obj₀Equiv.symm i, hi⟩
  let x₀ : S.toSSet.FundamentalGroupoid := SSet.FundamentalGroupoid.mk v₀
  -- Build a canonical 1-simplex in `Δ[n]` from `a` to `b` when `a ≤ b`.
  let mk1 {a b : Fin (n + 1)} (hab : a ≤ b) : Δ[n] _⦋1⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun r ↦ if r = 0 then a else b, by
      intro p q hpq; fin_cases p <;> fin_cases q
      · exact le_rfl
      · exact hab
      · exact absurd hpq (by decide)
      · exact le_rfl⟩)
  let mk2 {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b ≤ c) : Δ[n] _⦋2⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun r ↦ if r = 0 then a else if r = 1 then b else c, by
        intro p q hpq; fin_cases p <;> fin_cases q
        · exact le_rfl
        · exact hab
        · exact le_trans hab hbc
        · exact absurd hpq (by decide)
        · exact le_rfl
        · exact hbc
        · exact absurd hpq (by decide)
        · exact absurd hpq (by decide)
        · exact le_rfl⟩)
  have mk1_apply : ∀ {a b : Fin (n + 1)} (hab : a ≤ b) (r : Fin 2),
      mk1 hab r = if r = 0 then a else b := fun _ _ ↦ rfl
  have mk2_apply : ∀ {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b ≤ c) (r : Fin 3),
      mk2 hab hbc r = if r = 0 then a else if r = 1 then b else c := fun _ _ _ ↦ rfl
  have mk1_d1 : ∀ {a b : Fin (n + 1)} (hab : a ≤ b),
      (Δ[n] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op (mk1 hab) =
        SSet.stdSimplex.obj₀Equiv.symm a := by
    intro a b hab; apply SSet.stdSimplex.objEquiv.injective; ext r; fin_cases r; rfl
  have mk1_d0 : ∀ {a b : Fin (n + 1)} (hab : a ≤ b),
      (Δ[n] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op (mk1 hab) =
        SSet.stdSimplex.obj₀Equiv.symm b := by
    intro a b hab; apply SSet.stdSimplex.objEquiv.injective; ext r; fin_cases r; rfl
  have mk2_d2 : ∀ {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b ≤ c),
      (Δ[n] : SSet.{0}).map (SimplexCategory.δ (2 : Fin 3)).op (mk2 hab hbc) = mk1 hab := by
    intro a b c hab hbc; apply SSet.stdSimplex.objEquiv.injective; ext r; fin_cases r <;> rfl
  have mk2_d0 : ∀ {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b ≤ c),
      (Δ[n] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 3)).op (mk2 hab hbc) = mk1 hbc := by
    intro a b c hab hbc; apply SSet.stdSimplex.objEquiv.injective; ext r; fin_cases r <;> rfl
  have mk2_d1 : ∀ {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b ≤ c),
      (Δ[n] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 3)).op (mk2 hab hbc) =
        mk1 (le_trans hab hbc) := by
    intro a b c hab hbc; apply SSet.stdSimplex.objEquiv.injective; ext r; fin_cases r <;> rfl
  have edge_eq_mk1 : ∀ {a b : S.toSSet _⦋0⦌} (e : SSet.Edge a b),
      ∃ h : a.val 0 ≤ b.val 0, e.edge.val = mk1 h := by
    intro a b e
    have h0 : e.edge.val 0 = a.val 0 := by
      have h := congrArg (fun (u : S.toSSet _⦋0⦌) ↦ u.val 0) e.src_eq
      exact h
    have h1 : e.edge.val 1 = b.val 0 := by
      have h := congrArg (fun (u : S.toSSet _⦋0⦌) ↦ u.val 0) e.tgt_eq
      exact h
    have hle : a.val 0 ≤ b.val 0 := by
      rw [← h0, ← h1]
      exact (SSet.stdSimplex.asOrderHom e.edge.val).monotone (by decide : (0 : Fin 2) ≤ 1)
    refine ⟨hle, ?_⟩
    apply SSet.stdSimplex.objEquiv.injective; ext r
    fin_cases r
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
  -- Canonical edge in `S` between `v₀` and `v`.
  have mkEdgeMem : ∀ (v : S.toSSet _⦋0⦌) {a b : Fin (n + 1)} (hab : a ≤ b)
      (ha : a = i ∨ a = v.val 0) (hb : b = i ∨ b = v.val 0),
      mk1 hab ∈ S.obj (op ⦋1⦌) := by
    intro v a b hab ha hb
    refine hcone v.val v.property (mk1 hab) fun r ↦ ?_
    fin_cases r
    · rcases ha with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨0, h.symm⟩
    · rcases hb with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨0, h.symm⟩
  have val_eq_obj0 : ∀ (v : S.toSSet _⦋0⦌),
      v.val = SSet.stdSimplex.obj₀Equiv.symm (v.val 0) := by
    intro v; apply SSet.stdSimplex.objEquiv.injective; ext r; fin_cases r; rfl
  let pathFrom (v : S.toSSet _⦋0⦌) : x₀ ⟶ SSet.FundamentalGroupoid.mk v :=
    if h : i ≤ v.val 0 then
      SSet.FundamentalGroupoid.homMk
        { edge := ⟨mk1 h, mkEdgeMem v h (Or.inl rfl) (Or.inr rfl)⟩
          src_eq := Subtype.ext (mk1_d1 h)
          tgt_eq := Subtype.ext ((mk1_d0 h).trans (val_eq_obj0 v).symm) }
    else
      have h' : v.val 0 ≤ i := le_of_not_ge h
      inv (SSet.FundamentalGroupoid.homMk
        { edge := ⟨mk1 h', mkEdgeMem v h' (Or.inr rfl) (Or.inl rfl)⟩
          src_eq := Subtype.ext ((mk1_d1 h').trans (val_eq_obj0 v).symm)
          tgt_eq := Subtype.ext (mk1_d0 h') })
  have path_edge : ∀ {a b : S.toSSet _⦋0⦌} (e : SSet.Edge a b),
      pathFrom a ≫ SSet.FundamentalGroupoid.homMk e = pathFrom b := by
    intro a b e
    obtain ⟨hab, he⟩ := edge_eq_mk1 e
    have htri : ∀ {p q r : Fin (n + 1)} (hpq : p ≤ q) (hqr : q ≤ r)
        (hp : p = i ∨ p = a.val 0 ∨ p = b.val 0)
        (hq : q = i ∨ q = a.val 0 ∨ q = b.val 0)
        (hr : r = i ∨ r = a.val 0 ∨ r = b.val 0),
        mk2 hpq hqr ∈ S.obj (op ⦋2⦌) := by
      intro p q r hpq hqr hp hq hr
      refine hcone e.edge.val e.edge.property (mk2 hpq hqr) fun idx ↦ ?_
      have h0 : e.edge.val 0 = a.val 0 := by rw [he]; rfl
      have h1 : e.edge.val 1 = b.val 0 := by rw [he]; rfl
      fin_cases idx
      · rcases hp with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr ⟨0, h0.trans h.symm⟩
        · exact Or.inr ⟨1, h1.trans h.symm⟩
      · rcases hq with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr ⟨0, h0.trans h.symm⟩
        · exact Or.inr ⟨1, h1.trans h.symm⟩
      · rcases hr with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr ⟨0, h0.trans h.symm⟩
        · exact Or.inr ⟨1, h1.trans h.symm⟩
    by_cases ha : i ≤ a.val 0
    · have hb : i ≤ b.val 0 := le_trans ha hab
      simp only [pathFrom, dite_eq_left ha, dite_eq_left hb]
      let ea : SSet.Edge (X := S.toSSet) v₀ a :=
        { edge := ⟨mk1 ha, mkEdgeMem a ha (Or.inl rfl) (Or.inr rfl)⟩
          src_eq := Subtype.ext (mk1_d1 ha)
          tgt_eq := Subtype.ext ((mk1_d0 ha).trans (val_eq_obj0 a).symm) }
      let eb : SSet.Edge (X := S.toSSet) v₀ b :=
        { edge := ⟨mk1 hb, mkEdgeMem b hb (Or.inl rfl) (Or.inr rfl)⟩
          src_eq := Subtype.ext (mk1_d1 hb)
          tgt_eq := Subtype.ext ((mk1_d0 hb).trans (val_eq_obj0 b).symm) }
      have hc : SSet.Edge.CompStruct ea e eb :=
        { simplex := ⟨mk2 ha hab, htri ha hab (Or.inl rfl) (Or.inr (Or.inl rfl))
            (Or.inr (Or.inr rfl))⟩
          d₂ := Subtype.ext (mk2_d2 ha hab)
          d₀ := Subtype.ext ((mk2_d0 ha hab).trans he.symm)
          d₁ := Subtype.ext (mk2_d1 ha hab) }
      exact hc.homMk_comp
    · have ha' : a.val 0 ≤ i := le_of_not_ge ha
      by_cases hb : i ≤ b.val 0
      · simp only [pathFrom, dite_eq_right ha, dite_eq_left hb]
        rw [IsIso.inv_comp_eq]
        let ea : SSet.Edge (X := S.toSSet) a v₀ :=
          { edge := ⟨mk1 ha', mkEdgeMem a ha' (Or.inr rfl) (Or.inl rfl)⟩
            src_eq := Subtype.ext ((mk1_d1 ha').trans (val_eq_obj0 a).symm)
            tgt_eq := Subtype.ext (mk1_d0 ha') }
        let eb : SSet.Edge (X := S.toSSet) v₀ b :=
          { edge := ⟨mk1 hb, mkEdgeMem b hb (Or.inl rfl) (Or.inr rfl)⟩
            src_eq := Subtype.ext (mk1_d1 hb)
            tgt_eq := Subtype.ext ((mk1_d0 hb).trans (val_eq_obj0 b).symm) }
        have hc : SSet.Edge.CompStruct ea eb e :=
          { simplex := ⟨mk2 ha' hb, htri ha' hb (Or.inr (Or.inl rfl)) (Or.inl rfl)
              (Or.inr (Or.inr rfl))⟩
            d₂ := Subtype.ext (mk2_d2 ha' hb)
            d₀ := Subtype.ext (mk2_d0 ha' hb)
            d₁ := Subtype.ext ((mk2_d1 ha' hb).trans he.symm) }
        exact hc.homMk_comp.symm
      · have hb' : b.val 0 ≤ i := le_of_not_ge hb
        simp only [pathFrom, dite_eq_right ha, dite_eq_right hb]
        rw [IsIso.inv_comp_eq, IsIso.eq_comp_inv]
        let ea : SSet.Edge (X := S.toSSet) a v₀ :=
          { edge := ⟨mk1 ha', mkEdgeMem a ha' (Or.inr rfl) (Or.inl rfl)⟩
            src_eq := Subtype.ext ((mk1_d1 ha').trans (val_eq_obj0 a).symm)
            tgt_eq := Subtype.ext (mk1_d0 ha') }
        let eb : SSet.Edge (X := S.toSSet) b v₀ :=
          { edge := ⟨mk1 hb', mkEdgeMem b hb' (Or.inr rfl) (Or.inl rfl)⟩
            src_eq := Subtype.ext ((mk1_d1 hb').trans (val_eq_obj0 b).symm)
            tgt_eq := Subtype.ext (mk1_d0 hb') }
        have hc : SSet.Edge.CompStruct e eb ea :=
          { simplex := ⟨mk2 hab hb', htri hab hb' (Or.inr (Or.inl rfl))
              (Or.inr (Or.inr rfl)) (Or.inl rfl)⟩
            d₂ := Subtype.ext ((mk2_d2 hab hb').trans he.symm)
            d₀ := Subtype.ext (mk2_d0 hab hb')
            d₁ := Subtype.ext (mk2_d1 hab hb') }
        exact hc.homMk_comp
  have path_hom : ∀ {x y : S.toSSet.FundamentalGroupoid} (f : x ⟶ y),
      pathFrom x.pt ≫ f = pathFrom y.pt := by
    intro x y f
    induction f using SSet.FundamentalGroupoid.hom_rec with
    | @homMk a b e => exact path_edge e
    | inv f hf => rw [IsIso.comp_inv_eq, hf]
    | comp f g hf hg => rw [← Category.assoc, hf, hg]
  refine ⟨⟨x₀⟩, fun x y ↦ ⟨⟨inv (pathFrom x.pt) ≫ pathFrom y.pt⟩, ⟨fun f g ↦ ?_⟩⟩⟩
  have hf : f = inv (pathFrom x.pt) ≫ pathFrom y.pt := (IsIso.eq_inv_comp _).2 (path_hom f)
  have hg : g = inv (pathFrom x.pt) ≫ pathFrom y.pt := (IsIso.eq_inv_comp _).2 (path_hom g)
  exact hf.trans hg.symm

private theorem mapFundamentalGroupoid_horn_trivCof (n : ℕ) (i : Fin (n + 2)) :
    trivialCofibrations FolkCat
      (show FolkCat.of (Λ[n + 1, i] : SSet.{0}).FundamentalGroupoid ⟶
          FolkCat.of (Δ[n + 1] : SSet.{0}).FundamentalGroupoid from
        SSet.mapFundamentalGroupoid Λ[n + 1, i].ι) := by
  refine ⟨mapFundamentalGroupoid_cofibration _, ?_⟩
  have hL := subcomplex_fundamentalGroupoid_connected_thin (S := Λ[n + 1, i]) i
    (by
      rw [SSet.mem_horn_iff_notMem_range]
      let j : Fin (n + 2) := if i = 0 then ⟨1, by omega⟩ else 0
      refine ⟨j, ?_, ?_⟩
      · dsimp only [j]; split_ifs with h
        · intro h'; subst h; exact absurd (congrArg Fin.val h') (by simp)
        · exact Ne.symm h
      · rintro ⟨r, hr⟩
        fin_cases r
        dsimp only [j] at hr
        split_ifs at hr with h
        · rw [h] at hr
          have h0 : (0 : Fin (n + 2)) = ⟨1, by omega⟩ := hr
          exact absurd (congrArg Fin.val h0) (by simp)
        · exact h hr)
    (fun {d} s hs {d'} t ht ↦ by
      rw [SSet.mem_horn_iff_notMem_range] at hs ⊢
      obtain ⟨j, hji, hj⟩ := hs
      refine ⟨j, hji, ?_⟩
      rintro ⟨r, hr⟩
      rcases ht r with hri | ⟨q, hq⟩
      · exact hji (hr.symm.trans hri)
      · exact hj ⟨q, hq.trans hr⟩)
  have hR := subcomplex_fundamentalGroupoid_connected_thin (S := (⊤ : (Δ[n + 1] : SSet.{0}).Subcomplex)) i
    trivial (fun _ _ _ _ _ ↦ trivial)
  -- Transport `hR` across the isomorphism `(⊤ : Subcomplex).toSSet ≅ Δ[n + 1]`.
  let eTop : (⊤ : (Δ[n + 1] : SSet.{0}).Subcomplex).toSSet ≅ Δ[n + 1] :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := Subtype.val, invFun := fun x ↦ ⟨x, trivial⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })
      (fun _ ↦ rfl)
  have hInv : SSet.mapFundamentalGroupoid eTop.inv ⋙ SSet.mapFundamentalGroupoid eTop.hom =
      𝟭 (Δ[n + 1] : SSet.{0}).FundamentalGroupoid := by
    refine SSet.FundamentalGroupoid.functor_ext (fun _ ↦ rfl) (fun {x y} e ↦ ?_)
    rw [Functor.comp_map, SSet.mapFundamentalGroupoid_map_homMk,
      SSet.mapFundamentalGroupoid_map_homMk]
    simp only [Functor.id_map, eqToHom_refl, Category.comp_id, Category.id_comp]
    congr 1
  have hR' : ∀ (x y : (Δ[n + 1] : SSet.{0}).FundamentalGroupoid),
      Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y) := by
    intro x y
    obtain ⟨⟨f⟩, hsub⟩ := hR.2
      ((SSet.mapFundamentalGroupoid eTop.inv).obj x)
      ((SSet.mapFundamentalGroupoid eTop.inv).obj y)
    refine ⟨⟨eqToHom (Functor.congr_obj hInv x).symm ≫
        (SSet.mapFundamentalGroupoid eTop.hom).map f ≫
        eqToHom (Functor.congr_obj hInv y)⟩, ⟨fun u v ↦ ?_⟩⟩
    have hmap : (SSet.mapFundamentalGroupoid eTop.inv).map u =
        (SSet.mapFundamentalGroupoid eTop.inv).map v := hsub.elim _ _
    have hcomp := congrArg (SSet.mapFundamentalGroupoid eTop.hom).map hmap
    have hu := Functor.congr_hom hInv u
    have hv := Functor.congr_hom hInv v
    have heq : eqToHom (Functor.congr_obj hInv x) ≫ u ≫ eqToHom (Functor.congr_obj hInv y).symm =
        eqToHom (Functor.congr_obj hInv x) ≫ v ≫ eqToHom (Functor.congr_obj hInv y).symm :=
      hu.symm.trans (hcomp.trans hv)
    simpa [Category.assoc] using eqToHom (Functor.congr_obj hInv x).symm ≫=
      (heq =≫ eqToHom (Functor.congr_obj hInv y))
  refine
    { full := ⟨fun {x y} f ↦ ⟨(hL.2 x y).1.some, (hR' _ _).2.elim _ _⟩⟩
      faithful := ⟨fun {x y} _ _ _ ↦ (hL.2 x y).2.elim _ _⟩
      essSurj := ⟨fun y ↦
        ⟨hL.1.some, ⟨asIso (hR' _ y).1.some⟩⟩⟩ }

private theorem nerveMap_isKanFibration {G H : Type 0} [Groupoid.{0} G] [Groupoid.{0} H]
    (Q : G ⥤ H) (hQ : IsIsofibration Q) :
    letI := kanQuillenModelCategory.{0}
    Fibration (nerveMap Q) := by
  let := kanQuillenModelCategory.{0}
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L k hk
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hk
  obtain ⟨n, ⟨i⟩⟩ := hk
  exact hasLiftingProperty_nerveMap_of_folk Λ[n + 1, i].ι Q
    (folk_lifting_trivCof_fib _ _ (mapFundamentalGroupoid_horn_trivCof n i) hQ)

private theorem nerveMap_isTrivialKanFibration {G H : Type 0} [Groupoid.{0} G] [Groupoid.{0} H]
    (Q : G ⥤ H) (hQ : trivialFibrations FolkCat (show FolkCat.of G ⟶ FolkCat.of H from Q)) :
    letI := kanQuillenModelCategory.{0}
    trivialFibrations SSet.{0} (nerveMap Q) := by
  let := kanQuillenModelCategory.{0}
  rw [← cofibrations_rlp]
  intro K L j hj
  have : Mono j := (SSet.modelCategoryQuillen.cofibration_iff j).1 ((cofibration_iff j).2 hj)
  exact hasLiftingProperty_nerveMap_of_folk j Q
    (folk_lifting_cof_trivFib _ _ (mapFundamentalGroupoid_cofibration j) hQ)

/-- Strict pullback of functor categories `(A ⥤ X) ×_{(A ⥤ Y)} (B ⥤ Y)`. -/
private structure FunctorPullback {A B X Y : FolkCat} (I : A ⟶ B) (P : X ⟶ Y) where
  fst : A.Carrier ⥤ X.Carrier
  snd : B.Carrier ⥤ Y.Carrier
  comm : fst ⋙ P = I ⋙ snd

private structure FunctorPullbackHom {A B X Y : FolkCat} {I : A ⟶ B} {P : X ⟶ Y}
    (u v : FunctorPullback I P) where
  fst : u.fst ⟶ v.fst
  snd : u.snd ⟶ v.snd
  comm : ∀ a : A.Carrier,
    P.map (fst.app a) ≫ eqToHom (Functor.congr_obj v.comm a) =
      eqToHom (Functor.congr_obj u.comm a) ≫ snd.app (I.obj a)

@[ext]
private theorem FunctorPullbackHom.ext {A B X Y : FolkCat} {I : A ⟶ B} {P : X ⟶ Y}
    {u v : FunctorPullback I P} {α β : FunctorPullbackHom u v}
    (h1 : α.fst = β.fst) (h2 : α.snd = β.snd) : α = β := by
  cases α; cases β; cases h1; cases h2; rfl

private instance functorPullbackCategory {A B X Y : FolkCat} (I : A ⟶ B) (P : X ⟶ Y) :
    SmallCategory (FunctorPullback I P) where
  Hom := FunctorPullbackHom
  id u := ⟨𝟙 u.fst, 𝟙 u.snd, fun a ↦ by simp⟩
  comp α β := ⟨α.fst ≫ β.fst, α.snd ≫ β.snd, fun a ↦ by
    simp only [NatTrans.comp_app, Functor.map_comp, Category.assoc]
    rw [β.comm a, ← Category.assoc (P.map (α.fst.app a)), α.comm a, Category.assoc]⟩
  id_comp _ := FunctorPullbackHom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := FunctorPullbackHom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := FunctorPullbackHom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

private def pullbackCotensorMap {A B X Y : FolkCat} (I : A ⟶ B) (P : X ⟶ Y) :
    FolkCat.of (B.Carrier ⥤ X.Carrier) ⟶ FolkCat.of (FunctorPullback I P) where
  obj F := ⟨I ⋙ F, F ⋙ P, rfl⟩
  map {F G} η := ⟨Functor.whiskerLeft I η, Functor.whiskerRight η P, fun a ↦ by
    change P.map (η.app (I.obj a)) ≫ 𝟙 _ = 𝟙 _ ≫ P.map (η.app (I.obj a)); simp⟩
  map_id _ := FunctorPullbackHom.ext (by ext; rfl) (by
    apply NatTrans.ext; funext b; change P.map (𝟙 _) = 𝟙 _; simp)
  map_comp _ _ := FunctorPullbackHom.ext (by ext; rfl) (by
    apply NatTrans.ext; funext b; change P.map (_ ≫ _) = P.map _ ≫ P.map _; simp)

private theorem pullbackCotensorMap_isFibration {A B X Y : FolkCat} (I : A ⟶ B) (P : X ⟶ Y)
    (hI : cofibrations FolkCat I) (hP : fibrations FolkCat P) :
    fibrations FolkCat (pullbackCotensorMap I P) := by
  intro F target e
  let eFst : (I ⋙ F) ≅ target.fst :=
    ⟨e.hom.fst, e.inv.fst, congrArg FunctorPullbackHom.fst e.hom_inv_id,
      congrArg FunctorPullbackHom.fst e.inv_hom_id⟩
  let eSnd : (F ⋙ P) ≅ target.snd :=
    ⟨e.hom.snd, e.inv.snd, congrArg FunctorPullbackHom.snd e.hom_inv_id,
      congrArg FunctorPullbackHom.snd e.inv_hom_id⟩
  have choiceAt (b : B.Carrier) :
      ∃ (x : X.Carrier) (hx : P.obj x = target.snd.obj b) (ψ : F.obj b ≅ x),
        P.mapIso ψ ≪≫ eqToIso hx = eSnd.app b ∧
        ∀ (a : A.Carrier) (ha : I.obj a = b),
          ∃ hfa : x = target.fst.obj a,
            ψ = eqToIso (congrArg F.obj ha.symm) ≪≫ eFst.app a ≪≫ eqToIso hfa.symm := by
    open Classical in
    by_cases h : ∃ a : A.Carrier, I.obj a = b
    · have onImg : ∀ (a₀ : A.Carrier) (b₀ : B.Carrier), I.obj a₀ = b₀ →
          ∃ (x : X.Carrier) (hx : P.obj x = target.snd.obj b₀) (ψ : F.obj b₀ ≅ x),
            P.mapIso ψ ≪≫ eqToIso hx = eSnd.app b₀ ∧
            ∀ (a : A.Carrier) (ha : I.obj a = b₀),
              ∃ hfa : x = target.fst.obj a,
                ψ = eqToIso (congrArg F.obj ha.symm) ≪≫ eFst.app a ≪≫ eqToIso hfa.symm := by
        rintro a₀ _ rfl
        refine ⟨target.fst.obj a₀, Functor.congr_obj target.comm a₀, eFst.app a₀, Iso.ext ?_,
          fun a ha ↦ ?_⟩
        · have hc := e.hom.comm a₀
          change P.map (e.hom.fst.app a₀) ≫ eqToHom (Functor.congr_obj target.comm a₀) =
            e.hom.snd.app (I.obj a₀)
          exact hc.trans (Category.id_comp _)
        · have ea : a = a₀ := hI ha
          subst ea
          exact ⟨rfl, Iso.ext (by simp)⟩
      exact onImg h.choose b h.choose_spec
    · obtain ⟨x, hx, ψ, hψ⟩ := hP (eSnd.app b)
      exact ⟨x, hx, ψ, hψ, fun a ha ↦ False.elim (h ⟨a, ha⟩)⟩
  let gObj (b : B.Carrier) : X.Carrier := (choiceAt b).choose
  let hq (b : B.Carrier) : P.obj (gObj b) = target.snd.obj b := (choiceAt b).choose_spec.choose
  let ψ (b : B.Carrier) : F.obj b ≅ gObj b := (choiceAt b).choose_spec.choose_spec.choose
  have hψP (b : B.Carrier) : P.mapIso (ψ b) ≪≫ eqToIso (hq b) = eSnd.app b :=
    (choiceAt b).choose_spec.choose_spec.choose_spec.1
  have hψI (a : A.Carrier) :
      ∃ hfa : gObj (I.obj a) = target.fst.obj a,
        ψ (I.obj a) = eFst.app a ≪≫ eqToIso hfa.symm := by
    obtain ⟨hfa, hIso⟩ := (choiceAt (I.obj a)).choose_spec.choose_spec.choose_spec.2 a rfl
    exact ⟨hfa, by simpa using hIso⟩
  let G : B.Carrier ⥤ X.Carrier :=
    { obj := gObj
      map {b₁ b₂} f := (ψ b₁).inv ≫ F.map f ≫ (ψ b₂).hom
      map_id _ := by simp
      map_comp _ _ := by simp }
  let η : F ≅ G := NatIso.ofComponents ψ (fun f ↦ by dsimp [G]; simp)
  have hIG : I ⋙ G = target.fst := by
    refine CategoryTheory.Functor.ext (fun a ↦ (hψI a).choose) (fun a₁ a₂ f ↦ ?_)
    have h₁ : (ψ (I.obj a₁)).inv = eqToHom (hψI a₁).choose ≫ e.inv.fst.app a₁ :=
      congrArg Iso.inv (hψI a₁).choose_spec
    have h₂ : (ψ (I.obj a₂)).hom = e.hom.fst.app a₂ ≫ eqToHom (hψI a₂).choose.symm :=
      congrArg Iso.hom (hψI a₂).choose_spec
    change (ψ (I.obj a₁)).inv ≫ F.map (I.map f) ≫ (ψ (I.obj a₂)).hom =
      eqToHom (hψI a₁).choose ≫ target.fst.map f ≫ eqToHom (hψI a₂).choose.symm
    rw [h₁, h₂]
    have hnat : F.map (I.map f) ≫ e.hom.fst.app a₂ = e.hom.fst.app a₁ ≫ target.fst.map f :=
      e.hom.fst.naturality f
    have hinv : e.inv.fst.app a₁ ≫ e.hom.fst.app a₁ = 𝟙 (target.fst.obj a₁) :=
      congrArg (fun t : target.fst ⟶ target.fst ↦ t.app a₁)
        (congrArg FunctorPullbackHom.fst e.inv_hom_id)
    have hnat' : e.inv.fst.app a₁ ≫ F.map (I.map f) ≫ e.hom.fst.app a₂ = target.fst.map f := by
      rw [hnat, ← Category.assoc, hinv, Category.id_comp]
    have hlhs : (eqToHom (hψI a₁).choose ≫ e.inv.fst.app a₁) ≫ F.map (I.map f) ≫
          (e.hom.fst.app a₂ ≫ eqToHom (hψI a₂).choose.symm) =
        eqToHom (hψI a₁).choose ≫ (e.inv.fst.app a₁ ≫ F.map (I.map f) ≫ e.hom.fst.app a₂) ≫
          eqToHom (hψI a₂).choose.symm := by simp only [Category.assoc]
    rw [hlhs, hnat']
  have hGP : G ⋙ P = target.snd := by
    refine CategoryTheory.Functor.ext hq (fun b₁ b₂ f ↦ ?_)
    have hP_hom (b : B.Carrier) : P.map (ψ b).hom = e.hom.snd.app b ≫ eqToHom (hq b).symm := by
      have h : P.map (ψ b).hom ≫ eqToHom (hq b) = e.hom.snd.app b := congrArg Iso.hom (hψP b)
      have t := h =≫ eqToHom (hq b).symm
      rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at t; exact t
    have hP_inv (b : B.Carrier) : P.map (ψ b).inv = eqToHom (hq b) ≫ e.inv.snd.app b := by
      have h : eqToHom (hq b).symm ≫ P.map (ψ b).inv = e.inv.snd.app b := congrArg Iso.inv (hψP b)
      have t := eqToHom (hq b) ≫= h
      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at t; exact t
    have hnat : P.map (F.map f) ≫ e.hom.snd.app b₂ = e.hom.snd.app b₁ ≫ target.snd.map f :=
      e.hom.snd.naturality f
    have hinv : e.inv.snd.app b₁ ≫ e.hom.snd.app b₁ = 𝟙 (target.snd.obj b₁) :=
      congrArg (fun t : target.snd ⟶ target.snd ↦ t.app b₁)
        (congrArg FunctorPullbackHom.snd e.inv_hom_id)
    change P.map ((ψ b₁).inv ≫ F.map f ≫ (ψ b₂).hom) =
      eqToHom (hq b₁) ≫ target.snd.map f ≫ eqToHom (hq b₂).symm
    rw [Functor.map_comp, Functor.map_comp, hP_inv b₁, hP_hom b₂]
    have hnat' : e.inv.snd.app b₁ ≫ P.map (F.map f) ≫ e.hom.snd.app b₂ = target.snd.map f := by
      rw [hnat, ← Category.assoc, hinv, Category.id_comp]
    have hlhs : (eqToHom (hq b₁) ≫ e.inv.snd.app b₁) ≫ P.map (F.map f) ≫
          (e.hom.snd.app b₂ ≫ eqToHom (hq b₂).symm) =
        eqToHom (hq b₁) ≫ (e.inv.snd.app b₁ ≫ P.map (F.map f) ≫ e.hom.snd.app b₂) ≫
          eqToHom (hq b₂).symm := by simp only [Category.assoc]
    rw [hlhs, hnat']
  have hTarget : (pullbackCotensorMap I P).obj G = target := by
    have mkEq : ∀ (u v : FunctorPullback I P), u.fst = v.fst → u.snd = v.snd → u = v := by
      rintro ⟨f₁, s₁, c₁⟩ ⟨f₂, s₂, c₂⟩ rfl rfl; rfl
    exact mkEq _ _ hIG hGP
  refine ⟨G, hTarget, η, Iso.ext ?_⟩
  have eqToHom_fst : ∀ {u v : FunctorPullback I P} (h : u = v),
      (eqToHom h).fst = eqToHom (congrArg FunctorPullback.fst h) := by rintro u _ rfl; rfl
  have eqToHom_snd : ∀ {u v : FunctorPullback I P} (h : u = v),
      (eqToHom h).snd = eqToHom (congrArg FunctorPullback.snd h) := by rintro u _ rfl; rfl
  apply FunctorPullbackHom.ext
  · change Functor.whiskerLeft I η.hom ≫ (eqToHom hTarget).fst = e.hom.fst
    rw [eqToHom_fst hTarget]; apply NatTrans.ext; funext a
    rw [NatTrans.comp_app, Functor.whiskerLeft_app, eqToHom_app]
    have h₁ : (ψ (I.obj a)).hom = e.hom.fst.app a ≫ eqToHom (hψI a).choose.symm :=
      congrArg Iso.hom (hψI a).choose_spec
    change (ψ (I.obj a)).hom ≫ eqToHom _ = e.hom.fst.app a
    rw [h₁, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · change Functor.whiskerRight η.hom P ≫ (eqToHom hTarget).snd = e.hom.snd
    rw [eqToHom_snd hTarget]; apply NatTrans.ext; funext b
    rw [NatTrans.comp_app, Functor.whiskerRight_app, eqToHom_app]
    exact congrArg Iso.hom (hψP b)

private theorem pullbackCotensorMap_trivialFibration_of_trivFib {A B X Y : FolkCat}
    (I : A ⟶ B) (P : X ⟶ Y) (hI : cofibrations FolkCat I)
    (hP : trivialFibrations FolkCat P) :
    trivialFibrations FolkCat (pullbackCotensorMap I P) := by
  rw [folkTrivialFibration_iff]
  obtain ⟨_, ⟨ffP⟩⟩ := (folkTrivialFibration_iff P).mp hP
  have : P.Full := ffP.full; have : P.Faithful := ffP.faithful
  refine ⟨fun u ↦ ?_, ⟨?_⟩⟩
  · have hlift := folk_lifting_cof_trivFib I P hI hP
    have sq : CommSq u.fst I P u.snd := ⟨u.comm⟩
    have : sq.HasLift := hlift.sq_hasLift sq
    refine ⟨sq.lift, ?_⟩
    cases u; dsimp [pullbackCotensorMap] at *
    have h1 : I ⋙ sq.lift = _ := sq.fac_left
    have h2 : sq.lift ⋙ P = _ := sq.fac_right
    congr 1
  · refine
      { preimage {F G} α :=
          { app b := ffP.preimage (α.snd.app b)
            naturality b₁ b₂ f := P.map_injective (by
              rw [P.map_comp, ffP.map_preimage, P.map_comp, ffP.map_preimage]
              exact α.snd.naturality f) }
        map_preimage {F G} α := by
          apply FunctorPullbackHom.ext
          · apply NatTrans.ext; funext a; apply P.map_injective
            have hc : P.map (α.fst.app a) = α.snd.app (I.obj a) := by
              have t := α.comm a
              exact (Category.comp_id _).symm.trans (t.trans (Category.id_comp _))
            exact (ffP.map_preimage (α.snd.app (I.obj a))).trans hc.symm
          · apply NatTrans.ext; funext b; exact ffP.map_preimage (α.snd.app b)
        preimage_map {F G} η := by
          apply NatTrans.ext; funext b; exact ffP.preimage_map (η.app b) }

private theorem pullbackCotensorMap_trivialFibration_of_trivCof {A B X Y : FolkCat}
    (I : A ⟶ B) (P : X ⟶ Y) (hI : trivialCofibrations FolkCat I)
    (hP : fibrations FolkCat P) :
    trivialFibrations FolkCat (pullbackCotensorMap I P) := by
  rw [folkTrivialFibration_iff]
  have : I.IsEquivalence := (weakEquivalence_iff I).mp ((mem_trivialCofibrations_iff I).mp hI).2
  let E : A.Carrier ≌ B.Carrier := I.asEquivalence
  refine ⟨fun u ↦ ?_, ⟨?_⟩⟩
  · have hlift := folk_lifting_trivCof_fib I P hI hP
    have sq : CommSq u.fst I P u.snd := ⟨u.comm⟩
    have : sq.HasLift := hlift.sq_hasLift sq
    refine ⟨sq.lift, ?_⟩
    cases u; dsimp [pullbackCotensorMap] at *
    have h1 : I ⋙ sq.lift = _ := sq.fac_left
    have h2 : sq.lift ⋙ P = _ := sq.fac_right
    congr 1
  · refine
      { preimage {F G} α :=
          { app b :=
              F.map (E.counitIso.inv.app b) ≫ α.fst.app (E.inverse.obj b) ≫
                G.map (E.counitIso.hom.app b)
            naturality b₁ b₂ f := by
              have hnat₁ : f ≫ E.counitIso.inv.app b₂ =
                  E.counitIso.inv.app b₁ ≫ I.map (E.inverse.map f) :=
                E.counitIso.inv.naturality f
              have hnat₂ : I.map (E.inverse.map f) ≫ E.counitIso.hom.app b₂ =
                  E.counitIso.hom.app b₁ ≫ f :=
                E.counitIso.hom.naturality f
              have hα : F.map (I.map (E.inverse.map f)) ≫ α.fst.app (E.inverse.obj b₂) =
                  α.fst.app (E.inverse.obj b₁) ≫ G.map (I.map (E.inverse.map f)) :=
                α.fst.naturality (E.inverse.map f)
              have step1 : F.map f ≫ F.map (E.counitIso.inv.app b₂) =
                  F.map (E.counitIso.inv.app b₁) ≫ F.map (I.map (E.inverse.map f)) := by
                rw [← F.map_comp, hnat₁, F.map_comp]
              have step2 : G.map (I.map (E.inverse.map f)) ≫ G.map (E.counitIso.hom.app b₂) =
                  G.map (E.counitIso.hom.app b₁) ≫ G.map f := by
                rw [← G.map_comp, hnat₂, G.map_comp]
              calc
                F.map f ≫ F.map (E.counitIso.inv.app b₂) ≫ α.fst.app (E.inverse.obj b₂) ≫
                    G.map (E.counitIso.hom.app b₂)
                  = (F.map f ≫ F.map (E.counitIso.inv.app b₂)) ≫ α.fst.app (E.inverse.obj b₂) ≫
                      G.map (E.counitIso.hom.app b₂) := by simp only [Category.assoc]
                _ = F.map (E.counitIso.inv.app b₁) ≫
                      (F.map (I.map (E.inverse.map f)) ≫ α.fst.app (E.inverse.obj b₂)) ≫
                      G.map (E.counitIso.hom.app b₂) := by rw [step1]; simp only [Category.assoc]
                _ = F.map (E.counitIso.inv.app b₁) ≫ α.fst.app (E.inverse.obj b₁) ≫
                      (G.map (I.map (E.inverse.map f)) ≫ G.map (E.counitIso.hom.app b₂)) := by
                        rw [hα]; simp only [Category.assoc]
                _ = (F.map (E.counitIso.inv.app b₁) ≫ α.fst.app (E.inverse.obj b₁) ≫
                      G.map (E.counitIso.hom.app b₁)) ≫ G.map f := by
                        rw [step2]; simp only [Category.assoc] }
        map_preimage {F G} α := by
          apply FunctorPullbackHom.ext
          · apply NatTrans.ext; funext a
            have htri₁ : E.counitIso.hom.app (I.obj a) = I.map (E.unitIso.inv.app a) := by
              have t : I.map (E.unitIso.inv.app a) ≫ I.map (E.unitIso.hom.app a) ≫
                  E.counitIso.hom.app (I.obj a) = I.map (E.unitIso.inv.app a) ≫ 𝟙 (I.obj a) :=
                I.map (E.unitIso.inv.app a) ≫= E.functor_unitIso_comp a
              simpa [← Category.assoc, ← I.map_comp] using t
            have htri₂ : E.counitIso.inv.app (I.obj a) = I.map (E.unitIso.hom.app a) := by
              have t : (I.map (E.unitIso.hom.app a) ≫ E.counitIso.hom.app (I.obj a)) ≫
                  E.counitIso.inv.app (I.obj a) = 𝟙 (I.obj a) ≫ E.counitIso.inv.app (I.obj a) :=
                E.functor_unitIso_comp a =≫ E.counitIso.inv.app (I.obj a)
              rw [Category.assoc, Iso.hom_inv_id_app] at t
              exact (Category.id_comp _).symm.trans (t.symm.trans (Category.comp_id _))
            have hα : F.map (I.map (E.unitIso.hom.app a)) ≫ α.fst.app (E.inverse.obj (I.obj a)) =
                α.fst.app a ≫ G.map (I.map (E.unitIso.hom.app a)) :=
              α.fst.naturality (E.unitIso.hom.app a)
            have hGid : G.map (I.map (E.unitIso.hom.app a)) ≫
                G.map (I.map (E.unitIso.inv.app a)) = 𝟙 (G.obj (I.obj a)) := by
              rw [← G.map_comp, ← I.map_comp, Iso.hom_inv_id_app, I.map_id, G.map_id]; rfl
            change F.map (E.counitIso.inv.app (I.obj a)) ≫ α.fst.app (E.inverse.obj (I.obj a)) ≫
              G.map (E.counitIso.hom.app (I.obj a)) = α.fst.app a
            rw [htri₁, htri₂, ← Category.assoc, hα, Category.assoc, hGid]
            exact Category.comp_id _
          · apply NatTrans.ext; funext b
            have hc : P.map (α.fst.app (E.inverse.obj b)) = α.snd.app (I.obj (E.inverse.obj b)) := by
              have t := α.comm (E.inverse.obj b)
              exact (Category.comp_id _).symm.trans (t.trans (Category.id_comp _))
            have hnat : P.map (F.map (E.counitIso.inv.app b)) ≫ α.snd.app (I.obj (E.inverse.obj b)) =
                α.snd.app b ≫ P.map (G.map (E.counitIso.inv.app b)) :=
              α.snd.naturality (E.counitIso.inv.app b)
            have hPid : P.map (G.map (E.counitIso.inv.app b)) ≫
                P.map (G.map (E.counitIso.hom.app b)) = 𝟙 (P.obj (G.obj b)) := by
              rw [← P.map_comp, ← G.map_comp, Iso.inv_hom_id_app, G.map_id, P.map_id]; rfl
            change P.map (F.map (E.counitIso.inv.app b) ≫ α.fst.app (E.inverse.obj b) ≫
              G.map (E.counitIso.hom.app b)) = α.snd.app b
            rw [P.map_comp, P.map_comp, hc, ← Category.assoc, hnat, Category.assoc, hPid]
            exact Category.comp_id _
        preimage_map {F G} η := by
          apply NatTrans.ext; funext b
          have hnat : F.map (E.counitIso.inv.app b) ≫ η.app (I.obj (E.inverse.obj b)) =
              η.app b ≫ G.map (E.counitIso.inv.app b) :=
            η.naturality (E.counitIso.inv.app b)
          change F.map (E.counitIso.inv.app b) ≫ η.app (I.obj (E.inverse.obj b)) ≫
            G.map (E.counitIso.hom.app b) = η.app b
          rw [← Category.assoc, hnat, Category.assoc, ← Functor.map_comp]; simp }

private theorem coreMap_isIsofibration {C D : Type 0} [SmallCategory C] [SmallCategory D]
    (Q : C ⥤ D) (hQ : IsIsofibration Q) : IsIsofibration Q.core := by
  rintro ⟨x⟩ ⟨y⟩ e
  obtain ⟨x', hx', ψ, hψ⟩ := hQ (c := x) (d := y) e.hom.iso
  refine ⟨⟨x'⟩, congrArg Core.mk hx', ⟨⟨ψ⟩, ⟨ψ.symm⟩, by ext; exact ψ.hom_inv_id,
    by ext; exact ψ.inv_hom_id⟩, Iso.ext (Core.hom_ext ?_)⟩
  cases hx'
  simpa using congrArg Iso.hom hψ

private theorem coreMap_trivialFibration {C D : Type 0} [SmallCategory C] [SmallCategory D]
    (Q : C ⥤ D) (hQ : trivialFibrations FolkCat (show FolkCat.of C ⟶ FolkCat.of D from Q)) :
    trivialFibrations FolkCat (show FolkCat.of (Core C) ⟶ FolkCat.of (Core D) from Q.core) := by
  rw [folkTrivialFibration_iff] at hQ ⊢
  obtain ⟨hsurj, ⟨ff⟩⟩ := hQ
  refine ⟨fun ⟨y⟩ ↦ let ⟨x, hx⟩ := hsurj y; ⟨⟨x⟩, congrArg Core.mk hx⟩, ⟨?_⟩⟩
  exact
    { preimage {x y} f := ⟨ff.preimageIso f.iso⟩
      map_preimage {x y} f := Core.hom_ext (ff.map_preimage f.iso.hom)
      preimage_map {x y} f := Core.hom_ext (ff.preimage_map f.iso.hom) }

private theorem folk_eHomWhiskerLeft_eq {A X Y : FolkCat} (P : X ⟶ Y) :
    eHomWhiskerLeft SSet.{0} A P =
      nerveMap ((CategoryTheory.Functor.whiskeringRight A.Carrier X.Carrier Y.Carrier).obj P).core := by
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j hij ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  apply Core.hom_ext; apply NatTrans.ext; funext a
  change (NatTrans.hcomp (σ.map hij).iso.hom (NatTrans.id P)).app a =
    P.map ((σ.map hij).iso.hom.app a)
  rw [NatTrans.hcomp_app]; simp

private theorem folk_eHomWhiskerRight_eq {A B Y : FolkCat} (I : A ⟶ B) :
    eHomWhiskerRight SSet.{0} I Y =
      nerveMap ((CategoryTheory.Functor.whiskeringLeft A.Carrier B.Carrier Y.Carrier).obj I).core := by
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j hij ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  apply Core.hom_ext; apply NatTrans.ext; funext a
  change (NatTrans.hcomp (NatTrans.id I) (σ.map hij).iso.hom).app a =
    (σ.map hij).iso.hom.app (I.obj a)
  rw [NatTrans.hcomp_app]; simp

private theorem core_conj_iso_hom {C : Type 0} [SmallCategory C]
    {u₁ u₂ v₁ v₂ : Core C} (h₁ : u₁ = u₂) (h₂ : v₁ = v₂) (α : u₂ ⟶ v₁) :
    (eqToHom h₁ ≫ α ≫ eqToHom h₂).iso.hom =
      eqToHom (congrArg Core.of h₁) ≫ α.iso.hom ≫ eqToHom (congrArg Core.of h₂) := by
  cases h₁; cases h₂; simp

private theorem functorPullback_core_conj_fst {A B X Y : FolkCat} {I : A ⟶ B} {P : X ⟶ Y}
    {u₁ u₂ v₁ v₂ : Core (FunctorPullback I P)} (h₁ : u₁ = u₂) (h₂ : v₁ = v₂)
    (α : u₂ ⟶ v₁) :
    (eqToHom h₁ ≫ α ≫ eqToHom h₂).iso.hom.fst =
      eqToHom (congrArg (fun w : Core (FunctorPullback I P) ↦ w.of.fst) h₁) ≫
        α.iso.hom.fst ≫
        eqToHom (congrArg (fun w : Core (FunctorPullback I P) ↦ w.of.fst) h₂) := by
  cases h₁; cases h₂; simp

private theorem functorPullback_core_conj_snd {A B X Y : FolkCat} {I : A ⟶ B} {P : X ⟶ Y}
    {u₁ u₂ v₁ v₂ : Core (FunctorPullback I P)} (h₁ : u₁ = u₂) (h₂ : v₁ = v₂)
    (α : u₂ ⟶ v₁) :
    (eqToHom h₁ ≫ α ≫ eqToHom h₂).iso.hom.snd =
      eqToHom (congrArg (fun w : Core (FunctorPullback I P) ↦ w.of.snd) h₁) ≫
        α.iso.hom.snd ≫
        eqToHom (congrArg (fun w : Core (FunctorPullback I P) ↦ w.of.snd) h₂) := by
  cases h₁; cases h₂; simp

private def pullbackCotensorPullbackObj {A B X Y : FolkCat} (I : A ⟶ B) (P : X ⟶ Y) :
    (eHomFunctor SSet.{0} FolkCat).PullbackObjObj I P := by
  let projFst : FunctorPullback I P ⥤ (A.Carrier ⥤ X.Carrier) :=
    { obj u := u.fst, map α := α.fst, map_id _ := rfl, map_comp _ _ := rfl }
  let projSnd : FunctorPullback I P ⥤ (B.Carrier ⥤ Y.Carrier) :=
    { obj u := u.snd, map α := α.snd, map_id _ := rfl, map_comp _ _ := rfl }
  let fst : nerve (Core (FunctorPullback I P)) ⟶ (A ⟶[SSet.{0}] X) := nerveMap projFst.core
  let snd : nerve (Core (FunctorPullback I P)) ⟶ (B ⟶[SSet.{0}] Y) := nerveMap projSnd.core
  have hcomm_sq : fst ≫ eHomWhiskerLeft SSet.{0} A P = snd ≫ eHomWhiskerRight SSet.{0} I Y := by
    rw [folk_eHomWhiskerLeft_eq, folk_eHomWhiskerRight_eq]
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
    refine CategoryTheory.Functor.ext (fun i ↦ congrArg Core.mk (σ.obj i).of.comm) (fun i j hij ↦ ?_)
    apply Core.hom_ext; apply NatTrans.ext; funext a
    conv_rhs => rw [core_conj_eqToHom_app]
    have h1 := (σ.map hij).iso.hom.comm a
    change P.map ((σ.map hij).iso.hom.fst.app a) = _
    have h2 := h1 =≫ eqToHom (Functor.congr_obj (σ.obj j).of.comm a).symm
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
    rw [Category.assoc] at h2
    exact h2
  let conePB : PullbackCone (eHomWhiskerLeft SSet.{0} A P) (eHomWhiskerRight SSet.{0} I Y) :=
    PullbackCone.mk fst snd hcomm_sq
  have hIsPB : IsPullback fst snd (eHomWhiskerLeft SSet.{0} A P) (eHomWhiskerRight SSet.{0} I Y) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' conePB fun s ↦ ?_)
    have hw (n : SimplexCategoryᵒᵖ) (z : s.pt.obj n) :
        (nerveMap ((CategoryTheory.Functor.whiskeringRight A.Carrier X.Carrier Y.Carrier).obj P).core).app n
            (s.fst.app n z) =
          (nerveMap ((CategoryTheory.Functor.whiskeringLeft A.Carrier B.Carrier Y.Carrier).obj I).core).app n
            (s.snd.app n z) := by
      have hc := ConcreteCategory.congr_hom (congr_app s.condition n) z
      have hL := ConcreteCategory.congr_hom (congr_app (folk_eHomWhiskerLeft_eq (A := A) P) n)
        (s.fst.app n z)
      have hR := ConcreteCategory.congr_hom (congr_app (folk_eHomWhiskerRight_eq (Y := Y) I) n)
        (s.snd.app n z)
      exact hL.symm.trans (hc.trans hR)
    let liftMap : s.pt ⟶ nerve (Core (FunctorPullback I P)) :=
      { app n := ↾fun z ↦
          { obj i := ⟨⟨((s.fst.app n z).obj i).of, ((s.snd.app n z).obj i).of,
              congrArg Core.of (Functor.congr_obj (hw n z) i)⟩⟩
            map {i j} hij :=
              ⟨{ hom :=
                  { fst := ((s.fst.app n z).map hij).iso.hom
                    snd := ((s.snd.app n z).map hij).iso.hom
                    comm a := by
                      have hm := Functor.congr_hom (hw n z) hij
                      let getApp {u v : Core (A.Carrier ⥤ Y.Carrier)} (α : u ⟶ v) :=
                        α.iso.hom.app a
                      have happ := congrArg getApp hm
                      have hconj := core_conj_eqToHom_app (Functor.congr_obj (hw n z) i)
                        (Functor.congr_obj (hw n z) j).symm
                        (((nerveMap ((CategoryTheory.Functor.whiskeringLeft A.Carrier B.Carrier Y.Carrier).obj I).core).app n
                          (s.snd.app n z)).map hij) a
                      dsimp only [getApp] at happ
                      rw [hconj] at happ
                      change P.map (((s.fst.app n z).map hij).iso.hom.app a) =
                        eqToHom _ ≫ ((s.snd.app n z).map hij).iso.hom.app (I.obj a) ≫ eqToHom _ at happ
                      change P.map (((s.fst.app n z).map hij).iso.hom.app a) ≫ _ = _
                      rw [happ]
                      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] }
                 inv :=
                  { fst := ((s.fst.app n z).map hij).iso.inv
                    snd := ((s.snd.app n z).map hij).iso.inv
                    comm a := by
                      have hIso : ((s.fst.app n z).map hij).iso.inv.app a ≫
                          ((s.fst.app n z).map hij).iso.hom.app a = 𝟙 _ :=
                        ((s.fst.app n z).map hij).iso.inv_hom_id_app a
                      have hIsoS : ((s.snd.app n z).map hij).iso.hom.app (I.obj a) ≫
                          ((s.snd.app n z).map hij).iso.inv.app (I.obj a) = 𝟙 _ :=
                        ((s.snd.app n z).map hij).iso.hom_inv_id_app (I.obj a)
                      have hm := Functor.congr_hom (hw n z) hij
                      let getApp {u v : Core (A.Carrier ⥤ Y.Carrier)} (α : u ⟶ v) :=
                        α.iso.hom.app a
                      have happ := congrArg getApp hm
                      have hconj := core_conj_eqToHom_app (Functor.congr_obj (hw n z) i)
                        (Functor.congr_obj (hw n z) j).symm
                        (((nerveMap ((CategoryTheory.Functor.whiskeringLeft A.Carrier B.Carrier Y.Carrier).obj I).core).app n
                          (s.snd.app n z)).map hij) a
                      dsimp only [getApp] at happ
                      rw [hconj] at happ
                      change P.map (((s.fst.app n z).map hij).iso.hom.app a) =
                        eqToHom _ ≫ ((s.snd.app n z).map hij).iso.hom.app (I.obj a) ≫ eqToHom _ at happ
                      have hfwd : P.map (((s.fst.app n z).map hij).iso.hom.app a) ≫
                          eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj (hw n z) j)) a) =
                          eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj (hw n z) i)) a) ≫
                            ((s.snd.app n z).map hij).iso.hom.app (I.obj a) := by
                        rw [happ]; simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
                      have h1 := P.map (((s.fst.app n z).map hij).iso.inv.app a) ≫= hfwd
                      rw [← Category.assoc, ← P.map_comp, hIso, P.map_id, Category.id_comp] at h1
                      have h2 := h1 =≫ ((s.snd.app n z).map hij).iso.inv.app (I.obj a)
                      simp only [Category.assoc, hIsoS] at h2
                      erw [Category.comp_id] at h2
                      exact h2.symm }
                 hom_inv_id := FunctorPullbackHom.ext ((s.fst.app n z).map hij).iso.hom_inv_id
                   ((s.snd.app n z).map hij).iso.hom_inv_id
                 inv_hom_id := FunctorPullbackHom.ext ((s.fst.app n z).map hij).iso.inv_hom_id
                   ((s.snd.app n z).map hij).iso.inv_hom_id }⟩
            map_id i := Core.hom_ext (FunctorPullbackHom.ext
              (congrArg (fun u ↦ u.iso.hom) ((s.fst.app n z).map_id i))
              (congrArg (fun u ↦ u.iso.hom) ((s.snd.app n z).map_id i)))
            map_comp hij hjk := Core.hom_ext (FunctorPullbackHom.ext
              (congrArg (fun u ↦ u.iso.hom) ((s.fst.app n z).map_comp hij hjk))
              (congrArg (fun u ↦ u.iso.hom) ((s.snd.app n z).map_comp hij hjk))) }
        naturality n m θ := by
          apply ConcreteCategory.hom_ext; intro z
          have h1 := ConcreteCategory.congr_hom (s.fst.naturality θ) z
          have h2 := ConcreteCategory.congr_hom (s.snd.naturality θ) z
          refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
          · apply congrArg Core.mk
            have mkEq : ∀ (u v : FunctorPullback I P), u.fst = v.fst → u.snd = v.snd → u = v := by
              rintro ⟨f₁, s₁, c₁⟩ ⟨f₂, s₂, c₂⟩ rfl rfl; rfl
            exact mkEq _ _ (congrArg Core.of (Functor.congr_obj h1 i))
              (congrArg Core.of (Functor.congr_obj h2 i))
          · apply Core.hom_ext; apply FunctorPullbackHom.ext
            · have hf1 := congrArg (fun u ↦ u.iso.hom) (Functor.congr_hom h1 hij)
              change ((s.fst.app m (s.pt.map θ z)).map hij).iso.hom =
                (eqToHom (Functor.congr_obj h1 i) ≫
                  ((s.fst.app n z).map ((SimplexCategory.Hom.toOrderHom θ.unop).monotone.functor.map hij)) ≫
                  eqToHom (Functor.congr_obj h1 j).symm).iso.hom at hf1
              rw [core_conj_iso_hom] at hf1
              conv_rhs => rw [functorPullback_core_conj_fst]
              exact hf1
            · have hf2 := congrArg (fun u ↦ u.iso.hom) (Functor.congr_hom h2 hij)
              change ((s.snd.app m (s.pt.map θ z)).map hij).iso.hom =
                (eqToHom (Functor.congr_obj h2 i) ≫
                  ((s.snd.app n z).map ((SimplexCategory.Hom.toOrderHom θ.unop).monotone.functor.map hij)) ≫
                  eqToHom (Functor.congr_obj h2 j).symm).iso.hom at hf2
              rw [core_conj_iso_hom] at hf2
              conv_rhs => rw [functorPullback_core_conj_snd]
              exact hf2 }
    refine ⟨liftMap, ?_, ?_, fun {m} hm1 hm2 ↦ ?_⟩
    · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro z
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; apply Core.hom_ext; rfl)
    · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro z
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; apply Core.hom_ext; rfl)
    · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro z
      have h1 := ConcreteCategory.congr_hom (congr_app hm1 n) z
      have h2 := ConcreteCategory.congr_hom (congr_app hm2 n) z
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
      · apply congrArg Core.mk
        have mkEq : ∀ (u v : FunctorPullback I P), u.fst = v.fst → u.snd = v.snd → u = v := by
          rintro ⟨f₁, s₁, c₁⟩ ⟨f₂, s₂, c₂⟩ rfl rfl; rfl
        exact mkEq _ _ (congrArg Core.of (Functor.congr_obj h1 i))
          (congrArg Core.of (Functor.congr_obj h2 i))
      · apply Core.hom_ext; apply FunctorPullbackHom.ext
        · have hf1 := congrArg (fun u ↦ u.iso.hom) (Functor.congr_hom h1 hij)
          change ((m.app n z).map hij).iso.hom.fst =
            (eqToHom (Functor.congr_obj h1 i) ≫ ((s.fst.app n z).map hij) ≫
              eqToHom (Functor.congr_obj h1 j).symm).iso.hom at hf1
          rw [core_conj_iso_hom] at hf1
          conv_rhs => rw [functorPullback_core_conj_fst]
          exact hf1
        · have hf2 := congrArg (fun u ↦ u.iso.hom) (Functor.congr_hom h2 hij)
          change ((m.app n z).map hij).iso.hom.snd =
            (eqToHom (Functor.congr_obj h2 i) ≫ ((s.snd.app n z).map hij) ≫
              eqToHom (Functor.congr_obj h2 j).symm).iso.hom at hf2
          rw [core_conj_iso_hom] at hf2
          conv_rhs => rw [functorPullback_core_conj_snd]
          exact hf2
  exact
    { pt := nerve (Core (FunctorPullback I P))
      fst := fst
      snd := snd
      isPullback := hIsPB
      π := nerveMap (pullbackCotensorMap I P).core
      π_fst := by
        change nerveMap (pullbackCotensorMap I P).core ≫ fst = eHomWhiskerRight SSet.{0} I X
        rw [folk_eHomWhiskerRight_eq]
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
        refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
          simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; apply Core.hom_ext; rfl)
      π_snd := by
        change nerveMap (pullbackCotensorMap I P).core ≫ snd = eHomWhiskerLeft SSet.{0} B P
        rw [folk_eHomWhiskerLeft_eq]
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
        refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
          simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; apply Core.hom_ext; rfl) }

/-- `FolkCat` with Rezk's `Core`-nerve enrichment is a simplicial model category
(HTT Definition A.3.1.5). -/
theorem folk_isSimplicialModelCategory : IsSimplicialModelCategory.{0} FolkCat := by
  let := kanQuillenModelCategory.{0}
  have := kanQuillen_isMonoidalModelCategory.{0}
  rw [← isEnrichedModelCategory_iff_isSimplicialModelCategory,
    isEnrichedModelCategory_iff_pullbackComparison]
  refine ⟨⟨folkEnrichedTensors⟩, ⟨folkEnrichedCotensors⟩, fun {A B X Y} I P PB hI hP ↦ ?_⟩
  let PB₀ := pullbackCotensorPullbackObj I P
  let ePt : PB₀.pt ≅ PB.pt :=
    PB₀.isPullback.isoPullback ≪≫ PB.isPullback.isoPullback.symm
  have hπ : PB₀.π ≫ ePt.hom = PB.π := by
    apply PB.isPullback.hom_ext
    · have hf : ePt.hom ≫ PB.fst = PB₀.fst := by
        dsimp only [ePt, Iso.trans_hom, Iso.symm_hom]
        rw [Category.assoc, IsPullback.isoPullback_inv_fst, IsPullback.isoPullback_hom_fst]
      rw [Category.assoc, hf, PB₀.π_fst, PB.π_fst]
    · have hs : ePt.hom ≫ PB.snd = PB₀.snd := by
        dsimp only [ePt, Iso.trans_hom, Iso.symm_hom]
        rw [Category.assoc, IsPullback.isoPullback_inv_snd, IsPullback.isoPullback_hom_snd]
      rw [Category.assoc, hs, PB₀.π_snd, PB.π_snd]
  let eArrow : CategoryTheory.Arrow.mk PB₀.π ≅ CategoryTheory.Arrow.mk PB.π :=
    CategoryTheory.Arrow.isoMk (Iso.refl _) ePt (by simpa using hπ.symm)
  have hI' : cofibrations FolkCat I := (cofibration_iff I).1 hI
  have hP' : fibrations FolkCat P := (fibration_iff P).1 hP
  refine ⟨?_, fun hw ↦ ?_⟩
  · have hfib₀ : Fibration PB₀.π :=
      nerveMap_isKanFibration (pullbackCotensorMap I P).core
        (coreMap_isIsofibration _ (pullbackCotensorMap_isFibration I P hI' hP'))
    exact (fibration_iff _).2 (((fibrations SSet.{0}).arrow_mk_iso_iff eArrow).1
      ((fibration_iff _).1 hfib₀))
  · have htriv₀ : trivialFibrations SSet.{0} PB₀.π := by
      rcases hw with hIw | hPw
      · exact nerveMap_isTrivialKanFibration (pullbackCotensorMap I P).core
          (coreMap_trivialFibration _ (pullbackCotensorMap_trivialFibration_of_trivCof I P
            ⟨hI', (weakEquivalence_iff I).1 hIw⟩ hP'))
      · exact nerveMap_isTrivialKanFibration (pullbackCotensorMap I P).core
          (coreMap_trivialFibration _ (pullbackCotensorMap_trivialFibration_of_trivFib I P
            hI' ⟨hP', (weakEquivalence_iff P).1 hPw⟩))
    exact ((trivialFibrations SSet.{0}).arrow_mk_iso_iff eArrow).1 htriv₀

end SimplicialModel

/-! ### Section 2: `FolkCat` is a combinatorial model category -/

section CombinatorialModel

private theorem nerveFunctor_isCardinalAccessible :
    have : Fact Cardinal.aleph0.{0}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
    nerveFunctor.{0, 0}.IsCardinalAccessible.{0} Cardinal.aleph0.{0} := by
  have : Fact Cardinal.aleph0.{0}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  constructor
  intro J _ _
  have : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{0}
  exact preservesColimitsOfShape_ordinaryNerve (J := J)

/-- `FolkCat` is locally finitely presentable (via the accessible reflective nerve embedding
`Cat ↪ SSet`). -/
theorem folk_isLocallyPresentable : IsLocallyPresentable.{0} FolkCat := by
  have : Fact Cardinal.aleph0.{0}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have : nerveFunctor.{0, 0}.IsCardinalAccessible.{0} Cardinal.aleph0.{0} :=
    nerveFunctor_isCardinalAccessible
  have : nerveFunctor.{0, 0}.Full := nerveFunctor.fullyfaithful.full
  have : nerveFunctor.{0, 0}.Faithful := nerveFunctor.fullyfaithful.faithful
  have : IsCardinalLocallyPresentable.{0} Cat.{0, 0} Cardinal.aleph0.{0} :=
    nerveAdjunction.{0}.isCardinalLocallyPresentable Cardinal.aleph0.{0}
  have : IsLocallyPresentable.{0} Cat.{0, 0} := ⟨⟨Cardinal.aleph0.{0}, inferInstance, inferInstance⟩⟩
  exact FolkCat.equivCat.symm.isLocallyPresentable

/-- Generating cofibration `I₀ : ∅ ⟶ •` detecting surjectivity on objects. -/
private def genCof0 : FolkCat.of (Discrete PEmpty.{1}) ⟶ FolkCat.of (Discrete PUnit.{1}) where
  obj x := PEmpty.elim x.as
  map {x} _ := PEmpty.elim x.as
  map_id x := PEmpty.elim x.as
  map_comp {x} _ _ _ _ := PEmpty.elim x.as

/-- Generating cofibration `I₁ : {0, 1} ⟶ [1]` detecting fullness. -/
private def genCof1 : FolkCat.of (Discrete Bool) ⟶ FolkCat.of (Fin 2) where
  obj b := if b.as then 1 else 0
  map {x y} f := eqToHom (by have h := Discrete.eq_of_hom f; rw [h])
  map_id _ := rfl
  map_comp _ _ := Subsingleton.elim _ _

/-- Generating cofibration `I₂ : (0 ⇉ 1) ⟶ [1]` detecting faithfulness. -/
private def genCof2 : FolkCat.of WalkingParallelPair ⟶ FolkCat.of (Fin 2) where
  obj x := WalkingParallelPair.casesOn x 0 1
  map {x y} f := match f with
    | WalkingParallelPairHom.id _ => 𝟙 _
    | WalkingParallelPairHom.left => homOfLE (by decide : (0 : Fin 2) ≤ 1)
    | WalkingParallelPairHom.right => homOfLE (by decide : (0 : Fin 2) ≤ 1)
  map_id _ := rfl
  map_comp _ _ := Subsingleton.elim _ _

private def genCofDom (k : Fin 3) : FolkCat :=
  if k = 0 then FolkCat.of (Discrete PEmpty.{1})
  else if k = 1 then FolkCat.of (Discrete Bool)
  else FolkCat.of WalkingParallelPair

private def genCofCod (k : Fin 3) : FolkCat :=
  if k = 0 then FolkCat.of (Discrete PUnit.{1})
  else if k = 1 then FolkCat.of (Fin 2)
  else FolkCat.of (Fin 2)

private def genCofHom (k : Fin 3) : genCofDom k ⟶ genCofCod k :=
  if h0 : k = 0 then
    eqToHom (by simp [genCofDom, h0]) ≫ genCof0 ≫ eqToHom (by simp [genCofCod, h0])
  else if h1 : k = 1 then
    eqToHom (by simp [genCofDom, h1]) ≫ genCof1 ≫ eqToHom (by simp [genCofCod, h1])
  else
    eqToHom (by simp [genCofDom, h0, h1]) ≫ genCof2 ≫ eqToHom (by simp [genCofCod, h0, h1])

private abbrev folkGeneratingCofibrations : MorphismProperty FolkCat :=
  MorphismProperty.ofHoms genCofHom

private abbrev folkGeneratingTrivialCofibrations : MorphismProperty FolkCat :=
  MorphismProperty.ofHoms (fun _ : PUnit.{1} ↦ walkingIsoSource)

private def arrowFunctor {Y : FolkCat} {y₁ y₂ : Y.Carrier} (u : y₁ ⟶ y₂) :
    FolkCat.of (Fin 2) ⟶ Y where
  obj i := if i = 0 then y₁ else y₂
  map {i j} hij :=
    if hi : i = 0 then
      if hj : j = 0 then eqToHom (by simp [hi, hj])
      else eqToHom (by simp [hi]) ≫ u ≫ eqToHom (by simp [hj])
    else
      if hj : j = 0 then False.elim (by
        have hle : i.val ≤ j.val := hij.le
        have hj0 : j.val = 0 := congrArg Fin.val hj
        have hi0 : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv)
        omega)
      else eqToHom (by simp [hi, hj])
  map_id i := by
    by_cases hi : i = 0 <;> simp [hi]
  map_comp {i j k} hij hjk := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hk : k = 0
    · simp [hi, hj, hk]
    · simp [hi, hj, hk]
    · exfalso
      have hle : j.val ≤ k.val := hjk.le
      have hk0 : k.val = 0 := congrArg Fin.val hk
      have hj0 : j.val ≠ 0 := fun hv ↦ hj (Fin.ext hv)
      omega
    · simp [hi, hj, hk]
    · exfalso
      have hle : i.val ≤ j.val := hij.le
      have hj0 : j.val = 0 := congrArg Fin.val hj
      have hi0 : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv)
      omega
    · exfalso
      have hle : i.val ≤ j.val := hij.le
      have hj0 : j.val = 0 := congrArg Fin.val hj
      have hi0 : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv)
      omega
    · exfalso
      have hle : j.val ≤ k.val := hjk.le
      have hk0 : k.val = 0 := congrArg Fin.val hk
      have hj0 : j.val ≠ 0 := fun hv ↦ hj (Fin.ext hv)
      omega
    · simp [hi, hj, hk]

private theorem folkGeneratingCofibrations_rlp :
    folkGeneratingCofibrations.rlp = trivialFibrations FolkCat := by
  ext X Y P
  rw [folkTrivialFibration_iff]
  constructor
  · intro hP
    have h0 : HasLiftingProperty genCof0 P := by
      have hk : HasLiftingProperty (genCofHom 0) P := hP _ ⟨0⟩
      simpa [genCofHom, genCofDom, genCofCod] using hk
    have h1 : HasLiftingProperty genCof1 P := by
      have hk : HasLiftingProperty (genCofHom 1) P := hP _ ⟨1⟩
      simpa [genCofHom, genCofDom, genCofCod] using hk
    have h2 : HasLiftingProperty genCof2 P := by
      have hk : HasLiftingProperty (genCofHom 2) P := hP _ ⟨2⟩
      simpa [genCofHom, genCofDom, genCofCod] using hk
    have hsurj : Function.Surjective P.obj := by
      intro y
      let f : FolkCat.of (Discrete PEmpty.{1}) ⟶ X :=
        { obj x := PEmpty.elim x.as
          map {x} _ := PEmpty.elim x.as
          map_id x := PEmpty.elim x.as
          map_comp {x} _ _ _ _ := PEmpty.elim x.as }
      let g : FolkCat.of (Discrete PUnit.{1}) ⟶ Y := (CategoryTheory.Functor.const _).obj y
      have sq : CommSq f genCof0 P g := ⟨CategoryTheory.Functor.ext
        (fun x ↦ PEmpty.elim x.as) (fun x _ _ ↦ PEmpty.elim x.as)⟩
      have : sq.HasLift := h0.sq_hasLift sq
      exact ⟨sq.lift.obj ⟨PUnit.unit⟩, Functor.congr_obj sq.fac_right ⟨PUnit.unit⟩⟩
    have hfull : P.Full := by
      constructor
      intro x₁ x₂ u
      let f : FolkCat.of (Discrete Bool) ⟶ X :=
        { obj b := if b.as then x₂ else x₁
          map {a b} h := eqToHom (by have heq := Discrete.eq_of_hom h; rw [heq])
          map_id _ := rfl
          map_comp {a b c} h₁ h₂ := by
            simp [eqToHom_trans] }
      let g : FolkCat.of (Fin 2) ⟶ Y := arrowFunctor u
      have sq : CommSq f genCof1 P g := ⟨CategoryTheory.Functor.ext
        (fun ⟨b⟩ ↦ by cases b <;> rfl)
        (fun ⟨a⟩ ⟨b⟩ h ↦ by
          have heq := Discrete.eq_of_hom h; cases heq; cases a <;> simp [f, g, arrowFunctor, genCof1])⟩
      have : sq.HasLift := h1.sq_hasLift sq
      have h0' : sq.lift.obj 0 = x₁ := Functor.congr_obj sq.fac_left ⟨false⟩
      have h1' : sq.lift.obj 1 = x₂ := Functor.congr_obj sq.fac_left ⟨true⟩
      refine ⟨eqToHom h0'.symm ≫ sq.lift.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
          eqToHom h1', ?_⟩
      rw [P.map_comp, P.map_comp, eqToHom_map, eqToHom_map]
      have hm : (sq.lift ⋙ P).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
          eqToHom (Functor.congr_obj sq.fac_right 0) ≫ g.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
            eqToHom (Functor.congr_obj sq.fac_right 1).symm :=
        Functor.congr_hom sq.fac_right (homOfLE (by decide : (0 : Fin 2) ≤ 1))
      change eqToHom _ ≫ (sq.lift ⋙ P).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom _ = u
      rw [hm]
      simp [g, arrowFunctor]
    have hfaith : P.Faithful := by
      constructor
      intro x₁ x₂ u₁ u₂ hu
      let f : FolkCat.of WalkingParallelPair ⟶ X :=
        { obj i := WalkingParallelPair.casesOn i x₁ x₂
          map {i j} h := match h with
            | WalkingParallelPairHom.id _ => 𝟙 _
            | WalkingParallelPairHom.left => u₁
            | WalkingParallelPairHom.right => u₂
          map_id _ := rfl
          map_comp {i j k} h₁ h₂ := by
            change WalkingParallelPairHom i j at h₁
            change WalkingParallelPairHom j k at h₂
            cases h₁ with
            | id _ =>
              cases h₂ with
              | id _ => exact (Category.id_comp _).symm
              | left => exact (Category.id_comp _).symm
              | right => exact (Category.id_comp _).symm
            | left =>
              cases h₂ with
              | id _ => exact (Category.comp_id _).symm
            | right =>
              cases h₂ with
              | id _ => exact (Category.comp_id _).symm }
      let g : FolkCat.of (Fin 2) ⟶ Y := arrowFunctor (P.map u₁)
      have sq : CommSq f genCof2 P g := ⟨CategoryTheory.Functor.ext
        (fun i ↦ by cases i <;> rfl)
        (fun i j h ↦ by
          change WalkingParallelPairHom i j at h
          cases h with
          | id i => cases i <;> simp [f, g, arrowFunctor, genCof2]
          | left => change P.map u₁ = eqToHom _ ≫ g.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom _
                    simp [g, arrowFunctor]
          | right => change P.map u₂ = eqToHom _ ≫ g.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom _
                     simp [g, arrowFunctor, hu])⟩
      have : sq.HasLift := h2.sq_hasLift sq
      have hf := Functor.congr_hom sq.fac_left WalkingParallelPairHom.left
      have ht := Functor.congr_hom sq.fac_left WalkingParallelPairHom.right
      have heq : eqToHom (Functor.congr_obj sq.fac_left WalkingParallelPair.zero) ≫ u₁ ≫
          eqToHom (Functor.congr_obj sq.fac_left WalkingParallelPair.one).symm =
          eqToHom (Functor.congr_obj sq.fac_left WalkingParallelPair.zero) ≫ u₂ ≫
          eqToHom (Functor.congr_obj sq.fac_left WalkingParallelPair.one).symm :=
        hf.symm.trans ht
      have h3 := eqToHom (Functor.congr_obj sq.fac_left WalkingParallelPair.zero).symm ≫= heq =≫
        eqToHom (Functor.congr_obj sq.fac_left WalkingParallelPair.one)
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id, Category.id_comp] using h3
    exact ⟨hsurj, ⟨Functor.FullyFaithful.ofFullyFaithful P⟩⟩
  · intro hP A B I hI
    obtain ⟨k⟩ := hI
    fin_cases k
    · have hk : HasLiftingProperty genCof0 P :=
        folk_lifting_cof_trivFib genCof0 P (fun x ↦ PEmpty.elim x.as)
          ((folkTrivialFibration_iff P).2 hP)
      simpa [genCofHom, genCofDom, genCofCod] using hk
    · have hk : HasLiftingProperty genCof1 P :=
        folk_lifting_cof_trivFib genCof1 P
          (fun ⟨a⟩ ⟨b⟩ h ↦ by cases a <;> cases b <;> simp_all [genCof1])
          ((folkTrivialFibration_iff P).2 hP)
      simpa [genCofHom, genCofDom, genCofCod] using hk
    · have hk : HasLiftingProperty genCof2 P :=
        folk_lifting_cof_trivFib genCof2 P
          (fun a b h ↦ by cases a <;> cases b <;> simp_all [genCof2])
          ((folkTrivialFibration_iff P).2 hP)
      simpa [genCofHom, genCofDom, genCofCod] using hk

private theorem folkGeneratingTrivialCofibrations_rlp :
    folkGeneratingTrivialCofibrations.rlp = fibrations FolkCat := by
  ext X Y P
  rw [folkFibrations_iff_rlp_walkingIso]
  constructor
  · intro hP; exact hP walkingIsoSource ⟨PUnit.unit⟩
  · intro hP A B J hJ; rcases hJ with ⟨⟨⟩⟩; exact hP

/-- `FolkCat` is a combinatorial model category (HTT Definition A.2.6.1). -/
theorem folk_isCombinatorialModelCategory : IsCombinatorialModelCategory.{0} FolkCat := by
  have : IsLocallyPresentable.{0} FolkCat := folk_isLocallyPresentable
  have : IsSmall.{0} folkGeneratingCofibrations := MorphismProperty.isSmall_ofHoms genCofHom
  have : IsSmall.{0} folkGeneratingTrivialCofibrations :=
    MorphismProperty.isSmall_ofHoms (fun _ : PUnit.{1} ↦ walkingIsoSource)
  exact IsCombinatorialModelCategory.of_rlp folkGeneratingCofibrations_rlp
    folkGeneratingTrivialCofibrations_rlp

end CombinatorialModel

/-! ### Section 3: The index `C_BF = BF` and the chunk `countableBC2` -/

section IndexAndChunkDefs

/-- The free group on countably many generators `ℕ`. -/
abbrev FreeNat : Type 0 := FreeGroup ℕ

private instance countable_freeNat : Countable FreeNat :=
  Function.Surjective.countable (f := FreeGroup.mk) (fun x ↦ Quot.exists_rep x)

/-- The unit-copower simplicial enrichment of the delooping `BF = SingleObj FreeNat`. -/
abbrev IndexBF : Type 0 := UnitCopower.Index SSet.{0} (SingleObj FreeNat)

/-- The small simplicial category `C = BF`, with discrete mapping spaces `∐_{g ∈ F} Δ⁰`. -/
abbrev C_BF : SmallSimplicialCategory.{0} := EnrichedCat.of SSet.{0} IndexBF

private def constNervePoint (S : Type 0) (s : S) : 𝟙_ SSet.{0} ⟶ nerve (Discrete S) where
  app _ := ↾fun _ ↦ (CategoryTheory.Functor.const _).obj ⟨s⟩
  naturality _ _ _ := rfl

/-- The unit copower `∐_{s : S} Δ⁰` is isomorphic to `nerve (Discrete S)`. -/
private def unitCopowerIsoNerveDiscrete (S : Type 0) :
    (UnitCopower.functor SSet.{0}).obj S ≅ nerve (Discrete S) where
  hom := Sigma.desc (constNervePoint S)
  inv :=
    { app n := ↾fun σ ↦ (Sigma.ι (fun _ : S ↦ 𝟙_ SSet.{0}) (σ.obj 0).as).app n PUnit.unit
      naturality n m θ := by
        apply ConcreteCategory.hom_ext; intro σ
        have hconst : (σ.obj ((SimplexCategory.Hom.toOrderHom θ.unop) 0)).as = (σ.obj 0).as :=
          (Discrete.eq_of_hom (σ.map (homOfLE (Fin.zero_le _)))).symm
        change (Sigma.ι (fun _ : S ↦ 𝟙_ SSet.{0})
          (σ.obj ((SimplexCategory.Hom.toOrderHom θ.unop) 0)).as).app m PUnit.unit =
          ((UnitCopower.functor SSet.{0}).obj S).map θ
            ((Sigma.ι (fun _ : S ↦ 𝟙_ SSet.{0}) (σ.obj 0).as).app n PUnit.unit)
        rw [hconst]
        exact ConcreteCategory.congr_hom
          ((Sigma.ι (fun _ : S ↦ 𝟙_ SSet.{0}) (σ.obj 0).as).naturality θ) PUnit.unit }
  hom_inv_id := by
    apply Sigma.hom_ext; intro s
    rw [← Category.assoc, Sigma.ι_comp_desc]
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    exact (ConcreteCategory.congr_hom (congr_app (Category.comp_id
      (Sigma.ι (fun _ : S ↦ 𝟙_ SSet.{0}) s)) n) (PUnit.unit : (𝟙_ SSet.{0}).obj n)).symm
  inv_hom_id := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
    have hfac : (Sigma.ι (fun _ : S ↦ 𝟙_ SSet.{0}) (σ.obj 0).as ≫
        Sigma.desc (constNervePoint S)).app n PUnit.unit =
        (CategoryTheory.Functor.const _).obj ⟨(σ.obj 0).as⟩ := by
      have h := Sigma.ι_comp_desc (constNervePoint S) (σ.obj 0).as
      exact ConcreteCategory.congr_hom (congr_app h n) (PUnit.unit : (𝟙_ SSet.{0}).obj n)
    change (Sigma.ι (fun _ : S ↦ 𝟙_ SSet.{0}) (σ.obj 0).as ≫
      Sigma.desc (constNervePoint S)).app n PUnit.unit = σ
    rw [hfac]
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · exact Discrete.ext (Discrete.eq_of_hom (σ.map (homOfLE (Fin.zero_le i))))
    · exact Subsingleton.elim _ _

/-- Every hom simplicial set of `C_BF` is a Kan complex (it is discrete, isomorphic to
`nerve (Discrete FreeNat)`). -/
instance C_BF_locallyKan (a b : C_BF) : (a ⟶[SSet.{0}] b).KanComplex := by
  let S : Type 0 := (show SingleObj FreeNat from a) ⟶ (show SingleObj FreeNat from b)
  let : Groupoid.{0} (Discrete S) :=
    { inv {x y} f := eqToHom (Discrete.ext (Discrete.eq_of_hom f).symm)
      inv_comp _ := Subsingleton.elim _ _
      comp_inv _ := Subsingleton.elim _ _ }
  let e : (a ⟶[SSet.{0}] b) ≅ nerve (Discrete S) := unitCopowerIsoNerveDiscrete S
  have hK : (nerve (Discrete S)).KanComplex := nerve_kanComplex (Discrete S)
  rw [kanComplex_iff_hornFilling] at hK ⊢
  intro n i f
  obtain ⟨g, hg⟩ := hK n i (f ≫ e.hom)
  refine ⟨g ≫ e.inv, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- The one-object groupoid `BC₂` with automorphism group `ℤ/2ℤ` (modeled on `Bool` with `xor`). -/
structure BC2 : Type 0 where
  star : PUnit

instance bc2Groupoid : Groupoid.{0} BC2 where
  Hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  id_comp a := Bool.false_xor a
  comp_id a := Bool.xor_false a
  assoc a b c := Bool.xor_assoc a b c
  inv a := a
  inv_comp a := Bool.xor_self a
  comp_inv a := Bool.xor_self a

/-- `BC₂` as an object of `FolkCat`. -/
@[expose] def folkBC2 : FolkCat := FolkCat.of BC2

/-- The full subcategory `W` of `FolkCat` consisting of countable groupoids equivalent to `BC₂`. -/
@[expose] def countableBC2 : ObjectProperty FolkCat :=
  fun X ↦ Countable X.Carrier ∧ Nonempty (X.Carrier ≌ BC2)

theorem countableBC2_folkBC2 : countableBC2 folkBC2 :=
  ⟨⟨fun _ ↦ 0, fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ ↦ rfl⟩, ⟨CategoryTheory.Equivalence.refl⟩⟩

section BC2Properties

variable {X : FolkCat}

/-- Every morphism in a category equivalent to `BC₂` is an isomorphism. -/
private theorem isIso_of_equiv_BC2 (hX : Nonempty (X.Carrier ≌ BC2)) {x y : X.Carrier}
    (f : x ⟶ y) : IsIso f := by
  obtain ⟨E⟩ := hX
  have : IsIso (E.functor.map f) := inferInstance
  exact isIso_of_reflects_iso f E.functor

/-- Every hom-set in a category equivalent to `BC₂` is in bijection with `Bool` (size 2). -/
private noncomputable def homEquivBool_of_equiv_BC2 (E : X.Carrier ≌ BC2) (x y : X.Carrier) :
    (x ⟶ y) ≃ Bool :=
  E.fullyFaithfulFunctor.homEquiv

private theorem nonempty_hom_of_equiv_BC2 (hX : Nonempty (X.Carrier ≌ BC2)) (x y : X.Carrier) :
    Nonempty (x ⟶ y) := by
  obtain ⟨E⟩ := hX
  exact ⟨(homEquivBool_of_equiv_BC2 E x y).symm false⟩

private theorem nonempty_iso_of_equiv_BC2 (hX : Nonempty (X.Carrier ≌ BC2)) (x y : X.Carrier) :
    Nonempty (x ≅ y) := by
  obtain ⟨f⟩ := nonempty_hom_of_equiv_BC2 hX x y
  have := isIso_of_equiv_BC2 hX f
  exact ⟨asIso f⟩

private theorem countable_iso_of_equiv_BC2 (hX : Nonempty (X.Carrier ≌ BC2)) (x y : X.Carrier) :
    Countable (x ≅ y) := by
  obtain ⟨E⟩ := hX
  have : Countable (x ⟶ y) :=
    Function.Injective.countable (homEquivBool_of_equiv_BC2 E x y).injective
  exact Function.Injective.countable (f := Iso.hom) (fun _ _ h ↦ Iso.ext h)

private theorem nonempty_carrier_of_equiv_BC2 (hX : Nonempty (X.Carrier ≌ BC2)) :
    Nonempty X.Carrier := by
  obtain ⟨E⟩ := hX
  exact ⟨E.inverse.obj ⟨PUnit.unit⟩⟩

/-- Existence and uniqueness of the non-identity automorphism `τ_x : x ⟶ x` in a `BC₂`-groupoid. -/
private theorem existsUnique_nonid_aut (hX : Nonempty (X.Carrier ≌ BC2)) (x : X.Carrier) :
    ∃! τ : x ⟶ x, τ ≠ 𝟙 x := by
  obtain ⟨E⟩ := hX
  let e := homEquivBool_of_equiv_BC2 E x x
  have hid : e (𝟙 x) = false := E.functor.map_id x
  refine ⟨e.symm true, fun h ↦ by
    have h' := congrArg e h
    rw [e.apply_symm_apply, hid] at h'
    exact Bool.noConfusion h', fun τ hτ ↦ ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  cases h : e τ
  · exfalso; exact hτ (e.injective (h.trans hid.symm))
  · rfl

/-- The canonical non-identity automorphism `τ_x : x ⟶ x` at an object of a `BC₂`-groupoid. -/
private def nonidAut (hX : Nonempty (X.Carrier ≌ BC2)) (x : X.Carrier) : x ⟶ x :=
  (existsUnique_nonid_aut hX x).choose

private theorem nonidAut_ne_id (hX : Nonempty (X.Carrier ≌ BC2)) (x : X.Carrier) :
    nonidAut hX x ≠ 𝟙 x :=
  (existsUnique_nonid_aut hX x).choose_spec.1

private theorem eq_id_or_nonidAut (hX : Nonempty (X.Carrier ≌ BC2)) {x : X.Carrier}
    (γ : x ⟶ x) : γ = 𝟙 x ∨ γ = nonidAut hX x := by
  by_cases h : γ = 𝟙 x
  · exact Or.inl h
  · exact Or.inr ((existsUnique_nonid_aut hX x).choose_spec.2 γ h)

private theorem nonidAut_central (hX : Nonempty (X.Carrier ≌ BC2)) {x y : X.Carrier}
    (u : x ⟶ y) : u ≫ nonidAut hX y = nonidAut hX x ≫ u := by
  rcases hX with ⟨E⟩
  apply E.functor.map_injective
  let bx : Bool := E.functor.map (nonidAut ⟨E⟩ x)
  let by_ : Bool := E.functor.map (nonidAut ⟨E⟩ y)
  have h1 : bx = true := by
    cases h : bx
    · exfalso
      exact nonidAut_ne_id ⟨E⟩ x (E.functor.map_injective (h.trans (E.functor.map_id x).symm))
    · rfl
  have h2 : by_ = true := by
    cases h : by_
    · exfalso
      exact nonidAut_ne_id ⟨E⟩ y (E.functor.map_injective (h.trans (E.functor.map_id y).symm))
    · rfl
  rw [E.functor.map_comp, E.functor.map_comp]
  change xor (E.functor.map u) by_ = xor bx (E.functor.map u)
  rw [h1, h2]
  exact Bool.xor_comm (E.functor.map u) true

private theorem nonidAut_preserved {Y : FolkCat} (hX : Nonempty (X.Carrier ≌ BC2))
    (hY : Nonempty (Y.Carrier ≌ BC2)) (F : X ⟶ Y) [F.Faithful] (x : X.Carrier) :
    F.map (nonidAut hX x) = nonidAut hY (F.obj x) := by
  have hne : F.map (nonidAut hX x) ≠ 𝟙 (F.obj x) := fun h ↦
    nonidAut_ne_id hX x (F.map_injective (h.trans (F.map_id x).symm))
  exact (existsUnique_nonid_aut hY (F.obj x)).choose_spec.2 _ hne

end BC2Properties

end IndexAndChunkDefs

/-! ### Section 4: `countableBC2` is a projective `C_BF`-chunk (HTT Definition A.3.4.9) -/

section DiagramChunk

open EnrichedChunk
open scoped EnrichedChunk
open CategoryTheory.Enriched.FunctorCategory

/-! #### Helper: building unit-graded `Leg`s in `SSet.{0}` -/

private theorem folk_eHomWhiskerLeft_app_simplex {A X Y : FolkCat} (P : X ⟶ Y)
    {n : SimplexCategoryᵒᵖ} (σ : (A ⟶[SSet.{0}] X).obj n) :
    (eHomWhiskerLeft SSet.{0} A P).app n σ =
      σ ⋙ ((CategoryTheory.Functor.whiskeringRight A.Carrier X.Carrier Y.Carrier).obj P).core := by
  have h := ConcreteCategory.congr_hom (congr_app (folk_eHomWhiskerLeft_eq (A := A) P) n) σ
  exact h

private theorem folk_eHomWhiskerRight_app_simplex {A B Y : FolkCat} (I : A ⟶ B)
    {n : SimplexCategoryᵒᵖ} (σ : (B ⟶[SSet.{0}] Y).obj n) :
    (eHomWhiskerRight SSet.{0} I Y).app n σ =
      σ ⋙ ((CategoryTheory.Functor.whiskeringLeft A.Carrier B.Carrier Y.Carrier).obj I).core := by
  have h := ConcreteCategory.congr_hom (congr_app (folk_eHomWhiskerRight_eq (Y := Y) I) n) σ
  exact h

/-- Build a unit-graded enriched natural transformation `Leg SSet.{0} F G` from ordinary
components satisfying the enriched whiskering naturality equation. -/
private def mkChunkLeg {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A]
    {J : Type} [SmallCategory J] {P : ObjectProperty A}
    (F G : EnrichedFunctor SSet.{0} (Families P J) A)
    (comp : ∀ D : Families P J, F.obj D ⟶ G.obj D)
    (hnat : ∀ D E : Families P J,
      F.map D E ≫ eHomWhiskerLeft SSet.{0} (F.obj D) (comp E) =
        G.map D E ≫ eHomWhiskerRight SSet.{0} (comp D) (G.obj E)) :
    Leg SSet.{0} F G where
  app D := eHomEquiv SSet.{0} (comp D)
  naturality D E := by
    erw [← cancel_epi (λ_ (D ⟶[SSet.{0}] E)).inv]
    simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
    erw [Category.assoc, Iso.inv_hom_id_assoc, rightUnitor_inv_comp_tensorHom_assoc,
      leftUnitor_inv_comp_tensorHom_assoc]
    exact hnat D E

private theorem mkChunkLeg_component {A : Type 1} [Category.{0} A]
    [EnrichedOrdinaryCategory SSet.{0} A] {J : Type} [SmallCategory J] {P : ObjectProperty A}
    (F G : EnrichedFunctor SSet.{0} (Families P J) A)
    (comp : ∀ D : Families P J, F.obj D ⟶ G.obj D)
    (hnat : ∀ D E : Families P J,
      F.map D E ≫ eHomWhiskerLeft SSet.{0} (F.obj D) (comp E) =
        G.map D E ≫ eHomWhiskerRight SSet.{0} (comp D) (G.obj E))
    (D : Families P J) :
    (mkChunkLeg F G comp hnat).component SSet.{0} D = comp D :=
  (eHomEquiv SSet.{0}).symm_apply_apply _

/-! #### Unified `FanMid` construction (HTT A.3.4.1(a)) -/

/-- Complementary object payload for the `FanMid` replacement of a fan `(X, Y, φ)`. -/
private structure FanExtra (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, X ⟶ Y i) : Type 0 where
  g : G
  x : X.Carrier
  y : ∀ i : Fin n, (Y i).Carrier
  α : ∀ i : Fin n, (φ i).obj x ≅ y i

/-- Objects of the `FanMid` replacement of a fan `(X, Y, φ)`. -/
private structure FanMid (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, X ⟶ Y i) : Type 0 where
  val : X.Carrier ⊕ FanExtra G X Y φ

private def FanMid.src {G : Type 0} {X : FolkCat} {n : ℕ}
    {Y : Fin n → FolkCat} {φ : ∀ i : Fin n, X ⟶ Y i}
    (u : FanMid G X Y φ) : X.Carrier :=
  Sum.elim id FanExtra.x u.val

private instance fanMidCatInst (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, X ⟶ Y i) :
    SmallCategory (FanMid G X Y φ) where
  Hom u v := u.src ⟶ v.src
  id u := 𝟙 u.src
  comp f g := f ≫ g

private theorem fanMid_eqToHom {G : Type 0} {X : FolkCat} {n : ℕ}
    {Y : Fin n → FolkCat} {φ : ∀ i : Fin n, X ⟶ Y i} {u v : FanMid G X Y φ} (h : u = v) :
    (eqToHom h : u ⟶ v) = (eqToHom (congrArg FanMid.src h) : u.src ⟶ v.src) := by
  subst h; rfl

private abbrev FanMidCat (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, X ⟶ Y i) : FolkCat :=
  FolkCat.of (FanMid G X Y φ)

private def fanMidLeft (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, X ⟶ Y i) :
    X ⟶ FanMidCat G X Y φ where
  obj x := ⟨Sum.inl x⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private def fanMidProj (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, X ⟶ Y i) :
    FanMidCat G X Y φ ⟶ X where
  obj u := u.src
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private def fanMidRightObj {G : Type 0} {X : FolkCat} {n : ℕ}
    {Y : Fin n → FolkCat} {φ : ∀ i : Fin n, X ⟶ Y i} (i : Fin n)
    (u : FanMid G X Y φ) : (Y i).Carrier :=
  Sum.elim (fun x ↦ (φ i).obj x) (fun e ↦ e.y i) u.val

private def fanMidIso {G : Type 0} {X : FolkCat} {n : ℕ}
    {Y : Fin n → FolkCat} {φ : ∀ i : Fin n, X ⟶ Y i} (i : Fin n)
    (u : FanMid G X Y φ) : (φ i).obj u.src ≅ fanMidRightObj i u :=
  match u with
  | ⟨Sum.inl x⟩ => Iso.refl ((φ i).obj x)
  | ⟨Sum.inr e⟩ => e.α i

private def fanMidRight (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, X ⟶ Y i) (i : Fin n) :
    FanMidCat G X Y φ ⟶ Y i where
  obj u := fanMidRightObj i u
  map {u v} f := (fanMidIso i u).inv ≫ (φ i).map f ≫ (fanMidIso i v).hom
  map_id u := by
    change (fanMidIso i u).inv ≫ (φ i).map (𝟙 u.src) ≫ (fanMidIso i u).hom = 𝟙 _
    simp
  map_comp {u v w} f g := by
    change (fanMidIso i u).inv ≫ (φ i).map (f ≫ g) ≫ (fanMidIso i w).hom = _
    simp [Category.assoc]

private theorem fanMid_factors (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, X ⟶ Y i) (i : Fin n) :
    fanMidLeft G X Y φ ≫ fanMidRight G X Y φ i = φ i := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (Iso.refl ((φ i).obj x)).inv ≫ (φ i).map f ≫ (Iso.refl ((φ i).obj y)).hom = (φ i).map f
  simp

private theorem fanMidLeft_isEquivalence (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, X ⟶ Y i) :
    (fanMidLeft G X Y φ).IsEquivalence := by
  let eqv : X.Carrier ≌ FanMid G X Y φ :=
    { functor := fanMidLeft G X Y φ
      inverse := fanMidProj G X Y φ
      unitIso := Iso.refl _
      counitIso := NatIso.ofComponents
        (fun u ↦ ⟨𝟙 u.src, 𝟙 u.src, Category.id_comp _, Category.id_comp _⟩)
        (fun {u v} f ↦
          let f' : u.src ⟶ v.src := f
          (Category.comp_id f').trans (Category.id_comp f').symm)
      functor_unitIso_comp _ := Category.id_comp _ }
  exact eqv.isEquivalence_functor

private theorem fanMidLeft_trivialCofibration (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, X ⟶ Y i) :
    trivialCofibrations FolkCat (fanMidLeft G X Y φ) :=
  ⟨fun _ _ h ↦ Sum.inl.inj (congrArg FanMid.val h), fanMidLeft_isEquivalence G X Y φ⟩

private theorem fanMidCat_countableBC2 (G : Type 0) [Countable G] (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, X ⟶ Y i)
    (hX : countableBC2 X) (hY : ∀ i, countableBC2 (Y i)) :
    countableBC2 (FanMidCat G X Y φ) := by
  have : Countable X.Carrier := hX.1
  have : ∀ i, Countable (Y i).Carrier := fun i ↦ (hY i).1
  have hCountExtra : Countable (FanExtra G X Y φ) := by
    let emb : FanExtra G X Y φ →
        Σ p : G × X.Carrier × (∀ i : Fin n, (Y i).Carrier),
          (∀ i : Fin n, (φ i).obj p.2.1 ≅ p.2.2 i) :=
      fun e ↦ ⟨(e.g, e.x, e.y), e.α⟩
    have hinj : Function.Injective emb := by
      rintro ⟨g₁, x₁, y₁, α₁⟩ ⟨g₂, x₂, y₂, α₂⟩ h
      have h1 : (g₁, x₁, y₁) = (g₂, x₂, y₂) := congrArg Sigma.fst h
      rcases Prod.mk.inj h1 with ⟨rfl, hxy⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      subst h2; rfl
    have : ∀ p : G × X.Carrier × (∀ i : Fin n, (Y i).Carrier),
        Countable (∀ i : Fin n, (φ i).obj p.2.1 ≅ p.2.2 i) := fun p ↦ by
      have : ∀ i, Countable ((φ i).obj p.2.1 ≅ p.2.2 i) :=
        fun i ↦ countable_iso_of_equiv_BC2 (hY i).2 _ _
      infer_instance
    exact Function.Injective.countable hinj
  have hCount : Countable (FanMid G X Y φ) :=
    Function.Injective.countable (f := FanMid.val) (fun ⟨a⟩ ⟨b⟩ h ↦ congrArg FanMid.mk h)
  obtain ⟨E⟩ := hX.2
  have := fanMidLeft_isEquivalence G X Y φ
  exact ⟨hCount, ⟨(fanMidLeft G X Y φ).asEquivalence.symm.trans E⟩⟩

private theorem fanMidRight_piLift_fibration (G : Type 0) (g₀ : G) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, X ⟶ Y i) :
    fibrations FolkCat (Pi.lift (fun i : Fin n ↦ fanMidRight G X Y φ i)) := by
  rw [folkFibrations_iff_rlp_walkingIso]
  constructor
  intro f g sq
  let x : FanMid G X Y φ := f.obj ⟨PUnit.unit⟩
  have hfac (i : Fin n) : f ≫ fanMidRight G X Y φ i = walkingIsoSource ≫ (g ≫ Pi.π Y i) := by
    have := sq.w =≫ Pi.π Y i
    simpa [Category.assoc] using this
  let gi (i : Fin n) : FolkCat.of WalkingIso ⟶ Y i := g ≫ Pi.π Y i
  let y (i : Fin n) : (Y i).Carrier := (gi i).obj .one
  let hx (i : Fin n) : (fanMidRight G X Y φ i).obj x = (gi i).obj .zero :=
    Functor.congr_obj (hfac i) ⟨PUnit.unit⟩
  let step (i : Fin n) : (gi i).obj .zero ≅ (gi i).obj .one :=
    (gi i).mapIso ⟨(PUnit.unit : (.zero : WalkingIso) ⟶ .one), PUnit.unit, rfl, rfl⟩
  let ψ (i : Fin n) : (fanMidRight G X Y φ i).obj x ≅ y i := eqToIso (hx i) ≪≫ step i
  let x' : FanMid G X Y φ :=
    ⟨Sum.inr ⟨g₀, x.src, y, fun i ↦ fanMidIso i x ≪≫ ψ i⟩⟩
  let lObj : WalkingIso → FanMid G X Y φ := fun b ↦
    match b with
    | .zero => x
    | .one => x'
  let l : FolkCat.of WalkingIso ⟶ FanMidCat G X Y φ :=
    { obj := lObj
      map {a b} _ :=
        (eqToHom (by cases a <;> cases b <;> rfl) :
          (lObj a).src ⟶ (lObj b).src)
      map_id a := by cases a <;> rfl
      map_comp {a b c} _ _ := by
        cases a <;> cases b <;> cases c <;> exact (Category.id_comp (𝟙 x.src)).symm }
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun ⟨⟨⟩⟩ ↦ rfl) (fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ ↦ by simp [l])
  · apply limit.hom_ext; rintro ⟨i⟩
    rw [Category.assoc, limit.lift_π]
    change l ≫ fanMidRight G X Y φ i = gi i
    refine CategoryTheory.Functor.ext (fun b ↦ ?_) (fun a b α ↦ ?_)
    · cases b
      · exact hx i
      · rfl
    · cases a <;> cases b
      · change (fanMidIso i x).inv ≫ (φ i).map (𝟙 x.src) ≫ (fanMidIso i x).hom =
          eqToHom (hx i) ≫ (gi i).map (𝟙 WalkingIso.zero) ≫ eqToHom (hx i).symm
        simp; rfl
      · change (fanMidIso i x).inv ≫ (φ i).map (𝟙 x.src) ≫
            (fanMidIso i x ≪≫ ψ i).hom =
          eqToHom (hx i) ≫ (gi i).map (PUnit.unit : (.zero : WalkingIso) ⟶ .one) ≫ eqToHom rfl
        simp [ψ, step]
      · change (fanMidIso i x ≪≫ ψ i).inv ≫ (φ i).map (𝟙 x.src) ≫
            (fanMidIso i x).hom =
          eqToHom rfl ≫ (gi i).map (PUnit.unit : (.one : WalkingIso) ⟶ .zero) ≫ eqToHom (hx i).symm
        simp [ψ, step]
      · change (fanMidIso i x').inv ≫ (φ i).map (𝟙 x'.src) ≫ (fanMidIso i x').hom =
          eqToHom rfl ≫ (gi i).map (𝟙 WalkingIso.one) ≫ eqToHom rfl
        simp; rfl

/-- Functorial action on `FanMidCat` induced by a strictly commuting fan morphism. -/
private def fanMidMapObj {G : Type 0} (μ : G → G) {X₁ X₂ : FolkCat} {n : ℕ}
    {Y₁ Y₂ : Fin n → FolkCat} {φ₁ : ∀ i, X₁ ⟶ Y₁ i} {φ₂ : ∀ i, X₂ ⟶ Y₂ i}
    (F_X : X₁ ⟶ X₂) (F_Y : ∀ i, Y₁ i ⟶ Y₂ i)
    (hcomm : ∀ i, F_X ⋙ φ₂ i = φ₁ i ⋙ F_Y i)
    (u : FanMid G X₁ Y₁ φ₁) : FanMid G X₂ Y₂ φ₂ :=
  match u with
  | ⟨Sum.inl x⟩ => ⟨Sum.inl (F_X.obj x)⟩
  | ⟨Sum.inr e⟩ => ⟨Sum.inr
      ⟨μ e.g, F_X.obj e.x, fun i ↦ (F_Y i).obj (e.y i),
        fun i ↦ eqToIso (Functor.congr_obj (hcomm i) e.x) ≪≫ (F_Y i).mapIso (e.α i)⟩⟩

private theorem fanMidMapObj_src {G : Type 0} (μ : G → G) {X₁ X₂ : FolkCat} {n : ℕ}
    {Y₁ Y₂ : Fin n → FolkCat} {φ₁ : ∀ i, X₁ ⟶ Y₁ i} {φ₂ : ∀ i, X₂ ⟶ Y₂ i}
    (F_X : X₁ ⟶ X₂) (F_Y : ∀ i, Y₁ i ⟶ Y₂ i)
    (hcomm : ∀ i, F_X ⋙ φ₂ i = φ₁ i ⋙ F_Y i) (u : FanMid G X₁ Y₁ φ₁) :
    (fanMidMapObj μ F_X F_Y hcomm u).src = F_X.obj u.src := by
  rcases u with ⟨x | e⟩ <;> rfl

private def fanMidMap {G : Type 0} (μ : G → G) {X₁ X₂ : FolkCat} {n : ℕ}
    {Y₁ Y₂ : Fin n → FolkCat} {φ₁ : ∀ i, X₁ ⟶ Y₁ i} {φ₂ : ∀ i, X₂ ⟶ Y₂ i}
    (F_X : X₁ ⟶ X₂) (F_Y : ∀ i, Y₁ i ⟶ Y₂ i)
    (hcomm : ∀ i, F_X ⋙ φ₂ i = φ₁ i ⋙ F_Y i) :
    FanMidCat G X₁ Y₁ φ₁ ⟶ FanMidCat G X₂ Y₂ φ₂ where
  obj := fanMidMapObj μ F_X F_Y hcomm
  map {u v} f :=
    let h : (fanMidMapObj μ F_X F_Y hcomm u).src ⟶ (fanMidMapObj μ F_X F_Y hcomm v).src :=
      eqToHom (fanMidMapObj_src μ F_X F_Y hcomm u) ≫ F_X.map f ≫
        eqToHom (fanMidMapObj_src μ F_X F_Y hcomm v).symm
    h
  map_id u := by
    change eqToHom (fanMidMapObj_src μ F_X F_Y hcomm u) ≫ F_X.map (𝟙 u.src) ≫
        eqToHom (fanMidMapObj_src μ F_X F_Y hcomm u).symm =
      𝟙 (fanMidMapObj μ F_X F_Y hcomm u).src
    simp
  map_comp {u v w} f g := by
    change eqToHom (fanMidMapObj_src μ F_X F_Y hcomm u) ≫ F_X.map (f ≫ g) ≫
        eqToHom (fanMidMapObj_src μ F_X F_Y hcomm w).symm =
      (eqToHom (fanMidMapObj_src μ F_X F_Y hcomm u) ≫ F_X.map f ≫
          eqToHom (fanMidMapObj_src μ F_X F_Y hcomm v).symm) ≫
        (eqToHom (fanMidMapObj_src μ F_X F_Y hcomm v) ≫ F_X.map g ≫
          eqToHom (fanMidMapObj_src μ F_X F_Y hcomm w).symm)
    simp [Category.assoc]

private theorem fanMidMap_id {G : Type 0} {X : FolkCat} {n : ℕ}
    {Y : Fin n → FolkCat} {φ : ∀ i, X ⟶ Y i} :
    fanMidMap (G := G) id (𝟙 X) (fun i ↦ 𝟙 (Y i)) (fun _ ↦ rfl) =
      𝟙 (FanMidCat G X Y φ) := by
  refine CategoryTheory.Functor.ext (fun u ↦ ?_) (fun u v f ↦ ?_)
  · rcases u with ⟨x | ⟨g, x, y, α⟩⟩
    · rfl
    · apply congrArg FanMid.mk; apply congrArg Sum.inr
      change FanExtra.mk g x y (fun i ↦ Iso.refl _ ≪≫ α i) = FanExtra.mk g x y α
      congr 1; funext i; apply Iso.ext; exact Category.id_comp _
  · rcases u with ⟨x₁ | e₁⟩ <;> rcases v with ⟨x₂ | e₂⟩ <;>
      · change 𝟙 _ ≫ f ≫ 𝟙 _ = 𝟙 _ ≫ f ≫ 𝟙 _
        rfl

private theorem fanMidMap_comp {G : Type 0} (μ₁ μ₂ : G → G) {X₁ X₂ X₃ : FolkCat} {n : ℕ}
    {Y₁ Y₂ Y₃ : Fin n → FolkCat}
    {φ₁ : ∀ i, X₁ ⟶ Y₁ i} {φ₂ : ∀ i, X₂ ⟶ Y₂ i} {φ₃ : ∀ i, X₃ ⟶ Y₃ i}
    (F₁ : X₁ ⟶ X₂) (G₁ : ∀ i, Y₁ i ⟶ Y₂ i) (h₁ : ∀ i, F₁ ⋙ φ₂ i = φ₁ i ⋙ G₁ i)
    (F₂ : X₂ ⟶ X₃) (G₂ : ∀ i, Y₂ i ⟶ Y₃ i) (h₂ : ∀ i, F₂ ⋙ φ₃ i = φ₂ i ⋙ G₂ i)
    (h₁₂ : ∀ i, (F₁ ≫ F₂) ⋙ φ₃ i = φ₁ i ⋙ (G₁ i ≫ G₂ i)) :
    fanMidMap (G := G) (μ₂ ∘ μ₁) (F₁ ≫ F₂) (fun i ↦ G₁ i ≫ G₂ i) h₁₂ =
      fanMidMap (G := G) μ₁ F₁ G₁ h₁ ≫ fanMidMap (G := G) μ₂ F₂ G₂ h₂ := by
  refine CategoryTheory.Functor.ext (fun u ↦ ?_) (fun u v f ↦ ?_)
  · rcases u with ⟨x | ⟨g, x, y, α⟩⟩
    · rfl
    · apply congrArg FanMid.mk; apply congrArg Sum.inr
      change FanExtra.mk (μ₂ (μ₁ g)) (F₂.obj (F₁.obj x)) (fun i ↦ (G₂ i).obj ((G₁ i).obj (y i))) _ =
        FanExtra.mk (μ₂ (μ₁ g)) (F₂.obj (F₁.obj x)) (fun i ↦ (G₂ i).obj ((G₁ i).obj (y i))) _
      congr 1; funext i; apply Iso.ext
      simp [eqToHom_map]; rfl
  · rcases u with ⟨x₁ | e₁⟩ <;> rcases v with ⟨x₂ | e₂⟩ <;>
      · change 𝟙 _ ≫ F₂.map (F₁.map f) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 _ ≫ F₂.map (𝟙 _ ≫ F₁.map f ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _
        simp

private theorem fanMidMap_left {G : Type 0} (μ : G → G) {X₁ X₂ : FolkCat} {n : ℕ}
    {Y₁ Y₂ : Fin n → FolkCat} {φ₁ : ∀ i, X₁ ⟶ Y₁ i} {φ₂ : ∀ i, X₂ ⟶ Y₂ i}
    (F_X : X₁ ⟶ X₂) (F_Y : ∀ i, Y₁ i ⟶ Y₂ i)
    (hcomm : ∀ i, F_X ⋙ φ₂ i = φ₁ i ⋙ F_Y i) :
    fanMidLeft G X₁ Y₁ φ₁ ≫ fanMidMap μ F_X F_Y hcomm = F_X ≫ fanMidLeft G X₂ Y₂ φ₂ := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ ?_)
  change 𝟙 _ ≫ F_X.map f ≫ 𝟙 _ = 𝟙 _ ≫ F_X.map f ≫ 𝟙 _
  rfl

private theorem fanMidMap_right {G : Type 0} (μ : G → G) {X₁ X₂ : FolkCat} {n : ℕ}
    {Y₁ Y₂ : Fin n → FolkCat} {φ₁ : ∀ i, X₁ ⟶ Y₁ i} {φ₂ : ∀ i, X₂ ⟶ Y₂ i}
    (F_X : X₁ ⟶ X₂) (F_Y : ∀ i, Y₁ i ⟶ Y₂ i)
    (hcomm : ∀ i, F_X ⋙ φ₂ i = φ₁ i ⋙ F_Y i) (i : Fin n) :
    fanMidMap μ F_X F_Y hcomm ≫ fanMidRight G X₂ Y₂ φ₂ i =
      fanMidRight G X₁ Y₁ φ₁ i ≫ F_Y i := by
  refine CategoryTheory.Functor.ext (fun u ↦ ?_) (fun u v f ↦ ?_)
  · rcases u with ⟨x | e⟩
    · exact Functor.congr_obj (hcomm i) x
    · rfl
  · rcases u with ⟨x | e⟩
    · rcases v with ⟨y | e'⟩
      · have hhom := Functor.congr_hom (hcomm i) f
        change 𝟙 _ ≫ (φ₂ i).map (𝟙 _ ≫ F_X.map f ≫ 𝟙 _) ≫ 𝟙 _ =
          eqToHom _ ≫ (F_Y i).map (𝟙 _ ≫ (φ₁ i).map f ≫ 𝟙 _) ≫ eqToHom _
        simpa using hhom
      · have hhom := Functor.congr_hom (hcomm i) f
        change 𝟙 _ ≫ (φ₂ i).map (𝟙 _ ≫ F_X.map f ≫ 𝟙 _) ≫
            (eqToHom (Functor.congr_obj (hcomm i) e'.x) ≫ (F_Y i).map (e'.α i).hom) =
          eqToHom (Functor.congr_obj (hcomm i) x) ≫
            (F_Y i).map (𝟙 _ ≫ (φ₁ i).map f ≫ (e'.α i).hom) ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id, Functor.map_comp, ← Category.assoc]
        change (φ₂ i).map (F_X.map f) =
          eqToHom _ ≫ (F_Y i).map ((φ₁ i).map f) ≫ eqToHom _ at hhom
        rw [hhom]; simp
    · rcases v with ⟨y | e'⟩
      · have hhom := Functor.congr_hom (hcomm i) f
        change ((F_Y i).map (e.α i).inv ≫ eqToHom (Functor.congr_obj (hcomm i) e.x).symm) ≫
            (φ₂ i).map (𝟙 _ ≫ F_X.map f ≫ 𝟙 _) ≫ 𝟙 _ =
          𝟙 _ ≫ (F_Y i).map ((e.α i).inv ≫ (φ₁ i).map f ≫ 𝟙 _) ≫
            eqToHom (Functor.congr_obj (hcomm i) y).symm
        simp only [Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
        change (φ₂ i).map (F_X.map f) =
          eqToHom _ ≫ (F_Y i).map ((φ₁ i).map f) ≫ eqToHom _ at hhom
        rw [hhom]; simp
      · have hhom := Functor.congr_hom (hcomm i) f
        change ((F_Y i).map (e.α i).inv ≫ eqToHom (Functor.congr_obj (hcomm i) e.x).symm) ≫
            (φ₂ i).map (𝟙 _ ≫ F_X.map f ≫ 𝟙 _) ≫
            (eqToHom (Functor.congr_obj (hcomm i) e'.x) ≫ (F_Y i).map (e'.α i).hom) =
          𝟙 _ ≫ (F_Y i).map ((e.α i).inv ≫ (φ₁ i).map f ≫ (e'.α i).hom) ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
        change (φ₂ i).map (F_X.map f) =
          eqToHom _ ≫ (F_Y i).map ((φ₁ i).map f) ≫ eqToHom _ at hhom
        rw [hhom]; simp

/-- Natural isomorphism between two `fanMidMap`s induced by a natural iso on the apex `η_X`. -/
private def fanMidNatIso {G : Type 0} (μ : G → G) {X₁ X₂ : FolkCat} {n : ℕ}
    {Y₁ Y₂ : Fin n → FolkCat} {φ₁ : ∀ i, X₁ ⟶ Y₁ i} {φ₂ : ∀ i, X₂ ⟶ Y₂ i}
    {F_X F'_X : X₁ ⟶ X₂} {F_Y F'_Y : ∀ i, Y₁ i ⟶ Y₂ i}
    (hcomm : ∀ i, F_X ⋙ φ₂ i = φ₁ i ⋙ F_Y i)
    (hcomm' : ∀ i, F'_X ⋙ φ₂ i = φ₁ i ⋙ F'_Y i)
    (η_X : @Iso (X₁.Carrier ⥤ X₂.Carrier) _ F_X F'_X) :
    @Iso (FanMid G X₁ Y₁ φ₁ ⥤ FanMid G X₂ Y₂ φ₂) _
      (fanMidMap (G := G) μ F_X F_Y hcomm) (fanMidMap (G := G) μ F'_X F'_Y hcomm') :=
  NatIso.ofComponents
    (fun u ↦
      let h : (fanMidMapObj μ F_X F_Y hcomm u).src ⟶ (fanMidMapObj μ F'_X F'_Y hcomm' u).src :=
        eqToHom (fanMidMapObj_src μ F_X F_Y hcomm u) ≫ η_X.hom.app u.src ≫
          eqToHom (fanMidMapObj_src μ F'_X F'_Y hcomm' u).symm
      let h' : (fanMidMapObj μ F'_X F'_Y hcomm' u).src ⟶ (fanMidMapObj μ F_X F_Y hcomm u).src :=
        eqToHom (fanMidMapObj_src μ F'_X F'_Y hcomm' u) ≫ η_X.inv.app u.src ≫
          eqToHom (fanMidMapObj_src μ F_X F_Y hcomm u).symm
      ⟨h, h',
        by change h ≫ h' = 𝟙 (fanMidMapObj μ F_X F_Y hcomm u).src; simp [h, h', Category.assoc],
        by change h' ≫ h = 𝟙 (fanMidMapObj μ F'_X F'_Y hcomm' u).src; simp [h, h', Category.assoc]⟩)
    (fun {u v} f ↦ by
      rcases u with ⟨x₁ | e₁⟩ <;> rcases v with ⟨x₂ | e₂⟩ <;>
        · change (𝟙 _ ≫ F_X.map f ≫ 𝟙 _) ≫ (𝟙 _ ≫ η_X.hom.app _ ≫ 𝟙 _) =
            (𝟙 _ ≫ η_X.hom.app _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ F'_X.map f ≫ 𝟙 _)
          simp)

private theorem fanMidNatIso_hcomp_eq {G : Type 0} {X₁ X₂ X₃ : FolkCat} {n : ℕ}
    {Y₁ Y₂ Y₃ : Fin n → FolkCat}
    {φ₁ : ∀ i, X₁ ⟶ Y₁ i} {φ₂ : ∀ i, X₂ ⟶ Y₂ i} {φ₃ : ∀ i, X₃ ⟶ Y₃ i}
    {F₁ F₁' : X₁ ⟶ X₂} {G₁ G₁' : ∀ i, Y₁ i ⟶ Y₂ i}
    {F₂ F₂' : X₂ ⟶ X₃} {G₂ G₂' : ∀ i, Y₂ i ⟶ Y₃ i}
    {F₁₂ F₁₂' : X₁ ⟶ X₃} {G₁₂ G₁₂' : ∀ i, Y₁ i ⟶ Y₃ i}
    (h₁ : ∀ i, F₁ ⋙ φ₂ i = φ₁ i ⋙ G₁ i) (h₁' : ∀ i, F₁' ⋙ φ₂ i = φ₁ i ⋙ G₁' i)
    (h₂ : ∀ i, F₂ ⋙ φ₃ i = φ₂ i ⋙ G₂ i) (h₂' : ∀ i, F₂' ⋙ φ₃ i = φ₂ i ⋙ G₂' i)
    (h₁₂ : ∀ i, F₁₂ ⋙ φ₃ i = φ₁ i ⋙ G₁₂ i) (h₁₂' : ∀ i, F₁₂' ⋙ φ₃ i = φ₁ i ⋙ G₁₂' i)
    (η₁ : @Iso (X₁.Carrier ⥤ X₂.Carrier) _ F₁ F₁')
    (η₂ : @Iso (X₂.Carrier ⥤ X₃.Carrier) _ F₂ F₂')
    (η₁₂ : @Iso (X₁.Carrier ⥤ X₃.Carrier) _ F₁₂ F₁₂')
    (u : FanMid G X₁ Y₁ φ₁)
    (hF : F₁₂ = F₁ ≫ F₂) (hF' : F₁₂' = F₁' ≫ F₂')
    (hG : G₁₂ = fun i ↦ G₁ i ≫ G₂ i) (hG' : G₁₂' = fun i ↦ G₁' i ≫ G₂' i)
    (hη : η₁₂.hom.app u.src =
      eqToHom (Functor.congr_obj hF u.src) ≫ (NatIso.hcomp η₁ η₂).hom.app u.src ≫
        eqToHom (Functor.congr_obj hF' u.src).symm)
    {hEq : (⟨fanMidMap (G := G) id F₁₂ G₁₂ h₁₂⟩ :
        Core (FanMid G X₁ Y₁ φ₁ ⥤ FanMid G X₃ Y₃ φ₃)) =
      ⟨fanMidMap (G := G) id F₁ G₁ h₁ ⋙ fanMidMap (G := G) id F₂ G₂ h₂⟩}
    {hEq' : (⟨fanMidMap (G := G) id F₁₂' G₁₂' h₁₂'⟩ :
        Core (FanMid G X₁ Y₁ φ₁ ⥤ FanMid G X₃ Y₃ φ₃)) =
      ⟨fanMidMap (G := G) id F₁' G₁' h₁' ⋙ fanMidMap (G := G) id F₂' G₂' h₂'⟩} :
    (fanMidNatIso (G := G) id h₁₂ h₁₂' η₁₂).hom.app u =
      eqToHom (congrArg (fun a : Core (FanMid G X₁ Y₁ φ₁ ⥤ FanMid G X₃ Y₃ φ₃) ↦ a.of.obj u) hEq) ≫
        (NatIso.hcomp (fanMidNatIso (G := G) id h₁ h₁' η₁)
          (fanMidNatIso (G := G) id h₂ h₂' η₂)).hom.app u ≫
        eqToHom (congrArg (fun a : Core (FanMid G X₁ Y₁ φ₁ ⥤ FanMid G X₃ Y₃ φ₃) ↦ a.of.obj u) hEq').symm := by
  subst hF; subst hF'; subst hG; subst hG'
  rw [fanMid_eqToHom, fanMid_eqToHom]
  have hL : (fanMidNatIso (G := G) id h₁₂ h₁₂' η₁₂).hom.app u =
      eqToHom (fanMidMapObj_src id (F₁ ≫ F₂) (fun i ↦ G₁ i ≫ G₂ i) h₁₂ u) ≫
        η₁₂.hom.app u.src ≫
        eqToHom (fanMidMapObj_src id (F₁' ≫ F₂') (fun i ↦ G₁' i ≫ G₂' i) h₁₂' u).symm := rfl
  have hR : (NatIso.hcomp (fanMidNatIso (G := G) id h₁ h₁' η₁)
        (fanMidNatIso (G := G) id h₂ h₂' η₂)).hom.app u =
      (eqToHom (fanMidMapObj_src id F₂ G₂ h₂ (fanMidMapObj id F₁ G₁ h₁ u)) ≫
        η₂.hom.app (fanMidMapObj id F₁ G₁ h₁ u).src ≫
        eqToHom (fanMidMapObj_src id F₂' G₂' h₂' (fanMidMapObj id F₁ G₁ h₁ u)).symm) ≫
      (eqToHom (fanMidMapObj_src id F₂' G₂' h₂' (fanMidMapObj id F₁ G₁ h₁ u)) ≫
        F₂'.map (eqToHom (fanMidMapObj_src id F₁ G₁ h₁ u) ≫ η₁.hom.app u.src ≫
          eqToHom (fanMidMapObj_src id F₁' G₁' h₁' u).symm) ≫
        eqToHom (fanMidMapObj_src id F₂' G₂' h₂' (fanMidMapObj id F₁' G₁' h₁' u)).symm) :=
    NatTrans.hcomp_app _ _ u
  have hη' : η₁₂.hom.app u.src = (NatTrans.hcomp η₁.hom η₂.hom).app u.src := by
    simpa using hη
  rw [hL, hR, hη', NatTrans.hcomp_app]
  rcases u with ⟨x | e⟩ <;>
    · dsimp [FanMid.src, fanMidMapObj, fanMidMap]
      change _ = (𝟙 _ ≫ _ ≫ 𝟙 _ : _ ⟶ _)
      simp

private theorem fanMidNatIso_whiskerRight {G : Type 0} (μ : G → G) {X₁ X₂ : FolkCat} {n : ℕ}
    {Y₁ Y₂ : Fin n → FolkCat} {φ₁ : ∀ i, X₁ ⟶ Y₁ i} {φ₂ : ∀ i, X₂ ⟶ Y₂ i}
    {F_X F'_X : X₁ ⟶ X₂} {F_Y F'_Y : ∀ i, Y₁ i ⟶ Y₂ i}
    (hcomm : ∀ i, F_X ⋙ φ₂ i = φ₁ i ⋙ F_Y i)
    (hcomm' : ∀ i, F'_X ⋙ φ₂ i = φ₁ i ⋙ F'_Y i)
    (η_X : @Iso (X₁.Carrier ⥤ X₂.Carrier) _ F_X F'_X)
    (η_Y : ∀ i, @Iso ((Y₁ i).Carrier ⥤ (Y₂ i).Carrier) _ (F_Y i) (F'_Y i))
    (hη : ∀ i (x : X₁.Carrier),
      (φ₂ i).map (η_X.hom.app x) =
        eqToHom (Functor.congr_obj (hcomm i) x) ≫ (η_Y i).hom.app ((φ₁ i).obj x) ≫
          eqToHom (Functor.congr_obj (hcomm' i) x).symm)
    (i : Fin n) (u : FanMid G X₁ Y₁ φ₁) :
    (fanMidRight G X₂ Y₂ φ₂ i).map ((fanMidNatIso μ hcomm hcomm' η_X).hom.app u) =
      eqToHom (Functor.congr_obj (fanMidMap_right μ F_X F_Y hcomm i) u) ≫
        (η_Y i).hom.app ((fanMidRight G X₁ Y₁ φ₁ i).obj u) ≫
        eqToHom (Functor.congr_obj (fanMidMap_right μ F'_X F'_Y hcomm' i) u).symm := by
  rcases u with ⟨x | e⟩
  · change 𝟙 _ ≫ (φ₂ i).map (𝟙 _ ≫ η_X.hom.app x ≫ 𝟙 _) ≫ 𝟙 _ =
      eqToHom _ ≫ (η_Y i).hom.app ((φ₁ i).obj x) ≫ eqToHom _
    simpa using hη i x
  · change ((F_Y i).map (e.α i).inv ≫ eqToHom (Functor.congr_obj (hcomm i) e.x).symm) ≫
        (φ₂ i).map (𝟙 _ ≫ η_X.hom.app e.x ≫ 𝟙 _) ≫
        (eqToHom (Functor.congr_obj (hcomm' i) e.x) ≫ (F'_Y i).map (e.α i).hom) =
      𝟙 _ ≫ (η_Y i).hom.app (e.y i) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rw [hη i e.x]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← (η_Y i).hom.naturality (e.α i).hom, ← Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-! #### Unified `CofanMid` construction (HTT A.3.4.1(b)) -/

private structure CofanMid (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, Y i ⟶ X) : Type 0 where
  val : (Σ i : Fin n, (Y i).Carrier) ⊕ (G × X.Carrier)

private def CofanMid.tgt {G : Type 0} {X : FolkCat} {n : ℕ}
    {Y : Fin n → FolkCat} {φ : ∀ i : Fin n, Y i ⟶ X}
    (u : CofanMid G X Y φ) : X.Carrier :=
  Sum.elim (fun p ↦ (φ p.1).obj p.2) Prod.snd u.val

private instance cofanMidCatInst (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, Y i ⟶ X) :
    SmallCategory (CofanMid G X Y φ) where
  Hom u v := u.tgt ⟶ v.tgt
  id u := 𝟙 u.tgt
  comp f g := f ≫ g

private theorem cofanMid_eqToHom {G : Type 0} {X : FolkCat} {n : ℕ}
    {Y : Fin n → FolkCat} {φ : ∀ i : Fin n, Y i ⟶ X} {u v : CofanMid G X Y φ} (h : u = v) :
    (eqToHom h : u ⟶ v) = (eqToHom (congrArg CofanMid.tgt h) : u.tgt ⟶ v.tgt) := by
  subst h; rfl

private abbrev CofanMidCat (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, Y i ⟶ X) : FolkCat :=
  FolkCat.of (CofanMid G X Y φ)

private def cofanMidLeft (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, Y i ⟶ X) (i : Fin n) :
    Y i ⟶ CofanMidCat G X Y φ where
  obj y := ⟨Sum.inl ⟨i, y⟩⟩
  map f := (φ i).map f
  map_id y := (φ i).map_id y
  map_comp f g := (φ i).map_comp f g

private def cofanMidRight (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, Y i ⟶ X) :
    CofanMidCat G X Y φ ⟶ X where
  obj u := u.tgt
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem cofanMid_factors (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, Y i ⟶ X) (i : Fin n) :
    cofanMidLeft G X Y φ i ≫ cofanMidRight G X Y φ = φ i := rfl

private theorem cofanMidRight_trivialFibration (G : Type 0) (g₀ : G) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, Y i ⟶ X) :
    trivialFibrations FolkCat (cofanMidRight G X Y φ) := by
  rw [folkTrivialFibration_iff]
  refine ⟨fun x ↦ ⟨⟨Sum.inr (g₀, x)⟩, rfl⟩, ⟨{
    preimage f := f
    map_preimage _ := rfl
    preimage_map _ := rfl }⟩⟩

private theorem cofanMidCat_countableBC2 (G : Type 0) (g₀ : G) [Countable G] (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, Y i ⟶ X)
    (hX : countableBC2 X) (hY : ∀ i, countableBC2 (Y i)) :
    countableBC2 (CofanMidCat G X Y φ) := by
  have : Countable X.Carrier := hX.1
  have : ∀ i, Countable (Y i).Carrier := fun i ↦ (hY i).1
  have hCount : Countable (CofanMid G X Y φ) :=
    Function.Injective.countable (f := CofanMid.val) (fun ⟨a⟩ ⟨b⟩ h ↦ congrArg CofanMid.mk h)
  obtain ⟨E⟩ := hX.2
  have htf := cofanMidRight_trivialFibration G g₀ X Y φ
  have : (cofanMidRight G X Y φ).IsEquivalence := htf.2
  exact ⟨hCount, ⟨(cofanMidRight G X Y φ).asEquivalence.trans E⟩⟩

private theorem cofanMidLeft_sigmaDesc_cofibration (G : Type 0) (X : FolkCat) {n : ℕ}
    (Y : Fin n → FolkCat) (φ : ∀ i : Fin n, Y i ⟶ X) :
    cofibrations FolkCat (Sigma.desc (fun i : Fin n ↦ cofanMidLeft G X Y φ i)) := by
  rw [← trivialFibrations_llp (C := FolkCat)]
  intro U V Q hQ
  rw [folkTrivialFibration_iff] at hQ
  obtain ⟨hsurj, ⟨Q_ff⟩⟩ := hQ
  constructor
  intro f g sq
  let lObj (u : CofanMid G X Y φ) : U.Carrier :=
    Sum.elim (fun p ↦ (Sigma.ι Y p.1 ≫ f).obj p.2)
      (fun p ↦ (hsurj (g.obj ⟨Sum.inr p⟩)).choose) u.val
  have hlQ (u : CofanMid G X Y φ) : Q.obj (lObj u) = g.obj u := by
    rcases u with ⟨⟨i, y⟩ | p⟩
    · have hwi : (Sigma.ι Y i ≫ f) ≫ Q = cofanMidLeft G X Y φ i ≫ g := by
        have := Sigma.ι Y i ≫= sq.w
        simpa [Category.assoc] using this
      exact Functor.congr_obj hwi y
    · exact (hsurj (g.obj ⟨Sum.inr p⟩)).choose_spec
  let l : CofanMidCat G X Y φ ⟶ U :=
    { obj := lObj
      map {a b} α := Q_ff.preimage (eqToHom (hlQ a) ≫ g.map α ≫ eqToHom (hlQ b).symm)
      map_id a := Q_ff.map_injective (by simp)
      map_comp {a b c} α β := Q_ff.map_injective (by simp [Category.assoc]) }
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply Sigma.hom_ext; intro i
    rw [← Category.assoc, Sigma.ι_comp_desc]
    have hwi : (Sigma.ι Y i ≫ f) ≫ Q = cofanMidLeft G X Y φ i ≫ g := by
      have := Sigma.ι Y i ≫= sq.w
      simpa [Category.assoc] using this
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun y₁ y₂ α ↦ ?_)
    apply Q_ff.map_injective
    have h1 := Q_ff.map_preimage (eqToHom (hlQ ⟨Sum.inl ⟨i, y₁⟩⟩) ≫
      g.map ((cofanMidLeft G X Y φ i).map α) ≫ eqToHom (hlQ ⟨Sum.inl ⟨i, y₂⟩⟩).symm)
    have h2 := Functor.congr_hom hwi α
    change Q.map (Q_ff.preimage _) = Q.map (eqToHom rfl ≫ (Sigma.ι Y i ≫ f).map α ≫ eqToHom rfl)
    rw [h1]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change eqToHom (Functor.congr_obj hwi y₁) ≫
      (cofanMidLeft G X Y φ i ≫ g).map α ≫ eqToHom (Functor.congr_obj hwi y₂).symm =
      ((Sigma.ι Y i ≫ f) ≫ Q).map α
    rw [h2]
  · refine CategoryTheory.Functor.ext hlQ (fun a b α ↦ ?_)
    change Q.map (Q_ff.preimage _) = eqToHom (hlQ a) ≫ g.map α ≫ eqToHom (hlQ b).symm
    exact Q_ff.map_preimage _

/-- Functorial action on `CofanMidCat` induced by a strictly commuting cofan morphism. -/
private def cofanMidMapObj {G : Type 0} (μ : G → G) {X₁ X₂ : FolkCat} {n : ℕ}
    {Y₁ Y₂ : Fin n → FolkCat} {φ₁ : ∀ i, Y₁ i ⟶ X₁} {φ₂ : ∀ i, Y₂ i ⟶ X₂}
    (F_X : X₁ ⟶ X₂) (F_Y : ∀ i, Y₁ i ⟶ Y₂ i)
    (u : CofanMid G X₁ Y₁ φ₁) : CofanMid G X₂ Y₂ φ₂ :=
  ⟨Sum.elim (fun p ↦ Sum.inl ⟨p.1, (F_Y p.1).obj p.2⟩)
    (fun p ↦ Sum.inr (μ p.1, F_X.obj p.2)) u.val⟩

private theorem cofanMidMapObj_tgt {G : Type 0} (μ : G → G) {X₁ X₂ : FolkCat} {n : ℕ}
    {Y₁ Y₂ : Fin n → FolkCat} {φ₁ : ∀ i, Y₁ i ⟶ X₁} {φ₂ : ∀ i, Y₂ i ⟶ X₂}
    (F_X : X₁ ⟶ X₂) (F_Y : ∀ i, Y₁ i ⟶ Y₂ i)
    (hcomm : ∀ i, F_Y i ⋙ φ₂ i = φ₁ i ⋙ F_X) (u : CofanMid G X₁ Y₁ φ₁) :
    (cofanMidMapObj (φ₂ := φ₂) μ F_X F_Y u).tgt = F_X.obj u.tgt := by
  rcases u with ⟨⟨i, y⟩ | ⟨g, x⟩⟩
  · exact Functor.congr_obj (hcomm i) y
  · rfl

private def cofanMidMap {G : Type 0} (μ : G → G) {X₁ X₂ : FolkCat} {n : ℕ}
    {Y₁ Y₂ : Fin n → FolkCat} {φ₁ : ∀ i, Y₁ i ⟶ X₁} {φ₂ : ∀ i, Y₂ i ⟶ X₂}
    (F_X : X₁ ⟶ X₂) (F_Y : ∀ i, Y₁ i ⟶ Y₂ i)
    (hcomm : ∀ i, F_Y i ⋙ φ₂ i = φ₁ i ⋙ F_X) :
    CofanMidCat G X₁ Y₁ φ₁ ⟶ CofanMidCat G X₂ Y₂ φ₂ where
  obj := cofanMidMapObj (φ₂ := φ₂) μ F_X F_Y
  map {u v} f :=
    let h : (cofanMidMapObj (φ₂ := φ₂) μ F_X F_Y u).tgt ⟶
        (cofanMidMapObj (φ₂ := φ₂) μ F_X F_Y v).tgt :=
      eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm u) ≫ F_X.map f ≫
        eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm v).symm
    h
  map_id u := by
    change eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm u) ≫ F_X.map (𝟙 u.tgt) ≫
        eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm u).symm =
      𝟙 (cofanMidMapObj (φ₂ := φ₂) μ F_X F_Y u).tgt
    simp
  map_comp {u v w} f g := by
    change eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm u) ≫ F_X.map (f ≫ g) ≫
        eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm w).symm =
      (eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm u) ≫ F_X.map f ≫
          eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm v).symm) ≫
        (eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm v) ≫ F_X.map g ≫
          eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm w).symm)
    simp [Category.assoc]

private theorem cofanMidMap_id {G : Type 0} {X : FolkCat} {n : ℕ}
    {Y : Fin n → FolkCat} {φ : ∀ i, Y i ⟶ X} :
    cofanMidMap (G := G) id (𝟙 X) (fun i ↦ 𝟙 (Y i)) (fun _ ↦ rfl) =
      𝟙 (CofanMidCat G X Y φ) := by
  refine CategoryTheory.Functor.ext (fun u ↦ ?_) (fun u v f ↦ ?_)
  · rcases u with ⟨⟨i, y⟩ | ⟨g, x⟩⟩ <;> rfl
  · rcases u with ⟨⟨i₁, y₁⟩ | ⟨g₁, x₁⟩⟩ <;> rcases v with ⟨⟨i₂, y₂⟩ | ⟨g₂, x₂⟩⟩ <;>
      · change 𝟙 _ ≫ f ≫ 𝟙 _ = 𝟙 _ ≫ f ≫ 𝟙 _
        rfl

private theorem cofanMidMap_comp {G : Type 0} (μ₁ μ₂ : G → G) {X₁ X₂ X₃ : FolkCat} {n : ℕ}
    {Y₁ Y₂ Y₃ : Fin n → FolkCat}
    {φ₁ : ∀ i, Y₁ i ⟶ X₁} {φ₂ : ∀ i, Y₂ i ⟶ X₂} {φ₃ : ∀ i, Y₃ i ⟶ X₃}
    (F₁ : X₁ ⟶ X₂) (G₁ : ∀ i, Y₁ i ⟶ Y₂ i) (h₁ : ∀ i, G₁ i ⋙ φ₂ i = φ₁ i ⋙ F₁)
    (F₂ : X₂ ⟶ X₃) (G₂ : ∀ i, Y₂ i ⟶ Y₃ i) (h₂ : ∀ i, G₂ i ⋙ φ₃ i = φ₂ i ⋙ F₂)
    (h₁₂ : ∀ i, (G₁ i ≫ G₂ i) ⋙ φ₃ i = φ₁ i ⋙ (F₁ ≫ F₂)) :
    cofanMidMap (G := G) (μ₂ ∘ μ₁) (F₁ ≫ F₂) (fun i ↦ G₁ i ≫ G₂ i) h₁₂ =
      cofanMidMap (G := G) μ₁ F₁ G₁ h₁ ≫ cofanMidMap (G := G) μ₂ F₂ G₂ h₂ := by
  refine CategoryTheory.Functor.ext (fun u ↦ ?_) (fun u v f ↦ ?_)
  · rcases u with ⟨⟨i, y⟩ | ⟨g, x⟩⟩ <;> rfl
  · rcases u with ⟨⟨i₁, y₁⟩ | ⟨g₁, x₁⟩⟩ <;> rcases v with ⟨⟨i₂, y₂⟩ | ⟨g₂, x₂⟩⟩ <;>
      · change eqToHom (cofanMidMapObj_tgt (μ₂ ∘ μ₁) (F₁ ≫ F₂) (fun i ↦ G₁ i ≫ G₂ i) h₁₂ _) ≫
            F₂.map (F₁.map f) ≫
            eqToHom (cofanMidMapObj_tgt (μ₂ ∘ μ₁) (F₁ ≫ F₂) (fun i ↦ G₁ i ≫ G₂ i) h₁₂ _).symm =
          𝟙 _ ≫ (eqToHom (cofanMidMapObj_tgt μ₂ F₂ G₂ h₂ _) ≫
            F₂.map (eqToHom (cofanMidMapObj_tgt μ₁ F₁ G₁ h₁ _) ≫ F₁.map f ≫
              eqToHom (cofanMidMapObj_tgt μ₁ F₁ G₁ h₁ _).symm) ≫
            eqToHom (cofanMidMapObj_tgt μ₂ F₂ G₂ h₂ _).symm) ≫ 𝟙 _
        simp [eqToHom_map, Category.assoc]

private theorem cofanMidMap_left {G : Type 0} (μ : G → G) {X₁ X₂ : FolkCat} {n : ℕ}
    {Y₁ Y₂ : Fin n → FolkCat} {φ₁ : ∀ i, Y₁ i ⟶ X₁} {φ₂ : ∀ i, Y₂ i ⟶ X₂}
    (F_X : X₁ ⟶ X₂) (F_Y : ∀ i, Y₁ i ⟶ Y₂ i)
    (hcomm : ∀ i, F_Y i ⋙ φ₂ i = φ₁ i ⋙ F_X) (i : Fin n) :
    cofanMidLeft G X₁ Y₁ φ₁ i ≫ cofanMidMap μ F_X F_Y hcomm =
      F_Y i ≫ cofanMidLeft G X₂ Y₂ φ₂ i := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun y₁ y₂ f ↦ ?_)
  have hhom := Functor.congr_hom (hcomm i) f
  change (eqToHom _ : _ ⟶ _) ≫ F_X.map ((φ₁ i).map f) ≫ eqToHom _ =
    𝟙 _ ≫ (φ₂ i).map ((F_Y i).map f) ≫ 𝟙 _
  simpa using hhom.symm

private theorem cofanMidMap_right {G : Type 0} (μ : G → G) {X₁ X₂ : FolkCat} {n : ℕ}
    {Y₁ Y₂ : Fin n → FolkCat} {φ₁ : ∀ i, Y₁ i ⟶ X₁} {φ₂ : ∀ i, Y₂ i ⟶ X₂}
    (F_X : X₁ ⟶ X₂) (F_Y : ∀ i, Y₁ i ⟶ Y₂ i)
    (hcomm : ∀ i, F_Y i ⋙ φ₂ i = φ₁ i ⋙ F_X) :
    cofanMidMap μ F_X F_Y hcomm ≫ cofanMidRight G X₂ Y₂ φ₂ =
      cofanMidRight G X₁ Y₁ φ₁ ≫ F_X := by
  refine CategoryTheory.Functor.ext (cofanMidMapObj_tgt μ F_X F_Y hcomm) (fun u v f ↦ ?_)
  rfl

private def cofanMidNatIso {G : Type 0} (μ : G → G) {X₁ X₂ : FolkCat} {n : ℕ}
    {Y₁ Y₂ : Fin n → FolkCat} {φ₁ : ∀ i, Y₁ i ⟶ X₁} {φ₂ : ∀ i, Y₂ i ⟶ X₂}
    {F_X F'_X : X₁ ⟶ X₂} {F_Y F'_Y : ∀ i, Y₁ i ⟶ Y₂ i}
    (hcomm : ∀ i, F_Y i ⋙ φ₂ i = φ₁ i ⋙ F_X)
    (hcomm' : ∀ i, F'_Y i ⋙ φ₂ i = φ₁ i ⋙ F'_X)
    (η_X : @Iso (X₁.Carrier ⥤ X₂.Carrier) _ F_X F'_X) :
    @Iso (CofanMid G X₁ Y₁ φ₁ ⥤ CofanMid G X₂ Y₂ φ₂) _
      (cofanMidMap (G := G) μ F_X F_Y hcomm) (cofanMidMap (G := G) μ F'_X F'_Y hcomm') :=
  NatIso.ofComponents
    (fun u ↦
      let h : (cofanMidMapObj (φ₂ := φ₂) μ F_X F_Y u).tgt ⟶
          (cofanMidMapObj (φ₂ := φ₂) μ F'_X F'_Y u).tgt :=
        eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm u) ≫ η_X.hom.app u.tgt ≫
          eqToHom (cofanMidMapObj_tgt μ F'_X F'_Y hcomm' u).symm
      let h' : (cofanMidMapObj (φ₂ := φ₂) μ F'_X F'_Y u).tgt ⟶
          (cofanMidMapObj (φ₂ := φ₂) μ F_X F_Y u).tgt :=
        eqToHom (cofanMidMapObj_tgt μ F'_X F'_Y hcomm' u) ≫ η_X.inv.app u.tgt ≫
          eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm u).symm
      ⟨h, h',
        by change h ≫ h' = 𝟙 (cofanMidMapObj (φ₂ := φ₂) μ F_X F_Y u).tgt; simp [h, h', Category.assoc],
        by change h' ≫ h = 𝟙 (cofanMidMapObj (φ₂ := φ₂) μ F'_X F'_Y u).tgt; simp [h, h', Category.assoc]⟩)
    (fun {u v} f ↦ by
      change (eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm u) ≫ F_X.map f ≫
          eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm v).symm) ≫
          (eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm v) ≫ η_X.hom.app v.tgt ≫
            eqToHom (cofanMidMapObj_tgt μ F'_X F'_Y hcomm' v).symm) =
        (eqToHom (cofanMidMapObj_tgt μ F_X F_Y hcomm u) ≫ η_X.hom.app u.tgt ≫
          eqToHom (cofanMidMapObj_tgt μ F'_X F'_Y hcomm' u).symm) ≫
          (eqToHom (cofanMidMapObj_tgt μ F'_X F'_Y hcomm' u) ≫ F'_X.map f ≫
            eqToHom (cofanMidMapObj_tgt μ F'_X F'_Y hcomm' v).symm)
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (F_X.map f), η_X.hom.naturality f, Category.assoc])

/-- Helper extracting natural-transformation components from a morphism equality in
`Core (A ⥤ B)`. -/
private theorem core_hom_eq_app {A B : Type 0} [SmallCategory A] [SmallCategory B]
    {F G : Core (A ⥤ B)} {α β : F ⟶ G} (h : α = β) (x : A) :
    α.iso.hom.app x = β.iso.hom.app x :=
  congrArg (fun γ : F ⟶ G ↦ γ.iso.hom.app x) h

private theorem cofanMidNatIso_hcomp_eq {G : Type 0} {X₁ X₂ X₃ : FolkCat} {n : ℕ}
    {Y₁ Y₂ Y₃ : Fin n → FolkCat}
    {φ₁ : ∀ i, Y₁ i ⟶ X₁} {φ₂ : ∀ i, Y₂ i ⟶ X₂} {φ₃ : ∀ i, Y₃ i ⟶ X₃}
    {F₁ F₁' : X₁ ⟶ X₂} {G₁ G₁' : ∀ i, Y₁ i ⟶ Y₂ i}
    {F₂ F₂' : X₂ ⟶ X₃} {G₂ G₂' : ∀ i, Y₂ i ⟶ Y₃ i}
    {F₁₂ F₁₂' : X₁ ⟶ X₃} {G₁₂ G₁₂' : ∀ i, Y₁ i ⟶ Y₃ i}
    (h₁ : ∀ i, G₁ i ⋙ φ₂ i = φ₁ i ⋙ F₁) (h₁' : ∀ i, G₁' i ⋙ φ₂ i = φ₁ i ⋙ F₁')
    (h₂ : ∀ i, G₂ i ⋙ φ₃ i = φ₂ i ⋙ F₂) (h₂' : ∀ i, G₂' i ⋙ φ₃ i = φ₂ i ⋙ F₂')
    (h₁₂ : ∀ i, G₁₂ i ⋙ φ₃ i = φ₁ i ⋙ F₁₂) (h₁₂' : ∀ i, G₁₂' i ⋙ φ₃ i = φ₁ i ⋙ F₁₂')
    (η₁ : @Iso (X₁.Carrier ⥤ X₂.Carrier) _ F₁ F₁')
    (η₂ : @Iso (X₂.Carrier ⥤ X₃.Carrier) _ F₂ F₂')
    (η₁₂ : @Iso (X₁.Carrier ⥤ X₃.Carrier) _ F₁₂ F₁₂')
    (u : CofanMid G X₁ Y₁ φ₁)
    (hF : F₁₂ = F₁ ≫ F₂) (hF' : F₁₂' = F₁' ≫ F₂')
    (hG : G₁₂ = fun i ↦ G₁ i ≫ G₂ i) (hG' : G₁₂' = fun i ↦ G₁' i ≫ G₂' i)
    (hη : η₁₂.hom.app u.tgt =
      eqToHom (Functor.congr_obj hF u.tgt) ≫ (NatIso.hcomp η₁ η₂).hom.app u.tgt ≫
        eqToHom (Functor.congr_obj hF' u.tgt).symm)
    {hEq : (⟨cofanMidMap (G := G) id F₁₂ G₁₂ h₁₂⟩ :
        Core (CofanMid G X₁ Y₁ φ₁ ⥤ CofanMid G X₃ Y₃ φ₃)) =
      ⟨cofanMidMap (G := G) id F₁ G₁ h₁ ⋙ cofanMidMap (G := G) id F₂ G₂ h₂⟩}
    {hEq' : (⟨cofanMidMap (G := G) id F₁₂' G₁₂' h₁₂'⟩ :
        Core (CofanMid G X₁ Y₁ φ₁ ⥤ CofanMid G X₃ Y₃ φ₃)) =
      ⟨cofanMidMap (G := G) id F₁' G₁' h₁' ⋙ cofanMidMap (G := G) id F₂' G₂' h₂'⟩} :
    (cofanMidNatIso (G := G) id h₁₂ h₁₂' η₁₂).hom.app u =
      eqToHom (congrArg (fun a : Core (CofanMid G X₁ Y₁ φ₁ ⥤ CofanMid G X₃ Y₃ φ₃) ↦ a.of.obj u) hEq) ≫
        (NatIso.hcomp (cofanMidNatIso (G := G) id h₁ h₁' η₁)
          (cofanMidNatIso (G := G) id h₂ h₂' η₂)).hom.app u ≫
        eqToHom (congrArg (fun a : Core (CofanMid G X₁ Y₁ φ₁ ⥤ CofanMid G X₃ Y₃ φ₃) ↦ a.of.obj u) hEq').symm := by
  subst hF; subst hF'; subst hG; subst hG'
  rw [cofanMid_eqToHom, cofanMid_eqToHom]
  have hL : (cofanMidNatIso (G := G) id h₁₂ h₁₂' η₁₂).hom.app u =
      eqToHom (cofanMidMapObj_tgt id (F₁ ≫ F₂) (fun i ↦ G₁ i ≫ G₂ i) h₁₂ u) ≫
        η₁₂.hom.app u.tgt ≫
        eqToHom (cofanMidMapObj_tgt id (F₁' ≫ F₂') (fun i ↦ G₁' i ≫ G₂' i) h₁₂' u).symm := rfl
  have hR : (NatIso.hcomp (cofanMidNatIso (G := G) id h₁ h₁' η₁)
        (cofanMidNatIso (G := G) id h₂ h₂' η₂)).hom.app u =
      (eqToHom (cofanMidMapObj_tgt id F₂ G₂ h₂ (cofanMidMapObj id F₁ G₁ u)) ≫
        η₂.hom.app (cofanMidMapObj id F₁ G₁ u).tgt ≫
        eqToHom (cofanMidMapObj_tgt id F₂' G₂' h₂' (cofanMidMapObj id F₁ G₁ u)).symm) ≫
      (eqToHom (cofanMidMapObj_tgt id F₂' G₂' h₂' (cofanMidMapObj id F₁ G₁ u)) ≫
        F₂'.map (eqToHom (cofanMidMapObj_tgt id F₁ G₁ h₁ u) ≫ η₁.hom.app u.tgt ≫
          eqToHom (cofanMidMapObj_tgt id F₁' G₁' h₁' u).symm) ≫
        eqToHom (cofanMidMapObj_tgt id F₂' G₂' h₂' (cofanMidMapObj id F₁' G₁' u)).symm) :=
    NatTrans.hcomp_app _ _ u
  have hη' : η₁₂.hom.app u.tgt = (NatTrans.hcomp η₁.hom η₂.hom).app u.tgt := by
    simpa using hη
  have hnat2 : η₂.hom.app (F₁.obj u.tgt) =
      eqToHom (congrArg F₂.obj (cofanMidMapObj_tgt id F₁ G₁ h₁ u).symm) ≫
        η₂.hom.app (cofanMidMapObj id F₁ G₁ u).tgt ≫
        eqToHom (congrArg F₂'.obj (cofanMidMapObj_tgt id F₁ G₁ h₁ u)) := by
    have hn := η₂.hom.naturality (eqToHom (cofanMidMapObj_tgt id F₁ G₁ h₁ u))
    rw [eqToHom_map, eqToHom_map] at hn
    calc η₂.hom.app (F₁.obj u.tgt)
        = eqToHom (congrArg F₂.obj (cofanMidMapObj_tgt id F₁ G₁ h₁ u).symm) ≫
            (eqToHom (congrArg F₂.obj (cofanMidMapObj_tgt id F₁ G₁ h₁ u)) ≫
              η₂.hom.app (F₁.obj u.tgt)) := by simp
      _ = eqToHom (congrArg F₂.obj (cofanMidMapObj_tgt id F₁ G₁ h₁ u).symm) ≫
            η₂.hom.app (cofanMidMapObj id F₁ G₁ u).tgt ≫
            eqToHom (congrArg F₂'.obj (cofanMidMapObj_tgt id F₁ G₁ h₁ u)) := by
          rw [hn]
  change (cofanMidNatIso (G := G) id h₁₂ h₁₂' η₁₂).hom.app u =
    ((eqToHom (congrArg CofanMid.tgt (congrArg (fun a : Core (CofanMid G X₁ Y₁ φ₁ ⥤ CofanMid G X₃ Y₃ φ₃) ↦ a.of.obj u) hEq)) : _ ⟶ _) ≫
      (NatIso.hcomp (cofanMidNatIso (G := G) id h₁ h₁' η₁)
        (cofanMidNatIso (G := G) id h₂ h₂' η₂)).hom.app u ≫
      (eqToHom (congrArg CofanMid.tgt (congrArg (fun a : Core (CofanMid G X₁ Y₁ φ₁ ⥤ CofanMid G X₃ Y₃ φ₃) ↦ a.of.obj u) hEq').symm) : _ ⟶ _) :
      (cofanMidMapObj id (F₁ ≫ F₂) (fun i ↦ G₁ i ≫ G₂ i) u).tgt ⟶
      (cofanMidMapObj id (F₁' ≫ F₂') (fun i ↦ G₁' i ≫ G₂' i) u).tgt)
  rw [hL, hR, hη', NatTrans.hcomp_app, hnat2]
  simp [Category.assoc, eqToHom_map]

private theorem cofanMidNatIso_whisker_equiv_eq {G : Type 0} (μ : G → G) {X₁ X₂ : FolkCat} {n : ℕ}
    {Y₁ Y₂ : Fin n → FolkCat}
    {φ₁ : ∀ i, Y₁ i ⟶ X₁} {φ₂ : ∀ i, Y₂ i ⟶ X₂}
    {F F' : X₁ ⟶ X₂} {H H' : ∀ i, Y₁ i ⟶ Y₂ i}
    (aX₁ : X₁ ⟶ X₁) (aY₁ : ∀ i, Y₁ i ⟶ Y₁ i)
    (aX₂ : X₂ ⟶ X₂) (aY₂ : ∀ i, Y₂ i ⟶ Y₂ i)
    (h₁ : ∀ i, H i ⋙ φ₂ i = φ₁ i ⋙ F) (h₁' : ∀ i, H' i ⋙ φ₂ i = φ₁ i ⋙ F')
    (ha₁ : ∀ i, aY₁ i ⋙ φ₁ i = φ₁ i ⋙ aX₁) (ha₂ : ∀ i, aY₂ i ⋙ φ₂ i = φ₂ i ⋙ aX₂)
    (η : @Iso (X₁.Carrier ⥤ X₂.Carrier) _ F F')
    (u : CofanMid G X₁ Y₁ φ₁)
    (hF : F ≫ aX₂ = aX₁ ≫ F) (hF' : F' ≫ aX₂ = aX₁ ≫ F')
    (hη : aX₂.map (η.hom.app u.tgt) =
      eqToHom (Functor.congr_obj hF u.tgt) ≫ η.hom.app (aX₁.obj u.tgt) ≫
        eqToHom (Functor.congr_obj hF' u.tgt).symm)
    {hEq : (⟨cofanMidMap (G := G) id F H h₁ ⋙ cofanMidMap (G := G) μ aX₂ aY₂ ha₂⟩ :
        Core (CofanMid G X₁ Y₁ φ₁ ⥤ CofanMid G X₂ Y₂ φ₂)) =
      ⟨cofanMidMap (G := G) μ aX₁ aY₁ ha₁ ⋙ cofanMidMap (G := G) id F H h₁⟩}
    {hEq' : (⟨cofanMidMap (G := G) id F' H' h₁' ⋙ cofanMidMap (G := G) μ aX₂ aY₂ ha₂⟩ :
        Core (CofanMid G X₁ Y₁ φ₁ ⥤ CofanMid G X₂ Y₂ φ₂)) =
      ⟨cofanMidMap (G := G) μ aX₁ aY₁ ha₁ ⋙ cofanMidMap (G := G) id F' H' h₁'⟩} :
    (cofanMidMap (G := G) μ aX₂ aY₂ ha₂).map ((cofanMidNatIso (G := G) id h₁ h₁' η).hom.app u) =
      eqToHom (congrArg (fun a : Core (CofanMid G X₁ Y₁ φ₁ ⥤ CofanMid G X₂ Y₂ φ₂) ↦ a.of.obj u) hEq) ≫
        (cofanMidNatIso (G := G) id h₁ h₁' η).hom.app ((cofanMidMap (G := G) μ aX₁ aY₁ ha₁).obj u) ≫
        eqToHom (congrArg (fun a : Core (CofanMid G X₁ Y₁ φ₁ ⥤ CofanMid G X₂ Y₂ φ₂) ↦ a.of.obj u) hEq').symm := by
  rw [cofanMid_eqToHom, cofanMid_eqToHom]
  have hL : (cofanMidMap (G := G) μ aX₂ aY₂ ha₂).map
        ((cofanMidNatIso (G := G) id h₁ h₁' η).hom.app u) =
      eqToHom (cofanMidMapObj_tgt μ aX₂ aY₂ ha₂ (cofanMidMapObj id F H u)) ≫
        aX₂.map (eqToHom (cofanMidMapObj_tgt id F H h₁ u) ≫ η.hom.app u.tgt ≫
          eqToHom (cofanMidMapObj_tgt id F' H' h₁' u).symm) ≫
        eqToHom (cofanMidMapObj_tgt μ aX₂ aY₂ ha₂ (cofanMidMapObj id F' H' u)).symm := rfl
  have hR : (cofanMidNatIso (G := G) id h₁ h₁' η).hom.app
        ((cofanMidMap (G := G) μ aX₁ aY₁ ha₁).obj u) =
      eqToHom (cofanMidMapObj_tgt id F H h₁ (cofanMidMapObj μ aX₁ aY₁ u)) ≫
        η.hom.app (cofanMidMapObj μ aX₁ aY₁ u).tgt ≫
        eqToHom (cofanMidMapObj_tgt id F' H' h₁' (cofanMidMapObj μ aX₁ aY₁ u)).symm := rfl
  have hnat : η.hom.app (aX₁.obj u.tgt) =
      eqToHom (congrArg F.obj (cofanMidMapObj_tgt μ aX₁ aY₁ ha₁ u).symm) ≫
        η.hom.app (cofanMidMapObj μ aX₁ aY₁ u).tgt ≫
        eqToHom (congrArg F'.obj (cofanMidMapObj_tgt μ aX₁ aY₁ ha₁ u)) := by
    have hn := η.hom.naturality (eqToHom (cofanMidMapObj_tgt μ aX₁ aY₁ ha₁ u))
    rw [eqToHom_map, eqToHom_map] at hn
    calc η.hom.app (aX₁.obj u.tgt)
        = eqToHom (congrArg F.obj (cofanMidMapObj_tgt μ aX₁ aY₁ ha₁ u).symm) ≫
            (eqToHom (congrArg F.obj (cofanMidMapObj_tgt μ aX₁ aY₁ ha₁ u)) ≫
              η.hom.app (aX₁.obj u.tgt)) := by simp
      _ = eqToHom (congrArg F.obj (cofanMidMapObj_tgt μ aX₁ aY₁ ha₁ u).symm) ≫
            η.hom.app (cofanMidMapObj μ aX₁ aY₁ u).tgt ≫
            eqToHom (congrArg F'.obj (cofanMidMapObj_tgt μ aX₁ aY₁ ha₁ u)) := by
          rw [hn]
  change (cofanMidMap (G := G) μ aX₂ aY₂ ha₂).map ((cofanMidNatIso (G := G) id h₁ h₁' η).hom.app u) =
    ((eqToHom (congrArg CofanMid.tgt (congrArg (fun a : Core (CofanMid G X₁ Y₁ φ₁ ⥤ CofanMid G X₂ Y₂ φ₂) ↦ a.of.obj u) hEq)) : _ ⟶ _) ≫
      (cofanMidNatIso (G := G) id h₁ h₁' η).hom.app ((cofanMidMap (G := G) μ aX₁ aY₁ ha₁).obj u) ≫
      (eqToHom (congrArg CofanMid.tgt (congrArg (fun a : Core (CofanMid G X₁ Y₁ φ₁ ⥤ CofanMid G X₂ Y₂ φ₂) ↦ a.of.obj u) hEq').symm) : _ ⟶ _) :
      (cofanMidMapObj μ aX₂ aY₂ (cofanMidMapObj id F H u)).tgt ⟶
      (cofanMidMapObj μ aX₂ aY₂ (cofanMidMapObj id F' H' u)).tgt)
  rw [hL, hR, Functor.map_comp, Functor.map_comp, hη, hnat]
  simp [Category.assoc, eqToHom_map]

/-! #### Ambient chunk `EnrichedChunk.IsChunk SSet.{0} countableBC2` -/

private theorem ambientFan_hSimplex {n : ℕ}
    (D E : Families countableBC2 (FanShape n)) (m : SimplexCategoryᵒᵖ)
    (σ : (D ⟶[SSet.{0}] E).obj m) (i : Fin n) :
    ((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star).app m σ) ⋙
      ((CategoryTheory.Functor.whiskeringRight (D.obj.obj WithInitial.star).Carrier
          (E.obj.obj WithInitial.star).Carrier
          (E.obj.obj (WithInitial.of (Discrete.mk i))).Carrier).obj
        (E.obj.map (WithInitial.homTo (Discrete.mk i)))).core =
    ((enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i))).app m σ) ⋙
      ((CategoryTheory.Functor.whiskeringLeft (D.obj.obj WithInitial.star).Carrier
          (D.obj.obj (WithInitial.of (Discrete.mk i))).Carrier
          (E.obj.obj (WithInitial.of (Discrete.mk i))).Carrier).obj
        (D.obj.map (WithInitial.homTo (Discrete.mk i)))).core := by
  have hc := ConcreteCategory.congr_hom
    (congr_app (enrichedHom_condition SSet.{0} D.obj E.obj (WithInitial.homTo (Discrete.mk i))) m) σ
  rw [← folk_eHomWhiskerLeft_app_simplex, ← folk_eHomWhiskerRight_app_simplex]
  exact hc

private def ambientFanMapSimplex {n : ℕ}
    (D E : Families countableBC2 (FanShape n)) (m : SimplexCategoryᵒᵖ)
    (σ : (D ⟶[SSet.{0}] E).obj m) :
    (FanMidCat PUnit.{1} (D.obj.obj WithInitial.star)
        (fun i ↦ D.obj.obj (WithInitial.of (Discrete.mk i)))
        (fun i ↦ D.obj.map (WithInitial.homTo (Discrete.mk i))) ⟶[SSet.{0}]
      FanMidCat PUnit.{1} (E.obj.obj WithInitial.star)
        (fun i ↦ E.obj.obj (WithInitial.of (Discrete.mk i)))
        (fun i ↦ E.obj.map (WithInitial.homTo (Discrete.mk i)))).obj m :=
  let σX := (enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star).app m σ
  let σY (i : Fin n) := (enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i))).app m σ
  { obj r := ⟨fanMidMap (G := PUnit.{1}) id (σX.obj r).of (fun i ↦ ((σY i).obj r).of)
      (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientFan_hSimplex D E m σ i) r))⟩
    map {r s} hrs := ⟨fanMidNatIso (G := PUnit.{1}) id _ _ (σX.map hrs).iso⟩
    map_id r := by
      apply Core.hom_ext; apply NatTrans.ext; funext u
      have h := core_hom_eq_app (σX.map_id r) u.src
      rcases u with ⟨x | e⟩ <;>
        · change 𝟙 _ ≫ (σX.map (𝟙 r)).iso.hom.app _ ≫ 𝟙 _ = 𝟙 _
          rw [h]; simp
    map_comp {r s t} hrs hst := by
      apply Core.hom_ext; apply NatTrans.ext; funext u
      have h := core_hom_eq_app (σX.map_comp hrs hst) u.src
      rcases u with ⟨x | e⟩ <;>
        · change 𝟙 _ ≫ (σX.map (hrs ≫ hst)).iso.hom.app _ ≫ 𝟙 _ =
            (𝟙 _ ≫ (σX.map hrs).iso.hom.app _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ (σX.map hst).iso.hom.app _ ≫ 𝟙 _)
          rw [h]; simp }

private def ambientFanMid (n : ℕ) :
    EnrichedFunctor SSet.{0} (Families countableBC2 (FanShape n)) FolkCat where
  obj D := FanMidCat PUnit.{1} (D.obj.obj WithInitial.star)
    (fun i ↦ D.obj.obj (WithInitial.of (Discrete.mk i)))
    (fun i ↦ D.obj.map (WithInitial.homTo (Discrete.mk i)))
  map D E :=
    { app m := ↾fun σ ↦ ambientFanMapSimplex D E m σ
      naturality m k θ := by
        apply ConcreteCategory.hom_ext; intro σ
        have hX : (enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star).app k
            ((D ⟶[SSet.{0}] E).map θ σ) =
            (D.obj.obj WithInitial.star ⟶[SSet.{0}] E.obj.obj WithInitial.star).map θ
              ((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star).app m σ) :=
          ConcreteCategory.congr_hom
            ((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star).naturality θ) σ
        have hY (i : Fin n) := ConcreteCategory.congr_hom
          ((enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i))).naturality θ) σ
        refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun r s hrs ↦ ?_)
        · apply congrArg Core.mk
          have hx := congrArg Core.of (Functor.congr_obj hX r)
          have hy (i : Fin n) := congrArg Core.of (Functor.congr_obj (hY i) r)
          have hgen : ∀ (F₁ F₂ : D.obj.obj WithInitial.star ⟶ E.obj.obj WithInitial.star)
              (hF : F₁ = F₂)
              (G₁ G₂ : ∀ i, D.obj.obj (WithInitial.of (Discrete.mk i)) ⟶
                E.obj.obj (WithInitial.of (Discrete.mk i))) (hG : G₁ = G₂)
              (hc₁ : ∀ i, F₁ ⋙ E.obj.map (WithInitial.homTo (Discrete.mk i)) =
                D.obj.map (WithInitial.homTo (Discrete.mk i)) ⋙ G₁ i)
              (hc₂ : ∀ i, F₂ ⋙ E.obj.map (WithInitial.homTo (Discrete.mk i)) =
                D.obj.map (WithInitial.homTo (Discrete.mk i)) ⋙ G₂ i),
              fanMidMap (G := PUnit.{1}) id F₁ G₁ hc₁ =
                fanMidMap (G := PUnit.{1}) id F₂ G₂ hc₂ := by
            rintro F₁ _ rfl G₁ _ rfl _ _; rfl
          exact hgen _ _ hx _ _ (funext hy) _ _
        · apply Core.hom_ext; apply NatTrans.ext; funext u
          conv_rhs => rw [core_conj_eqToHom_app]
          have hxa := core_hom_eq_app (Functor.congr_hom hX hrs) u.src
          rw [core_conj_eqToHom_app] at hxa
          rcases u with ⟨x | e⟩ <;>
            · change 𝟙 _ ≫ (((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star).app k
                  ((D ⟶[SSet.{0}] E).map θ σ)).map hrs).iso.hom.app _ ≫ 𝟙 _ =
                eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX r)) _) ≫
                (𝟙 _ ≫ (((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star).app m σ).map
                  ((SimplexCategory.Hom.toOrderHom θ.unop).monotone.functor.map hrs)).iso.hom.app _ ≫
                  𝟙 _) ≫
                eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX s)) _).symm
              simp only [Category.id_comp, Category.comp_id]
              exact hxa }
  map_id D := by
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    have hX : (enrichedHomπ SSet.{0} D.obj D.obj WithInitial.star).app m
        ((eId SSet.{0} D).app m PUnit.unit) =
        (eId SSet.{0} (D.obj.obj WithInitial.star)).app m PUnit.unit :=
      ConcreteCategory.congr_hom (congr_app (enrichedId_π SSet.{0} D.obj WithInitial.star) m)
        (PUnit.unit : (𝟙_ SSet.{0}).obj m)
    have hY (i : Fin n) := ConcreteCategory.congr_hom
      (congr_app (enrichedId_π SSet.{0} D.obj (WithInitial.of (Discrete.mk i))) m)
      (PUnit.unit : (𝟙_ SSet.{0}).obj m)
    refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun r s hrs ↦ ?_)
    · apply congrArg Core.mk
      have hx := congrArg Core.of (Functor.congr_obj hX r)
      have hy (i : Fin n) := congrArg Core.of (Functor.congr_obj (hY i) r)
      have hgen : ∀ (F : D.obj.obj WithInitial.star ⟶ D.obj.obj WithInitial.star)
          (hF : F = 𝟙 _)
          (G : ∀ i, D.obj.obj (WithInitial.of (Discrete.mk i)) ⟶
            D.obj.obj (WithInitial.of (Discrete.mk i)))
          (hG : G = fun i ↦ 𝟙 _)
          (hc : ∀ i, F ⋙ D.obj.map (WithInitial.homTo (Discrete.mk i)) =
            D.obj.map (WithInitial.homTo (Discrete.mk i)) ⋙ G i),
          fanMidMap (G := PUnit.{1}) id F G hc = 𝟙 _ := by
        rintro _ rfl _ rfl _; exact fanMidMap_id
      exact hgen _ hx _ (funext hy) _
    · apply Core.hom_ext; apply NatTrans.ext; funext u
      conv_rhs => rw [core_conj_eqToHom_app]
      have hxa := core_hom_eq_app (Functor.congr_hom hX hrs) u.src
      rw [core_conj_eqToHom_app] at hxa
      rcases u with ⟨x | e⟩ <;>
        · change 𝟙 _ ≫ (((enrichedHomπ SSet.{0} D.obj D.obj WithInitial.star).app m
              ((eId SSet.{0} D).app m PUnit.unit)).map hrs).iso.hom.app _ ≫ 𝟙 _ =
            eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX r)) _) ≫ 𝟙 _ ≫
            eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX s)) _).symm
          rw [Category.id_comp, Category.comp_id, hxa]
          rfl
  map_comp D E F := by
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
    have hX : (enrichedHomπ SSet.{0} D.obj F.obj WithInitial.star).app m
        ((eComp SSet.{0} D E F).app m p) =
        (eComp SSet.{0} (D.obj.obj WithInitial.star) (E.obj.obj WithInitial.star)
          (F.obj.obj WithInitial.star)).app m
          ((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star).app m p.1,
            (enrichedHomπ SSet.{0} E.obj F.obj WithInitial.star).app m p.2) :=
      ConcreteCategory.congr_hom
        (congr_app (enrichedComp_π SSet.{0} D.obj E.obj F.obj WithInitial.star) m) p
    have hY (i : Fin n) := ConcreteCategory.congr_hom
      (congr_app (enrichedComp_π SSet.{0} D.obj E.obj F.obj (WithInitial.of (Discrete.mk i))) m) p
    have hObj (r) :
        ((⟨fanMidMap (G := PUnit.{1}) id
            ((((enrichedHomπ SSet.{0} D.obj F.obj WithInitial.star).app m
              ((eComp SSet.{0} D E F).app m p)).obj r).of)
            (fun i ↦ (((enrichedHomπ SSet.{0} D.obj F.obj (WithInitial.of (Discrete.mk i))).app m
              ((eComp SSet.{0} D E F).app m p)).obj r).of)
            (fun i ↦ congrArg Core.of (Functor.congr_obj
              (ambientFan_hSimplex D F m ((eComp SSet.{0} D E F).app m p) i) r))⟩ :
            Core (FanMid PUnit.{1} (D.obj.obj WithInitial.star)
                (fun i ↦ D.obj.obj (WithInitial.of (Discrete.mk i)))
                (fun i ↦ D.obj.map (WithInitial.homTo (Discrete.mk i))) ⥤
              FanMid PUnit.{1} (F.obj.obj WithInitial.star)
                (fun i ↦ F.obj.obj (WithInitial.of (Discrete.mk i)))
                (fun i ↦ F.obj.map (WithInitial.homTo (Discrete.mk i))))) =
          ⟨fanMidMap (G := PUnit.{1}) id
            ((((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star).app m p.1).obj r).of)
            (fun i ↦ (((enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i))).app m
              p.1).obj r).of)
            (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientFan_hSimplex D E m p.1 i) r)) ⋙
          fanMidMap (G := PUnit.{1}) id
            ((((enrichedHomπ SSet.{0} E.obj F.obj WithInitial.star).app m p.2).obj r).of)
            (fun i ↦ (((enrichedHomπ SSet.{0} E.obj F.obj (WithInitial.of (Discrete.mk i))).app m
              p.2).obj r).of)
            (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientFan_hSimplex E F m p.2 i) r))⟩) := by
      apply congrArg Core.mk
      have hx := congrArg Core.of (Functor.congr_obj hX r)
      have hy (i : Fin n) := congrArg Core.of (Functor.congr_obj (hY i) r)
      have hgen : ∀ (F₁ : D.obj.obj WithInitial.star ⟶ E.obj.obj WithInitial.star)
          (F₂ : E.obj.obj WithInitial.star ⟶ F.obj.obj WithInitial.star)
          (F₁₂ : D.obj.obj WithInitial.star ⟶ F.obj.obj WithInitial.star) (hF : F₁₂ = F₁ ≫ F₂)
          (G₁ : ∀ i, D.obj.obj (WithInitial.of (Discrete.mk i)) ⟶
            E.obj.obj (WithInitial.of (Discrete.mk i)))
          (G₂ : ∀ i, E.obj.obj (WithInitial.of (Discrete.mk i)) ⟶
            F.obj.obj (WithInitial.of (Discrete.mk i)))
          (G₁₂ : ∀ i, D.obj.obj (WithInitial.of (Discrete.mk i)) ⟶
            F.obj.obj (WithInitial.of (Discrete.mk i)))
          (hG : G₁₂ = fun i ↦ G₁ i ≫ G₂ i)
          (h₁ : ∀ i, F₁ ⋙ E.obj.map (WithInitial.homTo (Discrete.mk i)) =
            D.obj.map (WithInitial.homTo (Discrete.mk i)) ⋙ G₁ i)
          (h₂ : ∀ i, F₂ ⋙ F.obj.map (WithInitial.homTo (Discrete.mk i)) =
            E.obj.map (WithInitial.homTo (Discrete.mk i)) ⋙ G₂ i)
          (h₁₂ : ∀ i, F₁₂ ⋙ F.obj.map (WithInitial.homTo (Discrete.mk i)) =
            D.obj.map (WithInitial.homTo (Discrete.mk i)) ⋙ G₁₂ i),
          fanMidMap (G := PUnit.{1}) id F₁₂ G₁₂ h₁₂ =
            fanMidMap (G := PUnit.{1}) id F₁ G₁ h₁ ≫ fanMidMap (G := PUnit.{1}) id F₂ G₂ h₂ := by
        rintro F₁ F₂ _ rfl G₁ G₂ _ rfl h₁ h₂ h₁₂
        exact fanMidMap_comp id id F₁ G₁ h₁ F₂ G₂ h₂ h₁₂
      exact hgen _ _ _ hx _ _ _ (funext hy) _ _ _
    refine CategoryTheory.Functor.ext hObj (fun r s hrs ↦ ?_)
    apply Core.hom_ext; apply NatTrans.ext; funext u
    conv_rhs => rw [core_conj_eqToHom_app]
    have hxa := core_hom_eq_app (Functor.congr_hom hX hrs) u.src
    rw [core_conj_eqToHom_app] at hxa
    exact fanMidNatIso_hcomp_eq
      (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientFan_hSimplex D E m p.1 i) r))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientFan_hSimplex D E m p.1 i) s))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientFan_hSimplex E F m p.2 i) r))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientFan_hSimplex E F m p.2 i) s))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientFan_hSimplex D F m ((eComp SSet.{0} D E F).app m p) i) r))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientFan_hSimplex D F m ((eComp SSet.{0} D E F).app m p) i) s))
      (((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star).app m p.1).map hrs).iso
      (((enrichedHomπ SSet.{0} E.obj F.obj WithInitial.star).app m p.2).map hrs).iso
      (((enrichedHomπ SSet.{0} D.obj F.obj WithInitial.star).app m ((eComp SSet.{0} D E F).app m p)).map hrs).iso
      u (congrArg Core.of (Functor.congr_obj hX r)) (congrArg Core.of (Functor.congr_obj hX s))
      (funext fun i ↦ congrArg Core.of (Functor.congr_obj (hY i) r))
      (funext fun i ↦ congrArg Core.of (Functor.congr_obj (hY i) s))
      hxa (hEq := hObj r) (hEq' := hObj s)

private def ambientFanFactorization (n : ℕ) :
    FanFactorization SSet.{0} countableBC2 n where
  middle := ambientFanMid n
  middle_mem D := fanMidCat_countableBC2 PUnit.{1} (D.obj.obj WithInitial.star)
    (fun i ↦ D.obj.obj (WithInitial.of (Discrete.mk i)))
    (fun i ↦ D.obj.map (WithInitial.homTo (Discrete.mk i)))
    (D.property WithInitial.star) (fun i ↦ D.property (WithInitial.of (Discrete.mk i)))
  left := mkChunkLeg (evaluation SSet.{0} countableBC2 WithInitial.star) (ambientFanMid n)
    (fun D ↦ fanMidLeft PUnit.{1} (D.obj.obj WithInitial.star)
      (fun i ↦ D.obj.obj (WithInitial.of (Discrete.mk i)))
      (fun i ↦ D.obj.map (WithInitial.homTo (Discrete.mk i))))
    (fun D E ↦ by
      apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro σ
      let σX := (enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star).app m σ
      let σY (j : Fin n) :=
        (enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk j))).app m σ
      change (eHomWhiskerLeft SSet.{0} _ _).app m σX =
        (eHomWhiskerRight SSet.{0} _ _).app m (ambientFanMapSimplex D E m σ)
      rw [folk_eHomWhiskerLeft_app_simplex, folk_eHomWhiskerRight_app_simplex]
      refine CategoryTheory.Functor.ext (fun r ↦ congrArg Core.mk
        (fanMidMap_left (G := PUnit.{1}) id (σX.obj r).of (fun j ↦ ((σY j).obj r).of)
          (fun j ↦ congrArg Core.of (Functor.congr_obj (ambientFan_hSimplex D E m σ j) r))).symm)
        (fun r s hrs ↦ ?_)
      apply Core.hom_ext; apply NatTrans.ext; funext x
      conv_rhs => rw [core_conj_eqToHom_app]
      change (σX.map hrs).iso.hom.app x =
        𝟙 _ ≫ (𝟙 _ ≫ (σX.map hrs).iso.hom.app x ≫ 𝟙 _) ≫ 𝟙 _
      simp)
  right i := mkChunkLeg (ambientFanMid n)
    (evaluation SSet.{0} countableBC2 (WithInitial.of (Discrete.mk i)))
    (fun D ↦ fanMidRight PUnit.{1} (D.obj.obj WithInitial.star)
      (fun j ↦ D.obj.obj (WithInitial.of (Discrete.mk j)))
      (fun j ↦ D.obj.map (WithInitial.homTo (Discrete.mk j))) i)
    (fun D E ↦ by
      apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro σ
      let σX := (enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star).app m σ
      let σY (j : Fin n) :=
        (enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk j))).app m σ
      change (eHomWhiskerLeft SSet.{0} _ _).app m (ambientFanMapSimplex D E m σ) =
        (eHomWhiskerRight SSet.{0} _ _).app m (σY i)
      rw [folk_eHomWhiskerLeft_app_simplex, folk_eHomWhiskerRight_app_simplex]
      refine CategoryTheory.Functor.ext (fun r ↦ congrArg Core.mk
        (fanMidMap_right (G := PUnit.{1}) id (σX.obj r).of (fun j ↦ ((σY j).obj r).of)
          (fun j ↦ congrArg Core.of (Functor.congr_obj (ambientFan_hSimplex D E m σ j) r)) i))
        (fun r s hrs ↦ ?_)
      apply Core.hom_ext; apply NatTrans.ext; funext u
      conv_rhs => rw [core_conj_eqToHom_app]
      have hη (j : Fin n) (x : (D.obj.obj WithInitial.star).Carrier) :
          (E.obj.map (WithInitial.homTo (Discrete.mk j))).map ((σX.map hrs).iso.hom.app x) =
            eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj (ambientFan_hSimplex D E m σ j) r)) x) ≫
              (((σY j).map hrs).iso.hom.app ((D.obj.map (WithInitial.homTo (Discrete.mk j))).obj x)) ≫
              eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj (ambientFan_hSimplex D E m σ j) s)) x).symm := by
        have hma := core_hom_eq_app (Functor.congr_hom (ambientFan_hSimplex D E m σ j) hrs) x
        rw [core_conj_eqToHom_app] at hma
        exact hma
      exact fanMidNatIso_whiskerRight id _ _ _ _ hη i u)
  factors D i := by
    rw [mkChunkLeg_component, mkChunkLeg_component]
    exact fanMid_factors PUnit.{1} _ _ _ i
  trivialCofibration D := by
    rw [mkChunkLeg_component]
    exact fanMidLeft_trivialCofibration PUnit.{1} _ _ _
  fibration D := by
    simp only [mkChunkLeg_component]
    exact fanMidRight_piLift_fibration PUnit.{1} PUnit.unit (D.obj.obj WithInitial.star)
      (fun i ↦ D.obj.obj (WithInitial.of (Discrete.mk i)))
      (fun i ↦ D.obj.map (WithInitial.homTo (Discrete.mk i)))

private theorem ambientCofan_hSimplex {n : ℕ}
    (D E : Families countableBC2 (CofanShape n)) (m : SimplexCategoryᵒᵖ)
    (σ : (D ⟶[SSet.{0}] E).obj m) (i : Fin n) :
    ((enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i))).app m σ) ⋙
      ((CategoryTheory.Functor.whiskeringRight (D.obj.obj (WithTerminal.of (Discrete.mk i))).Carrier
          (E.obj.obj (WithTerminal.of (Discrete.mk i))).Carrier
          (E.obj.obj WithTerminal.star).Carrier).obj
        (E.obj.map (WithTerminal.homFrom (Discrete.mk i)))).core =
    ((enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star).app m σ) ⋙
      ((CategoryTheory.Functor.whiskeringLeft (D.obj.obj (WithTerminal.of (Discrete.mk i))).Carrier
          (D.obj.obj WithTerminal.star).Carrier
          (E.obj.obj WithTerminal.star).Carrier).obj
        (D.obj.map (WithTerminal.homFrom (Discrete.mk i)))).core := by
  have hc := ConcreteCategory.congr_hom
    (congr_app (enrichedHom_condition SSet.{0} D.obj E.obj (WithTerminal.homFrom (Discrete.mk i))) m) σ
  rw [← folk_eHomWhiskerLeft_app_simplex, ← folk_eHomWhiskerRight_app_simplex]
  exact hc

private def ambientCofanMapSimplex {n : ℕ}
    (D E : Families countableBC2 (CofanShape n)) (m : SimplexCategoryᵒᵖ)
    (σ : (D ⟶[SSet.{0}] E).obj m) :
    (CofanMidCat PUnit.{1} (D.obj.obj WithTerminal.star)
        (fun i ↦ D.obj.obj (WithTerminal.of (Discrete.mk i)))
        (fun i ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⟶[SSet.{0}]
      CofanMidCat PUnit.{1} (E.obj.obj WithTerminal.star)
        (fun i ↦ E.obj.obj (WithTerminal.of (Discrete.mk i)))
        (fun i ↦ E.obj.map (WithTerminal.homFrom (Discrete.mk i)))).obj m :=
  let σX := (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star).app m σ
  let σY (i : Fin n) := (enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i))).app m σ
  let hc (r) (i : Fin n) := congrArg Core.of (Functor.congr_obj (ambientCofan_hSimplex D E m σ i) r)
  { obj r := ⟨cofanMidMap (G := PUnit.{1}) id (σX.obj r).of (fun i ↦ ((σY i).obj r).of) (hc r)⟩
    map {r s} hrs := ⟨cofanMidNatIso (G := PUnit.{1}) id (hc r) (hc s) (σX.map hrs).iso⟩
    map_id r := by
      apply Core.hom_ext; apply NatTrans.ext; funext u
      have h := core_hom_eq_app (σX.map_id r) u.tgt
      change eqToHom (cofanMidMapObj_tgt id (σX.obj r).of (fun i ↦ ((σY i).obj r).of) (hc r) u) ≫
          (σX.map (𝟙 r)).iso.hom.app u.tgt ≫
          eqToHom (cofanMidMapObj_tgt id (σX.obj r).of (fun i ↦ ((σY i).obj r).of) (hc r) u).symm = 𝟙 _
      rw [h]; simp
    map_comp {r s t} hrs hst := by
      apply Core.hom_ext; apply NatTrans.ext; funext u
      have h := core_hom_eq_app (σX.map_comp hrs hst) u.tgt
      change eqToHom (cofanMidMapObj_tgt id (σX.obj r).of (fun i ↦ ((σY i).obj r).of) (hc r) u) ≫
          (σX.map (hrs ≫ hst)).iso.hom.app u.tgt ≫
          eqToHom (cofanMidMapObj_tgt id (σX.obj t).of (fun i ↦ ((σY i).obj t).of) (hc t) u).symm =
        (eqToHom (cofanMidMapObj_tgt id (σX.obj r).of (fun i ↦ ((σY i).obj r).of) (hc r) u) ≫
            (σX.map hrs).iso.hom.app u.tgt ≫
            eqToHom (cofanMidMapObj_tgt id (σX.obj s).of (fun i ↦ ((σY i).obj s).of) (hc s) u).symm) ≫
          (eqToHom (cofanMidMapObj_tgt id (σX.obj s).of (fun i ↦ ((σY i).obj s).of) (hc s) u) ≫
            (σX.map hst).iso.hom.app u.tgt ≫
            eqToHom (cofanMidMapObj_tgt id (σX.obj t).of (fun i ↦ ((σY i).obj t).of) (hc t) u).symm)
      rw [h]; simp [Category.assoc] }

private def ambientCofanMid (n : ℕ) :
    EnrichedFunctor SSet.{0} (Families countableBC2 (CofanShape n)) FolkCat where
  obj D := CofanMidCat PUnit.{1} (D.obj.obj WithTerminal.star)
    (fun i ↦ D.obj.obj (WithTerminal.of (Discrete.mk i)))
    (fun i ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk i)))
  map D E :=
    { app m := ↾fun σ ↦ ambientCofanMapSimplex D E m σ
      naturality m k θ := by
        apply ConcreteCategory.hom_ext; intro σ
        have hX : (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star).app k
            ((D ⟶[SSet.{0}] E).map θ σ) =
            (D.obj.obj WithTerminal.star ⟶[SSet.{0}] E.obj.obj WithTerminal.star).map θ
              ((enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star).app m σ) :=
          ConcreteCategory.congr_hom
            ((enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star).naturality θ) σ
        have hY (i : Fin n) := ConcreteCategory.congr_hom
          ((enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i))).naturality θ) σ
        refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun r s hrs ↦ ?_)
        · apply congrArg Core.mk
          have hx := congrArg Core.of (Functor.congr_obj hX r)
          have hy (i : Fin n) := congrArg Core.of (Functor.congr_obj (hY i) r)
          have hgen : ∀ (F₁ F₂ : D.obj.obj WithTerminal.star ⟶ E.obj.obj WithTerminal.star)
              (hF : F₁ = F₂)
              (G₁ G₂ : ∀ i, D.obj.obj (WithTerminal.of (Discrete.mk i)) ⟶
                E.obj.obj (WithTerminal.of (Discrete.mk i))) (hG : G₁ = G₂)
              (hc₁ : ∀ i, G₁ i ⋙ E.obj.map (WithTerminal.homFrom (Discrete.mk i)) =
                D.obj.map (WithTerminal.homFrom (Discrete.mk i)) ⋙ F₁)
              (hc₂ : ∀ i, G₂ i ⋙ E.obj.map (WithTerminal.homFrom (Discrete.mk i)) =
                D.obj.map (WithTerminal.homFrom (Discrete.mk i)) ⋙ F₂),
              cofanMidMap (G := PUnit.{1}) id F₁ G₁ hc₁ =
                cofanMidMap (G := PUnit.{1}) id F₂ G₂ hc₂ := by
            rintro F₁ _ rfl G₁ _ rfl _ _; rfl
          exact hgen _ _ hx _ _ (funext hy) _ _
        · apply Core.hom_ext; apply NatTrans.ext; funext u
          conv_rhs => rw [core_conj_eqToHom_app]
          have hxa := core_hom_eq_app (Functor.congr_hom hX hrs) u.tgt
          rw [core_conj_eqToHom_app] at hxa
          let σk := (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star).app k
            ((D ⟶[SSet.{0}] E).map θ σ)
          let σm := (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star).app m σ
          let hck (t) (i : Fin n) := congrArg Core.of (Functor.congr_obj
            (ambientCofan_hSimplex D E k ((D ⟶[SSet.{0}] E).map θ σ) i) t)
          let hcm (t) (i : Fin n) := congrArg Core.of (Functor.congr_obj
            (ambientCofan_hSimplex D E m σ i) t)
          let hr_eq := Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX r)) u.tgt
          let hs_eq := Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX s)) u.tgt
          change eqToHom (cofanMidMapObj_tgt id (σk.obj r).of _ (hck r) u) ≫
              (σk.map hrs).iso.hom.app u.tgt ≫
              eqToHom (cofanMidMapObj_tgt id (σk.obj s).of _ (hck s) u).symm =
            eqToHom ((cofanMidMapObj_tgt id (σk.obj r).of _ (hck r) u).trans
                (hr_eq.trans (cofanMidMapObj_tgt id (σm.obj _).of _ (hcm _) u).symm)) ≫
              (eqToHom (cofanMidMapObj_tgt id (σm.obj _).of _ (hcm _) u) ≫
                (σm.map ((SimplexCategory.Hom.toOrderHom θ.unop).monotone.functor.map hrs)).iso.hom.app u.tgt ≫
                eqToHom (cofanMidMapObj_tgt id (σm.obj _).of _ (hcm _) u).symm) ≫
              eqToHom ((cofanMidMapObj_tgt id (σm.obj _).of _ (hcm _) u).trans
                (hs_eq.symm.trans (cofanMidMapObj_tgt id (σk.obj s).of _ (hck s) u).symm))
          rw [hxa]; simp [Category.assoc]; rfl }
  map_id D := by
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    have hX : (enrichedHomπ SSet.{0} D.obj D.obj WithTerminal.star).app m
        ((eId SSet.{0} D).app m PUnit.unit) =
        (eId SSet.{0} (D.obj.obj WithTerminal.star)).app m PUnit.unit :=
      ConcreteCategory.congr_hom (congr_app (enrichedId_π SSet.{0} D.obj WithTerminal.star) m)
        (PUnit.unit : (𝟙_ SSet.{0}).obj m)
    have hY (i : Fin n) := ConcreteCategory.congr_hom
      (congr_app (enrichedId_π SSet.{0} D.obj (WithTerminal.of (Discrete.mk i))) m)
      (PUnit.unit : (𝟙_ SSet.{0}).obj m)
    refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun r s hrs ↦ ?_)
    · apply congrArg Core.mk
      have hx := congrArg Core.of (Functor.congr_obj hX r)
      have hy (i : Fin n) := congrArg Core.of (Functor.congr_obj (hY i) r)
      have hgen : ∀ (F : D.obj.obj WithTerminal.star ⟶ D.obj.obj WithTerminal.star) (hF : F = 𝟙 _)
          (G : ∀ i, D.obj.obj (WithTerminal.of (Discrete.mk i)) ⟶
            D.obj.obj (WithTerminal.of (Discrete.mk i))) (hG : G = fun i ↦ 𝟙 _)
          (hc : ∀ i, G i ⋙ D.obj.map (WithTerminal.homFrom (Discrete.mk i)) =
            D.obj.map (WithTerminal.homFrom (Discrete.mk i)) ⋙ F),
          cofanMidMap (G := PUnit.{1}) id F G hc = 𝟙 _ := by
        rintro _ rfl _ rfl _; exact cofanMidMap_id
      exact hgen _ hx _ (funext hy) _
    · apply Core.hom_ext; apply NatTrans.ext; funext u
      conv_rhs => rw [core_conj_eqToHom_app]
      have hxa := core_hom_eq_app (Functor.congr_hom hX hrs) u.tgt
      rw [core_conj_eqToHom_app] at hxa
      let σ0 := (enrichedHomπ SSet.{0} D.obj D.obj WithTerminal.star).app m
        ((eId SSet.{0} D).app m PUnit.unit)
      let hc0 (t) (i : Fin n) := congrArg Core.of (Functor.congr_obj
        (ambientCofan_hSimplex D D m ((eId SSet.{0} D).app m PUnit.unit) i) t)
      let hr_eq := Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX r)) u.tgt
      let hs_eq := Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX s)) u.tgt
      change eqToHom (cofanMidMapObj_tgt id (σ0.obj r).of _ (hc0 r) u) ≫
          (σ0.map hrs).iso.hom.app u.tgt ≫
          eqToHom (cofanMidMapObj_tgt id (σ0.obj s).of _ (hc0 s) u).symm =
        eqToHom ((cofanMidMapObj_tgt id (σ0.obj r).of _ (hc0 r) u).trans hr_eq) ≫ 𝟙 _ ≫
        eqToHom (hs_eq.symm.trans (cofanMidMapObj_tgt id (σ0.obj s).of _ (hc0 s) u).symm)
      rw [hxa]
      change eqToHom _ ≫ (eqToHom _ ≫ 𝟙 _ ≫ eqToHom _) ≫ eqToHom _ = _
      simp
  map_comp D E F := by
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
    have hX : (enrichedHomπ SSet.{0} D.obj F.obj WithTerminal.star).app m
        ((eComp SSet.{0} D E F).app m p) =
        (eComp SSet.{0} (D.obj.obj WithTerminal.star) (E.obj.obj WithTerminal.star)
          (F.obj.obj WithTerminal.star)).app m
          ((enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star).app m p.1,
            (enrichedHomπ SSet.{0} E.obj F.obj WithTerminal.star).app m p.2) :=
      ConcreteCategory.congr_hom
        (congr_app (enrichedComp_π SSet.{0} D.obj E.obj F.obj WithTerminal.star) m) p
    have hY (i : Fin n) : (enrichedHomπ SSet.{0} D.obj F.obj (WithTerminal.of (Discrete.mk i))).app m
        ((eComp SSet.{0} D E F).app m p) =
        (eComp SSet.{0} (D.obj.obj (WithTerminal.of (Discrete.mk i)))
          (E.obj.obj (WithTerminal.of (Discrete.mk i)))
          (F.obj.obj (WithTerminal.of (Discrete.mk i)))).app m
          ((enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i))).app m p.1,
            (enrichedHomπ SSet.{0} E.obj F.obj (WithTerminal.of (Discrete.mk i))).app m p.2) :=
      ConcreteCategory.congr_hom
        (congr_app (enrichedComp_π SSet.{0} D.obj E.obj F.obj (WithTerminal.of (Discrete.mk i))) m) p
    have hObj (r) :
        ((⟨cofanMidMap (G := PUnit.{1}) id
            ((((enrichedHomπ SSet.{0} D.obj F.obj WithTerminal.star).app m
              ((eComp SSet.{0} D E F).app m p)).obj r).of)
            (fun i ↦ (((enrichedHomπ SSet.{0} D.obj F.obj (WithTerminal.of (Discrete.mk i))).app m
              ((eComp SSet.{0} D E F).app m p)).obj r).of)
            (fun i ↦ congrArg Core.of (Functor.congr_obj
              (ambientCofan_hSimplex D F m ((eComp SSet.{0} D E F).app m p) i) r))⟩ :
            Core (CofanMid PUnit.{1} (D.obj.obj WithTerminal.star)
                (fun i ↦ D.obj.obj (WithTerminal.of (Discrete.mk i)))
                (fun i ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⥤
              CofanMid PUnit.{1} (F.obj.obj WithTerminal.star)
                (fun i ↦ F.obj.obj (WithTerminal.of (Discrete.mk i)))
                (fun i ↦ F.obj.map (WithTerminal.homFrom (Discrete.mk i))))) =
          ⟨cofanMidMap (G := PUnit.{1}) id
            ((((enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star).app m p.1).obj r).of)
            (fun i ↦ (((enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i))).app m
              p.1).obj r).of)
            (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientCofan_hSimplex D E m p.1 i) r)) ⋙
          cofanMidMap (G := PUnit.{1}) id
            ((((enrichedHomπ SSet.{0} E.obj F.obj WithTerminal.star).app m p.2).obj r).of)
            (fun i ↦ (((enrichedHomπ SSet.{0} E.obj F.obj (WithTerminal.of (Discrete.mk i))).app m
              p.2).obj r).of)
            (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientCofan_hSimplex E F m p.2 i) r))⟩) := by
      apply congrArg Core.mk
      have hx := congrArg Core.of (Functor.congr_obj hX r)
      have hy (i : Fin n) := congrArg Core.of (Functor.congr_obj (hY i) r)
      have hgen : ∀ (F₁ : D.obj.obj WithTerminal.star ⟶ E.obj.obj WithTerminal.star)
          (F₂ : E.obj.obj WithTerminal.star ⟶ F.obj.obj WithTerminal.star)
          (F₁₂ : D.obj.obj WithTerminal.star ⟶ F.obj.obj WithTerminal.star) (hF : F₁₂ = F₁ ≫ F₂)
          (G₁ : ∀ i, D.obj.obj (WithTerminal.of (Discrete.mk i)) ⟶
            E.obj.obj (WithTerminal.of (Discrete.mk i)))
          (G₂ : ∀ i, E.obj.obj (WithTerminal.of (Discrete.mk i)) ⟶
            F.obj.obj (WithTerminal.of (Discrete.mk i)))
          (G₁₂ : ∀ i, D.obj.obj (WithTerminal.of (Discrete.mk i)) ⟶
            F.obj.obj (WithTerminal.of (Discrete.mk i)))
          (hG : G₁₂ = fun i ↦ G₁ i ≫ G₂ i)
          (h₁ : ∀ i, G₁ i ⋙ E.obj.map (WithTerminal.homFrom (Discrete.mk i)) =
            D.obj.map (WithTerminal.homFrom (Discrete.mk i)) ⋙ F₁)
          (h₂ : ∀ i, G₂ i ⋙ F.obj.map (WithTerminal.homFrom (Discrete.mk i)) =
            E.obj.map (WithTerminal.homFrom (Discrete.mk i)) ⋙ F₂)
          (h₁₂ : ∀ i, G₁₂ i ⋙ F.obj.map (WithTerminal.homFrom (Discrete.mk i)) =
            D.obj.map (WithTerminal.homFrom (Discrete.mk i)) ⋙ F₁₂),
          cofanMidMap (G := PUnit.{1}) id F₁₂ G₁₂ h₁₂ =
            cofanMidMap (G := PUnit.{1}) id F₁ G₁ h₁ ≫ cofanMidMap (G := PUnit.{1}) id F₂ G₂ h₂ := by
        rintro F₁ F₂ _ rfl G₁ G₂ _ rfl h₁ h₂ h₁₂
        exact cofanMidMap_comp id id F₁ G₁ h₁ F₂ G₂ h₂ h₁₂
      exact hgen _ _ _ hx _ _ _ (funext hy)
        (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientCofan_hSimplex D E m p.1 i) r))
        (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientCofan_hSimplex E F m p.2 i) r))
        (fun i ↦ congrArg Core.of (Functor.congr_obj
          (ambientCofan_hSimplex D F m ((eComp SSet.{0} D E F).app m p) i) r))
    refine CategoryTheory.Functor.ext hObj (fun r s hrs ↦ ?_)
    apply Core.hom_ext; apply NatTrans.ext; funext u
    conv_rhs => rw [core_conj_eqToHom_app]
    have hxa := core_hom_eq_app (Functor.congr_hom hX hrs) u.tgt
    rw [core_conj_eqToHom_app] at hxa
    exact cofanMidNatIso_hcomp_eq
      (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientCofan_hSimplex D E m p.1 i) r))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientCofan_hSimplex D E m p.1 i) s))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientCofan_hSimplex E F m p.2 i) r))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientCofan_hSimplex E F m p.2 i) s))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientCofan_hSimplex D F m ((eComp SSet.{0} D E F).app m p) i) r))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (ambientCofan_hSimplex D F m ((eComp SSet.{0} D E F).app m p) i) s))
      (((enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star).app m p.1).map hrs).iso
      (((enrichedHomπ SSet.{0} E.obj F.obj WithTerminal.star).app m p.2).map hrs).iso
      (((enrichedHomπ SSet.{0} D.obj F.obj WithTerminal.star).app m ((eComp SSet.{0} D E F).app m p)).map hrs).iso
      u (congrArg Core.of (Functor.congr_obj hX r)) (congrArg Core.of (Functor.congr_obj hX s))
      (funext fun i ↦ congrArg Core.of (Functor.congr_obj (hY i) r))
      (funext fun i ↦ congrArg Core.of (Functor.congr_obj (hY i) s))
      hxa (hEq := hObj r) (hEq' := hObj s)

private def ambientCofanFactorization (n : ℕ) :
    CofanFactorization SSet.{0} countableBC2 n where
  middle := ambientCofanMid n
  middle_mem D := cofanMidCat_countableBC2 PUnit.{1} PUnit.unit (D.obj.obj WithTerminal.star)
    (fun i ↦ D.obj.obj (WithTerminal.of (Discrete.mk i)))
    (fun i ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk i)))
    (D.property WithTerminal.star) (fun i ↦ D.property (WithTerminal.of (Discrete.mk i)))
  left i := mkChunkLeg (evaluation SSet.{0} countableBC2 (WithTerminal.of (Discrete.mk i)))
    (ambientCofanMid n)
    (fun D ↦ cofanMidLeft PUnit.{1} (D.obj.obj WithTerminal.star)
      (fun j ↦ D.obj.obj (WithTerminal.of (Discrete.mk j)))
      (fun j ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk j))) i)
    (fun D E ↦ by
      apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro σ
      let σX := (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star).app m σ
      let σY (j : Fin n) :=
        (enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk j))).app m σ
      change (eHomWhiskerLeft SSet.{0} _ _).app m (σY i) =
        (eHomWhiskerRight SSet.{0} _ _).app m (ambientCofanMapSimplex D E m σ)
      rw [folk_eHomWhiskerLeft_app_simplex, folk_eHomWhiskerRight_app_simplex]
      refine CategoryTheory.Functor.ext (fun r ↦ congrArg Core.mk
        (cofanMidMap_left (G := PUnit.{1}) id (σX.obj r).of (fun j ↦ ((σY j).obj r).of)
          (fun j ↦ congrArg Core.of (Functor.congr_obj (ambientCofan_hSimplex D E m σ j) r)) i).symm)
        (fun r s hrs ↦ ?_)
      apply Core.hom_ext; apply NatTrans.ext; funext y
      conv_rhs => rw [core_conj_eqToHom_app]
      have hma := core_hom_eq_app (Functor.congr_hom (ambientCofan_hSimplex D E m σ i) hrs) y
      rw [core_conj_eqToHom_app] at hma
      change (E.obj.map (WithTerminal.homFrom (Discrete.mk i))).map (((σY i).map hrs).iso.hom.app y) =
        𝟙 _ ≫ (eqToHom _ ≫
          ((σX.map hrs).iso.hom.app ((D.obj.map (WithTerminal.homFrom (Discrete.mk i))).obj y)) ≫
            eqToHom _) ≫ 𝟙 _
      simpa using hma)
  right := mkChunkLeg (ambientCofanMid n) (evaluation SSet.{0} countableBC2 WithTerminal.star)
    (fun D ↦ cofanMidRight PUnit.{1} (D.obj.obj WithTerminal.star)
      (fun j ↦ D.obj.obj (WithTerminal.of (Discrete.mk j)))
      (fun j ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk j))))
    (fun D E ↦ by
      apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro σ
      let σX := (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star).app m σ
      let σY (j : Fin n) :=
        (enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk j))).app m σ
      change (eHomWhiskerLeft SSet.{0} _ _).app m (ambientCofanMapSimplex D E m σ) =
        (eHomWhiskerRight SSet.{0} _ _).app m σX
      rw [folk_eHomWhiskerLeft_app_simplex, folk_eHomWhiskerRight_app_simplex]
      refine CategoryTheory.Functor.ext (fun r ↦ congrArg Core.mk
        (cofanMidMap_right (G := PUnit.{1}) id (σX.obj r).of (fun j ↦ ((σY j).obj r).of)
          (fun j ↦ congrArg Core.of (Functor.congr_obj (ambientCofan_hSimplex D E m σ j) r))))
        (fun r s hrs ↦ ?_)
      apply Core.hom_ext; apply NatTrans.ext; funext u
      conv_rhs => rw [core_conj_eqToHom_app]
      change eqToHom _ ≫ ((σX.map hrs).iso.hom.app u.tgt) ≫ eqToHom _ =
        eqToHom _ ≫ ((σX.map hrs).iso.hom.app u.tgt) ≫ eqToHom _
      rfl)
  factors D i := by
    rw [mkChunkLeg_component, mkChunkLeg_component]
    exact cofanMid_factors PUnit.{1} _ _ _ i
  cofibration D := by
    simp only [mkChunkLeg_component]
    exact cofanMidLeft_sigmaDesc_cofibration PUnit.{1} (D.obj.obj WithTerminal.star)
      (fun i ↦ D.obj.obj (WithTerminal.of (Discrete.mk i)))
      (fun i ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk i)))
  trivialFibration D := by
    rw [mkChunkLeg_component]
    exact cofanMidRight_trivialFibration PUnit.{1} PUnit.unit _ _ _

theorem isChunk_countableBC2 : EnrichedChunk.IsChunk SSet.{0} countableBC2 where
  fan n := ⟨ambientFanFactorization n⟩
  cofan n := ⟨ambientCofanFactorization n⟩

/-! #### Diagram chunk `EnrichedChunk.IsChunk SSet.{0} (diagramsIn SSet.{0} C_BF countableBC2)` -/

/-- The unique object of `C_BF = BF`. -/
private abbrev starBF : IndexBF := UnitCopower.indexObj SSet.{0} (SingleObj.star FreeNat)

/-- Enriched diagrams `C_BF ⟶ FolkCat`. -/
abbrev DiagBF : Type 1 := EnrichedFunctorCategory SSet.{0} IndexBF FolkCat

private theorem eq_starBF (x : IndexBF) : x = starBF := rfl

/-- Evaluation of a `C_BF`-diagram at the unique object `∗`. -/
private abbrev valBF (F : DiagBF) : FolkCat := F.toEnrichedFunctor.obj starBF

/-- The `FreeNat`-action on `valBF F` extracted from `F : DiagBF`. -/
private abbrev actBF (F : DiagBF) (g : FreeNat) : valBF F ⟶ valBF F :=
  (UnitCopower.ordinaryDiagram SSet.{0} F).map
    (X := SingleObj.star FreeNat) (Y := SingleObj.star FreeNat) g

/-- Component of a morphism in `DiagBF` at the unique object `∗`. -/
private abbrev compBF {F G : DiagBF} (α : F ⟶ G) : valBF F ⟶ valBF G :=
  EnrichedFunctorCategory.component α starBF

private theorem compBF_comp {F G H : DiagBF} (α : F ⟶ G) (β : G ⟶ H) :
    compBF (α ≫ β) = compBF α ≫ compBF β :=
  EnrichedFunctorCategory.component_comp α β starBF

private theorem eHomEquiv_actBF (F : DiagBF) (g : FreeNat) :
    eHomEquiv SSet.{0} (actBF F g) =
      UnitCopower.indexHom SSet.{0} (x := SingleObj.star FreeNat) (y := SingleObj.star FreeNat) g ≫
        F.toEnrichedFunctor.map starBF starBF :=
  UnitCopower.eHomEquiv_ordinaryDiagram_map SSet.{0} F
    (x := SingleObj.star FreeNat) (y := SingleObj.star FreeNat) g

private theorem actBF_one (F : DiagBF) : actBF F 1 = 𝟙 (valBF F) :=
  (UnitCopower.ordinaryDiagram SSet.{0} F).map_id (SingleObj.star FreeNat)

private theorem actBF_mul (F : DiagBF) (h g : FreeNat) :
    actBF F (h * g) = actBF F g ≫ actBF F h :=
  (UnitCopower.ordinaryDiagram SSet.{0} F).map_comp
    (X := SingleObj.star FreeNat) (Y := SingleObj.star FreeNat) (Z := SingleObj.star FreeNat) g h

private theorem actBF_naturality {F G : DiagBF} (α : F ⟶ G) (g : FreeNat) :
    actBF F g ≫ compBF α = compBF α ≫ actBF G g :=
  (UnitCopower.ordinaryNatTrans SSet.{0} α).naturality
    (X := SingleObj.star FreeNat) (Y := SingleObj.star FreeNat) g

/-- Construct a `C_BF`-diagram from a category `X : FolkCat` with a left `FreeNat`-action. -/
private def mkDiagBF (X : FolkCat) (a : FreeNat → (X ⟶ X))
    (h1 : a 1 = 𝟙 X) (hmul : ∀ h g : FreeNat, a (h * g) = a g ≫ a h) : DiagBF :=
  UnitCopower.enrichDiagram SSet.{0}
    { obj _ := X
      map {_ _} g := a (show FreeNat from g)
      map_id _ := h1
      map_comp {_ _ _} g h := hmul (show FreeNat from h) (show FreeNat from g) }

private theorem actBF_mkDiagBF (X : FolkCat) (a : FreeNat → (X ⟶ X))
    (h1 : a 1 = 𝟙 X) (hmul : ∀ h g : FreeNat, a (h * g) = a g ≫ a h) (g : FreeNat) :
    actBF (mkDiagBF X a h1 hmul) g = a g := by
  apply (eHomEquiv SSet.{0}).injective
  rw [eHomEquiv_actBF]
  exact UnitCopower.indexHom_enrichDiagram_map SSet.{0} _
    (x := SingleObj.star FreeNat) (y := SingleObj.star FreeNat) g

/-- Construct a morphism in `DiagBF` from an equivariant morphism at `∗`. -/
private def mkHomBF {F G : DiagBF} (f : valBF F ⟶ valBF G)
    (hf : ∀ g : FreeNat, actBF F g ≫ f = f ≫ actBF G g) : F ⟶ G :=
  EnrichedFunctorCategory.homOfOrdinaryComponents (fun x ↦ eqToHom (by rw [eq_starBF x]) ≫ f ≫
      eqToHom (by rw [eq_starBF x])) (fun x y ↦ by
    obtain rfl : x = starBF := eq_starBF x
    obtain rfl : y = starBF := eq_starBF y
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply Sigma.hom_ext; intro g
    let g' : FreeNat := g
    change UnitCopower.indexHom SSet.{0} (x := SingleObj.star FreeNat)
          (y := SingleObj.star FreeNat) g' ≫
        (F.toEnrichedFunctor.map starBF starBF ≫ eHomWhiskerLeft SSet.{0} (valBF F) f) =
      UnitCopower.indexHom SSet.{0} (x := SingleObj.star FreeNat)
          (y := SingleObj.star FreeNat) g' ≫
        (G.toEnrichedFunctor.map starBF starBF ≫ eHomWhiskerRight SSet.{0} f (valBF G))
    rw [← Category.assoc, ← Category.assoc, ← eHomEquiv_actBF F g', ← eHomEquiv_actBF G g',
      ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight, hf g'])

private theorem compBF_mkHomBF {F G : DiagBF} (f : valBF F ⟶ valBF G)
    (hf : ∀ g : FreeNat, actBF F g ≫ f = f ≫ actBF G g) :
    compBF (mkHomBF f hf) = f := by
  rw [compBF, mkHomBF, EnrichedFunctorCategory.component_homOfOrdinaryComponents]
  simp

private theorem homBF_ext {F G : DiagBF} {α β : F ⟶ G} (h : compBF α = compBF β) : α = β :=
  EnrichedFunctorCategory.ordinaryComponent_ext fun x ↦ by
    obtain rfl : x = starBF := eq_starBF x
    exact h

/-- Projection from the enriched hom of `C_BF`-diagrams to the enriched hom at `∗`. -/
private abbrev diagramProjBF (F G : DiagBF) :
    (F ⟶[SSet.{0}] G) ⟶ (valBF F ⟶[SSet.{0}] valBF G) :=
  EnrichedFunctorCategory.diagramEnrichedHomProjection F.toEnrichedFunctor G.toEnrichedFunctor starBF

private theorem diagramProjBF_ext {F G : DiagBF} {K : SSet.{0}} {u v : K ⟶ (F ⟶[SSet.{0}] G)}
    (h : u ≫ diagramProjBF F G = v ≫ diagramProjBF F G) : u = v :=
  EnrichedFunctorCategory.diagramEnrichedHom_ext fun x ↦ by
    obtain rfl : x = starBF := eq_starBF x
    exact h

private theorem diagramProjBF_equivariant {F G : DiagBF} {K : SSet.{0}}
    (u : K ⟶ (F ⟶[SSet.{0}] G)) (g : FreeNat) :
    (u ≫ diagramProjBF F G) ≫ eHomWhiskerLeft SSet.{0} (valBF F) (actBF G g) =
      (u ≫ diagramProjBF F G) ≫ eHomWhiskerRight SSet.{0} (actBF F g) (valBF G) := by
  let p := EnrichedFunctorCategory.diagramEnrichedHomEquiv F.toEnrichedFunctor G.toEnrichedFunctor K u
  have hnat := p.naturality starBF starBF
  have hp : p.app starBF = u ≫ diagramProjBF F G :=
    EnrichedFunctorCategory.diagramEnrichedHomEquiv_app F.toEnrichedFunctor G.toEnrichedFunctor u starBF
  rw [hp] at hnat
  have hpre := (K ◁ UnitCopower.indexHom SSet.{0} (x := SingleObj.star FreeNat)
    (y := SingleObj.star FreeNat) g) ≫= hnat
  apply (cancel_epi (ρ_ K).hom).1
  have hL : (K ◁ UnitCopower.indexHom SSet.{0} (x := SingleObj.star FreeNat)
        (y := SingleObj.star FreeNat) g) ≫
        (β_ K (starBF ⟶[SSet.{0}] starBF)).hom ≫
        ((F.toEnrichedFunctor.map starBF starBF ⊗ₘ (u ≫ diagramProjBF F G)) ≫
          eComp SSet.{0} (valBF F) (valBF F) (valBF G)) =
      (ρ_ K).hom ≫ (u ≫ diagramProjBF F G) ≫ eHomWhiskerRight SSet.{0} (actBF F g) (valBF G) := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc,
      ← MonoidalCategory.tensorHom_id, Category.assoc, ← Category.assoc (_ ⊗ₘ 𝟙 K),
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, ← eHomEquiv_actBF F g,
      eHomWhiskerRight, braiding_tensorUnit_right, Category.assoc,
      MonoidalCategory.tensorHom_def', Category.assoc,
      ← MonoidalCategory.leftUnitor_inv_naturality_assoc, Category.assoc]
  have hR : (K ◁ UnitCopower.indexHom SSet.{0} (x := SingleObj.star FreeNat)
        (y := SingleObj.star FreeNat) g) ≫
        ((u ≫ diagramProjBF F G) ⊗ₘ G.toEnrichedFunctor.map starBF starBF) ≫
          eComp SSet.{0} (valBF F) (valBF G) (valBF G) =
      (ρ_ K).hom ≫ (u ≫ diagramProjBF F G) ≫ eHomWhiskerLeft SSet.{0} (valBF F) (actBF G g) := by
    rw [← MonoidalCategory.id_tensorHom, ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, ← eHomEquiv_actBF G g,
      eHomWhiskerLeft, MonoidalCategory.tensorHom_def, Category.assoc]
    rw [← Category.assoc (ρ_ K).hom, ← MonoidalCategory.rightUnitor_naturality,
      Category.assoc, Iso.hom_inv_id_assoc]
  exact hR.symm.trans (hpre.symm.trans hL)

/-- Lift an equivariant map `K ⟶ (valBF F ⟶[SSet] valBF G)` to `K ⟶ (F ⟶[SSet] G)`. -/
private def diagramHomLiftBF (F G : DiagBF) {K : SSet.{0}}
    (p : K ⟶ (valBF F ⟶[SSet.{0}] valBF G))
    (hp : ∀ g : FreeNat,
      p ≫ eHomWhiskerLeft SSet.{0} (valBF F) (actBF G g) =
      p ≫ eHomWhiskerRight SSet.{0} (actBF F g) (valBF G)) :
    K ⟶ (F ⟶[SSet.{0}] G) :=
  (EnrichedFunctorCategory.diagramEnrichedHomEquiv F.toEnrichedFunctor G.toEnrichedFunctor K).symm
    ⟨fun x ↦ p ≫ eqToHom (by rw [eq_starBF x]), fun x y ↦ by
      obtain rfl : x = starBF := eq_starBF x
      obtain rfl : y = starBF := eq_starBF y
      simp only [eqToHom_refl, Category.comp_id]
      change (β_ K (starBF ⟶[SSet.{0}] starBF)).hom ≫
          ((F.toEnrichedFunctor.map starBF starBF ⊗ₘ p) ≫
            eComp SSet.{0} (valBF F) (valBF F) (valBF G)) =
        (p ⊗ₘ G.toEnrichedFunctor.map starBF starBF) ≫
          eComp SSet.{0} (valBF F) (valBF G) (valBF G)
      let hc := Limits.isColimitOfPreserves (MonoidalCategory.tensorLeft K)
        (coproductIsCoproduct (fun _ : FreeNat ↦ 𝟙_ SSet.{0}))
      apply hc.hom_ext
      rintro ⟨g⟩
      change (K ◁ UnitCopower.indexHom SSet.{0} (x := SingleObj.star FreeNat)
            (y := SingleObj.star FreeNat) g) ≫
          (β_ K (starBF ⟶[SSet.{0}] starBF)).hom ≫
          ((F.toEnrichedFunctor.map starBF starBF ⊗ₘ p) ≫
            eComp SSet.{0} (valBF F) (valBF F) (valBF G)) =
        (K ◁ UnitCopower.indexHom SSet.{0} (x := SingleObj.star FreeNat)
            (y := SingleObj.star FreeNat) g) ≫
          (p ⊗ₘ G.toEnrichedFunctor.map starBF starBF) ≫
            eComp SSet.{0} (valBF F) (valBF G) (valBF G)
      have hL : (K ◁ UnitCopower.indexHom SSet.{0} (x := SingleObj.star FreeNat)
            (y := SingleObj.star FreeNat) g) ≫
            (β_ K (starBF ⟶[SSet.{0}] starBF)).hom ≫
            ((F.toEnrichedFunctor.map starBF starBF ⊗ₘ p) ≫
              eComp SSet.{0} (valBF F) (valBF F) (valBF G)) =
          (ρ_ K).hom ≫ p ≫ eHomWhiskerRight SSet.{0} (actBF F g) (valBF G) := by
        rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc,
          ← MonoidalCategory.tensorHom_id, ← Category.assoc (_ ⊗ₘ 𝟙 K),
          MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, ← eHomEquiv_actBF F g,
          eHomWhiskerRight, braiding_tensorUnit_right, Category.assoc,
          MonoidalCategory.tensorHom_def', Category.assoc,
          ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
      have hR : (K ◁ UnitCopower.indexHom SSet.{0} (x := SingleObj.star FreeNat)
            (y := SingleObj.star FreeNat) g) ≫
            (p ⊗ₘ G.toEnrichedFunctor.map starBF starBF) ≫
              eComp SSet.{0} (valBF F) (valBF G) (valBF G) =
          (ρ_ K).hom ≫ p ≫ eHomWhiskerLeft SSet.{0} (valBF F) (actBF G g) := by
        rw [← MonoidalCategory.id_tensorHom, ← Category.assoc,
          MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, ← eHomEquiv_actBF G g,
          eHomWhiskerLeft, MonoidalCategory.tensorHom_def, Category.assoc]
        rw [← Category.assoc (ρ_ K).hom, ← MonoidalCategory.rightUnitor_naturality,
          Category.assoc, Iso.hom_inv_id_assoc]
      rw [hL, hR, hp g]⟩

private theorem diagramHomLiftBF_proj (F G : DiagBF) {K : SSet.{0}}
    (p : K ⟶ (valBF F ⟶[SSet.{0}] valBF G))
    (hp : ∀ g : FreeNat,
      p ≫ eHomWhiskerLeft SSet.{0} (valBF F) (actBF G g) =
      p ≫ eHomWhiskerRight SSet.{0} (actBF F g) (valBF G)) :
    diagramHomLiftBF F G p hp ≫ diagramProjBF F G = p := by
  rw [diagramHomLiftBF, diagramProjBF,
    EnrichedFunctorCategory.diagramEnrichedHomEquiv_symm_projection]
  simp

private theorem eHomWhiskerLeft_diagramProjBF {F G H : DiagBF} (α : G ⟶ H) :
    eHomWhiskerLeft SSet.{0} F α ≫ diagramProjBF F H =
      diagramProjBF F G ≫ eHomWhiskerLeft SSet.{0} (valBF F) (compBF α) := by
  rw [eHomWhiskerLeft, eHomWhiskerLeft, Category.assoc, Category.assoc,
    EnrichedFunctorCategory.diagram_eComp_π, ← Category.assoc (_ ◁ _),
    ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
    EnrichedFunctorCategory.diagram_eHomEquiv_π]
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← Category.assoc (ρ_ _).inv,
    ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc]

private theorem eHomWhiskerRight_diagramProjBF {F G H : DiagBF} (α : F ⟶ G) :
    eHomWhiskerRight SSet.{0} α H ≫ diagramProjBF F H =
      diagramProjBF G H ≫ eHomWhiskerRight SSet.{0} (compBF α) (valBF H) := by
  rw [eHomWhiskerRight, eHomWhiskerRight, Category.assoc, Category.assoc,
    EnrichedFunctorCategory.diagram_eComp_π, ← Category.assoc (_ ▷ _),
    ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
    EnrichedFunctorCategory.diagram_eHomEquiv_π]
  rw [MonoidalCategory.tensorHom_def', Category.assoc, ← Category.assoc (λ_ _).inv,
    ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]

/-! ##### `FanMid FreeNat` on `DiagBF` and projective lifting -/

private def fanMidDiagramAct {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF} (φ : ∀ i : Fin n, X ⟶ Y i)
    (g : FreeNat) :
    FanMidCat FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i)) ⟶
      FanMidCat FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i)) :=
  fanMidMap (G := FreeNat) (g * ·) (actBF X g) (fun i ↦ actBF (Y i) g)
    (fun i ↦ actBF_naturality (φ i) g)

private def fanMidDiagram {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF} (φ : ∀ i : Fin n, X ⟶ Y i) :
    DiagBF :=
  mkDiagBF (FanMidCat FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i)))
    (fanMidDiagramAct φ)
    (by
      have h1 : (fun k : FreeNat ↦ (1 : FreeNat) * k) = id := funext one_mul
      have hgen : ∀ (μ : FreeNat → FreeNat) (hμ : μ = id)
          (F : valBF X ⟶ valBF X) (hF : F = 𝟙 (valBF X))
          (G : ∀ i, valBF (Y i) ⟶ valBF (Y i)) (hG : G = fun i ↦ 𝟙 (valBF (Y i)))
          (hc : ∀ i, F ⋙ compBF (φ i) = compBF (φ i) ⋙ G i),
          fanMidMap (G := FreeNat) μ F G hc = 𝟙 _ := by
        rintro _ rfl _ rfl _ rfl _; exact fanMidMap_id
      exact hgen _ h1 _ (actBF_one X) _ (funext fun i ↦ actBF_one (Y i)) _)
    (fun h g ↦ by
      have hmul : (fun k : FreeNat ↦ (h * g) * k) = (h * ·) ∘ (g * ·) :=
        funext fun k ↦ mul_assoc h g k
      have hgen : ∀ (μ : FreeNat → FreeNat) (hμ : μ = (h * ·) ∘ (g * ·))
          (F : valBF X ⟶ valBF X) (hF : F = actBF X g ≫ actBF X h)
          (G : ∀ i, valBF (Y i) ⟶ valBF (Y i)) (hG : G = fun i ↦ actBF (Y i) g ≫ actBF (Y i) h)
          (hc : ∀ i, F ⋙ compBF (φ i) = compBF (φ i) ⋙ G i),
          fanMidMap (G := FreeNat) μ F G hc =
            fanMidDiagramAct φ g ≫ fanMidDiagramAct φ h := by
        rintro _ rfl _ rfl _ rfl hc
        exact fanMidMap_comp (g * ·) (h * ·) (actBF X g) (fun i ↦ actBF (Y i) g)
          (fun i ↦ actBF_naturality (φ i) g)
          (actBF X h) (fun i ↦ actBF (Y i) h) (fun i ↦ actBF_naturality (φ i) h) hc
      exact hgen _ hmul _ (actBF_mul X h g) _ (funext fun i ↦ actBF_mul (Y i) h g) _)

private theorem actBF_fanMidDiagram {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF}
    (φ : ∀ i : Fin n, X ⟶ Y i) (g : FreeNat) :
    actBF (fanMidDiagram φ) g = fanMidDiagramAct φ g :=
  actBF_mkDiagBF _ _ _ _ g

private def fanMidDiagramLeft {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF} (φ : ∀ i : Fin n, X ⟶ Y i) :
    X ⟶ fanMidDiagram φ :=
  mkHomBF (fanMidLeft FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i)))
    (fun g ↦ by
      rw [actBF_fanMidDiagram]
      exact (fanMidMap_left (g * ·) (actBF X g) (fun i ↦ actBF (Y i) g)
        (fun i ↦ actBF_naturality (φ i) g)).symm)

private def fanMidDiagramRight {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF} (φ : ∀ i : Fin n, X ⟶ Y i)
    (i : Fin n) : fanMidDiagram φ ⟶ Y i :=
  mkHomBF (fanMidRight FreeNat (valBF X) (fun j ↦ valBF (Y j)) (fun j ↦ compBF (φ j)) i)
    (fun g ↦ by
      rw [actBF_fanMidDiagram]
      exact fanMidMap_right (g * ·) (actBF X g) (fun j ↦ actBF (Y j) g)
        (fun j ↦ actBF_naturality (φ j) g) i)

private theorem compBF_fanMidDiagramLeft {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF}
    (φ : ∀ i : Fin n, X ⟶ Y i) :
    compBF (fanMidDiagramLeft φ) =
      fanMidLeft FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i)) :=
  compBF_mkHomBF _ _

private theorem compBF_fanMidDiagramRight {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF}
    (φ : ∀ i : Fin n, X ⟶ Y i) (i : Fin n) :
    compBF (fanMidDiagramRight φ i) =
      fanMidRight FreeNat (valBF X) (fun j ↦ valBF (Y j)) (fun j ↦ compBF (φ j)) i :=
  compBF_mkHomBF _ _

private theorem fanMidDiagram_factors {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF}
    (φ : ∀ i : Fin n, X ⟶ Y i) (i : Fin n) :
    fanMidDiagramLeft φ ≫ fanMidDiagramRight φ i = φ i := by
  apply homBF_ext
  rw [compBF_comp, compBF_fanMidDiagramLeft, compBF_fanMidDiagramRight]
  exact fanMid_factors FreeNat _ _ _ i

/-- Shift an extra object of `FanMid FreeNat` by `k : FreeNat`. -/
private def fanExtraShift {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF} (φ : ∀ i : Fin n, X ⟶ Y i)
    (k : FreeNat) (e : FanExtra FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i))) :
    FanExtra FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i)) :=
  ⟨k * e.g, (actBF X k).obj e.x, fun i ↦ (actBF (Y i) k).obj (e.y i),
    fun i ↦ eqToIso (Functor.congr_obj (actBF_naturality (φ i) k) e.x) ≪≫
      (actBF (Y i) k).mapIso (e.α i)⟩

private theorem fanExtraShift_one {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF}
    (φ : ∀ i : Fin n, X ⟶ Y i)
    (e : FanExtra FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i))) :
    fanExtraShift φ 1 e = e := by
  have h := Functor.congr_obj ((actBF_fanMidDiagram φ 1).symm.trans (actBF_one (fanMidDiagram φ)))
    ⟨Sum.inr e⟩
  exact Sum.inr.inj (congrArg FanMid.val h)

private theorem fanExtraShift_mul {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF}
    (φ : ∀ i : Fin n, X ⟶ Y i) (h g : FreeNat)
    (e : FanExtra FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i))) :
    fanExtraShift φ (h * g) e = fanExtraShift φ h (fanExtraShift φ g e) := by
  have hm := Functor.congr_obj
    ((actBF_fanMidDiagram φ (h * g)).symm.trans
      ((actBF_mul (fanMidDiagram φ) h g).trans
        (by rw [actBF_fanMidDiagram, actBF_fanMidDiagram]))) ⟨Sum.inr e⟩
  exact Sum.inr.inj (congrArg FanMid.val hm)

/-- **Projective lifting lemma for `FanMid FreeNat` (Hub #3965)**:
`fanMidDiagramLeft φ : X ⟶ fanMidDiagram φ` is a projective cofibration in `FolkCat^{C_BF}`. -/
private theorem fanMidDiagramLeft_projectiveCofibration {X : DiagBF} {n : ℕ}
    {Y : Fin n → DiagBF} (φ : ∀ i : Fin n, X ⟶ Y i) :
    EnrichedFunctorCategory.projectiveCofibrations (fanMidDiagramLeft φ) := by
  intro U V Q hQ
  have hQstar : trivialFibrations FolkCat (compBF Q) := ⟨hQ.1 starBF, hQ.2 starBF⟩
  rw [folkTrivialFibration_iff] at hQstar
  obtain ⟨hsurj, ⟨Q_ff⟩⟩ := hQstar
  constructor
  intro f h sq
  let base (e : FanExtra FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i))) :=
    fanExtraShift φ e.g⁻¹ e
  have hbase_shift (k : FreeNat) (e) : base (fanExtraShift φ k e) = base e := by
    change fanExtraShift φ (k * e.g)⁻¹ (fanExtraShift φ k e) = fanExtraShift φ e.g⁻¹ e
    rw [← fanExtraShift_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hshift_base (e) : fanExtraShift φ e.g (base e) = e := by
    change fanExtraShift φ e.g (fanExtraShift φ e.g⁻¹ e) = e
    rw [← fanExtraShift_mul, mul_inv_cancel, fanExtraShift_one]
  let lObj (u : FanMid FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i))) :
      (valBF U).Carrier :=
    Sum.elim (fun x ↦ (compBF f).obj x)
      (fun e ↦ (actBF U e.g).obj (hsurj ((compBF h).obj ⟨Sum.inr (base e)⟩)).choose) u.val
  have hlQ (u) : (compBF Q).obj (lObj u) = (compBF h).obj u := by
    rcases u with ⟨x | e⟩
    · have hw := congrArg compBF sq.w
      rw [compBF_comp, compBF_comp, compBF_fanMidDiagramLeft] at hw
      exact Functor.congr_obj hw x
    · change (actBF U e.g ≫ compBF Q).obj _ = (compBF h).obj ⟨Sum.inr e⟩
      rw [Functor.congr_obj (actBF_naturality Q e.g) _]
      change (actBF V e.g).obj ((compBF Q).obj _) = (compBF h).obj ⟨Sum.inr e⟩
      rw [(hsurj ((compBF h).obj ⟨Sum.inr (base e)⟩)).choose_spec]
      have hh := Functor.congr_obj (actBF_naturality h e.g) ⟨Sum.inr (base e)⟩
      rw [actBF_fanMidDiagram] at hh
      change (compBF h ≫ actBF V e.g).obj ⟨Sum.inr (base e)⟩ = (compBF h).obj ⟨Sum.inr e⟩
      rw [← hh]
      exact congrArg (fun z ↦ (compBF h).obj ⟨Sum.inr z⟩) (hshift_base e)
  have hlEquiv (k : FreeNat) (u) :
      (actBF U k).obj (lObj u) = lObj ((fanMidDiagramAct φ k).obj u) := by
    rcases u with ⟨x | e⟩
    · exact Functor.congr_obj (actBF_naturality f k).symm x
    · change (actBF U k).obj ((actBF U e.g).obj _) =
        (actBF U (k * e.g)).obj (hsurj ((compBF h).obj ⟨Sum.inr (base (fanExtraShift φ k e))⟩)).choose
      rw [hbase_shift k e]
      exact (Functor.congr_obj (actBF_mul U k e.g) _).symm
  let lStar : valBF (fanMidDiagram φ) ⟶ valBF U :=
    { obj := lObj
      map {a b} α := Q_ff.preimage (eqToHom (hlQ a) ≫ (compBF h).map α ≫ eqToHom (hlQ b).symm)
      map_id a := Q_ff.map_injective (by simp)
      map_comp {a b c} α β := Q_ff.map_injective (by simp [Category.assoc]) }
  have hlNat (k : FreeNat) : actBF (fanMidDiagram φ) k ≫ lStar = lStar ≫ actBF U k := by
    rw [actBF_fanMidDiagram]
    refine CategoryTheory.Functor.ext (fun u ↦ (hlEquiv k u).symm) (fun a b α ↦ ?_)
    apply Q_ff.map_injective
    have h1 := Q_ff.map_preimage (eqToHom (hlQ ((fanMidDiagramAct φ k).obj a)) ≫
      (compBF h).map ((fanMidDiagramAct φ k).map α) ≫
      eqToHom (hlQ ((fanMidDiagramAct φ k).obj b)).symm)
    have hnatH : fanMidDiagramAct φ k ≫ compBF h = compBF h ≫ actBF V k :=
      (actBF_fanMidDiagram φ k).symm ▸ actBF_naturality h k
    have h2 := Functor.congr_hom (actBF_naturality Q k) (lStar.map α)
    have h3 := Functor.congr_hom hnatH α
    change (compBF Q).map (Q_ff.preimage _) =
      (compBF Q).map (eqToHom (hlEquiv k a).symm ≫ (actBF U k).map (lStar.map α) ≫
        eqToHom (hlEquiv k b))
    rw [h1, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    have h4 : (compBF Q).map (lStar.map α) =
        eqToHom (hlQ a) ≫ (compBF h).map α ≫ eqToHom (hlQ b).symm :=
      Q_ff.map_preimage _
    have hL : (compBF h).map ((fanMidDiagramAct φ k).map α) =
        eqToHom (Functor.congr_obj hnatH a) ≫
          (actBF V k).map ((compBF h).map α) ≫
          eqToHom (Functor.congr_obj hnatH b).symm := h3
    have hR : (compBF Q).map ((actBF U k).map (lStar.map α)) =
        eqToHom (Functor.congr_obj (actBF_naturality Q k) (lStar.obj a)) ≫
          (actBF V k).map ((compBF Q).map (lStar.map α)) ≫
          eqToHom (Functor.congr_obj (actBF_naturality Q k) (lStar.obj b)).symm := h2
    rw [hL, hR, h4, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    simp [Category.assoc]
  let l : fanMidDiagram φ ⟶ U := mkHomBF lStar hlNat
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply homBF_ext
    rw [compBF_comp, compBF_fanMidDiagramLeft, compBF_mkHomBF]
    have hsq := congrArg compBF sq.w
    rw [compBF_comp, compBF_comp, compBF_fanMidDiagramLeft] at hsq
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y α ↦ ?_)
    apply Q_ff.map_injective
    have h1 := Q_ff.map_preimage (eqToHom (hlQ ⟨Sum.inl x⟩) ≫
      (compBF h).map ((fanMidLeft FreeNat _ _ _).map α) ≫ eqToHom (hlQ ⟨Sum.inl y⟩).symm)
    have h2 := Functor.congr_hom hsq α
    change (compBF Q).map (Q_ff.preimage _) =
      (compBF Q).map (eqToHom rfl ≫ (compBF f).map α ≫ eqToHom rfl)
    rw [h1]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change eqToHom (Functor.congr_obj hsq x) ≫
      (fanMidLeft FreeNat _ _ _ ≫ compBF h).map α ≫ eqToHom (Functor.congr_obj hsq y).symm =
      (compBF f ≫ compBF Q).map α
    rw [h2]
  · apply homBF_ext
    rw [compBF_comp, compBF_mkHomBF]
    refine CategoryTheory.Functor.ext hlQ (fun a b α ↦ ?_)
    change (compBF Q).map (Q_ff.preimage _) = eqToHom (hlQ a) ≫ (compBF h).map α ≫ eqToHom (hlQ b).symm
    exact Q_ff.map_preimage _

private theorem fanMidDiagramRight_piLift_projectiveFibration {X : DiagBF} {n : ℕ}
    {Y : Fin n → DiagBF} [HasProduct Y] (φ : ∀ i : Fin n, X ⟶ Y i) :
    EnrichedFunctorCategory.projectiveFibrations (Pi.lift (fanMidDiagramRight φ)) := by
  intro x
  obtain rfl : x = starBF := eq_starBF x
  let E : DiagBF ⥤ FolkCat := EnrichedFunctorCategory.evaluation (V := SSet.{0}) starBF
  let : E.IsRightAdjoint := (folkEnrichedTensors.freeEvaluationAdjunction starBF).isRightAdjoint
  have hpi : Pi.lift (fun i : Fin n ↦ compBF (fanMidDiagramRight φ i)) =
      E.map (Pi.lift (fanMidDiagramRight φ)) ≫ piComparison E Y := by
    rw [map_lift_piComparison]
  have hfib : fibrations FolkCat (Pi.lift (fun i : Fin n ↦ compBF (fanMidDiagramRight φ i))) := by
    have hfun : (fun i : Fin n ↦ compBF (fanMidDiagramRight φ i)) =
        fun i : Fin n ↦ fanMidRight FreeNat (valBF X) (fun j ↦ valBF (Y j))
          (fun j ↦ compBF (φ j)) i :=
      funext fun i ↦ compBF_mkHomBF _ _
    rw [hfun]
    exact fanMidRight_piLift_fibration FreeNat 1 (valBF X) (fun j ↦ valBF (Y j))
      (fun j ↦ compBF (φ j))
  have heq : E.map (Pi.lift (fanMidDiagramRight φ)) =
      Pi.lift (fun i : Fin n ↦ compBF (fanMidDiagramRight φ i)) ≫ inv (piComparison E Y) := by
    rw [hpi, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  change fibrations FolkCat (E.map (Pi.lift (fanMidDiagramRight φ)))
  rw [heq]
  exact MorphismProperty.comp_mem _ _ _ hfib (MorphismProperty.of_isIso _ _)

/-! ##### `CofanMid FreeNat` on `DiagBF` and projective lifting -/

private def cofanMidDiagramAct {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF}
    (φ : ∀ i : Fin n, Y i ⟶ X) (g : FreeNat) :
    CofanMidCat FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i)) ⟶
      CofanMidCat FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i)) :=
  cofanMidMap (G := FreeNat) (g * ·) (actBF X g) (fun i ↦ actBF (Y i) g)
    (fun i ↦ actBF_naturality (φ i) g)

private def cofanMidDiagram {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF}
    (φ : ∀ i : Fin n, Y i ⟶ X) : DiagBF :=
  mkDiagBF (CofanMidCat FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i)))
    (cofanMidDiagramAct φ)
    (by
      have h1 : (fun k : FreeNat ↦ (1 : FreeNat) * k) = id := funext one_mul
      have hgen : ∀ (μ : FreeNat → FreeNat) (hμ : μ = id)
          (F : valBF X ⟶ valBF X) (hF : F = 𝟙 (valBF X))
          (G : ∀ i, valBF (Y i) ⟶ valBF (Y i)) (hG : G = fun i ↦ 𝟙 (valBF (Y i)))
          (hc : ∀ i, G i ⋙ compBF (φ i) = compBF (φ i) ⋙ F),
          cofanMidMap (G := FreeNat) μ F G hc = 𝟙 _ := by
        rintro _ rfl _ rfl _ rfl _; exact cofanMidMap_id
      exact hgen _ h1 _ (actBF_one X) _ (funext fun i ↦ actBF_one (Y i)) _)
    (fun h g ↦ by
      have hmul : (fun k : FreeNat ↦ (h * g) * k) = (h * ·) ∘ (g * ·) :=
        funext fun k ↦ mul_assoc h g k
      have hgen : ∀ (μ : FreeNat → FreeNat) (hμ : μ = (h * ·) ∘ (g * ·))
          (F : valBF X ⟶ valBF X) (hF : F = actBF X g ≫ actBF X h)
          (G : ∀ i, valBF (Y i) ⟶ valBF (Y i)) (hG : G = fun i ↦ actBF (Y i) g ≫ actBF (Y i) h)
          (hc : ∀ i, G i ⋙ compBF (φ i) = compBF (φ i) ⋙ F),
          cofanMidMap (G := FreeNat) μ F G hc =
            cofanMidDiagramAct φ g ≫ cofanMidDiagramAct φ h := by
        rintro _ rfl _ rfl _ rfl hc
        exact cofanMidMap_comp (g * ·) (h * ·) (actBF X g) (fun i ↦ actBF (Y i) g)
          (fun i ↦ actBF_naturality (φ i) g)
          (actBF X h) (fun i ↦ actBF (Y i) h) (fun i ↦ actBF_naturality (φ i) h) hc
      exact hgen _ hmul _ (actBF_mul X h g) _ (funext fun i ↦ actBF_mul (Y i) h g) _)

private theorem actBF_cofanMidDiagram {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF}
    (φ : ∀ i : Fin n, Y i ⟶ X) (g : FreeNat) :
    actBF (cofanMidDiagram φ) g = cofanMidDiagramAct φ g :=
  actBF_mkDiagBF _ _ _ _ g

private def cofanMidDiagramLeft {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF}
    (φ : ∀ i : Fin n, Y i ⟶ X) (i : Fin n) : Y i ⟶ cofanMidDiagram φ :=
  mkHomBF (cofanMidLeft FreeNat (valBF X) (fun j ↦ valBF (Y j)) (fun j ↦ compBF (φ j)) i)
    (fun g ↦ by
      rw [actBF_cofanMidDiagram]
      exact (cofanMidMap_left (g * ·) (actBF X g) (fun j ↦ actBF (Y j) g)
        (fun j ↦ actBF_naturality (φ j) g) i).symm)

private def cofanMidDiagramRight {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF}
    (φ : ∀ i : Fin n, Y i ⟶ X) : cofanMidDiagram φ ⟶ X :=
  mkHomBF (cofanMidRight FreeNat (valBF X) (fun j ↦ valBF (Y j)) (fun j ↦ compBF (φ j)))
    (fun g ↦ by
      rw [actBF_cofanMidDiagram]
      exact cofanMidMap_right (g * ·) (actBF X g) (fun j ↦ actBF (Y j) g)
        (fun j ↦ actBF_naturality (φ j) g))

private theorem compBF_cofanMidDiagramLeft {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF}
    (φ : ∀ i : Fin n, Y i ⟶ X) (i : Fin n) :
    compBF (cofanMidDiagramLeft φ i) =
      cofanMidLeft FreeNat (valBF X) (fun j ↦ valBF (Y j)) (fun j ↦ compBF (φ j)) i :=
  compBF_mkHomBF _ _

private theorem compBF_cofanMidDiagramRight {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF}
    (φ : ∀ i : Fin n, Y i ⟶ X) :
    compBF (cofanMidDiagramRight φ) =
      cofanMidRight FreeNat (valBF X) (fun j ↦ valBF (Y j)) (fun j ↦ compBF (φ j)) :=
  compBF_mkHomBF _ _

private theorem cofanMidDiagram_factors {X : DiagBF} {n : ℕ} {Y : Fin n → DiagBF}
    (φ : ∀ i : Fin n, Y i ⟶ X) (i : Fin n) :
    cofanMidDiagramLeft φ i ≫ cofanMidDiagramRight φ = φ i := by
  apply homBF_ext
  rw [compBF_comp, compBF_cofanMidDiagramLeft, compBF_cofanMidDiagramRight]
  exact cofanMid_factors FreeNat _ _ _ i

/-- **Projective lifting lemma for `CofanMid FreeNat` (Hub #3965)**:
`Sigma.desc (cofanMidDiagramLeft φ)` is a projective cofibration in `FolkCat^{C_BF}`. -/
private theorem cofanMidDiagramLeft_sigmaDesc_projectiveCofibration {X : DiagBF} {n : ℕ}
    {Y : Fin n → DiagBF} [HasCoproduct Y] (φ : ∀ i : Fin n, Y i ⟶ X) :
    EnrichedFunctorCategory.projectiveCofibrations (Sigma.desc (cofanMidDiagramLeft φ)) := by
  intro U V Q hQ
  have hQstar : trivialFibrations FolkCat (compBF Q) := ⟨hQ.1 starBF, hQ.2 starBF⟩
  rw [folkTrivialFibration_iff] at hQstar
  obtain ⟨hsurj, ⟨Q_ff⟩⟩ := hQstar
  constructor
  intro f h sq
  let lObj (u : CofanMid FreeNat (valBF X) (fun i ↦ valBF (Y i)) (fun i ↦ compBF (φ i))) :
      (valBF U).Carrier :=
    Sum.elim (fun p ↦ (compBF (Sigma.ι Y p.1 ≫ f)).obj p.2)
      (fun p ↦ (actBF U p.1).obj
        (hsurj ((compBF h).obj ⟨Sum.inr (1, (actBF X p.1⁻¹).obj p.2)⟩)).choose) u.val
  have hlQ (u) : (compBF Q).obj (lObj u) = (compBF h).obj u := by
    rcases u with ⟨⟨i, y⟩ | ⟨g, x⟩⟩
    · have hwi : (Sigma.ι Y i ≫ f) ≫ Q = cofanMidDiagramLeft φ i ≫ h := by
        have := Sigma.ι Y i ≫= sq.w
        simpa [Category.assoc] using this
      have hw := congrArg compBF hwi
      rw [compBF_comp (Sigma.ι Y i ≫ f) Q, compBF_comp (cofanMidDiagramLeft φ i) h,
        compBF_cofanMidDiagramLeft] at hw
      exact Functor.congr_obj hw y
    · change (actBF U g ≫ compBF Q).obj _ = (compBF h).obj ⟨Sum.inr (g, x)⟩
      rw [Functor.congr_obj (actBF_naturality Q g) _]
      change (actBF V g).obj ((compBF Q).obj _) = (compBF h).obj ⟨Sum.inr (g, x)⟩
      rw [(hsurj ((compBF h).obj ⟨Sum.inr (1, (actBF X g⁻¹).obj x)⟩)).choose_spec]
      have hh := Functor.congr_obj (actBF_naturality h g) ⟨Sum.inr (1, (actBF X g⁻¹).obj x)⟩
      rw [actBF_cofanMidDiagram] at hh
      change (compBF h ≫ actBF V g).obj ⟨Sum.inr (1, (actBF X g⁻¹).obj x)⟩ =
        (compBF h).obj ⟨Sum.inr (g, x)⟩
      rw [← hh]
      have hgx : (actBF X g).obj ((actBF X g⁻¹).obj x) = x := by
        change (actBF X g⁻¹ ≫ actBF X g).obj x = x
        rw [← Functor.congr_obj (actBF_mul X g g⁻¹) x, mul_inv_cancel, actBF_one]; rfl
      change (compBF h).obj ⟨Sum.inr (g * 1, (actBF X g).obj ((actBF X g⁻¹).obj x))⟩ = _
      rw [mul_one, hgx]
  have hlEquiv (k : FreeNat) (u) :
      (actBF U k).obj (lObj u) = lObj ((cofanMidDiagramAct φ k).obj u) := by
    rcases u with ⟨⟨i, y⟩ | ⟨g, x⟩⟩
    · exact Functor.congr_obj (actBF_naturality (Sigma.ι Y i ≫ f) k).symm y
    · change (actBF U k).obj ((actBF U g).obj _) =
        (actBF U (k * g)).obj
          (hsurj ((compBF h).obj ⟨Sum.inr (1, (actBF X (k * g)⁻¹).obj ((actBF X k).obj x))⟩)).choose
      have hinv : (actBF X (k * g)⁻¹).obj ((actBF X k).obj x) = (actBF X g⁻¹).obj x := by
        change (actBF X k ≫ actBF X (k * g)⁻¹).obj x = (actBF X g⁻¹).obj x
        rw [← Functor.congr_obj (actBF_mul X (k * g)⁻¹ k) x, mul_inv_rev, mul_assoc,
          inv_mul_cancel, mul_one]
      rw [hinv]
      exact (Functor.congr_obj (actBF_mul U k g) _).symm
  let lStar : valBF (cofanMidDiagram φ) ⟶ valBF U :=
    { obj := lObj
      map {a b} α := Q_ff.preimage (eqToHom (hlQ a) ≫ (compBF h).map α ≫ eqToHom (hlQ b).symm)
      map_id a := Q_ff.map_injective (by simp)
      map_comp {a b c} α β := Q_ff.map_injective (by simp [Category.assoc]) }
  have hlNat (k : FreeNat) : actBF (cofanMidDiagram φ) k ≫ lStar = lStar ≫ actBF U k := by
    rw [actBF_cofanMidDiagram]
    refine CategoryTheory.Functor.ext (fun u ↦ (hlEquiv k u).symm) (fun a b α ↦ ?_)
    apply Q_ff.map_injective
    have h1 := Q_ff.map_preimage (eqToHom (hlQ ((cofanMidDiagramAct φ k).obj a)) ≫
      (compBF h).map ((cofanMidDiagramAct φ k).map α) ≫
      eqToHom (hlQ ((cofanMidDiagramAct φ k).obj b)).symm)
    have hnatH : cofanMidDiagramAct φ k ≫ compBF h = compBF h ≫ actBF V k :=
      (actBF_cofanMidDiagram φ k).symm ▸ actBF_naturality h k
    have h2 := Functor.congr_hom (actBF_naturality Q k) (lStar.map α)
    have h3 := Functor.congr_hom hnatH α
    change (compBF Q).map (Q_ff.preimage _) =
      (compBF Q).map (eqToHom (hlEquiv k a).symm ≫ (actBF U k).map (lStar.map α) ≫
        eqToHom (hlEquiv k b))
    rw [h1, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    have h4 : (compBF Q).map (lStar.map α) =
        eqToHom (hlQ a) ≫ (compBF h).map α ≫ eqToHom (hlQ b).symm :=
      Q_ff.map_preimage _
    have hL : (compBF h).map ((cofanMidDiagramAct φ k).map α) =
        eqToHom (Functor.congr_obj hnatH a) ≫
          (actBF V k).map ((compBF h).map α) ≫
          eqToHom (Functor.congr_obj hnatH b).symm := h3
    have hR : (compBF Q).map ((actBF U k).map (lStar.map α)) =
        eqToHom (Functor.congr_obj (actBF_naturality Q k) (lStar.obj a)) ≫
          (actBF V k).map ((compBF Q).map (lStar.map α)) ≫
          eqToHom (Functor.congr_obj (actBF_naturality Q k) (lStar.obj b)).symm := h2
    rw [hL, hR, h4, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    simp [Category.assoc]
  let l : cofanMidDiagram φ ⟶ U := mkHomBF lStar hlNat
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply Sigma.hom_ext; intro i
    rw [← Category.assoc, Sigma.ι_comp_desc]
    apply homBF_ext
    rw [compBF_comp, compBF_cofanMidDiagramLeft, compBF_mkHomBF]
    have hwi : (Sigma.ι Y i ≫ f) ≫ Q = cofanMidDiagramLeft φ i ≫ h := by
      have := Sigma.ι Y i ≫= sq.w
      simpa [Category.assoc] using this
    have hsq := congrArg compBF hwi
    rw [compBF_comp (Sigma.ι Y i ≫ f) Q, compBF_comp (cofanMidDiagramLeft φ i) h,
      compBF_cofanMidDiagramLeft] at hsq
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun y₁ y₂ α ↦ ?_)
    apply Q_ff.map_injective
    have h1 := Q_ff.map_preimage (eqToHom (hlQ ⟨Sum.inl ⟨i, y₁⟩⟩) ≫
      (compBF h).map ((cofanMidLeft FreeNat _ _ _ i).map α) ≫ eqToHom (hlQ ⟨Sum.inl ⟨i, y₂⟩⟩).symm)
    have h2 := Functor.congr_hom hsq α
    change (compBF Q).map (Q_ff.preimage _) =
      (compBF Q).map (eqToHom rfl ≫ (compBF (Sigma.ι Y i ≫ f)).map α ≫ eqToHom rfl)
    rw [h1]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change eqToHom (Functor.congr_obj hsq y₁) ≫
      (cofanMidLeft FreeNat _ _ _ i ≫ compBF h).map α ≫ eqToHom (Functor.congr_obj hsq y₂).symm =
      (compBF (Sigma.ι Y i ≫ f) ≫ compBF Q).map α
    rw [h2]
  · apply homBF_ext
    rw [compBF_comp, compBF_mkHomBF]
    refine CategoryTheory.Functor.ext hlQ (fun a b α ↦ ?_)
    change (compBF Q).map (Q_ff.preimage _) = eqToHom (hlQ a) ≫ (compBF h).map α ≫ eqToHom (hlQ b).symm
    exact Q_ff.map_preimage _

/-! ##### Enriched `FanFactorization` and `CofanFactorization` on `diagramsIn C_BF countableBC2` -/

private theorem diagramFan_hSimplex {n : ℕ}
    (D E : Families (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) (FanShape n))
    (m : SimplexCategoryᵒᵖ) (σ : (D ⟶[SSet.{0}] E).obj m) (i : Fin n) :
    (((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫ diagramProjBF _ _).app m σ)) ⋙
      ((CategoryTheory.Functor.whiskeringRight (valBF (D.obj.obj WithInitial.star)).Carrier
          (valBF (E.obj.obj WithInitial.star)).Carrier
          (valBF (E.obj.obj (WithInitial.of (Discrete.mk i)))).Carrier).obj
        (compBF (E.obj.map (WithInitial.homTo (Discrete.mk i))))).core =
    (((enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i)) ≫
        diagramProjBF _ _).app m σ)) ⋙
      ((CategoryTheory.Functor.whiskeringLeft (valBF (D.obj.obj WithInitial.star)).Carrier
          (valBF (D.obj.obj (WithInitial.of (Discrete.mk i)))).Carrier
          (valBF (E.obj.obj (WithInitial.of (Discrete.mk i)))).Carrier).obj
        (compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))))).core := by
  have hc := enrichedHom_condition SSet.{0} D.obj E.obj (WithInitial.homTo (Discrete.mk i)) =≫
    diagramProjBF (D.obj.obj WithInitial.star) (E.obj.obj (WithInitial.of (Discrete.mk i)))
  rw [Category.assoc, Category.assoc] at hc
  have hL := eHomWhiskerLeft_diagramProjBF (F := D.obj.obj WithInitial.star)
    (G := E.obj.obj WithInitial.star) (H := E.obj.obj (WithInitial.of (Discrete.mk i)))
    (E.obj.map (WithInitial.homTo (Discrete.mk i)))
  have hR := eHomWhiskerRight_diagramProjBF (F := D.obj.obj WithInitial.star)
    (G := D.obj.obj (WithInitial.of (Discrete.mk i)))
    (H := E.obj.obj (WithInitial.of (Discrete.mk i)))
    (D.obj.map (WithInitial.homTo (Discrete.mk i)))
  have hc' : (enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫ diagramProjBF _ _) ≫
        eHomWhiskerLeft SSet.{0} (valBF (D.obj.obj WithInitial.star))
          (compBF (E.obj.map (WithInitial.homTo (Discrete.mk i)))) =
      (enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i)) ≫ diagramProjBF _ _) ≫
        eHomWhiskerRight SSet.{0} (compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))))
          (valBF (E.obj.obj (WithInitial.of (Discrete.mk i)))) := by
    rw [Category.assoc, ← hL, Category.assoc, ← hR]
    exact hc
  have hcm := ConcreteCategory.congr_hom (congr_app hc' m) σ
  rw [← folk_eHomWhiskerLeft_app_simplex, ← folk_eHomWhiskerRight_app_simplex]
  exact hcm

private def diagramFanMapStar {n : ℕ}
    (D E : Families (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) (FanShape n)) :
    (D ⟶[SSet.{0}] E) ⟶
      (valBF (fanMidDiagram (fun i : Fin n ↦ D.obj.map (WithInitial.homTo (Discrete.mk i)))) ⟶[SSet.{0}]
        valBF (fanMidDiagram (fun i : Fin n ↦ E.obj.map (WithInitial.homTo (Discrete.mk i))))) where
  app m := ↾fun σ ↦
    let σX := (enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫ diagramProjBF _ _).app m σ
    let σY (i : Fin n) :=
      (enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i)) ≫
        diagramProjBF _ _).app m σ
    { obj r := ⟨fanMidMap (G := FreeNat) id (σX.obj r).of (fun i ↦ ((σY i).obj r).of)
        (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramFan_hSimplex D E m σ i) r))⟩
      map {r s} hrs := ⟨fanMidNatIso (G := FreeNat) id _ _ (σX.map hrs).iso⟩
      map_id r := by
        apply Core.hom_ext; apply NatTrans.ext; funext u
        have h := core_hom_eq_app (σX.map_id r) u.src
        rcases u with ⟨x | e⟩ <;>
          · change 𝟙 _ ≫ (σX.map (𝟙 r)).iso.hom.app _ ≫ 𝟙 _ = 𝟙 _
            rw [h]; simp
      map_comp {r s t} hrs hst := by
        apply Core.hom_ext; apply NatTrans.ext; funext u
        have h := core_hom_eq_app (σX.map_comp hrs hst) u.src
        rcases u with ⟨x | e⟩ <;>
          · change 𝟙 _ ≫ (σX.map (hrs ≫ hst)).iso.hom.app _ ≫ 𝟙 _ =
              (𝟙 _ ≫ (σX.map hrs).iso.hom.app _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ (σX.map hst).iso.hom.app _ ≫ 𝟙 _)
            rw [h]; simp }
  naturality m k θ := by
    apply ConcreteCategory.hom_ext; intro σ
    have hX : (enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫ diagramProjBF _ _).app k
        ((D ⟶[SSet.{0}] E).map θ σ) =
        (valBF (D.obj.obj WithInitial.star) ⟶[SSet.{0}] valBF (E.obj.obj WithInitial.star)).map θ
          ((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫ diagramProjBF _ _).app m σ) :=
      ConcreteCategory.congr_hom
        ((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫ diagramProjBF _ _).naturality θ) σ
    have hY (i : Fin n) := ConcreteCategory.congr_hom
      ((enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i)) ≫
        diagramProjBF _ _).naturality θ) σ
    refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun r s hrs ↦ ?_)
    · apply congrArg Core.mk
      have hx := congrArg Core.of (Functor.congr_obj hX r)
      have hy (i : Fin n) := congrArg Core.of (Functor.congr_obj (hY i) r)
      have hgen : ∀ (F₁ F₂ : valBF (D.obj.obj WithInitial.star) ⟶ valBF (E.obj.obj WithInitial.star))
          (hF : F₁ = F₂)
          (G₁ G₂ : ∀ i, valBF (D.obj.obj (WithInitial.of (Discrete.mk i))) ⟶
            valBF (E.obj.obj (WithInitial.of (Discrete.mk i)))) (hG : G₁ = G₂)
          (hc₁ : ∀ i, F₁ ⋙ compBF (E.obj.map (WithInitial.homTo (Discrete.mk i))) =
            compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))) ⋙ G₁ i)
          (hc₂ : ∀ i, F₂ ⋙ compBF (E.obj.map (WithInitial.homTo (Discrete.mk i))) =
            compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))) ⋙ G₂ i),
          fanMidMap (G := FreeNat) id F₁ G₁ hc₁ = fanMidMap (G := FreeNat) id F₂ G₂ hc₂ := by
        rintro F₁ _ rfl G₁ _ rfl _ _; rfl
      exact hgen _ _ hx _ _ (funext hy) _ _
    · apply Core.hom_ext; apply NatTrans.ext; funext u
      conv_rhs => rw [core_conj_eqToHom_app]
      have hxa := core_hom_eq_app (Functor.congr_hom hX hrs) u.src
      rw [core_conj_eqToHom_app] at hxa
      rcases u with ⟨x | e⟩ <;>
        · change 𝟙 _ ≫ (((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫
              diagramProjBF _ _).app k ((D ⟶[SSet.{0}] E).map θ σ)).map hrs).iso.hom.app _ ≫ 𝟙 _ =
            eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX r)) _) ≫
            (𝟙 _ ≫ (((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫
              diagramProjBF _ _).app m σ).map
              ((SimplexCategory.Hom.toOrderHom θ.unop).monotone.functor.map hrs)).iso.hom.app _ ≫
              𝟙 _) ≫
            eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX s)) _).symm
          simp only [Category.id_comp, Category.comp_id]
          exact hxa

private theorem diagramFanMapStar_equivariant {n : ℕ}
    (D E : Families (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) (FanShape n))
    (g : FreeNat) :
    diagramFanMapStar D E ≫ eHomWhiskerLeft SSet.{0} _
        (actBF (fanMidDiagram (fun i : Fin n ↦ E.obj.map (WithInitial.homTo (Discrete.mk i)))) g) =
      diagramFanMapStar D E ≫ eHomWhiskerRight SSet.{0}
        (actBF (fanMidDiagram (fun i : Fin n ↦ D.obj.map (WithInitial.homTo (Discrete.mk i)))) g) _ := by
  rw [actBF_fanMidDiagram, actBF_fanMidDiagram]
  apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro σ
  have hX := ConcreteCategory.congr_hom (congr_app
    (diagramProjBF_equivariant (enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star) g) m) σ
  have hY (i : Fin n) := ConcreteCategory.congr_hom (congr_app
    (diagramProjBF_equivariant (enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i))) g) m) σ
  change (eHomWhiskerLeft SSet.{0} (valBF (D.obj.obj WithInitial.star))
        (actBF (E.obj.obj WithInitial.star) g)).app m _ =
      (eHomWhiskerRight SSet.{0} (actBF (D.obj.obj WithInitial.star) g)
        (valBF (E.obj.obj WithInitial.star))).app m _ at hX
  change (eHomWhiskerLeft SSet.{0}
        (valBF (fanMidDiagram (fun i : Fin n ↦ D.obj.map (WithInitial.homTo (Discrete.mk i)))))
        (fanMidDiagramAct (fun i : Fin n ↦ E.obj.map (WithInitial.homTo (Discrete.mk i))) g)).app m _ =
      (eHomWhiskerRight SSet.{0}
        (fanMidDiagramAct (fun i : Fin n ↦ D.obj.map (WithInitial.homTo (Discrete.mk i))) g)
        (valBF (fanMidDiagram (fun i : Fin n ↦ E.obj.map (WithInitial.homTo (Discrete.mk i)))))).app m _
  rw [folk_eHomWhiskerLeft_app_simplex, folk_eHomWhiskerRight_app_simplex] at hX ⊢
  refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun r s hrs ↦ ?_)
  · apply congrArg Core.mk
    have hx : ((((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫ diagramProjBF _ _).app m σ).obj r).of ≫
          actBF (E.obj.obj WithInitial.star) g) =
        actBF (D.obj.obj WithInitial.star) g ≫
          (((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫ diagramProjBF _ _).app m σ).obj r).of :=
      congrArg Core.of (Functor.congr_obj hX r)
    have hy (i : Fin n) :
        ((((enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i)) ≫
            diagramProjBF _ _).app m σ).obj r).of ≫
          actBF (E.obj.obj (WithInitial.of (Discrete.mk i))) g) =
        actBF (D.obj.obj (WithInitial.of (Discrete.mk i))) g ≫
          (((enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i)) ≫
            diagramProjBF _ _).app m σ).obj r).of := by
      have hi := hY i
      change (eHomWhiskerLeft SSet.{0} (valBF (D.obj.obj (WithInitial.of (Discrete.mk i))))
          (actBF (E.obj.obj (WithInitial.of (Discrete.mk i))) g)).app m _ =
        (eHomWhiskerRight SSet.{0} (actBF (D.obj.obj (WithInitial.of (Discrete.mk i))) g)
          (valBF (E.obj.obj (WithInitial.of (Discrete.mk i))))).app m _ at hi
      rw [folk_eHomWhiskerLeft_app_simplex, folk_eHomWhiskerRight_app_simplex] at hi
      exact congrArg Core.of (Functor.congr_obj hi r)
    let FX : valBF (D.obj.obj WithInitial.star) ⟶ valBF (E.obj.obj WithInitial.star) :=
      (((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫ diagramProjBF _ _).app m σ).obj r).of
    let FY (i : Fin n) : valBF (D.obj.obj (WithInitial.of (Discrete.mk i))) ⟶
        valBF (E.obj.obj (WithInitial.of (Discrete.mk i))) :=
      (((enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i)) ≫
        diagramProjBF _ _).app m σ).obj r).of
    have hc1 (i : Fin n) : FX ⋙ compBF (E.obj.map (WithInitial.homTo (Discrete.mk i))) =
        compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))) ⋙ FY i :=
      congrArg Core.of (Functor.congr_obj (diagramFan_hSimplex D E m σ i) r)
    have hL1 := (fanMidMap_comp (G := FreeNat) id (g * ·) FX FY hc1
      (actBF (E.obj.obj WithInitial.star) g)
      (fun i ↦ actBF (E.obj.obj (WithInitial.of (Discrete.mk i))) g)
      (fun i ↦ actBF_naturality (E.obj.map (WithInitial.homTo (Discrete.mk i))) g)
      (fun i ↦ by
        have hnatE : actBF (E.obj.obj WithInitial.star) g ⋙
            compBF (E.obj.map (WithInitial.homTo (Discrete.mk i))) =
            compBF (E.obj.map (WithInitial.homTo (Discrete.mk i))) ⋙
            actBF (E.obj.obj (WithInitial.of (Discrete.mk i))) g :=
          actBF_naturality (E.obj.map (WithInitial.homTo (Discrete.mk i))) g
        change (FX ⋙ actBF (E.obj.obj WithInitial.star) g) ⋙
            compBF (E.obj.map (WithInitial.homTo (Discrete.mk i))) =
          compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))) ⋙
            (FY i ⋙ actBF (E.obj.obj (WithInitial.of (Discrete.mk i))) g)
        rw [Functor.assoc, hnatE, ← Functor.assoc, hc1 i, Functor.assoc])).symm
    have hR1 := (fanMidMap_comp (G := FreeNat) (g * ·) id
      (actBF (D.obj.obj WithInitial.star) g)
      (fun i ↦ actBF (D.obj.obj (WithInitial.of (Discrete.mk i))) g)
      (fun i ↦ actBF_naturality (D.obj.map (WithInitial.homTo (Discrete.mk i))) g)
      FX FY hc1
      (fun i ↦ by
        have hnatD : actBF (D.obj.obj WithInitial.star) g ⋙
            compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))) =
            compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))) ⋙
            actBF (D.obj.obj (WithInitial.of (Discrete.mk i))) g :=
          actBF_naturality (D.obj.map (WithInitial.homTo (Discrete.mk i))) g
        change (actBF (D.obj.obj WithInitial.star) g ⋙ FX) ⋙
            compBF (E.obj.map (WithInitial.homTo (Discrete.mk i))) =
          compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))) ⋙
            (actBF (D.obj.obj (WithInitial.of (Discrete.mk i))) g ⋙ FY i)
        rw [Functor.assoc, hc1 i, ← Functor.assoc, hnatD, Functor.assoc])).symm
    change fanMidMap (G := FreeNat) id FX FY hc1 ≫
        fanMidMap (G := FreeNat) (g * ·) (actBF (E.obj.obj WithInitial.star) g)
          (fun i ↦ actBF (E.obj.obj (WithInitial.of (Discrete.mk i))) g)
          (fun i ↦ actBF_naturality (E.obj.map (WithInitial.homTo (Discrete.mk i))) g) =
      fanMidMap (G := FreeNat) (g * ·) (actBF (D.obj.obj WithInitial.star) g)
          (fun i ↦ actBF (D.obj.obj (WithInitial.of (Discrete.mk i))) g)
          (fun i ↦ actBF_naturality (D.obj.map (WithInitial.homTo (Discrete.mk i))) g) ≫
        fanMidMap (G := FreeNat) id FX FY hc1
    rw [hL1, hR1]
    have hgen : ∀ (F₁ F₂ : valBF (D.obj.obj WithInitial.star) ⟶ valBF (E.obj.obj WithInitial.star))
        (hF : F₁ = F₂)
        (G₁ G₂ : ∀ i, valBF (D.obj.obj (WithInitial.of (Discrete.mk i))) ⟶
          valBF (E.obj.obj (WithInitial.of (Discrete.mk i)))) (hG : G₁ = G₂)
        (hc₁ : ∀ i, F₁ ⋙ compBF (E.obj.map (WithInitial.homTo (Discrete.mk i))) =
          compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))) ⋙ G₁ i)
        (hc₂ : ∀ i, F₂ ⋙ compBF (E.obj.map (WithInitial.homTo (Discrete.mk i))) =
          compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))) ⋙ G₂ i),
        fanMidMap (G := FreeNat) (g * ·) F₁ G₁ hc₁ = fanMidMap (G := FreeNat) (g * ·) F₂ G₂ hc₂ := by
      rintro F₁ _ rfl G₁ _ rfl _ _; rfl
    exact hgen _ _ hx _ _ (funext hy) _ _
  · apply Core.hom_ext; apply NatTrans.ext; funext u
    conv_rhs => rw [core_conj_eqToHom_app]
    have hxa := core_hom_eq_app (Functor.congr_hom hX hrs) u.src
    rw [core_conj_eqToHom_app] at hxa
    rcases u with ⟨x | e⟩ <;>
      · change 𝟙 _ ≫ (actBF (E.obj.obj WithInitial.star) g).map
            (𝟙 _ ≫ (((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫
              diagramProjBF _ _).app m σ).map hrs).iso.hom.app _ ≫ 𝟙 _) ≫ 𝟙 _ =
          eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX r)) _) ≫
            (𝟙 _ ≫ (((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫
              diagramProjBF _ _).app m σ).map hrs).iso.hom.app
              ((actBF (D.obj.obj WithInitial.star) g).obj _) ≫ 𝟙 _) ≫
            eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX s)) _).symm
        simp only [Category.id_comp, Category.comp_id]
        exact hxa

private def diagramFanMid (n : ℕ) :
    EnrichedFunctor SSet.{0}
      (Families (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) (FanShape n)) DiagBF where
  obj D := fanMidDiagram (fun i : Fin n ↦ D.obj.map (WithInitial.homTo (Discrete.mk i)))
  map D E := diagramHomLiftBF _ _ (diagramFanMapStar D E) (diagramFanMapStar_equivariant D E)
  map_id D := by
    apply diagramProjBF_ext
    rw [Category.assoc, diagramHomLiftBF_proj, EnrichedFunctorCategory.diagram_eId_π]
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    have hX : (enrichedHomπ SSet.{0} D.obj D.obj WithInitial.star ≫ diagramProjBF _ _).app m
        ((eId SSet.{0} D).app m PUnit.unit) =
        (eId SSet.{0} (valBF (D.obj.obj WithInitial.star))).app m PUnit.unit := by
      have h : (eId SSet.{0} D ≫ enrichedHomπ SSet.{0} D.obj D.obj WithInitial.star) ≫
            diagramProjBF (D.obj.obj WithInitial.star) (D.obj.obj WithInitial.star) =
          eId SSet.{0} (D.obj.obj WithInitial.star) ≫
            diagramProjBF (D.obj.obj WithInitial.star) (D.obj.obj WithInitial.star) :=
        enrichedId_π SSet.{0} D.obj WithInitial.star =≫ diagramProjBF _ _
      rw [Category.assoc, EnrichedFunctorCategory.diagram_eId_π] at h
      exact ConcreteCategory.congr_hom (congr_app h m) (PUnit.unit : (𝟙_ SSet.{0}).obj m)
    refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun r s hrs ↦ ?_)
    · apply congrArg Core.mk
      have hx := congrArg Core.of (Functor.congr_obj hX r)
      have hy (i : Fin n) : (((enrichedHomπ SSet.{0} D.obj D.obj (WithInitial.of (Discrete.mk i)) ≫
            diagramProjBF _ _).app m ((eId SSet.{0} D).app m PUnit.unit)).obj r).of =
          𝟙 (valBF (D.obj.obj (WithInitial.of (Discrete.mk i)))) := by
        have h : (eId SSet.{0} D ≫ enrichedHomπ SSet.{0} D.obj D.obj (WithInitial.of (Discrete.mk i))) ≫
              diagramProjBF (D.obj.obj (WithInitial.of (Discrete.mk i)))
                (D.obj.obj (WithInitial.of (Discrete.mk i))) =
            eId SSet.{0} (D.obj.obj (WithInitial.of (Discrete.mk i))) ≫
              diagramProjBF (D.obj.obj (WithInitial.of (Discrete.mk i)))
                (D.obj.obj (WithInitial.of (Discrete.mk i))) :=
          enrichedId_π SSet.{0} D.obj (WithInitial.of (Discrete.mk i)) =≫ diagramProjBF _ _
        rw [Category.assoc, EnrichedFunctorCategory.diagram_eId_π] at h
        have hi := ConcreteCategory.congr_hom (congr_app h m) (PUnit.unit : (𝟙_ SSet.{0}).obj m)
        exact congrArg Core.of (Functor.congr_obj hi r)
      have hgen : ∀ (F : valBF (D.obj.obj WithInitial.star) ⟶ valBF (D.obj.obj WithInitial.star))
          (hF : F = 𝟙 _)
          (G : ∀ i, valBF (D.obj.obj (WithInitial.of (Discrete.mk i))) ⟶
            valBF (D.obj.obj (WithInitial.of (Discrete.mk i))))
          (hG : G = fun i ↦ 𝟙 _)
          (hc : ∀ i, F ⋙ compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))) =
            compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))) ⋙ G i),
          fanMidMap (G := FreeNat) id F G hc = 𝟙 _ := by
        rintro _ rfl _ rfl _; exact fanMidMap_id
      exact hgen _ hx _ (funext hy) _
    · apply Core.hom_ext; apply NatTrans.ext; funext u
      conv_rhs => rw [core_conj_eqToHom_app]
      have hxa := core_hom_eq_app (Functor.congr_hom hX hrs) u.src
      rw [core_conj_eqToHom_app] at hxa
      rcases u with ⟨x | e⟩ <;>
        · change 𝟙 _ ≫ (((enrichedHomπ SSet.{0} D.obj D.obj WithInitial.star ≫
              diagramProjBF _ _).app m ((eId SSet.{0} D).app m PUnit.unit)).map hrs).iso.hom.app _ ≫
              𝟙 _ =
            eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX r)) _) ≫ 𝟙 _ ≫
            eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX s)) _).symm
          rw [Category.id_comp, Category.comp_id, hxa]; rfl
  map_comp D E F := by
    apply diagramProjBF_ext
    rw [Category.assoc, diagramHomLiftBF_proj, Category.assoc,
      EnrichedFunctorCategory.diagram_eComp_π, ← Category.assoc (_ ⊗ₘ _),
      MonoidalCategory.tensorHom_comp_tensorHom, diagramHomLiftBF_proj, diagramHomLiftBF_proj]
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
    have hX : (enrichedHomπ SSet.{0} D.obj F.obj WithInitial.star ≫ diagramProjBF _ _).app m
        ((eComp SSet.{0} D E F).app m p) =
        (eComp SSet.{0} (valBF (D.obj.obj WithInitial.star)) (valBF (E.obj.obj WithInitial.star))
          (valBF (F.obj.obj WithInitial.star))).app m
          ((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫ diagramProjBF _ _).app m p.1,
            (enrichedHomπ SSet.{0} E.obj F.obj WithInitial.star ≫ diagramProjBF _ _).app m p.2) := by
      have h : (eComp SSet.{0} D E F ≫ enrichedHomπ SSet.{0} D.obj F.obj WithInitial.star) ≫
            diagramProjBF (D.obj.obj WithInitial.star) (F.obj.obj WithInitial.star) =
          ((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ⊗ₘ
            enrichedHomπ SSet.{0} E.obj F.obj WithInitial.star) ≫
            eComp SSet.{0} (D.obj.obj WithInitial.star) (E.obj.obj WithInitial.star)
              (F.obj.obj WithInitial.star)) ≫
            diagramProjBF (D.obj.obj WithInitial.star) (F.obj.obj WithInitial.star) :=
        enrichedComp_π SSet.{0} D.obj E.obj F.obj WithInitial.star =≫ diagramProjBF _ _
      rw [Category.assoc, Category.assoc, EnrichedFunctorCategory.diagram_eComp_π,
        ← Category.assoc (_ ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom] at h
      exact ConcreteCategory.congr_hom (congr_app h m) p
    have hY (i : Fin n) : (enrichedHomπ SSet.{0} D.obj F.obj (WithInitial.of (Discrete.mk i)) ≫
          diagramProjBF _ _).app m ((eComp SSet.{0} D E F).app m p) =
        (eComp SSet.{0} (valBF (D.obj.obj (WithInitial.of (Discrete.mk i))))
          (valBF (E.obj.obj (WithInitial.of (Discrete.mk i))))
          (valBF (F.obj.obj (WithInitial.of (Discrete.mk i))))).app m
          ((enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i)) ≫
              diagramProjBF _ _).app m p.1,
            (enrichedHomπ SSet.{0} E.obj F.obj (WithInitial.of (Discrete.mk i)) ≫
              diagramProjBF _ _).app m p.2) := by
      have h : (eComp SSet.{0} D E F ≫
            enrichedHomπ SSet.{0} D.obj F.obj (WithInitial.of (Discrete.mk i))) ≫
            diagramProjBF (D.obj.obj (WithInitial.of (Discrete.mk i)))
              (F.obj.obj (WithInitial.of (Discrete.mk i))) =
          ((enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i)) ⊗ₘ
            enrichedHomπ SSet.{0} E.obj F.obj (WithInitial.of (Discrete.mk i))) ≫
            eComp SSet.{0} (D.obj.obj (WithInitial.of (Discrete.mk i)))
              (E.obj.obj (WithInitial.of (Discrete.mk i)))
              (F.obj.obj (WithInitial.of (Discrete.mk i)))) ≫
            diagramProjBF (D.obj.obj (WithInitial.of (Discrete.mk i)))
              (F.obj.obj (WithInitial.of (Discrete.mk i))) :=
        enrichedComp_π SSet.{0} D.obj E.obj F.obj (WithInitial.of (Discrete.mk i)) =≫
          diagramProjBF _ _
      rw [Category.assoc, Category.assoc, EnrichedFunctorCategory.diagram_eComp_π,
        ← Category.assoc (_ ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom] at h
      exact ConcreteCategory.congr_hom (congr_app h m) p
    have hObj (r) :
        ((⟨fanMidMap (G := FreeNat) id
            ((((enrichedHomπ SSet.{0} D.obj F.obj WithInitial.star ≫ diagramProjBF _ _).app m
              ((eComp SSet.{0} D E F).app m p)).obj r).of)
            (fun i ↦ (((enrichedHomπ SSet.{0} D.obj F.obj (WithInitial.of (Discrete.mk i)) ≫
              diagramProjBF _ _).app m ((eComp SSet.{0} D E F).app m p)).obj r).of)
            (fun i ↦ congrArg Core.of (Functor.congr_obj
              (diagramFan_hSimplex D F m ((eComp SSet.{0} D E F).app m p) i) r))⟩ :
            Core (FanMid FreeNat (valBF (D.obj.obj WithInitial.star))
                (fun i ↦ valBF (D.obj.obj (WithInitial.of (Discrete.mk i))))
                (fun i ↦ compBF (D.obj.map (WithInitial.homTo (Discrete.mk i)))) ⥤
              FanMid FreeNat (valBF (F.obj.obj WithInitial.star))
                (fun i ↦ valBF (F.obj.obj (WithInitial.of (Discrete.mk i))))
                (fun i ↦ compBF (F.obj.map (WithInitial.homTo (Discrete.mk i)))))) =
          ⟨fanMidMap (G := FreeNat) id
            ((((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫ diagramProjBF _ _).app m
              p.1).obj r).of)
            (fun i ↦ (((enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i)) ≫
              diagramProjBF _ _).app m p.1).obj r).of)
            (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramFan_hSimplex D E m p.1 i) r)) ⋙
          fanMidMap (G := FreeNat) id
            ((((enrichedHomπ SSet.{0} E.obj F.obj WithInitial.star ≫ diagramProjBF _ _).app m
              p.2).obj r).of)
            (fun i ↦ (((enrichedHomπ SSet.{0} E.obj F.obj (WithInitial.of (Discrete.mk i)) ≫
              diagramProjBF _ _).app m p.2).obj r).of)
            (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramFan_hSimplex E F m p.2 i) r))⟩) := by
      apply congrArg Core.mk
      have hx := congrArg Core.of (Functor.congr_obj hX r)
      have hy (i : Fin n) := congrArg Core.of (Functor.congr_obj (hY i) r)
      have hgen : ∀ (F₁ : valBF (D.obj.obj WithInitial.star) ⟶ valBF (E.obj.obj WithInitial.star))
          (F₂ : valBF (E.obj.obj WithInitial.star) ⟶ valBF (F.obj.obj WithInitial.star))
          (F₁₂ : valBF (D.obj.obj WithInitial.star) ⟶ valBF (F.obj.obj WithInitial.star))
          (hF : F₁₂ = F₁ ≫ F₂)
          (G₁ : ∀ i, valBF (D.obj.obj (WithInitial.of (Discrete.mk i))) ⟶
            valBF (E.obj.obj (WithInitial.of (Discrete.mk i))))
          (G₂ : ∀ i, valBF (E.obj.obj (WithInitial.of (Discrete.mk i))) ⟶
            valBF (F.obj.obj (WithInitial.of (Discrete.mk i))))
          (G₁₂ : ∀ i, valBF (D.obj.obj (WithInitial.of (Discrete.mk i))) ⟶
            valBF (F.obj.obj (WithInitial.of (Discrete.mk i))))
          (hG : G₁₂ = fun i ↦ G₁ i ≫ G₂ i)
          (h₁ : ∀ i, F₁ ⋙ compBF (E.obj.map (WithInitial.homTo (Discrete.mk i))) =
            compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))) ⋙ G₁ i)
          (h₂ : ∀ i, F₂ ⋙ compBF (F.obj.map (WithInitial.homTo (Discrete.mk i))) =
            compBF (E.obj.map (WithInitial.homTo (Discrete.mk i))) ⋙ G₂ i)
          (h₁₂ : ∀ i, F₁₂ ⋙ compBF (F.obj.map (WithInitial.homTo (Discrete.mk i))) =
            compBF (D.obj.map (WithInitial.homTo (Discrete.mk i))) ⋙ G₁₂ i),
          fanMidMap (G := FreeNat) id F₁₂ G₁₂ h₁₂ =
            fanMidMap (G := FreeNat) id F₁ G₁ h₁ ≫ fanMidMap (G := FreeNat) id F₂ G₂ h₂ := by
        rintro F₁ F₂ _ rfl G₁ G₂ _ rfl h₁ h₂ h₁₂
        exact fanMidMap_comp id id F₁ G₁ h₁ F₂ G₂ h₂ h₁₂
      exact hgen _ _ _ hx _ _ _ (funext hy) _ _ _
    refine CategoryTheory.Functor.ext hObj (fun r s hrs ↦ ?_)
    apply Core.hom_ext; apply NatTrans.ext; funext u
    conv_rhs => rw [core_conj_eqToHom_app]
    have hxa := core_hom_eq_app (Functor.congr_hom hX hrs) u.src
    rw [core_conj_eqToHom_app] at hxa
    exact fanMidNatIso_hcomp_eq
      (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramFan_hSimplex D E m p.1 i) r))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramFan_hSimplex D E m p.1 i) s))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramFan_hSimplex E F m p.2 i) r))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramFan_hSimplex E F m p.2 i) s))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramFan_hSimplex D F m ((eComp SSet.{0} D E F).app m p) i) r))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramFan_hSimplex D F m ((eComp SSet.{0} D E F).app m p) i) s))
      (((enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫ diagramProjBF _ _).app m p.1).map hrs).iso
      (((enrichedHomπ SSet.{0} E.obj F.obj WithInitial.star ≫ diagramProjBF _ _).app m p.2).map hrs).iso
      (((enrichedHomπ SSet.{0} D.obj F.obj WithInitial.star ≫ diagramProjBF _ _).app m ((eComp SSet.{0} D E F).app m p)).map hrs).iso
      u (congrArg Core.of (Functor.congr_obj hX r)) (congrArg Core.of (Functor.congr_obj hX s))
      (funext fun i ↦ congrArg Core.of (Functor.congr_obj (hY i) r))
      (funext fun i ↦ congrArg Core.of (Functor.congr_obj (hY i) s))
      hxa (hEq := hObj r) (hEq' := hObj s)

private theorem diagramCofan_hSimplex {n : ℕ}
    (D E : Families (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) (CofanShape n))
    (m : SimplexCategoryᵒᵖ) (σ : (D ⟶[SSet.{0}] E).obj m) (i : Fin n) :
    (((enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i)) ≫
        diagramProjBF _ _).app m σ)) ⋙
      ((CategoryTheory.Functor.whiskeringRight
          (valBF (D.obj.obj (WithTerminal.of (Discrete.mk i)))).Carrier
          (valBF (E.obj.obj (WithTerminal.of (Discrete.mk i)))).Carrier
          (valBF (E.obj.obj WithTerminal.star)).Carrier).obj
        (compBF (E.obj.map (WithTerminal.homFrom (Discrete.mk i))))).core =
    (((enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _).app m σ)) ⋙
      ((CategoryTheory.Functor.whiskeringLeft
          (valBF (D.obj.obj (WithTerminal.of (Discrete.mk i)))).Carrier
          (valBF (D.obj.obj WithTerminal.star)).Carrier
          (valBF (E.obj.obj WithTerminal.star)).Carrier).obj
        (compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))))).core := by
  have hc := enrichedHom_condition SSet.{0} D.obj E.obj (WithTerminal.homFrom (Discrete.mk i)) =≫
    diagramProjBF (D.obj.obj (WithTerminal.of (Discrete.mk i))) (E.obj.obj WithTerminal.star)
  rw [Category.assoc, Category.assoc] at hc
  have hL := eHomWhiskerLeft_diagramProjBF (F := D.obj.obj (WithTerminal.of (Discrete.mk i)))
    (G := E.obj.obj (WithTerminal.of (Discrete.mk i))) (H := E.obj.obj WithTerminal.star)
    (E.obj.map (WithTerminal.homFrom (Discrete.mk i)))
  have hR := eHomWhiskerRight_diagramProjBF (F := D.obj.obj (WithTerminal.of (Discrete.mk i)))
    (G := D.obj.obj WithTerminal.star) (H := E.obj.obj WithTerminal.star)
    (D.obj.map (WithTerminal.homFrom (Discrete.mk i)))
  have hc' : (enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i)) ≫ diagramProjBF _ _) ≫
        eHomWhiskerLeft SSet.{0} (valBF (D.obj.obj (WithTerminal.of (Discrete.mk i))))
          (compBF (E.obj.map (WithTerminal.homFrom (Discrete.mk i)))) =
      (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _) ≫
        eHomWhiskerRight SSet.{0} (compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))))
          (valBF (E.obj.obj WithTerminal.star)) := by
    rw [Category.assoc, ← hL, Category.assoc, ← hR]
    exact hc
  have hcm := ConcreteCategory.congr_hom (congr_app hc' m) σ
  rw [← folk_eHomWhiskerLeft_app_simplex, ← folk_eHomWhiskerRight_app_simplex]
  exact hcm

private def diagramCofanMapStar {n : ℕ}
    (D E : Families (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) (CofanShape n)) :
    (D ⟶[SSet.{0}] E) ⟶
      (valBF (cofanMidDiagram (fun i : Fin n ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk i)))) ⟶[SSet.{0}]
        valBF (cofanMidDiagram (fun i : Fin n ↦ E.obj.map (WithTerminal.homFrom (Discrete.mk i))))) where
  app m := ↾fun σ ↦
    let σX := (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _).app m σ
    let σY (i : Fin n) :=
      (enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i)) ≫
        diagramProjBF _ _).app m σ
    let hc (r) (i : Fin n) := congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex D E m σ i) r)
    { obj r := ⟨cofanMidMap (G := FreeNat) id (σX.obj r).of (fun i ↦ ((σY i).obj r).of) (hc r)⟩
      map {r s} hrs := ⟨cofanMidNatIso (G := FreeNat) id (hc r) (hc s) (σX.map hrs).iso⟩
      map_id r := by
        apply Core.hom_ext; apply NatTrans.ext; funext u
        have h := core_hom_eq_app (σX.map_id r) u.tgt
        change eqToHom (cofanMidMapObj_tgt id (σX.obj r).of (fun i ↦ ((σY i).obj r).of) (hc r) u) ≫
            (σX.map (𝟙 r)).iso.hom.app u.tgt ≫
            eqToHom (cofanMidMapObj_tgt id (σX.obj r).of (fun i ↦ ((σY i).obj r).of) (hc r) u).symm = 𝟙 _
        rw [h]; simp
      map_comp {r s t} hrs hst := by
        apply Core.hom_ext; apply NatTrans.ext; funext u
        have h := core_hom_eq_app (σX.map_comp hrs hst) u.tgt
        change eqToHom (cofanMidMapObj_tgt id (σX.obj r).of (fun i ↦ ((σY i).obj r).of) (hc r) u) ≫
            (σX.map (hrs ≫ hst)).iso.hom.app u.tgt ≫
            eqToHom (cofanMidMapObj_tgt id (σX.obj t).of (fun i ↦ ((σY i).obj t).of) (hc t) u).symm =
          (eqToHom (cofanMidMapObj_tgt id (σX.obj r).of (fun i ↦ ((σY i).obj r).of) (hc r) u) ≫
              (σX.map hrs).iso.hom.app u.tgt ≫
              eqToHom (cofanMidMapObj_tgt id (σX.obj s).of (fun i ↦ ((σY i).obj s).of) (hc s) u).symm) ≫
            (eqToHom (cofanMidMapObj_tgt id (σX.obj s).of (fun i ↦ ((σY i).obj s).of) (hc s) u) ≫
              (σX.map hst).iso.hom.app u.tgt ≫
              eqToHom (cofanMidMapObj_tgt id (σX.obj t).of (fun i ↦ ((σY i).obj t).of) (hc t) u).symm)
        rw [h]; simp [Category.assoc] }
  naturality m k θ := by
    apply ConcreteCategory.hom_ext; intro σ
    have hX : (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _).app k
        ((D ⟶[SSet.{0}] E).map θ σ) =
        (valBF (D.obj.obj WithTerminal.star) ⟶[SSet.{0}] valBF (E.obj.obj WithTerminal.star)).map θ
          ((enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _).app m σ) :=
      ConcreteCategory.congr_hom
        ((enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _).naturality θ) σ
    have hY (i : Fin n) := ConcreteCategory.congr_hom
      ((enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i)) ≫
        diagramProjBF _ _).naturality θ) σ
    refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun r s hrs ↦ ?_)
    · apply congrArg Core.mk
      have hx := congrArg Core.of (Functor.congr_obj hX r)
      have hy (i : Fin n) := congrArg Core.of (Functor.congr_obj (hY i) r)
      have hgen : ∀ (F₁ F₂ : valBF (D.obj.obj WithTerminal.star) ⟶ valBF (E.obj.obj WithTerminal.star))
          (hF : F₁ = F₂)
          (G₁ G₂ : ∀ i, valBF (D.obj.obj (WithTerminal.of (Discrete.mk i))) ⟶
            valBF (E.obj.obj (WithTerminal.of (Discrete.mk i)))) (hG : G₁ = G₂)
          (hc₁ : ∀ i, G₁ i ⋙ compBF (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) =
            compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⋙ F₁)
          (hc₂ : ∀ i, G₂ i ⋙ compBF (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) =
            compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⋙ F₂),
          cofanMidMap (G := FreeNat) id F₁ G₁ hc₁ = cofanMidMap (G := FreeNat) id F₂ G₂ hc₂ := by
        rintro F₁ _ rfl G₁ _ rfl _ _; rfl
      exact hgen _ _ hx _ _ (funext hy) _ _
    · apply Core.hom_ext; apply NatTrans.ext; funext u
      conv_rhs => rw [core_conj_eqToHom_app]
      have hxa := core_hom_eq_app (Functor.congr_hom hX hrs) u.tgt
      rw [core_conj_eqToHom_app] at hxa
      let σk := (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _).app k
        ((D ⟶[SSet.{0}] E).map θ σ)
      let σm := (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _).app m σ
      let hck (t) (i : Fin n) := congrArg Core.of (Functor.congr_obj
        (diagramCofan_hSimplex D E k ((D ⟶[SSet.{0}] E).map θ σ) i) t)
      let hcm (t) (i : Fin n) := congrArg Core.of (Functor.congr_obj
        (diagramCofan_hSimplex D E m σ i) t)
      let hr_eq := Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX r)) u.tgt
      let hs_eq := Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX s)) u.tgt
      change eqToHom (cofanMidMapObj_tgt id (σk.obj r).of _ (hck r) u) ≫
          (σk.map hrs).iso.hom.app u.tgt ≫
          eqToHom (cofanMidMapObj_tgt id (σk.obj s).of _ (hck s) u).symm =
        eqToHom ((cofanMidMapObj_tgt id (σk.obj r).of _ (hck r) u).trans
            (hr_eq.trans (cofanMidMapObj_tgt id (σm.obj _).of _ (hcm _) u).symm)) ≫
          (eqToHom (cofanMidMapObj_tgt id (σm.obj _).of _ (hcm _) u) ≫
            (σm.map ((SimplexCategory.Hom.toOrderHom θ.unop).monotone.functor.map hrs)).iso.hom.app u.tgt ≫
            eqToHom (cofanMidMapObj_tgt id (σm.obj _).of _ (hcm _) u).symm) ≫
          eqToHom ((cofanMidMapObj_tgt id (σm.obj _).of _ (hcm _) u).trans
            (hs_eq.symm.trans (cofanMidMapObj_tgt id (σk.obj s).of _ (hck s) u).symm))
      rw [hxa]
      simp [Category.assoc]; rfl

private theorem diagramCofanMapStar_equivariant {n : ℕ}
    (D E : Families (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) (CofanShape n))
    (g : FreeNat) :
    diagramCofanMapStar D E ≫ eHomWhiskerLeft SSet.{0} _
        (actBF (cofanMidDiagram (fun i : Fin n ↦ E.obj.map (WithTerminal.homFrom (Discrete.mk i)))) g) =
      diagramCofanMapStar D E ≫ eHomWhiskerRight SSet.{0}
        (actBF (cofanMidDiagram (fun i : Fin n ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk i)))) g) _ := by
  rw [actBF_cofanMidDiagram, actBF_cofanMidDiagram]
  apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro σ
  have hX := ConcreteCategory.congr_hom (congr_app
    (diagramProjBF_equivariant (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star) g) m) σ
  have hY (i : Fin n) := ConcreteCategory.congr_hom (congr_app
    (diagramProjBF_equivariant (enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i))) g) m) σ
  change (eHomWhiskerLeft SSet.{0} (valBF (D.obj.obj WithTerminal.star))
        (actBF (E.obj.obj WithTerminal.star) g)).app m _ =
      (eHomWhiskerRight SSet.{0} (actBF (D.obj.obj WithTerminal.star) g)
        (valBF (E.obj.obj WithTerminal.star))).app m _ at hX
  change (eHomWhiskerLeft SSet.{0}
        (valBF (cofanMidDiagram (fun i : Fin n ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk i)))))
        (cofanMidDiagramAct (fun i : Fin n ↦ E.obj.map (WithTerminal.homFrom (Discrete.mk i))) g)).app m _ =
      (eHomWhiskerRight SSet.{0}
        (cofanMidDiagramAct (fun i : Fin n ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk i))) g)
        (valBF (cofanMidDiagram (fun i : Fin n ↦ E.obj.map (WithTerminal.homFrom (Discrete.mk i)))))).app m _
  rw [folk_eHomWhiskerLeft_app_simplex, folk_eHomWhiskerRight_app_simplex] at hX ⊢
  have hObj (r : Fin (m.unop.len + 1)) :
      (((diagramCofanMapStar D E).app m σ ⋙
        ((CategoryTheory.Functor.whiskeringRight _ _ _).obj
          (cofanMidDiagramAct (fun i : Fin n ↦ E.obj.map (WithTerminal.homFrom (Discrete.mk i))) g)).core).obj r) =
      (((diagramCofanMapStar D E).app m σ ⋙
        ((CategoryTheory.Functor.whiskeringLeft _ _ _).obj
          (cofanMidDiagramAct (fun i : Fin n ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk i))) g)).core).obj r) := by
    apply congrArg Core.mk
    have hx := congrArg Core.of (Functor.congr_obj hX r)
    have hy (i : Fin n) :
        ((((enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i)) ≫
            diagramProjBF _ _).app m σ).obj r).of ≫
          actBF (E.obj.obj (WithTerminal.of (Discrete.mk i))) g) =
        actBF (D.obj.obj (WithTerminal.of (Discrete.mk i))) g ≫
          (((enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i)) ≫
            diagramProjBF _ _).app m σ).obj r).of := by
      have hi := hY i
      change (eHomWhiskerLeft SSet.{0} (valBF (D.obj.obj (WithTerminal.of (Discrete.mk i))))
          (actBF (E.obj.obj (WithTerminal.of (Discrete.mk i))) g)).app m _ =
        (eHomWhiskerRight SSet.{0} (actBF (D.obj.obj (WithTerminal.of (Discrete.mk i))) g)
          (valBF (E.obj.obj (WithTerminal.of (Discrete.mk i))))).app m _ at hi
      rw [folk_eHomWhiskerLeft_app_simplex, folk_eHomWhiskerRight_app_simplex] at hi
      exact congrArg Core.of (Functor.congr_obj hi r)
    let FX : valBF (D.obj.obj WithTerminal.star) ⟶ valBF (E.obj.obj WithTerminal.star) :=
      (((enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _).app m σ).obj r).of
    let FY (i : Fin n) : valBF (D.obj.obj (WithTerminal.of (Discrete.mk i))) ⟶
        valBF (E.obj.obj (WithTerminal.of (Discrete.mk i))) :=
      (((enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i)) ≫
        diagramProjBF _ _).app m σ).obj r).of
    have hc1 (i : Fin n) : FY i ⋙ compBF (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) =
        compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⋙ FX :=
      congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex D E m σ i) r)
    have hL1 := (cofanMidMap_comp (G := FreeNat) id (g * ·) FX FY hc1
      (actBF (E.obj.obj WithTerminal.star) g)
      (fun i ↦ actBF (E.obj.obj (WithTerminal.of (Discrete.mk i))) g)
      (fun i ↦ actBF_naturality (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) g)
      (fun i ↦ by
        have hnatE : actBF (E.obj.obj (WithTerminal.of (Discrete.mk i))) g ⋙
            compBF (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) =
            compBF (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⋙
            actBF (E.obj.obj WithTerminal.star) g :=
          actBF_naturality (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) g
        change (FY i ⋙ actBF (E.obj.obj (WithTerminal.of (Discrete.mk i))) g) ⋙
            compBF (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) =
          compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⋙
            (FX ⋙ actBF (E.obj.obj WithTerminal.star) g)
        rw [Functor.assoc, hnatE, ← Functor.assoc, hc1 i, Functor.assoc])).symm
    have hR1 := (cofanMidMap_comp (G := FreeNat) (g * ·) id
      (actBF (D.obj.obj WithTerminal.star) g)
      (fun i ↦ actBF (D.obj.obj (WithTerminal.of (Discrete.mk i))) g)
      (fun i ↦ actBF_naturality (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) g)
      FX FY hc1
      (fun i ↦ by
        have hnatD : actBF (D.obj.obj (WithTerminal.of (Discrete.mk i))) g ⋙
            compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) =
            compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⋙
            actBF (D.obj.obj WithTerminal.star) g :=
          actBF_naturality (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) g
        change (actBF (D.obj.obj (WithTerminal.of (Discrete.mk i))) g ⋙ FY i) ⋙
            compBF (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) =
          compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⋙
            (actBF (D.obj.obj WithTerminal.star) g ⋙ FX)
        rw [Functor.assoc, hc1 i, ← Functor.assoc, hnatD, Functor.assoc])).symm
    change cofanMidMap (G := FreeNat) id FX FY hc1 ≫
        cofanMidMap (G := FreeNat) (g * ·) (actBF (E.obj.obj WithTerminal.star) g)
          (fun i ↦ actBF (E.obj.obj (WithTerminal.of (Discrete.mk i))) g)
          (fun i ↦ actBF_naturality (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) g) =
      cofanMidMap (G := FreeNat) (g * ·) (actBF (D.obj.obj WithTerminal.star) g)
          (fun i ↦ actBF (D.obj.obj (WithTerminal.of (Discrete.mk i))) g)
          (fun i ↦ actBF_naturality (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) g) ≫
        cofanMidMap (G := FreeNat) id FX FY hc1
    rw [hL1, hR1]
    have hgen : ∀ (F₁ F₂ : valBF (D.obj.obj WithTerminal.star) ⟶ valBF (E.obj.obj WithTerminal.star))
        (hF : F₁ = F₂)
        (G₁ G₂ : ∀ i, valBF (D.obj.obj (WithTerminal.of (Discrete.mk i))) ⟶
          valBF (E.obj.obj (WithTerminal.of (Discrete.mk i)))) (hG : G₁ = G₂)
        (hc₁ : ∀ i, G₁ i ⋙ compBF (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) =
          compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⋙ F₁)
        (hc₂ : ∀ i, G₂ i ⋙ compBF (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) =
          compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⋙ F₂),
        cofanMidMap (G := FreeNat) (g * ·) F₁ G₁ hc₁ = cofanMidMap (G := FreeNat) (g * ·) F₂ G₂ hc₂ := by
      rintro F₁ _ rfl G₁ _ rfl _ _; rfl
    exact hgen _ _ hx _ _ (funext hy) _ _
  refine CategoryTheory.Functor.ext hObj (fun r s hrs ↦ ?_)
  apply Core.hom_ext; apply NatTrans.ext; funext u
  conv_rhs => rw [core_conj_eqToHom_app]
  have hxa := core_hom_eq_app (Functor.congr_hom hX hrs) u.tgt
  rw [core_conj_eqToHom_app] at hxa
  let σX := (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _).app m σ
  have hF : (σX.obj r).of ≫ actBF (E.obj.obj WithTerminal.star) g =
      actBF (D.obj.obj WithTerminal.star) g ≫ (σX.obj r).of :=
    congrArg Core.of (Functor.congr_obj hX r)
  have hF' : (σX.obj s).of ≫ actBF (E.obj.obj WithTerminal.star) g =
      actBF (D.obj.obj WithTerminal.star) g ≫ (σX.obj s).of :=
    congrArg Core.of (Functor.congr_obj hX s)
  exact cofanMidNatIso_whisker_equiv_eq (G := FreeNat) (g * ·)
    (actBF (D.obj.obj WithTerminal.star) g)
    (fun i ↦ actBF (D.obj.obj (WithTerminal.of (Discrete.mk i))) g)
    (actBF (E.obj.obj WithTerminal.star) g)
    (fun i ↦ actBF (E.obj.obj (WithTerminal.of (Discrete.mk i))) g)
    (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex D E m σ i) r))
    (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex D E m σ i) s))
    (fun i ↦ actBF_naturality (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) g)
    (fun i ↦ actBF_naturality (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) g)
    (σX.map hrs).iso u hF hF' hxa (hEq := hObj r) (hEq' := hObj s)

private def diagramCofanMid (n : ℕ) :
    EnrichedFunctor SSet.{0}
      (Families (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) (CofanShape n)) DiagBF where
  obj D := cofanMidDiagram (fun i : Fin n ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk i)))
  map D E := diagramHomLiftBF _ _ (diagramCofanMapStar D E) (diagramCofanMapStar_equivariant D E)
  map_id D := by
    apply diagramProjBF_ext
    rw [Category.assoc, diagramHomLiftBF_proj, EnrichedFunctorCategory.diagram_eId_π]
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    have hX : (enrichedHomπ SSet.{0} D.obj D.obj WithTerminal.star ≫ diagramProjBF _ _).app m
        ((eId SSet.{0} D).app m PUnit.unit) =
        (eId SSet.{0} (valBF (D.obj.obj WithTerminal.star))).app m PUnit.unit := by
      have h : (eId SSet.{0} D ≫ enrichedHomπ SSet.{0} D.obj D.obj WithTerminal.star) ≫
            diagramProjBF (D.obj.obj WithTerminal.star) (D.obj.obj WithTerminal.star) =
          eId SSet.{0} (D.obj.obj WithTerminal.star) ≫
            diagramProjBF (D.obj.obj WithTerminal.star) (D.obj.obj WithTerminal.star) :=
        enrichedId_π SSet.{0} D.obj WithTerminal.star =≫ diagramProjBF _ _
      rw [Category.assoc, EnrichedFunctorCategory.diagram_eId_π] at h
      exact ConcreteCategory.congr_hom (congr_app h m) (PUnit.unit : (𝟙_ SSet.{0}).obj m)
    refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun r s hrs ↦ ?_)
    · apply congrArg Core.mk
      have hx := congrArg Core.of (Functor.congr_obj hX r)
      have hy (i : Fin n) : (((enrichedHomπ SSet.{0} D.obj D.obj (WithTerminal.of (Discrete.mk i)) ≫
            diagramProjBF _ _).app m ((eId SSet.{0} D).app m PUnit.unit)).obj r).of =
          𝟙 (valBF (D.obj.obj (WithTerminal.of (Discrete.mk i)))) := by
        have h : (eId SSet.{0} D ≫ enrichedHomπ SSet.{0} D.obj D.obj (WithTerminal.of (Discrete.mk i))) ≫
              diagramProjBF (D.obj.obj (WithTerminal.of (Discrete.mk i)))
                (D.obj.obj (WithTerminal.of (Discrete.mk i))) =
            eId SSet.{0} (D.obj.obj (WithTerminal.of (Discrete.mk i))) ≫
              diagramProjBF (D.obj.obj (WithTerminal.of (Discrete.mk i)))
                (D.obj.obj (WithTerminal.of (Discrete.mk i))) :=
          enrichedId_π SSet.{0} D.obj (WithTerminal.of (Discrete.mk i)) =≫ diagramProjBF _ _
        rw [Category.assoc, EnrichedFunctorCategory.diagram_eId_π] at h
        have hi := ConcreteCategory.congr_hom (congr_app h m) (PUnit.unit : (𝟙_ SSet.{0}).obj m)
        exact congrArg Core.of (Functor.congr_obj hi r)
      have hgen : ∀ (F : valBF (D.obj.obj WithTerminal.star) ⟶ valBF (D.obj.obj WithTerminal.star))
          (hF : F = 𝟙 _)
          (G : ∀ i, valBF (D.obj.obj (WithTerminal.of (Discrete.mk i))) ⟶
            valBF (D.obj.obj (WithTerminal.of (Discrete.mk i))))
          (hG : G = fun i ↦ 𝟙 _)
          (hc : ∀ i, G i ⋙ compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) =
            compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⋙ F),
          cofanMidMap (G := FreeNat) id F G hc = 𝟙 _ := by
        rintro _ rfl _ rfl _; exact cofanMidMap_id
      exact hgen _ hx _ (funext hy) _
    · apply Core.hom_ext; apply NatTrans.ext; funext u
      conv_rhs => rw [core_conj_eqToHom_app]
      have hxa := core_hom_eq_app (Functor.congr_hom hX hrs) u.tgt
      rw [core_conj_eqToHom_app] at hxa
      let σ0 := (enrichedHomπ SSet.{0} D.obj D.obj WithTerminal.star ≫ diagramProjBF _ _).app m
        ((eId SSet.{0} D).app m PUnit.unit)
      let hc0 (t) (i : Fin n) := congrArg Core.of (Functor.congr_obj
        (diagramCofan_hSimplex D D m ((eId SSet.{0} D).app m PUnit.unit) i) t)
      let hr_eq := Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX r)) u.tgt
      let hs_eq := Functor.congr_obj (congrArg Core.of (Functor.congr_obj hX s)) u.tgt
      change eqToHom (cofanMidMapObj_tgt id (σ0.obj r).of _ (hc0 r) u) ≫
          (σ0.map hrs).iso.hom.app u.tgt ≫
          eqToHom (cofanMidMapObj_tgt id (σ0.obj s).of _ (hc0 s) u).symm =
        eqToHom ((cofanMidMapObj_tgt id (σ0.obj r).of _ (hc0 r) u).trans hr_eq) ≫ 𝟙 _ ≫
        eqToHom (hs_eq.symm.trans (cofanMidMapObj_tgt id (σ0.obj s).of _ (hc0 s) u).symm)
      rw [hxa]
      change eqToHom _ ≫ (eqToHom _ ≫ 𝟙 _ ≫ eqToHom _) ≫ eqToHom _ = _
      simp
  map_comp D E F := by
    apply diagramProjBF_ext
    rw [Category.assoc, diagramHomLiftBF_proj, Category.assoc,
      EnrichedFunctorCategory.diagram_eComp_π, ← Category.assoc (_ ⊗ₘ _),
      MonoidalCategory.tensorHom_comp_tensorHom, diagramHomLiftBF_proj, diagramHomLiftBF_proj]
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
    have hX : (enrichedHomπ SSet.{0} D.obj F.obj WithTerminal.star ≫ diagramProjBF _ _).app m
        ((eComp SSet.{0} D E F).app m p) =
        (eComp SSet.{0} (valBF (D.obj.obj WithTerminal.star)) (valBF (E.obj.obj WithTerminal.star))
          (valBF (F.obj.obj WithTerminal.star))).app m
          ((enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _).app m p.1,
            (enrichedHomπ SSet.{0} E.obj F.obj WithTerminal.star ≫ diagramProjBF _ _).app m p.2) := by
      have h : (eComp SSet.{0} D E F ≫ enrichedHomπ SSet.{0} D.obj F.obj WithTerminal.star) ≫
            diagramProjBF (D.obj.obj WithTerminal.star) (F.obj.obj WithTerminal.star) =
          ((enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ⊗ₘ
            enrichedHomπ SSet.{0} E.obj F.obj WithTerminal.star) ≫
            eComp SSet.{0} (D.obj.obj WithTerminal.star) (E.obj.obj WithTerminal.star)
              (F.obj.obj WithTerminal.star)) ≫
            diagramProjBF (D.obj.obj WithTerminal.star) (F.obj.obj WithTerminal.star) :=
        enrichedComp_π SSet.{0} D.obj E.obj F.obj WithTerminal.star =≫ diagramProjBF _ _
      rw [Category.assoc, Category.assoc, EnrichedFunctorCategory.diagram_eComp_π,
        ← Category.assoc (_ ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom] at h
      exact ConcreteCategory.congr_hom (congr_app h m) p
    have hY (i : Fin n) : (enrichedHomπ SSet.{0} D.obj F.obj (WithTerminal.of (Discrete.mk i)) ≫
          diagramProjBF _ _).app m ((eComp SSet.{0} D E F).app m p) =
        (eComp SSet.{0} (valBF (D.obj.obj (WithTerminal.of (Discrete.mk i))))
          (valBF (E.obj.obj (WithTerminal.of (Discrete.mk i))))
          (valBF (F.obj.obj (WithTerminal.of (Discrete.mk i))))).app m
          ((enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i)) ≫
              diagramProjBF _ _).app m p.1,
            (enrichedHomπ SSet.{0} E.obj F.obj (WithTerminal.of (Discrete.mk i)) ≫
              diagramProjBF _ _).app m p.2) := by
      have h : (eComp SSet.{0} D E F ≫
            enrichedHomπ SSet.{0} D.obj F.obj (WithTerminal.of (Discrete.mk i))) ≫
            diagramProjBF (D.obj.obj (WithTerminal.of (Discrete.mk i)))
              (F.obj.obj (WithTerminal.of (Discrete.mk i))) =
          ((enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i)) ⊗ₘ
            enrichedHomπ SSet.{0} E.obj F.obj (WithTerminal.of (Discrete.mk i))) ≫
            eComp SSet.{0} (D.obj.obj (WithTerminal.of (Discrete.mk i)))
              (E.obj.obj (WithTerminal.of (Discrete.mk i)))
              (F.obj.obj (WithTerminal.of (Discrete.mk i)))) ≫
            diagramProjBF (D.obj.obj (WithTerminal.of (Discrete.mk i)))
              (F.obj.obj (WithTerminal.of (Discrete.mk i))) :=
        enrichedComp_π SSet.{0} D.obj E.obj F.obj (WithTerminal.of (Discrete.mk i)) =≫
          diagramProjBF _ _
      rw [Category.assoc, Category.assoc, EnrichedFunctorCategory.diagram_eComp_π,
        ← Category.assoc (_ ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom] at h
      exact ConcreteCategory.congr_hom (congr_app h m) p
    have hObj (r) :
        ((⟨cofanMidMap (G := FreeNat) id
            ((((enrichedHomπ SSet.{0} D.obj F.obj WithTerminal.star ≫ diagramProjBF _ _).app m
              ((eComp SSet.{0} D E F).app m p)).obj r).of)
            (fun i ↦ (((enrichedHomπ SSet.{0} D.obj F.obj (WithTerminal.of (Discrete.mk i)) ≫
              diagramProjBF _ _).app m ((eComp SSet.{0} D E F).app m p)).obj r).of)
            (fun i ↦ congrArg Core.of (Functor.congr_obj
              (diagramCofan_hSimplex D F m ((eComp SSet.{0} D E F).app m p) i) r))⟩ :
            Core (CofanMid FreeNat (valBF (D.obj.obj WithTerminal.star))
                (fun i ↦ valBF (D.obj.obj (WithTerminal.of (Discrete.mk i))))
                (fun i ↦ compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i)))) ⥤
              CofanMid FreeNat (valBF (F.obj.obj WithTerminal.star))
                (fun i ↦ valBF (F.obj.obj (WithTerminal.of (Discrete.mk i))))
                (fun i ↦ compBF (F.obj.map (WithTerminal.homFrom (Discrete.mk i)))))) =
          ⟨cofanMidMap (G := FreeNat) id
            ((((enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _).app m
              p.1).obj r).of)
            (fun i ↦ (((enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i)) ≫
              diagramProjBF _ _).app m p.1).obj r).of)
            (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex D E m p.1 i) r)) ⋙
          cofanMidMap (G := FreeNat) id
            ((((enrichedHomπ SSet.{0} E.obj F.obj WithTerminal.star ≫ diagramProjBF _ _).app m
              p.2).obj r).of)
            (fun i ↦ (((enrichedHomπ SSet.{0} E.obj F.obj (WithTerminal.of (Discrete.mk i)) ≫
              diagramProjBF _ _).app m p.2).obj r).of)
            (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex E F m p.2 i) r))⟩) := by
      apply congrArg Core.mk
      have hx := congrArg Core.of (Functor.congr_obj hX r)
      have hy (i : Fin n) := congrArg Core.of (Functor.congr_obj (hY i) r)
      have hgen : ∀ (F₁ : valBF (D.obj.obj WithTerminal.star) ⟶ valBF (E.obj.obj WithTerminal.star))
          (F₂ : valBF (E.obj.obj WithTerminal.star) ⟶ valBF (F.obj.obj WithTerminal.star))
          (F₁₂ : valBF (D.obj.obj WithTerminal.star) ⟶ valBF (F.obj.obj WithTerminal.star))
          (hF : F₁₂ = F₁ ≫ F₂)
          (G₁ : ∀ i, valBF (D.obj.obj (WithTerminal.of (Discrete.mk i))) ⟶
            valBF (E.obj.obj (WithTerminal.of (Discrete.mk i))))
          (G₂ : ∀ i, valBF (E.obj.obj (WithTerminal.of (Discrete.mk i))) ⟶
            valBF (F.obj.obj (WithTerminal.of (Discrete.mk i))))
          (G₁₂ : ∀ i, valBF (D.obj.obj (WithTerminal.of (Discrete.mk i))) ⟶
            valBF (F.obj.obj (WithTerminal.of (Discrete.mk i))))
          (hG : G₁₂ = fun i ↦ G₁ i ≫ G₂ i)
          (h₁ : ∀ i, G₁ i ⋙ compBF (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) =
            compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⋙ F₁)
          (h₂ : ∀ i, G₂ i ⋙ compBF (F.obj.map (WithTerminal.homFrom (Discrete.mk i))) =
            compBF (E.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⋙ F₂)
          (h₁₂ : ∀ i, G₁₂ i ⋙ compBF (F.obj.map (WithTerminal.homFrom (Discrete.mk i))) =
            compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i))) ⋙ F₁₂),
          cofanMidMap (G := FreeNat) id F₁₂ G₁₂ h₁₂ =
            cofanMidMap (G := FreeNat) id F₁ G₁ h₁ ≫ cofanMidMap (G := FreeNat) id F₂ G₂ h₂ := by
        rintro F₁ F₂ _ rfl G₁ G₂ _ rfl h₁ h₂ h₁₂
        exact cofanMidMap_comp id id F₁ G₁ h₁ F₂ G₂ h₂ h₁₂
      exact hgen _ _ _ hx _ _ _ (funext hy)
        (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex D E m p.1 i) r))
        (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex E F m p.2 i) r))
        (fun i ↦ congrArg Core.of (Functor.congr_obj
          (diagramCofan_hSimplex D F m ((eComp SSet.{0} D E F).app m p) i) r))
    refine CategoryTheory.Functor.ext hObj (fun r s hrs ↦ ?_)
    apply Core.hom_ext; apply NatTrans.ext; funext u
    conv_rhs => rw [core_conj_eqToHom_app]
    have hxa := core_hom_eq_app (Functor.congr_hom hX hrs) u.tgt
    rw [core_conj_eqToHom_app] at hxa
    exact cofanMidNatIso_hcomp_eq
      (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex D E m p.1 i) r))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex D E m p.1 i) s))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex E F m p.2 i) r))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex E F m p.2 i) s))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex D F m ((eComp SSet.{0} D E F).app m p) i) r))
      (fun i ↦ congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex D F m ((eComp SSet.{0} D E F).app m p) i) s))
      (((enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _).app m p.1).map hrs).iso
      (((enrichedHomπ SSet.{0} E.obj F.obj WithTerminal.star ≫ diagramProjBF _ _).app m p.2).map hrs).iso
      (((enrichedHomπ SSet.{0} D.obj F.obj WithTerminal.star ≫ diagramProjBF _ _).app m ((eComp SSet.{0} D E F).app m p)).map hrs).iso
      u (congrArg Core.of (Functor.congr_obj hX r)) (congrArg Core.of (Functor.congr_obj hX s))
      (funext fun i ↦ congrArg Core.of (Functor.congr_obj (hY i) r))
      (funext fun i ↦ congrArg Core.of (Functor.congr_obj (hY i) s))
      hxa (hEq := hObj r) (hEq' := hObj s)

private theorem cofibrations_eq_projectiveCofibrations
    (P : ModelCategory DiagBF)
    (hP_fib : (letI := P; fibrations DiagBF) = EnrichedFunctorCategory.projectiveFibrations)
    (hP_weq : (letI := P; weakEquivalences DiagBF) = EnrichedFunctorCategory.diagramWeakEquivalences) :
    (letI := P; cofibrations DiagBF) = EnrichedFunctorCategory.projectiveCofibrations := by
  let := P
  rw [← trivialFibrations_llp (C := DiagBF)]
  have htf : trivialFibrations DiagBF =
      EnrichedFunctorCategory.projectiveFibrations ⊓
        EnrichedFunctorCategory.diagramWeakEquivalences := by
    rw [trivialFibrations, hP_fib, hP_weq]
  rw [htf]
  rfl

private theorem diagramFanFactorization_left_nat {n : ℕ}
    (D E : Families (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) (FanShape n)) :
    (evaluation SSet.{0} (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2)
        WithInitial.star).map D E ≫
      eHomWhiskerLeft SSet.{0} _ (fanMidDiagramLeft
        (fun i : Fin n ↦ E.obj.map (WithInitial.homTo (Discrete.mk i)))) =
    (diagramFanMid n).map D E ≫
      eHomWhiskerRight SSet.{0} (fanMidDiagramLeft
        (fun i : Fin n ↦ D.obj.map (WithInitial.homTo (Discrete.mk i)))) _ := by
  apply diagramProjBF_ext
  change enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫
      (eHomWhiskerLeft SSet.{0} _ _ ≫ diagramProjBF _ _) =
    diagramHomLiftBF _ _ (diagramFanMapStar D E) (diagramFanMapStar_equivariant D E) ≫
      (eHomWhiskerRight SSet.{0} _ _ ≫ diagramProjBF _ _)
  rw [eHomWhiskerLeft_diagramProjBF, eHomWhiskerRight_diagramProjBF,
    ← Category.assoc, ← Category.assoc, diagramHomLiftBF_proj,
    compBF_fanMidDiagramLeft, compBF_fanMidDiagramLeft]
  apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro σ
  let σX := (enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫ diagramProjBF _ _).app m σ
  let σY (j : Fin n) :=
    (enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk j)) ≫
      diagramProjBF _ _).app m σ
  change (eHomWhiskerLeft SSet.{0} _ _).app m σX =
    (eHomWhiskerRight SSet.{0} _ _).app m ((diagramFanMapStar D E).app m σ)
  rw [folk_eHomWhiskerLeft_app_simplex, folk_eHomWhiskerRight_app_simplex]
  refine CategoryTheory.Functor.ext (fun r ↦ congrArg Core.mk
    (fanMidMap_left (G := FreeNat) id (σX.obj r).of (fun j ↦ ((σY j).obj r).of)
      (fun j ↦ congrArg Core.of (Functor.congr_obj (diagramFan_hSimplex D E m σ j) r))).symm)
    (fun r s hrs ↦ ?_)
  apply Core.hom_ext; apply NatTrans.ext; funext x
  conv_rhs => rw [core_conj_eqToHom_app, fanMid_eqToHom, fanMid_eqToHom]
  change (σX.map hrs).iso.hom.app x =
    𝟙 _ ≫ (𝟙 _ ≫ (σX.map hrs).iso.hom.app x ≫ 𝟙 _) ≫ 𝟙 _
  simp

private theorem diagramFanFactorization_right_nat {n : ℕ} (i : Fin n)
    (D E : Families (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) (FanShape n)) :
    (diagramFanMid n).map D E ≫
      eHomWhiskerLeft SSet.{0} _ (fanMidDiagramRight
        (fun j : Fin n ↦ E.obj.map (WithInitial.homTo (Discrete.mk j))) i) =
    (evaluation SSet.{0} (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2)
        (WithInitial.of (Discrete.mk i))).map D E ≫
      eHomWhiskerRight SSet.{0} (fanMidDiagramRight
        (fun j : Fin n ↦ D.obj.map (WithInitial.homTo (Discrete.mk j))) i) _ := by
  apply diagramProjBF_ext
  change diagramHomLiftBF _ _ (diagramFanMapStar D E) (diagramFanMapStar_equivariant D E) ≫
      (eHomWhiskerLeft SSet.{0} _ _ ≫ diagramProjBF _ _) =
    enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk i)) ≫
      (eHomWhiskerRight SSet.{0} _ _ ≫ diagramProjBF _ _)
  rw [eHomWhiskerLeft_diagramProjBF, eHomWhiskerRight_diagramProjBF,
    ← Category.assoc, ← Category.assoc, diagramHomLiftBF_proj,
    compBF_fanMidDiagramRight, compBF_fanMidDiagramRight]
  apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro σ
  let σX := (enrichedHomπ SSet.{0} D.obj E.obj WithInitial.star ≫ diagramProjBF _ _).app m σ
  let σY (j : Fin n) :=
    (enrichedHomπ SSet.{0} D.obj E.obj (WithInitial.of (Discrete.mk j)) ≫
      diagramProjBF _ _).app m σ
  change (eHomWhiskerLeft SSet.{0} _ _).app m ((diagramFanMapStar D E).app m σ) =
    (eHomWhiskerRight SSet.{0} _ _).app m (σY i)
  rw [folk_eHomWhiskerLeft_app_simplex, folk_eHomWhiskerRight_app_simplex]
  refine CategoryTheory.Functor.ext (fun r ↦ congrArg Core.mk
    (fanMidMap_right (G := FreeNat) id (σX.obj r).of (fun j ↦ ((σY j).obj r).of)
      (fun j ↦ congrArg Core.of (Functor.congr_obj (diagramFan_hSimplex D E m σ j) r)) i))
    (fun r s hrs ↦ ?_)
  apply Core.hom_ext; apply NatTrans.ext; funext u
  conv_rhs => rw [core_conj_eqToHom_app]
  have hη (j : Fin n) (x : (valBF (D.obj.obj WithInitial.star)).Carrier) :
      (compBF (E.obj.map (WithInitial.homTo (Discrete.mk j)))).map
          ((σX.map hrs).iso.hom.app x) =
        eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj (diagramFan_hSimplex D E m σ j) r)) x) ≫
          (((σY j).map hrs).iso.hom.app
            ((compBF (D.obj.map (WithInitial.homTo (Discrete.mk j)))).obj x)) ≫
          eqToHom (Functor.congr_obj (congrArg Core.of (Functor.congr_obj (diagramFan_hSimplex D E m σ j) s)) x).symm := by
    have hma := core_hom_eq_app (Functor.congr_hom (diagramFan_hSimplex D E m σ j) hrs) x
    rw [core_conj_eqToHom_app] at hma
    exact hma
  exact fanMidNatIso_whiskerRight id _ _ _ _ hη i u

private def diagramFanFactorization
    (P : ModelCategory DiagBF)
    (hP_fib : (letI := P; fibrations DiagBF) = EnrichedFunctorCategory.projectiveFibrations)
    (hP_weq : (letI := P; weakEquivalences DiagBF) = EnrichedFunctorCategory.diagramWeakEquivalences)
    (n : ℕ) :
    letI := P
    FanFactorization SSet.{0} (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) n :=
  letI := P
  { middle := diagramFanMid n
    middle_mem D x := by
      obtain rfl : x = starBF := eq_starBF x
      exact fanMidCat_countableBC2 FreeNat _ _ _
        (D.property WithInitial.star starBF)
        (fun i ↦ D.property (WithInitial.of (Discrete.mk i)) starBF)
    left := mkChunkLeg
      (evaluation SSet.{0} (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) WithInitial.star)
      (diagramFanMid n)
      (fun D ↦ fanMidDiagramLeft (fun i : Fin n ↦ D.obj.map (WithInitial.homTo (Discrete.mk i))))
      diagramFanFactorization_left_nat
    right i := mkChunkLeg (diagramFanMid n)
      (evaluation SSet.{0} (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2)
        (WithInitial.of (Discrete.mk i)))
      (fun D ↦ fanMidDiagramRight (fun j : Fin n ↦ D.obj.map (WithInitial.homTo (Discrete.mk j))) i)
      (diagramFanFactorization_right_nat i)
    factors D i := by
      rw [mkChunkLeg_component, mkChunkLeg_component]
      exact fanMidDiagram_factors _ i
    trivialCofibration D := by
      rw [mkChunkLeg_component]
      change (letI := P; cofibrations DiagBF) _ ∧ (letI := P; weakEquivalences DiagBF) _
      rw [cofibrations_eq_projectiveCofibrations P hP_fib hP_weq, hP_weq]
      refine ⟨fanMidDiagramLeft_projectiveCofibration _, fun x ↦ ?_⟩
      obtain rfl : x = starBF := eq_starBF x
      change weakEquivalences FolkCat (compBF (fanMidDiagramLeft _))
      rw [compBF_fanMidDiagramLeft]
      exact fanMidLeft_isEquivalence FreeNat _ _ _
    fibration D := by
      change (letI := P; fibrations DiagBF) _
      rw [hP_fib]
      simp only [mkChunkLeg_component]
      exact fanMidDiagramRight_piLift_projectiveFibration _ }

private theorem diagramCofanFactorization_left_nat {n : ℕ} (i : Fin n)
    (D E : Families (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) (CofanShape n)) :
    (evaluation SSet.{0} (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2)
        (WithTerminal.of (Discrete.mk i))).map D E ≫
      eHomWhiskerLeft SSet.{0} _ (cofanMidDiagramLeft
        (fun j : Fin n ↦ E.obj.map (WithTerminal.homFrom (Discrete.mk j))) i) =
    (diagramCofanMid n).map D E ≫
      eHomWhiskerRight SSet.{0} (cofanMidDiagramLeft
        (fun j : Fin n ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk j))) i) _ := by
  apply diagramProjBF_ext
  change enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk i)) ≫
      (eHomWhiskerLeft SSet.{0} _ _ ≫ diagramProjBF _ _) =
    diagramHomLiftBF _ _ (diagramCofanMapStar D E) (diagramCofanMapStar_equivariant D E) ≫
      (eHomWhiskerRight SSet.{0} _ _ ≫ diagramProjBF _ _)
  rw [eHomWhiskerLeft_diagramProjBF, eHomWhiskerRight_diagramProjBF,
    ← Category.assoc, ← Category.assoc, diagramHomLiftBF_proj,
    compBF_cofanMidDiagramLeft, compBF_cofanMidDiagramLeft]
  apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro σ
  let σX := (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _).app m σ
  let σY (j : Fin n) :=
    (enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk j)) ≫
      diagramProjBF _ _).app m σ
  change (eHomWhiskerLeft SSet.{0} _ _).app m (σY i) =
    (eHomWhiskerRight SSet.{0} _ _).app m ((diagramCofanMapStar D E).app m σ)
  rw [folk_eHomWhiskerLeft_app_simplex, folk_eHomWhiskerRight_app_simplex]
  refine CategoryTheory.Functor.ext (fun r ↦ congrArg Core.mk
    (cofanMidMap_left (G := FreeNat) id (σX.obj r).of (fun j ↦ ((σY j).obj r).of)
      (fun j ↦ congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex D E m σ j) r)) i).symm)
    (fun r s hrs ↦ ?_)
  apply Core.hom_ext; apply NatTrans.ext; funext y
  conv_rhs => rw [core_conj_eqToHom_app]
  have hma := core_hom_eq_app (Functor.congr_hom (diagramCofan_hSimplex D E m σ i) hrs) y
  rw [core_conj_eqToHom_app] at hma
  change (compBF (E.obj.map (WithTerminal.homFrom (Discrete.mk i)))).map
      (((σY i).map hrs).iso.hom.app y) =
    𝟙 _ ≫ (eqToHom _ ≫
      ((σX.map hrs).iso.hom.app
        ((compBF (D.obj.map (WithTerminal.homFrom (Discrete.mk i)))).obj y)) ≫
        eqToHom _) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact hma

private theorem diagramCofanFactorization_right_nat {n : ℕ}
    (D E : Families (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) (CofanShape n)) :
    (diagramCofanMid n).map D E ≫
      eHomWhiskerLeft SSet.{0} _ (cofanMidDiagramRight
        (fun j : Fin n ↦ E.obj.map (WithTerminal.homFrom (Discrete.mk j)))) =
    (evaluation SSet.{0} (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2)
        WithTerminal.star).map D E ≫
      eHomWhiskerRight SSet.{0} (cofanMidDiagramRight
        (fun j : Fin n ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk j)))) _ := by
  apply diagramProjBF_ext
  change diagramHomLiftBF _ _ (diagramCofanMapStar D E) (diagramCofanMapStar_equivariant D E) ≫
      (eHomWhiskerLeft SSet.{0} _ _ ≫ diagramProjBF _ _) =
    enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫
      (eHomWhiskerRight SSet.{0} _ _ ≫ diagramProjBF _ _)
  rw [eHomWhiskerLeft_diagramProjBF, eHomWhiskerRight_diagramProjBF,
    ← Category.assoc, ← Category.assoc, diagramHomLiftBF_proj,
    compBF_cofanMidDiagramRight, compBF_cofanMidDiagramRight]
  apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro σ
  let σX := (enrichedHomπ SSet.{0} D.obj E.obj WithTerminal.star ≫ diagramProjBF _ _).app m σ
  let σY (j : Fin n) :=
    (enrichedHomπ SSet.{0} D.obj E.obj (WithTerminal.of (Discrete.mk j)) ≫
      diagramProjBF _ _).app m σ
  change (eHomWhiskerLeft SSet.{0} _ _).app m ((diagramCofanMapStar D E).app m σ) =
    (eHomWhiskerRight SSet.{0} _ _).app m σX
  rw [folk_eHomWhiskerLeft_app_simplex, folk_eHomWhiskerRight_app_simplex]
  refine CategoryTheory.Functor.ext (fun r ↦ congrArg Core.mk
    (cofanMidMap_right (G := FreeNat) id (σX.obj r).of (fun j ↦ ((σY j).obj r).of)
      (fun j ↦ congrArg Core.of (Functor.congr_obj (diagramCofan_hSimplex D E m σ j) r))))
    (fun r s hrs ↦ ?_)
  apply Core.hom_ext; apply NatTrans.ext; funext u
  conv_rhs => rw [core_conj_eqToHom_app]
  rfl

private def diagramCofanFactorization
    (P : ModelCategory DiagBF)
    (hP_fib : (letI := P; fibrations DiagBF) = EnrichedFunctorCategory.projectiveFibrations)
    (hP_weq : (letI := P; weakEquivalences DiagBF) = EnrichedFunctorCategory.diagramWeakEquivalences)
    (n : ℕ) :
    letI := P
    CofanFactorization SSet.{0} (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) n :=
  letI := P
  { middle := diagramCofanMid n
    middle_mem D x := by
      obtain rfl : x = starBF := eq_starBF x
      exact cofanMidCat_countableBC2 FreeNat 1 _ _ _
        (D.property WithTerminal.star starBF)
        (fun i ↦ D.property (WithTerminal.of (Discrete.mk i)) starBF)
    left i := mkChunkLeg
      (evaluation SSet.{0} (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2)
        (WithTerminal.of (Discrete.mk i)))
      (diagramCofanMid n)
      (fun D ↦ cofanMidDiagramLeft (fun j : Fin n ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk j))) i)
      (diagramCofanFactorization_left_nat i)
    right := mkChunkLeg (diagramCofanMid n)
      (evaluation SSet.{0} (EnrichedModel.diagramsIn SSet.{0} IndexBF countableBC2) WithTerminal.star)
      (fun D ↦ cofanMidDiagramRight (fun j : Fin n ↦ D.obj.map (WithTerminal.homFrom (Discrete.mk j))))
      diagramCofanFactorization_right_nat
    factors D i := by
      rw [mkChunkLeg_component, mkChunkLeg_component]
      exact cofanMidDiagram_factors _ i
    cofibration D := by
      change (letI := P; cofibrations DiagBF) _
      rw [cofibrations_eq_projectiveCofibrations P hP_fib hP_weq]
      simp only [mkChunkLeg_component]
      exact cofanMidDiagramLeft_sigmaDesc_projectiveCofibration _
    trivialFibration D := by
      rw [mkChunkLeg_component]
      change (letI := P; fibrations DiagBF) _ ∧ (letI := P; weakEquivalences DiagBF) _
      rw [hP_fib, hP_weq]
      refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · obtain rfl : x = starBF := eq_starBF x
        change fibrations FolkCat (compBF (cofanMidDiagramRight _))
        rw [compBF_cofanMidDiagramRight]
        exact (cofanMidRight_trivialFibration FreeNat 1 _ _ _).1
      · obtain rfl : x = starBF := eq_starBF x
        change weakEquivalences FolkCat (compBF (cofanMidDiagramRight _))
        rw [compBF_cofanMidDiagramRight]
        exact (cofanMidRight_trivialFibration FreeNat 1 _ _ _).2 }

/-- The diagrams `C_BF ⟶ FolkCat` with values in `countableBC2` form a chunk of `FolkCat^{C_BF}`
for the projective model structure (HTT Definition A.3.4.9). -/
theorem isChunk_diagramsIn_countableBC2
    (P : ModelCategory (EnrichedFunctorCategory SSet.{0} C_BF FolkCat))
    (hP_fib : (letI := P; fibrations (EnrichedFunctorCategory SSet.{0} C_BF FolkCat)) =
      EnrichedFunctorCategory.projectiveFibrations)
    (hP_weq : (letI := P; weakEquivalences (EnrichedFunctorCategory SSet.{0} C_BF FolkCat)) =
      EnrichedFunctorCategory.diagramWeakEquivalences) :
    letI := P
    EnrichedChunk.IsChunk SSet.{0} (EnrichedModel.diagramsIn SSet.{0} C_BF countableBC2) :=
  letI := P
  { fan n := ⟨diagramFanFactorization P hP_fib hP_weq n⟩
    cofan n := ⟨diagramCofanFactorization P hP_fib hP_weq n⟩ }

/-- **Step 1 of the refutation (Hub #3965)**: `countableBC2` is a `C_BF`-chunk of `FolkCat` in
the projective sense of HTT Definition A.3.4.9 (`EnrichedModel.IsDiagramChunk` for the projective
model structure on `FolkCat^{C_BF}`). -/
theorem isDiagramChunk_countableBC2
    (P : ModelCategory (EnrichedFunctorCategory SSet.{0} C_BF FolkCat))
    (hP_fib : (letI := P; fibrations (EnrichedFunctorCategory SSet.{0} C_BF FolkCat)) =
      EnrichedFunctorCategory.projectiveFibrations)
    (hP_weq : (letI := P; weakEquivalences (EnrichedFunctorCategory SSet.{0} C_BF FolkCat)) =
      EnrichedFunctorCategory.diagramWeakEquivalences) :
    letI := kanQuillenModelCategory.{0}
    letI := P
    EnrichedModel.IsDiagramChunk SSet.{0} C_BF countableBC2 :=
  ⟨isChunk_countableBC2, isChunk_diagramsIn_countableBC2 P hP_fib hP_weq⟩

end DiagramChunk

/-! ### Section 5: No injectively fibrant diagram lies in `countableBC2^{BF}` -/

section InjectiveObstruction

/-- Helper abbreviation for the action of `g : FreeNat` under `D : SingleObj FreeNat ⥤ FolkCat`. -/
private abbrev act (D : SingleObj FreeNat ⥤ FolkCat) (g : FreeNat) :
    D.obj (SingleObj.star FreeNat) ⟶ D.obj (SingleObj.star FreeNat) :=
  D.map (X := SingleObj.star FreeNat) (Y := SingleObj.star FreeNat) g

/-- The indiscrete groupoid on `FreeNat` with left translation `FreeNat`-action (`EF`). -/
private structure EFObj : Type 0 where
  val : FreeNat

private instance efCat : SmallCategory EFObj where
  Hom _ _ := PUnit.{1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private def efDiagram : SingleObj FreeNat ⥤ FolkCat where
  obj _ := FolkCat.of EFObj
  map {X Y} g :=
    let g' : FreeNat := g
    { obj k := ⟨g' * k.val⟩
      map _ := PUnit.unit
      map_id _ := rfl
      map_comp _ _ := rfl }
  map_id _ := CategoryTheory.Functor.ext (fun ⟨k⟩ ↦ congrArg EFObj.mk (one_mul k))
    (fun _ _ _ ↦ rfl)
  map_comp {X Y Z} g h :=
    let g' : FreeNat := g
    let h' : FreeNat := h
    CategoryTheory.Functor.ext (fun ⟨k⟩ ↦ by
      change EFObj.mk ((h' * g') * k) = EFObj.mk (h' * (g' * k))
      rw [mul_assoc])
    (fun _ _ _ ↦ rfl)

/-- The indiscrete groupoid on `Option FreeNat` (`EF⁺`), where `none` is fixed and
`some k ↦ some (g * k)`. -/
private structure EFPlusObj : Type 0 where
  val : Option FreeNat

private instance efPlusCat : SmallCategory EFPlusObj where
  Hom _ _ := PUnit.{1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private def efPlusDiagram : SingleObj FreeNat ⥤ FolkCat where
  obj _ := FolkCat.of EFPlusObj
  map {X Y} g :=
    let g' : FreeNat := g
    { obj k := ⟨k.val.map (g' * ·)⟩
      map _ := PUnit.unit
      map_id _ := rfl
      map_comp _ _ := rfl }
  map_id _ := CategoryTheory.Functor.ext (fun ⟨k⟩ ↦ by
      cases k with
      | none => rfl
      | some k => exact congrArg (fun z ↦ EFPlusObj.mk (some z)) (one_mul k))
    (fun _ _ _ ↦ rfl)
  map_comp {X Y Z} g h :=
    let g' : FreeNat := g
    let h' : FreeNat := h
    CategoryTheory.Functor.ext (fun ⟨k⟩ ↦ by
      cases k with
      | none => rfl
      | some k =>
        change EFPlusObj.mk (some ((h' * g') * k)) = EFPlusObj.mk (some (h' * (g' * k)))
        rw [mul_assoc])
    (fun _ _ _ ↦ rfl)

/-- The `FreeNat`-equivariant inclusion `EF ↪ EF⁺`, a pointwise trivial cofibration. -/
private def efIncl : efDiagram ⟶ efPlusDiagram where
  app _ :=
    { obj k := ⟨some k.val⟩
      map _ := PUnit.unit
      map_id _ := rfl
      map_comp _ _ := rfl }
  naturality _ _ _ := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private theorem efIncl_isPointwiseTrivialCofibration :
    ((cofibrations FolkCat).functorCategory (SingleObj FreeNat) ⊓
      (weakEquivalences FolkCat).functorCategory (SingleObj FreeNat)) efIncl := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · intro ⟨a⟩ ⟨b⟩ h
    exact congrArg EFObj.mk (Option.some.inj (congrArg EFPlusObj.val h))
  · let invF : FolkCat.of EFPlusObj ⟶ FolkCat.of EFObj :=
      { obj _ := ⟨1⟩
        map _ := PUnit.unit
        map_id _ := rfl
        map_comp _ _ := rfl }
    let eqv : EFObj ≌ EFPlusObj :=
      { functor := efIncl.app (SingleObj.star FreeNat)
        inverse := invF
        unitIso := NatIso.ofComponents (fun _ ↦ ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩) (fun _ ↦ rfl)
        counitIso := NatIso.ofComponents (fun _ ↦ ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩) (fun _ ↦ rfl)
        functor_unitIso_comp _ := rfl }
    exact eqv.isEquivalence_functor

private theorem not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  classical
  intro h
  obtain ⟨e, he⟩ := exists_injective_nat (ℕ → Bool)
  let d : ℕ → Bool := fun n ↦
    if hEx : ∃ a : ℕ → Bool, e a = n then !(Classical.choose hEx n) else false
  have hEx : ∃ a : ℕ → Bool, e a = e d := ⟨d, rfl⟩
  have hch : Classical.choose hEx = d := he (Classical.choose_spec hEx)
  have hval : d (e d) = !(d (e d)) := by
    change (if hEx' : ∃ a, e a = e d then !(Classical.choose hEx' (e d)) else false) = _
    simp only [hEx, ↓reduceDIte, hch]
  cases h : d (e d) <;> simp [h] at hval

/-- Helper cocycle group `M = Σ g : FreeNat, (x₀ ⟶ (act D g).obj x₀)` for constructing strict
equivariant functors `EF ⥤ X` by `FreeGroup.lift`. -/
private structure CocycleElem (D : SingleObj FreeNat ⥤ FolkCat)
    (x₀ : (D.obj (SingleObj.star FreeNat)).Carrier) where
  g : FreeNat
  hom : x₀ ⟶ (act D g).obj x₀

private theorem act_mul (D : SingleObj FreeNat ⥤ FolkCat) (g h : FreeNat)
    (x : (D.obj (SingleObj.star FreeNat)).Carrier) :
    (act D (g * h)).obj x = (act D g).obj ((act D h).obj x) := by
  have hm : act D (g * h) = act D h ⋙ act D g := by
    change D.map (CategoryStruct.comp (X := SingleObj.star FreeNat)
      (Y := SingleObj.star FreeNat) (Z := SingleObj.star FreeNat) h g) = _
    exact D.map_comp (X := SingleObj.star FreeNat) (Y := SingleObj.star FreeNat)
      (Z := SingleObj.star FreeNat) h g
  exact Functor.congr_obj hm x

private theorem act_one (D : SingleObj FreeNat ⥤ FolkCat)
    (x : (D.obj (SingleObj.star FreeNat)).Carrier) :
    (act D 1).obj x = x := by
  have hm : act D 1 = 𝟭 _ := D.map_id (SingleObj.star FreeNat)
  exact Functor.congr_obj hm x

private theorem act_map_mul (D : SingleObj FreeNat ⥤ FolkCat) (g h : FreeNat)
    {x y : (D.obj (SingleObj.star FreeNat)).Carrier} (f : x ⟶ y) :
    (act D (g * h)).map f =
      eqToHom (act_mul D g h x) ≫ (act D g).map ((act D h).map f) ≫
        eqToHom (act_mul D g h y).symm := by
  have hm : act D (g * h) = act D h ⋙ act D g := by
    change D.map (CategoryStruct.comp (X := SingleObj.star FreeNat)
      (Y := SingleObj.star FreeNat) (Z := SingleObj.star FreeNat) h g) = _
    exact D.map_comp (X := SingleObj.star FreeNat) (Y := SingleObj.star FreeNat)
      (Z := SingleObj.star FreeNat) h g
  exact Functor.congr_hom hm f

private theorem act_map_one (D : SingleObj FreeNat ⥤ FolkCat)
    {x y : (D.obj (SingleObj.star FreeNat)).Carrier} (f : x ⟶ y) :
    (act D 1).map f =
      eqToHom (act_one D x) ≫ f ≫ eqToHom (act_one D y).symm := by
  have hm : act D 1 = 𝟭 _ := D.map_id (SingleObj.star FreeNat)
  exact Functor.congr_hom hm f

private theorem cocycleElem_ext {D : SingleObj FreeNat ⥤ FolkCat}
    {x₀ : (D.obj (SingleObj.star FreeNat)).Carrier} {u v : CocycleElem D x₀}
    (hg : u.g = v.g)
    (hh : u.hom ≫ eqToHom (congrArg (fun k : FreeNat ↦ (act D k).obj x₀) hg) = v.hom) :
    u = v := by
  rcases u with ⟨g₁, f₁⟩; rcases v with ⟨g₂, f₂⟩
  dsimp only at hg hh; subst hg
  simp only [eqToHom_refl, Category.comp_id] at hh
  subst hh; rfl

private theorem cocycleElem_hom_of_eq {D : SingleObj FreeNat ⥤ FolkCat}
    {x₀ : (D.obj (SingleObj.star FreeNat)).Carrier} {u v : CocycleElem D x₀} (h : u = v) :
    u.hom ≫ eqToHom (congrArg (fun z : CocycleElem D x₀ ↦ (act D z.g).obj x₀) h) = v.hom := by
  cases h; simp

private theorem act_faithful (D : SingleObj FreeNat ⥤ FolkCat) (g : FreeNat) :
    (act D g).Faithful := by
  constructor
  intro x y f₁ f₂ hf
  have hinv := congrArg (act D g⁻¹).map hf
  have hm1 := act_map_mul D g⁻¹ g f₁
  have hm2 := act_map_mul D g⁻¹ g f₂
  have h1 := act_map_one D f₁
  have h2 := act_map_one D f₂
  have hg : g⁻¹ * g = 1 := inv_mul_cancel g
  have heq : (act D (g⁻¹ * g)).map f₁ = (act D (g⁻¹ * g)).map f₂ := by
    rw [hm1, hm2, hinv]
  rw [hg] at heq
  rw [h1, h2] at heq
  have h3 := eqToHom (act_one D x).symm ≫= heq =≫ eqToHom (act_one D y)
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, Category.id_comp] using h3

/-- For any ordinary `FreeNat`-diagram `D` whose value is a countable `BC₂`-groupoid,
`D` cannot be injectively fibrant (i.e. `terminal.from D` does not have RLP against `efIncl`). -/
private theorem not_rlp_efIncl_of_countableBC2 (D : SingleObj FreeNat ⥤ FolkCat)
    (hD : countableBC2 (D.obj (SingleObj.star FreeNat)))
    (hLift : HasLiftingProperty efIncl (terminal.from D)) : False := by
  let X : FolkCat := D.obj (SingleObj.star FreeNat)
  have hCount : Countable X.Carrier := hD.1
  have hEquiv : Nonempty (X.Carrier ≌ BC2) := hD.2
  obtain ⟨x₀⟩ := nonempty_carrier_of_equiv_BC2 hEquiv
  have hIso : ∀ {x y : X.Carrier} (f : x ⟶ y), IsIso f := fun f ↦ isIso_of_equiv_BC2 hEquiv f
  -- Group structure on `CocycleElem D x₀`.
  let mulFn (u v : CocycleElem D x₀) : CocycleElem D x₀ :=
    ⟨u.g * v.g, u.hom ≫ (act D u.g).map v.hom ≫ eqToHom (act_mul D u.g v.g x₀).symm⟩
  let oneVal : CocycleElem D x₀ := ⟨1, eqToHom (act_one D x₀).symm⟩
  let invFn (u : CocycleElem D x₀) : CocycleElem D x₀ :=
    have := hIso u.hom
    ⟨u.g⁻¹, eqToHom (show x₀ = (act D u.g⁻¹).obj ((act D u.g).obj x₀) by
        rw [← act_mul D u.g⁻¹ u.g x₀, inv_mul_cancel, act_one D x₀]) ≫
      (act D u.g⁻¹).map (inv u.hom) ≫ eqToHom rfl⟩
  let cocycleGroup : Group (CocycleElem D x₀) :=
    { mul := mulFn
      one := oneVal
      inv := invFn
      mul_assoc u v w := by
        refine cocycleElem_ext (mul_assoc u.g v.g w.g) ?_
        change (mulFn (mulFn u v) w).hom ≫ eqToHom _ = (mulFn u (mulFn v w)).hom
        dsimp only [mulFn]
        rw [Functor.map_comp, Functor.map_comp, act_map_mul D u.g v.g w.hom, eqToHom_map]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp]
      one_mul u := by
        refine cocycleElem_ext (one_mul u.g) ?_
        change (mulFn oneVal u).hom ≫ eqToHom _ = u.hom
        dsimp only [mulFn, oneVal]
        rw [act_map_one D u.hom]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id, Category.id_comp]
      mul_one u := by
        refine cocycleElem_ext (mul_one u.g) ?_
        change (mulFn u oneVal).hom ≫ eqToHom _ = u.hom
        dsimp only [mulFn, oneVal]
        rw [eqToHom_map]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      inv_mul_cancel u := by
        have := hIso u.hom
        refine cocycleElem_ext (inv_mul_cancel u.g) ?_
        change (mulFn (invFn u) u).hom ≫ eqToHom _ = oneVal.hom
        dsimp only [mulFn, invFn, oneVal]
        simp only [eqToHom_refl, Category.comp_id, Category.assoc]
        rw [← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
          Category.id_comp, eqToHom_trans, eqToHom_trans] }
  let := cocycleGroup
  -- Choose one reference morphism `u n : x₀ ⟶ (act D (FreeGroup.of n)).obj x₀` per generator.
  let u : ∀ n : ℕ, x₀ ⟶ (act D (FreeGroup.of n)).obj x₀ := fun n ↦
    (nonempty_hom_of_equiv_BC2 hEquiv x₀ ((act D (FreeGroup.of n)).obj x₀)).some
  let τ₀ : x₀ ⟶ x₀ := nonidAut hEquiv x₀
  -- For each `a : ℕ → Bool`, build the cocycle homomorphism `φ a : FreeNat →* CocycleElem D x₀`.
  let φ (a : ℕ → Bool) : FreeNat →* CocycleElem D x₀ :=
    FreeGroup.lift fun n ↦ ⟨FreeGroup.of n, if a n then τ₀ ≫ u n else u n⟩
  have hφ_g (a : ℕ → Bool) (g : FreeNat) : (φ a g).g = g := by
    let proj : CocycleElem D x₀ →* FreeNat :=
      { toFun z := z.g, map_one' := rfl, map_mul' _ _ := rfl }
    have hcomp : proj.comp (φ a) = MonoidHom.id FreeNat := by
      apply FreeGroup.ext_hom; intro n
      change (φ a (FreeGroup.of n)).g = FreeGroup.of n
      simp [φ]
    exact congrArg (fun f : FreeNat →* FreeNat ↦ f g) hcomp
  let c (a : ℕ → Bool) (g : FreeNat) : x₀ ⟶ (act D g).obj x₀ :=
    (φ a g).hom ≫ eqToHom (congrArg (fun k : FreeNat ↦ (act D k).obj x₀) (hφ_g a g))
  have hc_mul (a : ℕ → Bool) (h g : FreeNat) :
      c a (h * g) = c a h ≫ (act D h).map (c a g) ≫ eqToHom (act_mul D h g x₀).symm := by
    have heq := cocycleElem_hom_of_eq (map_mul (φ a) h g)
    have hgh := hφ_g a h
    have hmap : ∀ (k : FreeNat) (hk : k = h) (w : x₀ ⟶ (act D (φ a g).g).obj x₀),
        (act D k).map w = eqToHom (by rw [hk]) ≫ (act D h).map w ≫ eqToHom (by rw [hk]) := by
      rintro _ rfl _; simp
    have hpg : (φ a h * φ a g).g = h * g := by
      change (φ a h).g * (φ a g).g = h * g
      rw [hφ_g a h, hφ_g a g]
    have heq' := heq =≫ eqToHom (congrArg (fun k : FreeNat ↦ (act D k).obj x₀) hpg)
    dsimp only [c]
    have hL : (φ a (h * g)).hom ≫ eqToHom (congrArg (fun k : FreeNat ↦ (act D k).obj x₀) (hφ_g a (h * g))) =
        (φ a h * φ a g).hom ≫ eqToHom (congrArg (fun k : FreeNat ↦ (act D k).obj x₀) hpg) := by
      simpa only [Category.assoc, eqToHom_trans] using heq'
    rw [hL]
    change ((φ a h).hom ≫ (act D (φ a h).g).map (φ a g).hom ≫
      eqToHom (act_mul D (φ a h).g (φ a g).g x₀).symm) ≫ eqToHom _ = _
    rw [hmap (φ a h).g hgh (φ a g).hom, Functor.map_comp, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans]
  have hc_one (a : ℕ → Bool) : c a 1 = eqToHom (act_one D x₀).symm := by
    have heq := cocycleElem_hom_of_eq (map_one (φ a))
    exact heq
  have hc_of (a : ℕ → Bool) (n : ℕ) :
      c a (FreeGroup.of n) = if a n then τ₀ ≫ u n else u n := by
    have hof : φ a (FreeGroup.of n) = ⟨FreeGroup.of n, if a n then τ₀ ≫ u n else u n⟩ :=
      FreeGroup.lift_apply_of
    exact cocycleElem_hom_of_eq hof
  -- Build the equivariant functor `Φ a : efDiagram ⟶ D`.
  let Φ (a : ℕ → Bool) : efDiagram ⟶ D :=
    { app _ :=
        { obj k := (act D k.val).obj x₀
          map {k l} _ :=
            have := hIso (c a k.val)
            inv (c a k.val) ≫ c a l.val
          map_id k := by
            have := hIso (c a k.val)
            exact IsIso.inv_hom_id (c a k.val)
          map_comp {k l m} _ _ := by
            have := hIso (c a k.val)
            have := hIso (c a l.val)
            simp [Category.assoc] }
      naturality _ _ h := by
        let h' : FreeNat := h
        refine CategoryTheory.Functor.ext (fun ⟨k⟩ ↦ act_mul D h' k x₀) (fun ⟨k⟩ ⟨l⟩ _ ↦ ?_)
        have := hIso (c a k)
        have := hIso (c a l)
        have := hIso (c a h')
        have := hIso (c a (h' * k))
        have := hIso ((act D h').map (c a k))
        change inv (c a (h' * k)) ≫ c a (h' * l) =
          eqToHom (act_mul D h' k x₀) ≫ (act D h').map (inv (c a k) ≫ c a l) ≫
            eqToHom (act_mul D h' l x₀).symm
        rw [Functor.map_comp, Functor.map_inv]
        apply (cancel_epi (c a (h' * k))).1
        rw [IsIso.hom_inv_id_assoc]
        have hck := hc_mul a h' k
        have hcl := hc_mul a h' l
        have hck' : c a (h' * k) ≫ eqToHom (act_mul D h' k x₀) = c a h' ≫ (act D h').map (c a k) := by
          rw [hck]; simp [Category.assoc]
        rw [← Category.assoc, hck']
        simp only [Category.assoc, IsIso.hom_inv_id_assoc]
        rw [hcl] }
  -- Extend each `Φ a` along `efIncl` to `Ψ a : efPlusDiagram ⟶ D`.
  let Ψ (a : ℕ → Bool) : efPlusDiagram ⟶ D := by
    have sq : CommSq (Φ a) efIncl (terminal.from D) (terminal.from efPlusDiagram) :=
      ⟨terminal.hom_ext _ _⟩
    have : sq.HasLift := hLift.sq_hasLift sq
    exact sq.lift
  have hΨ_fac (a : ℕ → Bool) : efIncl ≫ Ψ a = Φ a := by
    dsimp only [Ψ]
    exact CommSq.fac_left _
  -- Extract the fixed object `y a` and connecting isomorphism `β a : y a ⟶ x₀`.
  let y (a : ℕ → Bool) : X.Carrier := ((Ψ a).app (SingleObj.star FreeNat)).obj ⟨none⟩
  have hy_fix (a : ℕ → Bool) (g : FreeNat) : (act D g).obj (y a) = y a := by
    have hnat := Functor.congr_obj
      ((Ψ a).naturality (X := SingleObj.star FreeNat) (Y := SingleObj.star FreeNat) g) ⟨none⟩
    exact hnat.symm
  have hΨ_some (a : ℕ → Bool) (k : FreeNat) :
      ((Ψ a).app (SingleObj.star FreeNat)).obj ⟨some k⟩ = (act D k).obj x₀ := by
    have hfac := congrArg (fun η : efDiagram ⟶ D ↦ (η.app (SingleObj.star FreeNat)).obj ⟨k⟩)
      (hΨ_fac a)
    exact hfac
  let β (a : ℕ → Bool) : y a ⟶ x₀ :=
    ((Ψ a).app (SingleObj.star FreeNat)).map (X := ⟨none⟩) (Y := ⟨some 1⟩) PUnit.unit ≫
      eqToHom ((hΨ_some a 1).trans (act_one D x₀))
  have hβ_eq (a : ℕ → Bool) (g : FreeNat) :
      eqToHom (hy_fix a g).symm ≫ (act D g).map (β a) = β a ≫ c a g := by
    have := hIso (c a 1)
    have hnat := Functor.congr_hom
      ((Ψ a).naturality (X := SingleObj.star FreeNat) (Y := SingleObj.star FreeNat) g)
      (X := (⟨none⟩ : EFPlusObj)) (Y := ⟨some 1⟩) PUnit.unit
    have hcomp : ((Ψ a).app (SingleObj.star FreeNat)).map
          (X := (⟨none⟩ : EFPlusObj)) (Y := ⟨some g⟩) PUnit.unit =
        ((Ψ a).app (SingleObj.star FreeNat)).map
          (X := (⟨none⟩ : EFPlusObj)) (Y := ⟨some 1⟩) PUnit.unit ≫
        ((Ψ a).app (SingleObj.star FreeNat)).map
          (X := (⟨some 1⟩ : EFPlusObj)) (Y := ⟨some g⟩) PUnit.unit := by
      rw [← ((Ψ a).app (SingleObj.star FreeNat)).map_comp]; rfl
    have hfac := Functor.congr_hom
      (congrArg (fun η : efDiagram ⟶ D ↦ η.app (SingleObj.star FreeNat)) (hΨ_fac a))
      (X := (⟨1⟩ : EFObj)) (Y := ⟨g⟩) PUnit.unit
    have h1g : ((Ψ a).app (SingleObj.star FreeNat)).map
          (X := (⟨some 1⟩ : EFPlusObj)) (Y := ⟨some g⟩) PUnit.unit =
        eqToHom (hΨ_some a 1) ≫ (inv (c a 1) ≫ c a g) ≫ eqToHom (hΨ_some a g).symm := hfac
    have hinv1 : inv (c a 1) = eqToHom (act_one D x₀) := by
      apply (cancel_epi (c a 1)).1
      rw [IsIso.hom_inv_id, hc_one, eqToHom_trans, eqToHom_refl]
    -- Combine `hnat`, `hcomp`, `h1g`, and `hinv1`:
    dsimp only [β]
    rw [Functor.map_comp, eqToHom_map]
    have hnat' : (act D g).map
          (((Ψ a).app (SingleObj.star FreeNat)).map (X := ⟨none⟩) (Y := ⟨some 1⟩) PUnit.unit) =
        eqToHom (hy_fix a g) ≫
          ((Ψ a).app (SingleObj.star FreeNat)).map (X := ⟨none⟩) (Y := ⟨some (g * 1)⟩) PUnit.unit ≫
          eqToHom (Functor.congr_obj
            ((Ψ a).naturality (X := SingleObj.star FreeNat) (Y := SingleObj.star FreeNat) g)
            ⟨some 1⟩) := by
      change ((Ψ a).app (SingleObj.star FreeNat)).map (X := ⟨none⟩) (Y := ⟨some (g * 1)⟩) PUnit.unit =
        eqToHom (hy_fix a g).symm ≫
          (act D g).map (((Ψ a).app (SingleObj.star FreeNat)).map (X := ⟨none⟩) (Y := ⟨some 1⟩) PUnit.unit) ≫
          eqToHom (Functor.congr_obj
            ((Ψ a).naturality (X := SingleObj.star FreeNat) (Y := SingleObj.star FreeNat) g)
            ⟨some 1⟩).symm at hnat
      have h1 := eqToHom (hy_fix a g) ≫= hnat =≫ eqToHom (Functor.congr_obj
        ((Ψ a).naturality (X := SingleObj.star FreeNat) (Y := SingleObj.star FreeNat) g)
        ⟨some 1⟩)
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id, Category.id_comp] using h1.symm
    rw [hnat']
    simp only [Category.assoc, eqToHom_trans]
    have hgs_aux : ∀ (k₁ k₂ : FreeNat) (hk : k₁ = k₂),
        ((Ψ a).app (SingleObj.star FreeNat)).map (X := ⟨none⟩) (Y := ⟨some k₁⟩) PUnit.unit =
          ((Ψ a).app (SingleObj.star FreeNat)).map (X := ⟨none⟩) (Y := ⟨some k₂⟩) PUnit.unit ≫
            eqToHom (by rw [hk]) := by
      rintro _ _ rfl; simp
    have hgs := hgs_aux (g * 1) g (mul_one g)
    rw [hgs, hcomp, h1g, hinv1]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, Category.id_comp]
  -- Prove `a ↦ y a` is injective!
  have hy_inj : Function.Injective y := by
    intro a₁ a₂ hy
    have := hIso (β a₁)
    have := hIso (β a₂)
    let γ : x₀ ⟶ x₀ := inv (β a₁) ≫ eqToHom hy ≫ β a₂
    have hγ_comm (g : FreeNat) : c a₁ g ≫ (act D g).map γ = γ ≫ c a₁ g := by
      rcases eq_id_or_nonidAut hEquiv γ with hγ | hγ
      · rw [hγ, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
      · have := act_faithful D g
        rw [hγ, nonidAut_preserved hEquiv hEquiv (act D g) x₀]
        exact nonidAut_central hEquiv (c a₁ g)
    have hc_eq (g : FreeNat) : c a₂ g = c a₁ g := by
      apply (cancel_epi (β a₂)).1
      rw [← hβ_eq a₂ g]
      have hβ2 : β a₂ = eqToHom hy.symm ≫ β a₁ ≫ γ := by
        dsimp only [γ]; simp
      calc eqToHom (hy_fix a₂ g).symm ≫ (act D g).map (β a₂)
          = eqToHom (hy_fix a₂ g).symm ≫ (act D g).map (eqToHom hy.symm ≫ β a₁ ≫ γ) := by
            rw [hβ2]
        _ = eqToHom hy.symm ≫ (eqToHom (hy_fix a₁ g).symm ≫ (act D g).map (β a₁)) ≫
              (act D g).map γ := by
            rw [Functor.map_comp, Functor.map_comp, eqToHom_map]
            simp only [Category.assoc, eqToHom_trans_assoc]
        _ = eqToHom hy.symm ≫ (β a₁ ≫ c a₁ g) ≫ (act D g).map γ := by
            rw [hβ_eq a₁ g]
        _ = eqToHom hy.symm ≫ β a₁ ≫ (γ ≫ c a₁ g) := by
            rw [Category.assoc (β a₁), hγ_comm g]
        _ = β a₂ ≫ c a₁ g := by
            rw [hβ2]; simp only [Category.assoc]
    funext n
    have hgn := hc_eq (FreeGroup.of n)
    rw [hc_of a₂ n, hc_of a₁ n] at hgn
    have := hIso (u n)
    cases h1 : a₁ n <;> cases h2 : a₂ n
    · rfl
    · simp only [h1, h2, ↓reduceIte] at hgn
      exact absurd ((cancel_mono (u n)).1 (hgn.trans (Category.id_comp _).symm))
        (nonidAut_ne_id hEquiv x₀)
    · simp only [h1, h2, ↓reduceIte] at hgn
      exact absurd ((cancel_mono (u n)).1 (hgn.symm.trans (Category.id_comp _).symm))
        (nonidAut_ne_id hEquiv x₀)
    · rfl
  exact not_countable_nat_to_bool (hy_inj.countable)

/-- **Step 2 of the refutation (Hub #3965)**: No object of `countableBC2^{BF}` is injectively
fibrant in the injective model structure on `FolkCat^{C_BF}`. -/
theorem no_injectiveFibrant_in_countableBC2
    {I : ModelCategory (EnrichedFunctorCategory SSet.{0} C_BF FolkCat)}
    (hI_cof : (letI := I; cofibrations (EnrichedFunctorCategory SSet.{0} C_BF FolkCat)) =
      EnrichedFunctorCategory.injectiveCofibrations)
    (hI_weq : (letI := I; weakEquivalences (EnrichedFunctorCategory SSet.{0} C_BF FolkCat)) =
      EnrichedFunctorCategory.diagramWeakEquivalences)
    (F : EnrichedFunctorCategory SSet.{0} C_BF FolkCat)
    (hW : ∀ c : C_BF, countableBC2 (F.toEnrichedFunctor.obj c))
    (hFib : letI := I; IsFibrant F) : False := by
  let : ModelCategory (EnrichedFunctorCategory SSet.{0} IndexBF FolkCat) := I
  have hFibProp : EnrichedFunctorCategory.injectiveFibrations (terminal.from F) := by
    have hrlp : (trivialCofibrations (EnrichedFunctorCategory SSet.{0} IndexBF FolkCat)).rlp
        (terminal.from F) := by
      rw [trivialCofibrations_rlp (C := EnrichedFunctorCategory SSet.{0} IndexBF FolkCat)]
      exact (fibration_iff _).1 hFib
    intro A B j hj
    refine hrlp j ?_
    rw [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff]
    change (letI := I; cofibrations (EnrichedFunctorCategory SSet.{0} C_BF FolkCat)) j ∧
      (letI := I; weakEquivalences (EnrichedFunctorCategory SSet.{0} C_BF FolkCat)) j
    rw [hI_cof, hI_weq]
    exact hj
  have hOrdFib : HigherToposTheory.injectiveFibrations (SingleObj FreeNat) FolkCat
      (UnitCopower.ordinaryNatTrans SSet.{0} (C := SingleObj FreeNat) (A := FolkCat)
        (terminal.from F)) :=
    (UnitCopower.injectiveFibrations_ordinaryNatTrans_iff (V := SSet.{0})
      (C := SingleObj FreeNat) (A := FolkCat) (terminal.from F)).2 hFibProp
  let D : SingleObj FreeNat ⥤ FolkCat :=
    UnitCopower.ordinaryDiagram SSet.{0} (C := SingleObj FreeNat) (A := FolkCat) F
  let T_ord : SingleObj FreeNat ⥤ FolkCat :=
    UnitCopower.ordinaryDiagram SSet.{0} (C := SingleObj FreeNat) (A := FolkCat)
      (⊤_ EnrichedFunctorCategory SSet.{0} IndexBF FolkCat)
  have hTerm : IsTerminal T_ord :=
    IsTerminal.ofUniqueHom
      (fun G ↦ eqToHom (UnitCopower.ordinaryDiagram_enrichDiagram SSet.{0} G).symm ≫
        UnitCopower.ordinaryNatTrans SSet.{0} (C := SingleObj FreeNat) (A := FolkCat)
          (terminal.from (UnitCopower.enrichDiagram SSet.{0} G)))
      (fun G α ↦ by
        have h1 : UnitCopower.enrichNatTrans SSet.{0} α ≫
            eqToHom (UnitCopower.enrichDiagram_ordinaryDiagram SSet.{0} _) =
            terminal.from (UnitCopower.enrichDiagram SSet.{0} G) :=
          terminal.hom_ext _ _
        have h2 := congrArg (UnitCopower.ordinaryDiagrams SSet.{0} (C := SingleObj FreeNat)
          (A := FolkCat)).map h1
        ext x
        have h3 := NatTrans.congr_app h2 x
        have hcomp : ∀ {F₁ F₂ : EnrichedFunctorCategory SSet.{0} IndexBF FolkCat} (he : F₁ = F₂),
            EnrichedFunctorCategory.component (eqToHom he) (UnitCopower.indexObj SSet.{0} x) =
              eqToHom (congrArg (fun F ↦ F.toEnrichedFunctor.obj (UnitCopower.indexObj SSet.{0} x)) he) := by
          rintro _ _ rfl; simp
        rw [NatTrans.comp_app, eqToHom_app]
        change α.app x = eqToHom _ ≫ EnrichedFunctorCategory.component
          (terminal.from (UnitCopower.enrichDiagram SSet.{0} G)) (UnitCopower.indexObj SSet.{0} x)
        change EnrichedFunctorCategory.component (UnitCopower.enrichNatTrans SSet.{0} α ≫
            eqToHom (UnitCopower.enrichDiagram_ordinaryDiagram SSet.{0} _))
            (UnitCopower.indexObj SSet.{0} x) =
          EnrichedFunctorCategory.component
            (terminal.from (UnitCopower.enrichDiagram SSet.{0} G)) (UnitCopower.indexObj SSet.{0} x) at h3
        rw [EnrichedFunctorCategory.component_comp, UnitCopower.component_enrichNatTrans, hcomp] at h3
        simpa [Category.assoc] using h3)
  let eT : T_ord ≅ ⊤_ (SingleObj FreeNat ⥤ FolkCat) :=
    hTerm.uniqueUpToIso terminalIsTerminal
  have hLift : HasLiftingProperty efIncl (terminal.from D) := by
    have h1 : HasLiftingProperty efIncl
        (UnitCopower.ordinaryNatTrans SSet.{0} (C := SingleObj FreeNat) (A := FolkCat)
          (terminal.from F)) :=
      hOrdFib efIncl efIncl_isPointwiseTrivialCofibration
    have hArrow : CategoryTheory.Arrow.mk
          (UnitCopower.ordinaryNatTrans SSet.{0} (C := SingleObj FreeNat) (A := FolkCat)
            (terminal.from F)) ≅
        CategoryTheory.Arrow.mk (terminal.from D) :=
      CategoryTheory.Arrow.isoMk (Iso.refl D) eT (terminal.hom_ext _ _)
    exact (HasLiftingProperty.iff_of_arrow_iso_right efIncl hArrow).1 h1
  exact not_rlp_efIncl_of_countableBC2 D (hW (SingleObj.star FreeNat)) hLift

end InjectiveObstruction


/-! ### Section 6: Projective chunk equivalence and refutation of Remark 4.2.4.5 -/

section ProjectiveEquivalenceAndRefutation

open SplitUniverseQuillen SplitUniverseQuillen.ObjectPresentation
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.JoyalBergner
open HigherToposTheory.FunctorAccessibility
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (lift)

/-- The coherent nerve `S = N(C_BF)` of `C_BF = BF`. -/
abbrev S_BF : SSet.{0} := simplicialNerveFunctor.obj C_BF

/-- The coherent realization counit `u_BF : ℭ[N(C_BF)] ⟶ C_BF`. -/
abbrev u_BF : coherentRealization.obj S_BF ⟶ C_BF :=
  coherentRealizationAdjunction.counit.app C_BF

/-- The adjoint comparison map `s_BF : S_BF ⟶ N(C_BF)` (which is `𝟙 (N(C_BF))`). -/
abbrev s_BF : S_BF ⟶ SimplicialNerve (ForgetEnrichment SSet.{0} C_BF) :=
  coherentRealizationAdjunction.homEquiv S_BF C_BF u_BF

/-- The counit `u_BF : ℭ[S_BF] ⟶ C_BF` is a Bergner weak equivalence of small simplicial
categories (HTT Theorem 2.2.0.1). -/
theorem bergnerWeakEquivalences_u_BF :
    bergnerWeakEquivalences u_BF :=
  (bergnerWeakEquivalences_iff u_BF).2 (coherentNerveCounit_isGeometricEquivalence C_BF)

private theorem modelCategory_eq_of_cof_weq {B : Type*} [Category* B] {M M' : ModelCategory B}
    (hc : (letI := M; cofibrations B) = (letI := M'; cofibrations B))
    (hw : (letI := M; weakEquivalences B) = (letI := M'; weakEquivalences B)) : M = M' := by
  have hf : (letI := M; fibrations B) = (letI := M'; fibrations B) := by
    have h₁ : (letI := M; (trivialCofibrations B).rlp) = (letI := M; fibrations B) :=
      letI := M; trivialCofibrations_rlp B
    have h₂ : (letI := M'; (trivialCofibrations B).rlp) = (letI := M'; fibrations B) :=
      letI := M'; trivialCofibrations_rlp B
    exact h₁.symm.trans ((congrArg MorphismProperty.rlp (congrArg₂ (· ⊓ ·) hc hw)).trans h₂)
  obtain ⟨⟨f⟩, ⟨c⟩, ⟨w⟩⟩ := M
  obtain ⟨⟨f'⟩, ⟨c'⟩, ⟨w'⟩⟩ := M'
  obtain rfl : f = f' := hf
  obtain rfl : c = c' := hc
  obtain rfl : w = w' := hw
  rfl

private theorem projectiveModel_eq {P : ModelCategory DiagBF}
    (hP : IsProjectiveDiagramModel C_BF FolkCat P)
    (T : EnrichedTensors SSet.{0} FolkCat) (R : EnrichedCotensors SSet.{0} FolkCat)
    (hT : letI := kanQuillenModelCategory.{0}; T.IsModelCompatible)
    (hLP : IsLocallyPresentable.{0} FolkCat)
    (I₀ J₀ : MorphismProperty FolkCat) [IsSmall.{0} I₀] [IsSmall.{0} J₀]
    (hI₀ : I₀.rlp = trivialFibrations FolkCat) (hJ₀ : J₀.rlp = fibrations FolkCat) :
    (letI := kanQuillenModelCategory.{0}
      have := kanQuillen_isMonoidalModelCategory.{0}
      (StrictSimplicialDiagrams.projectiveModel C_BF T R hT I₀ J₀ hI₀ hJ₀).model) = P := by
  let := kanQuillenModelCategory.{0}
  have := kanQuillen_isMonoidalModelCategory.{0}
  let M := StrictSimplicialDiagrams.projectiveModel C_BF T R hT I₀ J₀ hI₀ hJ₀
  have hM_cof : (letI : ModelCategory DiagBF := M.model; cofibrations DiagBF) =
      EnrichedFunctorCategory.projectiveCofibrations :=
    cofibrations_eq_projectiveCofibrations M.model M.fibrations_eq M.weakEquivalences_eq
  have hP_cof : (letI : ModelCategory DiagBF := P; cofibrations DiagBF) =
      EnrichedFunctorCategory.projectiveCofibrations := hP.1
  have hP_weq : (letI : ModelCategory DiagBF := P; weakEquivalences DiagBF) =
      EnrichedFunctorCategory.diagramWeakEquivalences := hP.2
  have hM_weq : (letI : ModelCategory DiagBF := M.model; weakEquivalences DiagBF) =
      EnrichedFunctorCategory.diagramWeakEquivalences := M.weakEquivalences_eq
  exact modelCategory_eq_of_cof_weq (hM_cof.trans hP_cof.symm) (hM_weq.trans hP_weq.symm)

private theorem projectiveFibrations_eq_of_isProjectiveDiagramModel {P : ModelCategory DiagBF}
    (hP : IsProjectiveDiagramModel C_BF FolkCat P) :
    (letI := P; fibrations DiagBF) = EnrichedFunctorCategory.projectiveFibrations := by
  let := kanQuillenModelCategory.{0}
  have := kanQuillen_isMonoidalModelCategory.{0}
  obtain ⟨⟨R⟩, T, hT⟩ := isEnrichedModelCategory_iff_exists.1
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 folk_isSimplicialModelCategory)
  have hLP : IsLocallyPresentable.{0} FolkCat := folk_isCombinatorialModelCategory.isLocallyPresentable
  obtain ⟨I₀, J₀, _, _, -, -, hI₀, hJ₀⟩ := folk_isCombinatorialModelCategory.exists_generators
  let M := StrictSimplicialDiagrams.projectiveModel C_BF T R hT I₀ J₀ hI₀ hJ₀
  have hEq : M.model = P := projectiveModel_eq hP T R hT hLP I₀ J₀ hI₀ hJ₀
  rw [← hEq]
  exact M.fibrations_eq

/-- Comparing `evaluationMap` (with `FullSubcategory (BifibrantFor P)`) to
`StrictSimplicialDiagrams.projectiveBifibrantRestriction` (with
`(bifibrantDiagrams C_BF ⊤).FullSubcategory`) proves that the ambient projective comparison
map for `(FolkCat, C_BF, S_BF, u_BF)` is a categorical equivalence. -/
private theorem categoricalEquivalences_ambientProjectiveEvaluationMap
    {P : ModelCategory DiagBF}
    (hP : IsProjectiveDiagramModel C_BF FolkCat P) :
    SSet.categoricalEquivalences
      (evaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
        folk_isCombinatorialModelCategory) s_BF) := by
  let := kanQuillenModelCategory.{0}
  have := kanQuillen_isMonoidalModelCategory.{0}
  obtain ⟨M_B, _, hC_B, hW_B, -⟩ := exists_bergnerModelCategory_quillenEquivalence.{0}
  let := M_B
  obtain ⟨⟨R⟩, T, hT⟩ := isEnrichedModelCategory_iff_exists.1
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 folk_isSimplicialModelCategory)
  have hLP : IsLocallyPresentable.{0} FolkCat := folk_isCombinatorialModelCategory.isLocallyPresentable
  obtain ⟨I₀, J₀, _, _, -, -, hI₀, hJ₀⟩ := folk_isCombinatorialModelCategory.exists_generators
  let M := StrictSimplicialDiagrams.projectiveModel C_BF T R hT I₀ J₀ hI₀ hJ₀
  obtain rfl : M.model = P := projectiveModel_eq hP T R hT hLP I₀ J₀ hI₀ hJ₀
  have hRes : SSet.categoricalEquivalences
      (StrictSimplicialDiagrams.projectiveBifibrantRestriction C_BF T R M ⊤ u_BF) :=
    (StrictSimplicialDiagrams.projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient
      C_BF T R hT M I₀ J₀ hI₀ hJ₀ hC_B hW_B u_BF bergnerWeakEquivalences_u_BF).categoricalEquivalences
  let := M.model
  let eSrcF : EnrichedFunctor SSet.{0} (FullSubcategory (BifibrantFor M.model))
      (StrictSimplicialDiagrams.bifibrantDiagrams C_BF (⊤ : ObjectProperty FolkCat)).FullSubcategory :=
    { obj F := ⟨F.val, fun _ ↦ trivial, F.property.1, F.property.2⟩
      map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp _ _ _ := by rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]; rfl }
  let eSrcInvF : EnrichedFunctor SSet.{0}
      (StrictSimplicialDiagrams.bifibrantDiagrams C_BF (⊤ : ObjectProperty FolkCat)).FullSubcategory
      (FullSubcategory (BifibrantFor M.model)) :=
    { obj F := ⟨F.obj, F.property.2.1, F.property.2.2⟩
      map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp _ _ _ := by rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]; rfl }
  let eSrc : SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor M.model))) ≅
      StrictSimplicialDiagrams.enrichedNerve
        (StrictSimplicialDiagrams.bifibrantDiagrams C_BF (⊤ : ObjectProperty FolkCat)).FullSubcategory :=
    { hom := { app _ := ↾fun σ ↦ σ.comp SSet.{0} eSrcF
               naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; exact EnrichedFunctor.comp_assoc _ _ _ }
      inv := { app _ := ↾fun σ ↦ σ.comp SSet.{0} eSrcInvF
               naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; exact EnrichedFunctor.comp_assoc _ _ _ }
      hom_inv_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
        refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) (fun x y ↦ by simp [EnrichedFunctor.comp, eSrcF, eSrcInvF])
      inv_hom_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
        refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) (fun x y ↦ by simp [EnrichedFunctor.comp, eSrcF, eSrcInvF]) }
  let eTgtF : EnrichedFunctor SSet.{0} (FullSubcategory (BifibrantFor folkModelCategory))
      (StrictSimplicialDiagrams.bifibrantObjects (⊤ : ObjectProperty FolkCat)).FullSubcategory :=
    { obj X := ⟨X.val, trivial, X.property.1, X.property.2⟩
      map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp _ _ _ := by rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]; rfl }
  let eTgtInvF : EnrichedFunctor SSet.{0}
      (StrictSimplicialDiagrams.bifibrantObjects (⊤ : ObjectProperty FolkCat)).FullSubcategory
      (FullSubcategory (BifibrantFor folkModelCategory)) :=
    { obj X := ⟨X.obj, X.property.2.1, X.property.2.2⟩
      map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp _ _ _ := by rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]; rfl }
  let eTgt : SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor folkModelCategory))) ≅
      StrictSimplicialDiagrams.enrichedNerve
        (StrictSimplicialDiagrams.bifibrantObjects (⊤ : ObjectProperty FolkCat)).FullSubcategory :=
    { hom := { app _ := ↾fun σ ↦ σ.comp SSet.{0} eTgtF
               naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; exact EnrichedFunctor.comp_assoc _ _ _ }
      inv := { app _ := ↾fun σ ↦ σ.comp SSet.{0} eTgtInvF
               naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; exact EnrichedFunctor.comp_assoc _ _ _ }
      hom_inv_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
        refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) (fun x y ↦ by simp [EnrichedFunctor.comp, eTgtF, eTgtInvF])
      inv_hom_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
        refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) (fun x y ↦ by simp [EnrichedFunctor.comp, eTgtF, eTgtInvF]) }
  have hSq : eSrc.hom ≫ StrictSimplicialDiagrams.projectiveBifibrantRestriction C_BF T R M ⊤ u_BF =
      evaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
        folk_isCombinatorialModelCategory) s_BF ≫ (ihom _).map eTgt.hom := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
    change _ ◁ eSrc.hom ≫ MonoidalClosed.uncurry
        (StrictSimplicialDiagrams.restriction C_BF _ _ _ u_BF) =
      MonoidalClosed.uncurry (evaluationMap _ s_BF) ≫ eTgt.hom
    rw [StrictSimplicialDiagrams.uncurry_restriction, evaluationMap, MonoidalClosed.uncurry_curry]
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨x, τ⟩
    refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) (fun a b ↦ ?_)
    apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro f
    have hObjP : ∀ (F : (StrictSimplicialDiagrams.bifibrantDiagrams C_BF (⊤ : ObjectProperty FolkCat)).FullSubcategory)
        (c : C_BF), StrictSimplicialDiagrams.bifibrantObjects (⊤ : ObjectProperty FolkCat)
          (F.obj.toEnrichedFunctor.obj c) :=
      fun F c ↦ ⟨trivial,
        (hP.bifibrantFor_obj folk_isSimplicialModelCategory folk_isCombinatorialModelCategory
          F.obj ⟨F.property.2.1, F.property.2.2⟩ c).1,
        (hP.bifibrantFor_obj folk_isSimplicialModelCategory folk_isCombinatorialModelCategory
          F.obj ⟨F.property.2.1, F.property.2.2⟩ c).2⟩
    change ((StrictSimplicialDiagrams.evaluate C_BF _ _ hObjP (τ.comp SSet.{0} eSrcF)
      ((s_BF.app n x.down))).map a b).app k f =
      ((evaluateFull (hP.bifibrantFor_obj folk_isSimplicialModelCategory
        folk_isCombinatorialModelCategory) (s_BF.app n x.down) τ).comp SSet.{0} eTgtF |>.map a b).app k f
    rw [StrictSimplicialDiagrams.evaluate_map_app]
    simp only [StrictSimplicialDiagrams.compAt, EnrichedFunctor.comp, eSrcF, eTgtF,
      evaluateFull, evaluateAlong, evaluationHom, fullInclusion]
    rfl
  have heSrc : IsIso eSrc.hom := ⟨eSrc.inv, eSrc.hom_inv_id, eSrc.inv_hom_id⟩
  have heTgt : IsIso ((ihom (SSet.uliftFunctor.{1, 0}.obj S_BF)).map eTgt.hom) :=
    ⟨(ihom _).map eTgt.inv,
      by rw [← CategoryTheory.Functor.map_comp, eTgt.hom_inv_id, CategoryTheory.Functor.map_id],
      by rw [← CategoryTheory.Functor.map_comp, eTgt.inv_hom_id, CategoryTheory.Functor.map_id]⟩
  have hComp : SSet.categoricalEquivalences
      (evaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
        folk_isCombinatorialModelCategory) s_BF ≫ (ihom _).map eTgt.hom) := by
    rw [← hSq]
    exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso eSrc.hom) hRes
  exact SSet.categoricalEquivalences.of_postcomp _ ((ihom _).map eTgt.hom)
    (SSet.categoricalEquivalences.of_isIso ((ihom _).map eTgt.hom)) hComp

private theorem isFullyFaithful_ihom_map_of_isFullyFaithful {K X Y : SSet.{1}}
    [X.Quasicategory] [Y.Quasicategory] {i : X ⟶ Y} (hi : SimplicialMap.IsFullyFaithful i) :
    SimplicialMap.IsFullyFaithful ((ihom K).map i) := by
  have hfac : (ihom K).map i =
      (ihom K).map (toFullVertexImage i) ≫ (ihom K).map (fullVertexImage i).ι := by
    rw [← Functor.map_comp, toFullVertexImage_ι]
  rw [hfac]
  have h1 : SSet.categoricalEquivalences (toFullVertexImage i) :=
    ((isCategoricalEquivalence_toFullVertexImage_iff i).2 hi).categoricalEquivalences
  have h1' : SimplicialMap.IsFullyFaithful ((ihom K).map (toFullVertexImage i)) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (h1.ihom_map K))).1
  have h2 : SimplicialMap.IsFullyFaithful ((ihom K).map (fullVertexImage i).ι) :=
    isFullyFaithful_ihom_map_fullSubcategory K Y _
  exact h1'.comp h2

private theorem quasicategory_nerve_fullSubcategory_folk {B : Type 1} [Category.{0} B]
    [EnrichedOrdinaryCategory SSet.{0} B] {M : ModelCategory B}
    (hM : letI := M; IsSimplicialModelCategory.{0} B) {P : B → Prop}
    (hP : ∀ x, P x → BifibrantFor M x) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory P))).Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{0} (FullSubcategory P)) _ _
    fun x y ↦ by
      let := M
      have := (hP _ (ForgetEnrichment.to SSet.{0} x).property).1
      have := (hP _ (ForgetEnrichment.to SSet.{0} y).property).2
      exact IsSimplicialModelCategory.kanComplex_eHom hM
        (ForgetEnrichment.to SSet.{0} x).val (ForgetEnrichment.to SSet.{0} y).val

private theorem isFullyFaithful_nerve_fullInclusionOfLE_folk {B : Type 1} [Category.{0} B]
    [EnrichedOrdinaryCategory SSet.{0} B] {M : ModelCategory B}
    (hM : letI := M; IsSimplicialModelCategory.{0} B) {P P' : B → Prop}
    (hP : ∀ x, P x → P' x) (hP' : ∀ x, P' x → BifibrantFor M x) :
    SimplicialMap.IsFullyFaithful (ModelStructureChange.enrichedNerveMap
      (fullInclusionOfLE hP)) := by
  let := M
  have k {R : B → Prop} (hR : ∀ x, R x → BifibrantFor M x)
      (x y : ForgetEnrichment SSet.{0} (FullSubcategory R)) : (x ⟶[SSet.{0}] y).KanComplex := by
    have := (hR _ (ForgetEnrichment.to SSet.{0} x).property).1
    have := (hR _ (ForgetEnrichment.to SSet.{0} y).property).2
    exact IsSimplicialModelCategory.kanComplex_eHom hM
      (ForgetEnrichment.to SSet.{0} x).val (ForgetEnrichment.to SSet.{0} y).val
  have := k (fun x hx ↦ hP' x (hP x hx))
  have := k hP'
  exact (SimplicialFunctor.isFullyFaithful_iff_simplicialNerve
    (C := ForgetEnrichment SSet.{0} (FullSubcategory P))
    (D := ForgetEnrichment SSet.{0} (FullSubcategory P'))
    (fullInclusionOfLE hP)).1 fun _ _ ↦
      inferInstanceAs (IsIso (simplicialGeometricWeakEquivalences.Q.map (𝟙 _)))

private theorem isSimplicialModelCategory_projective_BF {P : ModelCategory DiagBF}
    (hP : IsProjectiveDiagramModel C_BF FolkCat P) :
    letI := P; IsSimplicialModelCategory.{0} DiagBF := by
  let := kanQuillenModelCategory.{0}
  have := kanQuillen_isMonoidalModelCategory.{0}
  have hV (K : SSet.{0}) : IsCofibrant K := by
    rw [HomotopicalAlgebra.isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
    infer_instance
  obtain ⟨⟨R⟩, T, hT⟩ := isEnrichedModelCategory_iff_exists.1
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 folk_isSimplicialModelCategory)
  have : IsLocallyPresentable.{0} FolkCat := folk_isCombinatorialModelCategory.isLocallyPresentable
  obtain ⟨I₀, J₀, _, _, -, -, hI₀, hJ₀⟩ := folk_isCombinatorialModelCategory.exists_generators
  obtain ⟨P', _, _, _, _, _, _, hP', _⟩ :=
    exists_compatibleEnrichedDiagramModelStructures (C := C_BF) T R hV hT I₀ J₀ hI₀ hJ₀
  obtain rfl : P' = P :=
    modelCategory_eq_of_cof_weq (hP'.1.trans hP.1.symm) (hP'.2.1.trans hP.2.symm)
  let : ModelCategory DiagBF := P'
  exact isEnrichedModelCategory_iff_isSimplicialModelCategory.1 hP'.2.2.2.2.2

/-- **Orbit resolution `orbitDiag F x₀`**: for any diagram `F : C_BF ⟶ FolkCat` and base object
`x₀ : (valBF F).Carrier`, the orbit category has object set `FreeNat` with free left
`FreeNat`-action and morphisms `g₁ ⟶ g₂` pulled back from `(actBF F g₁).obj x₀ ⟶ (actBF F g₂).obj x₀`.
Whenever `valBF F ≃ BC₂`, `orbitDiag F x₀` is projectively bifibrant, lies in `countableBC2^{BF}`,
and maps to `F` by a pointwise weak equivalence. -/
private structure OrbitObj (F : DiagBF) (x₀ : (valBF F).Carrier) : Type 0 where
  g : FreeNat

private instance orbitCatInst (F : DiagBF) (x₀ : (valBF F).Carrier) :
    SmallCategory (OrbitObj F x₀) where
  Hom a b := (actBF F a.g).obj x₀ ⟶ (actBF F b.g).obj x₀
  id a := 𝟙 ((actBF F a.g).obj x₀)
  comp α β := α ≫ β

private abbrev OrbitCat (F : DiagBF) (x₀ : (valBF F).Carrier) : FolkCat :=
  FolkCat.of (OrbitObj F x₀)

private def orbitActMap (F : DiagBF) (x₀ : (valBF F).Carrier) (k : FreeNat)
    {a b : OrbitObj F x₀} (α : (actBF F a.g).obj x₀ ⟶ (actBF F b.g).obj x₀) :
    (actBF F (k * a.g)).obj x₀ ⟶ (actBF F (k * b.g)).obj x₀ :=
  eqToHom (Functor.congr_obj (actBF_mul F k a.g) x₀) ≫
    (actBF F k).map α ≫
    eqToHom (Functor.congr_obj (actBF_mul F k b.g) x₀).symm

private def orbitAct (F : DiagBF) (x₀ : (valBF F).Carrier) (k : FreeNat) :
    OrbitCat F x₀ ⟶ OrbitCat F x₀ where
  obj a := ⟨k * a.g⟩
  map α := orbitActMap F x₀ k α
  map_id a := by
    change orbitActMap F x₀ k (𝟙 ((actBF F a.g).obj x₀)) = 𝟙 _
    dsimp only [orbitActMap]
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp {a b c} α β := by
    change orbitActMap F x₀ k ((α : (actBF F a.g).obj x₀ ⟶ (actBF F b.g).obj x₀) ≫ β) =
      orbitActMap F x₀ k α ≫ orbitActMap F x₀ k β
    dsimp only [orbitActMap]
    simp [Category.assoc]

private def orbitDiag (F : DiagBF) (x₀ : (valBF F).Carrier) : DiagBF :=
  mkDiagBF (OrbitCat F x₀) (orbitAct F x₀)
    (by
      refine CategoryTheory.Functor.ext (fun a ↦ congrArg OrbitObj.mk (one_mul a.g))
        (fun a b α ↦ ?_)
      have h1 := Functor.congr_hom (actBF_one F) (α : (actBF F a.g).obj x₀ ⟶ (actBF F b.g).obj x₀)
      have hEq : ∀ {u v : OrbitObj F x₀} (h : u = v),
          (eqToHom h : u ⟶ v) = eqToHom (congrArg (fun z : OrbitObj F x₀ ↦ (actBF F z.g).obj x₀) h) := by
        rintro _ _ rfl; rfl
      rw [hEq, hEq]
      change orbitActMap F x₀ 1 α =
        eqToHom (congrArg (fun z : OrbitObj F x₀ ↦ (actBF F z.g).obj x₀) (congrArg OrbitObj.mk (one_mul a.g))) ≫
        (α : (actBF F a.g).obj x₀ ⟶ (actBF F b.g).obj x₀) ≫
        eqToHom (congrArg (fun z : OrbitObj F x₀ ↦ (actBF F z.g).obj x₀) (congrArg OrbitObj.mk (one_mul b.g))).symm
      dsimp only [orbitActMap]
      rw [h1]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      rfl)
    (fun h g ↦ by
      refine CategoryTheory.Functor.ext (fun a ↦ congrArg OrbitObj.mk (mul_assoc h g a.g))
        (fun a b α ↦ ?_)
      have hm := Functor.congr_hom (actBF_mul F h g) (α : (actBF F a.g).obj x₀ ⟶ (actBF F b.g).obj x₀)
      have hEq : ∀ {u v : OrbitObj F x₀} (he : u = v),
          (eqToHom he : u ⟶ v) = eqToHom (congrArg (fun z : OrbitObj F x₀ ↦ (actBF F z.g).obj x₀) he) := by
        rintro _ _ rfl; rfl
      rw [hEq, hEq]
      change orbitActMap F x₀ (h * g) α =
        eqToHom (congrArg (fun z : OrbitObj F x₀ ↦ (actBF F z.g).obj x₀) (congrArg OrbitObj.mk (mul_assoc h g a.g))) ≫
        orbitActMap F x₀ h (orbitActMap F x₀ g α) ≫
        eqToHom (congrArg (fun z : OrbitObj F x₀ ↦ (actBF F z.g).obj x₀) (congrArg OrbitObj.mk (mul_assoc h g b.g))).symm
      dsimp only [orbitActMap]
      rw [hm, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      rfl)

private theorem actBF_orbitDiag (F : DiagBF) (x₀ : (valBF F).Carrier) (k : FreeNat) :
    actBF (orbitDiag F x₀) k = orbitAct F x₀ k :=
  actBF_mkDiagBF _ _ _ _ k

private def orbitDiagIncl (F : DiagBF) (x₀ : (valBF F).Carrier) : orbitDiag F x₀ ⟶ F :=
  mkHomBF
    { obj a := (actBF F a.g).obj x₀
      map α := α
      map_id _ := rfl
      map_comp _ _ := rfl }
    (fun k ↦ by
      rw [actBF_orbitDiag]
      refine CategoryTheory.Functor.ext (fun a ↦ Functor.congr_obj (actBF_mul F k a.g) x₀)
        (fun a b α ↦ ?_)
      rfl)

private theorem orbitDiag_isProjectivelyCofibrant
    {P : ModelCategory DiagBF} (hP : IsProjectiveDiagramModel C_BF FolkCat P)
    (F : DiagBF) (x₀ : (valBF F).Carrier) :
    letI := P; IsCofibrant (orbitDiag F x₀) := by
  let := P
  rw [HomotopicalAlgebra.isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp (C := DiagBF)]
  have htf : trivialFibrations DiagBF =
      EnrichedFunctorCategory.projectiveFibrations ⊓
        EnrichedFunctorCategory.diagramWeakEquivalences := by
    have hfib : fibrations DiagBF = EnrichedFunctorCategory.projectiveFibrations :=
      projectiveFibrations_eq_of_isProjectiveDiagramModel hP
    have hweq : weakEquivalences DiagBF = EnrichedFunctorCategory.diagramWeakEquivalences := hP.2
    rw [trivialFibrations, hfib, hweq]
  rw [htf]
  intro U V Q hQ
  have hQstar : trivialFibrations FolkCat (compBF Q) := ⟨hQ.1 starBF, hQ.2 starBF⟩
  rw [folkTrivialFibration_iff] at hQstar
  obtain ⟨hsurj, ⟨Q_ff⟩⟩ := hQstar
  constructor
  intro f h sq
  let u₀ : (valBF U).Carrier := (hsurj ((compBF h).obj ⟨1⟩)).choose
  have hu₀ : (compBF Q).obj u₀ = (compBF h).obj ⟨1⟩ := (hsurj ((compBF h).obj ⟨1⟩)).choose_spec
  let lObj (a : OrbitObj F x₀) : (valBF U).Carrier := (actBF U a.g).obj u₀
  have hlQ (a : OrbitObj F x₀) : (compBF Q).obj (lObj a) = (compBF h).obj a := by
    change (actBF U a.g ≫ compBF Q).obj u₀ = (compBF h).obj a
    rw [Functor.congr_obj (actBF_naturality Q a.g) u₀]
    change (actBF V a.g).obj ((compBF Q).obj u₀) = (compBF h).obj a
    rw [hu₀]
    have hh := Functor.congr_obj (actBF_naturality h a.g) ⟨1⟩
    rw [actBF_orbitDiag] at hh
    change (compBF h ≫ actBF V a.g).obj ⟨1⟩ = (compBF h).obj a
    rw [← hh]
    exact congrArg (fun z : OrbitObj F x₀ ↦ (compBF h).obj z) (congrArg OrbitObj.mk (mul_one a.g))
  have hlEquiv (k : FreeNat) (a : OrbitObj F x₀) :
      (actBF U k).obj (lObj a) = lObj ((orbitAct F x₀ k).obj a) :=
    (Functor.congr_obj (actBF_mul U k a.g) u₀).symm
  let lStar : valBF (orbitDiag F x₀) ⟶ valBF U :=
    { obj := lObj
      map {a b} α := Q_ff.preimage (eqToHom (hlQ a) ≫ (compBF h).map α ≫ eqToHom (hlQ b).symm)
      map_id a := Q_ff.map_injective (by simp)
      map_comp {a b c} α β := Q_ff.map_injective (by simp [Category.assoc]) }
  have hlNat (k : FreeNat) : actBF (orbitDiag F x₀) k ≫ lStar = lStar ≫ actBF U k := by
    rw [actBF_orbitDiag]
    refine CategoryTheory.Functor.ext (fun a ↦ (hlEquiv k a).symm) (fun a b α ↦ ?_)
    apply Q_ff.map_injective
    have h1 := Q_ff.map_preimage (eqToHom (hlQ ((orbitAct F x₀ k).obj a)) ≫
      (compBF h).map ((orbitAct F x₀ k).map α) ≫
      eqToHom (hlQ ((orbitAct F x₀ k).obj b)).symm)
    have hnatH : orbitAct F x₀ k ≫ compBF h = compBF h ≫ actBF V k :=
      (actBF_orbitDiag F x₀ k).symm ▸ actBF_naturality h k
    have h2 := Functor.congr_hom (actBF_naturality Q k) (lStar.map α)
    have h3 : (compBF h).map ((orbitAct F x₀ k).map α) =
        eqToHom (Functor.congr_obj hnatH a) ≫ (actBF V k).map ((compBF h).map α) ≫
          eqToHom (Functor.congr_obj hnatH b).symm := Functor.congr_hom hnatH α
    change (compBF Q).map (Q_ff.preimage _) =
      (compBF Q).map (eqToHom (hlEquiv k a).symm ≫ (actBF U k).map (lStar.map α) ≫
        eqToHom (hlEquiv k b))
    rw [h1, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    have h2' : (compBF Q).map ((actBF U k).map (lStar.map α)) =
        eqToHom (Functor.congr_obj (actBF_naturality Q k) (lStar.obj a)) ≫
          (actBF V k).map ((compBF Q).map (lStar.map α)) ≫
          eqToHom (Functor.congr_obj (actBF_naturality Q k) (lStar.obj b)).symm := h2
    have h4 : (compBF Q).map (lStar.map α) =
        eqToHom (hlQ a) ≫ (compBF h).map α ≫ eqToHom (hlQ b).symm :=
      Q_ff.map_preimage _
    rw [h3, h2', h4, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    simp [Category.assoc]
  let l : orbitDiag F x₀ ⟶ U := mkHomBF lStar hlNat
  refine CommSq.HasLift.mk' ⟨l, initial.hom_ext _ _, ?_⟩
  apply homBF_ext
  rw [compBF_comp, compBF_mkHomBF]
  refine CategoryTheory.Functor.ext hlQ (fun a b α ↦ ?_)
  change (compBF Q).map (Q_ff.preimage _) = eqToHom (hlQ a) ≫ (compBF h).map α ≫ eqToHom (hlQ b).symm
  exact Q_ff.map_preimage _

private theorem isProjectivelyFibrant_of_folk
    {P : ModelCategory DiagBF} (hP : IsProjectiveDiagramModel C_BF FolkCat P)
    (G : DiagBF) :
    letI := P; IsFibrant G := by
  have hfib : (letI := P; fibrations DiagBF) = EnrichedFunctorCategory.projectiveFibrations :=
    projectiveFibrations_eq_of_isProjectiveDiagramModel hP
  let := kanQuillenModelCategory.{0}
  have := kanQuillen_isMonoidalModelCategory.{0}
  obtain ⟨⟨R⟩, T, hT⟩ := isEnrichedModelCategory_iff_exists.1
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 folk_isSimplicialModelCategory)
  let := P
  rw [HomotopicalAlgebra.isFibrant_iff, fibration_iff, hfib]
  intro x
  obtain rfl : x = starBF := eq_starBF x
  let E : DiagBF ⥤ FolkCat := EnrichedFunctorCategory.evaluation (V := SSet.{0}) starBF
  let : E.IsRightAdjoint := (T.freeEvaluationAdjunction starBF).isRightAdjoint
  have ht : IsTerminal (E.obj (⊤_ DiagBF)) := IsTerminal.isTerminalObj E _ terminalIsTerminal
  exact (fibration_iff _).1 ((isFibrant_iff_of_isTerminal (E.map (terminal.from G)) ht).1
    (folk_isFibrant (E.obj G)))

private theorem orbitDiagIncl_weakEquivalence (F : DiagBF) (x₀ : (valBF F).Carrier)
    (hEq : Nonempty ((valBF F).Carrier ≌ BC2)) :
    EnrichedFunctorCategory.diagramWeakEquivalences (orbitDiagIncl F x₀) := by
  intro x
  obtain rfl : x = starBF := eq_starBF x
  change (compBF (orbitDiagIncl F x₀)).IsEquivalence
  dsimp [orbitDiagIncl]
  rw [compBF_mkHomBF]
  obtain ⟨e⟩ := hEq
  let J : OrbitCat F x₀ ⟶ valBF F :=
    { obj a := (actBF F a.g).obj x₀
      map α := α
      map_id _ := rfl
      map_comp _ _ := rfl }
  have hff : J.FullyFaithful :=
    { preimage f := f
      map_preimage _ := rfl
      preimage_map _ := rfl }
  have hFull : J.Full := hff.full
  have hFaith : J.Faithful := hff.faithful
  have hEss : J.EssSurj := ⟨fun y ↦ by
    refine ⟨⟨1⟩, ⟨?_⟩⟩
    have h1 : (actBF F 1).obj x₀ = x₀ := Functor.congr_obj (actBF_one F) x₀
    have heqBC2 : e.functor.obj x₀ = e.functor.obj y := by
      rcases e.functor.obj x₀ with ⟨⟨⟩⟩
      rcases e.functor.obj y with ⟨⟨⟩⟩
      rfl
    exact eqToIso h1 ≪≫ e.fullyFaithfulFunctor.preimageIso (eqToIso heqBC2)⟩
  exact ({ full := hFull, faithful := hFaith, essSurj := hEss } : J.IsEquivalence)

private theorem orbitDiag_mem_countableBC2 (F : DiagBF) (x₀ : (valBF F).Carrier)
    (hEq : Nonempty ((valBF F).Carrier ≌ BC2)) :
    ∀ c : C_BF, countableBC2 ((orbitDiag F x₀).toEnrichedFunctor.obj c) := by
  intro c
  obtain rfl : c = starBF := eq_starBF c
  obtain ⟨e⟩ := hEq
  have hW : (compBF (orbitDiagIncl F x₀)).IsEquivalence :=
    orbitDiagIncl_weakEquivalence F x₀ ⟨e⟩ starBF
  exact ⟨Function.Injective.countable (f := OrbitObj.g) (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg OrbitObj.mk h),
    ⟨(compBF (orbitDiagIncl F x₀)).asEquivalence.trans e⟩⟩

/-- An isomorphism in `Ho(N(FolkCat°))` witnesses an equivalence of the underlying categories. -/
private theorem equivalence_of_hoIso_folkNerve
    {x y : (SimplicialNerve (ForgetEnrichment SSet.{0}
      (FullSubcategory (BifibrantFor folkModelCategory)))) _⦋0⦌}
    (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) :
    Nonempty ((simplicialNerveVertexEquiv _ x).val.Carrier ≌
      (simplicialNerveVertexEquiv _ y).val.Carrier) := by
  let : ModelCategory (ForgetEnrichment SSet.{0} FolkCat) := underlyingModel FolkCat
  have hA' : IsSimplicialModelCategory.{0} (ForgetEnrichment SSet.{0} FolkCat) :=
    underlying_isSimplicialModelCategory folk_isSimplicialModelCategory
  have hBifEq : BifibrantFor folkModelCategory = Bifibrant FolkCat :=
    funext fun X ↦ propext (and_congr (underlyingModel_isCofibrant_iff FolkCat X)
      (underlyingModel_isFibrant_iff FolkCat X)).symm
  let key (R : FolkCat → Prop) (hR : R = Bifibrant FolkCat)
      {x y : (SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory R))) _⦋0⦌}
      (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) :
      Nonempty ((simplicialNerveVertexEquiv _ x).val.Carrier ≌
        (simplicialNerveVertexEquiv _ y).val.Carrier) := by
    subst hR
    let isoLoc := (bifibrantNerveToLocalization hA').mapIso e
    let X₀ : ForgetEnrichment SSet.{0} (BifibrantCategory FolkCat) :=
      simplicialNerveVertexEquiv _ x
    let Y₀ : ForgetEnrichment SSet.{0} (BifibrantCategory FolkCat) :=
      simplicialNerveVertexEquiv _ y
    have hX : IsCofibrant ((bifibrantInclusion FolkCat).forget.obj X₀) := X₀.property.1
    have hY : IsFibrant ((bifibrantInclusion FolkCat).forget.obj Y₀) := Y₀.property.2
    obtain ⟨f, hf⟩ := map_surjective_of_isLocalization
      (weakEquivalences (ForgetEnrichment SSet.{0} FolkCat)).Q
      (X := (bifibrantInclusion FolkCat).forget.obj X₀)
      (Y := (bifibrantInclusion FolkCat).forget.obj Y₀)
      (eqToIso (by
        have hx := (simplicialNerveVertexEquiv _).symm_apply_apply x
        change (bifibrantNerveToLocalization hA').obj (HomotopyCategory.mk x) = _
        rw [← hx]) ≪≫ isoLoc ≪≫ eqToIso (by
        have hy := (simplicialNerveVertexEquiv _).symm_apply_apply y
        change _ = (bifibrantNerveToLocalization hA').obj (HomotopyCategory.mk y)
        rw [← hy])).hom
    have hIsoQ : IsIso ((weakEquivalences (ForgetEnrichment SSet.{0} FolkCat)).Q.map f) := by
      rw [hf]; infer_instance
    have hW : WeakEquivalence f :=
      (weakEquivalence_iff_localization_isIso f).2 hIsoQ
    have hEqv : ((ForgetEnrichment.equiv SSet.{0} (D := FolkCat)).functor.map f).IsEquivalence :=
      hW.1
    exact ⟨((ForgetEnrichment.equiv SSet.{0} (D := FolkCat)).functor.map f).asEquivalence⟩
  exact key _ hBifEq e

/-- Evaluation of `evaluationMap` at a vertex of `S` recovers the object value at the image
object of `C` (vertex-level form of `evaluationMap_evaluation`). -/
private theorem evaluationMap_eval_vertex {P : DiagBF → Prop} {Q : FolkCat → Prop}
    (h : ∀ F, P F → ∀ c, Q (F.toEnrichedFunctor.obj c))
    (x : (SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory P))) _⦋0⦌) :
    (PointwiseIsomorphisms.evaluation (SSet.uliftFunctor.{1, 0}.obj S_BF)
        (SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory Q)))
        (ULift.up ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} C_BF)).symm starBF))).app
      (op ⦋0⦌) ((evaluationMap h s_BF).app (op ⦋0⦌) x) =
      (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (FullSubcategory Q))).symm
        ⟨valBF (simplicialNerveVertexEquiv _ x).val,
          h _ (simplicialNerveVertexEquiv _ x).property starBF⟩ := by
  let a₀ : (SSet.uliftFunctor.{1, 0}.obj S_BF) _⦋0⦌ :=
    ULift.up ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} C_BF)).symm starBF)
  have h₀ : evaluationMap h s_BF ≫ PointwiseIsomorphisms.evaluation _ _ a₀ =
      lift (SSet.const a₀) (𝟙 _) ≫ (SSet.uliftFunctor.{1, 0}).map s_BF ▷ _ ≫
        evaluationPairing h := by
    have hu (G : (SSet.uliftFunctor.{1, 0}).obj S_BF ⊗
        SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory P)) ⟶
        SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory Q))) :
        MonoidalClosed.curry G ≫ PointwiseIsomorphisms.evaluation _ _ a₀ =
          lift (SSet.const a₀) (𝟙 _) ≫ G := by
      have hG : _ ◁ MonoidalClosed.curry G ≫ (ihom.ev _).app _ = G :=
        (MonoidalClosed.uncurry_eq _).symm.trans (MonoidalClosed.uncurry_curry G)
      conv_rhs => rw [← hG]
      rw [PointwiseIsomorphisms.evaluation, CartesianMonoidalCategory.comp_lift_assoc,
        CartesianMonoidalCategory.lift_whiskerLeft_assoc, SSet.comp_const, Category.comp_id,
        Category.id_comp]
    exact hu _
  have h1 := ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) x
  change (PointwiseIsomorphisms.evaluation _ _ a₀).app (op ⦋0⦌)
    ((evaluationMap h s_BF).app (op ⦋0⦌) x) = _ at h1
  rw [h1]
  apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (FullSubcategory Q))).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  have hs : s_BF = 𝟙 S_BF := by
    apply (coherentRealizationAdjunction.homEquiv S_BF C_BF).symm.injective
    rw [Equiv.symm_apply_apply, coherentRealizationAdjunction.homEquiv_counit,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have ha : (s_BF.app (op ⦋0⦌) a₀.down).obj (SimplicialThickening.mk (ULift.up 0)) = starBF := by
    rw [hs]
    rfl
  change ((simplicialNerveVertexEquiv _ x).val.toEnrichedFunctor.obj
    ((s_BF.app (op ⦋0⦌) a₀.down).obj (SimplicialThickening.mk (ULift.up 0)))) =
    valBF (simplicialNerveVertexEquiv _ x).val
  rw [ha]

private theorem ihom_map_evaluation (K X Y : SSet.{1}) (j : X ⟶ Y) (a₀ : K _⦋0⦌) :
    (ihom K).map j ≫ PointwiseIsomorphisms.evaluation K Y a₀ =
      PointwiseIsomorphisms.evaluation K X a₀ ≫ j := by
  rw [PointwiseIsomorphisms.evaluation, PointwiseIsomorphisms.evaluation,
    CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const, Category.comp_id,
    Category.assoc, ← ihom.ev_naturality, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerLeft]
  simp

private theorem hoIso_of_projectiveWeakEquivalence
    {P : ModelCategory DiagBF} (hP_simp : letI := P; IsSimplicialModelCategory.{0} DiagBF)
    {F G : ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor P))}
    (s : F.val ⟶ G.val)
    (hs : letI := P; WeakEquivalence s) :
    Nonempty (SSet.HomotopyCategory.mk
        ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor P)))).symm F) ≅
      SSet.HomotopyCategory.mk
        ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor P)))).symm G)) := by
  let : ModelCategory DiagBF := P
  let : ModelCategory (ForgetEnrichment SSet.{0} DiagBF) := underlyingModel DiagBF
  have hB : IsSimplicialModelCategory.{0} (ForgetEnrichment SSet.{0} DiagBF) :=
    underlying_isSimplicialModelCategory hP_simp
  have key (R : DiagBF → Prop) (hR : R = Bifibrant DiagBF)
      {F G : ForgetEnrichment SSet.{0} (FullSubcategory R)} (s : F.val ⟶ G.val) (hs : WeakEquivalence s) :
      Nonempty (SSet.HomotopyCategory.mk
          ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (FullSubcategory R))).symm F) ≅
        SSet.HomotopyCategory.mk
          ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (FullSubcategory R))).symm G)) := by
    subst hR
    let L := (weakEquivalences (ForgetEnrichment SSet.{0} DiagBF)).Q
    let isoL := Localization.isoOfHom L (weakEquivalences (ForgetEnrichment SSet.{0} DiagBF))
      ((ForgetEnrichment.equiv SSet.{0}).inverse.map s) (by
        change (weakEquivalences DiagBF) ((eHomEquiv SSet.{0}).symm ((eHomEquiv SSet.{0}) s))
        rw [Equiv.symm_apply_apply]; exact hs.1)
    exact ⟨(bifibrantNerveToLocalization hB).preimageIso isoL⟩
  have hBifEq : BifibrantFor P = Bifibrant DiagBF :=
    funext fun G ↦ propext (and_congr (underlyingModel_isCofibrant_iff DiagBF G)
      (underlyingModel_isFibrant_iff DiagBF G)).symm
  exact key _ hBifEq s hs

private theorem valBF_equiv_BC2_of_hoIso
    {P : ModelCategory DiagBF} (hP : IsProjectiveDiagramModel C_BF FolkCat P)
    (v : ((ihom (SSet.uliftFunctor.{1, 0}.obj S_BF)).obj
      (SimplicialNerve (ForgetEnrichment SSet.{0}
        (FullSubcategory fun X : FolkCat ↦ BifibrantFor folkModelCategory X ∧ countableBC2 X)))) _⦋0⦌)
    (x : (SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor P)))) _⦋0⦌)
    (iso₁ : (SSet.mapHomotopyCategory
        (evaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
          folk_isCombinatorialModelCategory) s_BF)).obj (SSet.HomotopyCategory.mk x) ≅
      (SSet.mapHomotopyCategory
        ((ihom (SSet.uliftFunctor.{1, 0}.obj S_BF)).map
          (ModelStructureChange.enrichedNerveMap
            (fullInclusionOfLE
              (P := fun X : FolkCat ↦ BifibrantFor folkModelCategory X ∧ countableBC2 X)
              (P' := BifibrantFor folkModelCategory) (fun _ h ↦ h.1))))).obj
        (SSet.HomotopyCategory.mk v)) :
    Nonempty ((valBF (simplicialNerveVertexEquiv _ x).val).Carrier ≌ BC2) := by
  let Q_sub : FolkCat → Prop := fun X ↦ BifibrantFor folkModelCategory X ∧ countableBC2 X
  let j := ModelStructureChange.enrichedNerveMap
    (fullInclusionOfLE (P := Q_sub) (P' := BifibrantFor folkModelCategory) (fun _ h ↦ h.1))
  let jK := (ihom (SSet.uliftFunctor.{1, 0}.obj S_BF)).map j
  let fAmb := evaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
    folk_isCombinatorialModelCategory) s_BF
  let a₀ : (SSet.uliftFunctor.{1, 0}.obj S_BF) _⦋0⦌ :=
    ULift.up ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} C_BF)).symm starBF)
  let evAmb := PointwiseIsomorphisms.evaluation (SSet.uliftFunctor.{1, 0}.obj S_BF)
    (SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor folkModelCategory)))) a₀
  let evChunk := PointwiseIsomorphisms.evaluation (SSet.uliftFunctor.{1, 0}.obj S_BF)
    (SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory Q_sub))) a₀
  have hev_nat : evAmb.app (op ⦋0⦌) (jK.app (op ⦋0⦌) v) =
      j.app (op ⦋0⦌) (evChunk.app (op ⦋0⦌) v) :=
    ConcreteCategory.congr_hom (congr_app (ihom_map_evaluation _ _ _ j a₀) (op ⦋0⦌)) v
  have hIsoStar : SSet.HomotopyCategory.mk (evAmb.app (op ⦋0⦌) (fAmb.app (op ⦋0⦌) x)) ≅
      SSet.HomotopyCategory.mk (j.app (op ⦋0⦌) (evChunk.app (op ⦋0⦌) v)) :=
    (SSet.mapHomotopyCategory evAmb).mapIso iso₁ ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk hev_nat)
  obtain ⟨eFY⟩ := equivalence_of_hoIso_folkNerve hIsoStar
  have hValF : (simplicialNerveVertexEquiv _ (evAmb.app (op ⦋0⦌) (fAmb.app (op ⦋0⦌) x))).val =
      valBF (simplicialNerveVertexEquiv _ x).val := by
    rw [evaluationMap_eval_vertex, Equiv.apply_symm_apply]
  obtain ⟨eY⟩ : Nonempty ((simplicialNerveVertexEquiv _
      (j.app (op ⦋0⦌) (evChunk.app (op ⦋0⦌) v))).val.Carrier ≌ BC2) :=
    (simplicialNerveVertexEquiv _ (evChunk.app (op ⦋0⦌) v)).property.2.2
  rw [← hValF]
  exact ⟨eFY.trans eY⟩

private theorem enrichedNerveMap_fullInclusionOfLE_vertex {B : Type 1} [Category.{0} B]
    [EnrichedOrdinaryCategory SSet.{0} B] {P P' : B → Prop} (h : ∀ x, P x → P' x)
    (x : FullSubcategory P) :
    (ModelStructureChange.enrichedNerveMap (fullInclusionOfLE h)).app (op ⦋0⦌)
      ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (FullSubcategory P))).symm
        (ForgetEnrichment.of SSet.{0} x)) =
      (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (FullSubcategory P'))).symm
        (ForgetEnrichment.of SSet.{0} ⟨x.val, h x.val x.property⟩) := by
  apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (FullSubcategory P'))).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext rfl

private theorem essImage_of_commSq {A B C D : SSet.{1}}
    {fChunk : A ⟶ C} {fAmb : B ⟶ D} {i : A ⟶ B} {jK : C ⟶ D}
    (hSq : fChunk ≫ jK = i ≫ fAmb)
    (hjK_ff : SimplicialMap.IsFullyFaithful jK)
    {x₀ : A _⦋0⦌} {x : B _⦋0⦌} {v : C _⦋0⦌}
    (iso₀ : SSet.HomotopyCategory.mk (i.app (op ⦋0⦌) x₀) ≅ SSet.HomotopyCategory.mk x)
    (iso₁ : (SSet.mapHomotopyCategory fAmb).obj (SSet.HomotopyCategory.mk x) ≅
      (SSet.mapHomotopyCategory jK).obj (SSet.HomotopyCategory.mk v)) :
    (SSet.mapHomotopyCategory fChunk).essImage (SSet.HomotopyCategory.mk v) := by
  have hSqObj : jK.app (op ⦋0⦌) (fChunk.app (op ⦋0⦌) x₀) = fAmb.app (op ⦋0⦌) (i.app (op ⦋0⦌) x₀) :=
    ConcreteCategory.congr_hom (congr_app hSq (op ⦋0⦌)) x₀
  have hImgIso : (SSet.mapHomotopyCategory jK).obj
        ((SSet.mapHomotopyCategory fChunk).obj (SSet.HomotopyCategory.mk x₀)) ≅
      (SSet.mapHomotopyCategory jK).obj (SSet.HomotopyCategory.mk v) :=
    eqToIso (congrArg SSet.HomotopyCategory.mk hSqObj) ≪≫
      (SSet.mapHomotopyCategory fAmb).mapIso iso₀ ≪≫ iso₁
  obtain ⟨ff_jK⟩ := hjK_ff.ordinary
  exact ⟨SSet.HomotopyCategory.mk x₀, ⟨ff_jK.preimageIso hImgIso⟩⟩

private theorem projectiveChunkEvaluationMap_essSurj_aux
    {P : ModelCategory DiagBF}
    (hP : IsProjectiveDiagramModel C_BF FolkCat P)
    (hP_simp : letI := P; IsSimplicialModelCategory.{0} DiagBF)
    (hfAmb_es : SimplicialMap.IsEssentiallySurjective
      (evaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
        folk_isCombinatorialModelCategory) s_BF))
    (hjK_ff : SimplicialMap.IsFullyFaithful
      ((ihom (SSet.uliftFunctor.{1, 0}.obj S_BF)).map
        (ModelStructureChange.enrichedNerveMap
          (fullInclusionOfLE
            (P := fun X : FolkCat ↦ BifibrantFor folkModelCategory X ∧ countableBC2 X)
            (P' := BifibrantFor folkModelCategory) (fun _ h ↦ h.1)))))
    (hSq : chunkEvaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
        folk_isCombinatorialModelCategory) countableBC2 s_BF ≫
      (ihom (SSet.uliftFunctor.{1, 0}.obj S_BF)).map
        (ModelStructureChange.enrichedNerveMap
          (fullInclusionOfLE
            (P := fun X : FolkCat ↦ BifibrantFor folkModelCategory X ∧ countableBC2 X)
            (P' := BifibrantFor folkModelCategory) (fun _ h ↦ h.1))) =
      ModelStructureChange.enrichedNerveMap
        (fullInclusionOfLE
          (P := fun F : DiagBF ↦ BifibrantFor P F ∧ ∀ c, countableBC2 (F.toEnrichedFunctor.obj c))
          (P' := BifibrantFor P) (fun _ h ↦ h.1)) ≫
      evaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
        folk_isCombinatorialModelCategory) s_BF)
    (v : ((ihom (SSet.uliftFunctor.{1, 0}.obj S_BF)).obj
      (SimplicialNerve (ForgetEnrichment SSet.{0}
        (FullSubcategory fun X : FolkCat ↦ BifibrantFor folkModelCategory X ∧ countableBC2 X)))) _⦋0⦌) :
    (SSet.mapHomotopyCategory (chunkEvaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
      folk_isCombinatorialModelCategory) countableBC2 s_BF)).essImage
      (SSet.HomotopyCategory.mk v) := by
  let P_sub : DiagBF → Prop := fun F ↦ BifibrantFor P F ∧ ∀ c, countableBC2 (F.toEnrichedFunctor.obj c)
  let Q_sub : FolkCat → Prop := fun X ↦ BifibrantFor folkModelCategory X ∧ countableBC2 X
  let i := ModelStructureChange.enrichedNerveMap
    (fullInclusionOfLE (P := P_sub) (P' := BifibrantFor P) (fun _ h ↦ h.1))
  let j := ModelStructureChange.enrichedNerveMap
    (fullInclusionOfLE (P := Q_sub) (P' := BifibrantFor folkModelCategory) (fun _ h ↦ h.1))
  let jK := (ihom (SSet.uliftFunctor.{1, 0}.obj S_BF)).map j
  obtain ⟨x_ho, ⟨iso₁⟩⟩ := hfAmb_es.mem_essImage
    ((SSet.mapHomotopyCategory jK).obj (SSet.HomotopyCategory.mk v))
  induction x_ho using SSet.HomotopyCategory.rec with | mk x
  obtain ⟨eF⟩ := valBF_equiv_BC2_of_hoIso hP v x iso₁
  let F : DiagBF := (simplicialNerveVertexEquiv _ x).val
  let x₀ : (valBF F).Carrier := eF.inverse.obj ⟨PUnit.unit⟩
  let F₀ : DiagBF := orbitDiag F x₀
  have hF₀_mem : P_sub F₀ :=
    ⟨⟨orbitDiag_isProjectivelyCofibrant hP F x₀, isProjectivelyFibrant_of_folk hP F₀⟩,
      orbitDiag_mem_countableBC2 F x₀ ⟨eF⟩⟩
  let x₀_nerve : (SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory P_sub))) _⦋0⦌ :=
    (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (FullSubcategory P_sub))).symm
      (ForgetEnrichment.of SSet.{0} ⟨F₀, hF₀_mem⟩)
  have hW₀ : letI := P; WeakEquivalence (orbitDiagIncl F x₀) := by
    let := P
    exact ⟨hP.2 ▸ orbitDiagIncl_weakEquivalence F x₀ ⟨eF⟩⟩
  let F₀_obj : ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor P)) :=
    ForgetEnrichment.of SSet.{0} ⟨F₀, hF₀_mem.1⟩
  let x_obj : ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor P)) :=
    simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor P))) x
  obtain ⟨iso₀'⟩ := hoIso_of_projectiveWeakEquivalence hP_simp
    (F := F₀_obj) (G := x_obj) (orbitDiagIncl F x₀) hW₀
  have hIx₀ : i.app (op ⦋0⦌) x₀_nerve =
      (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor P)))).symm
        F₀_obj :=
    enrichedNerveMap_fullInclusionOfLE_vertex (P := P_sub) (P' := BifibrantFor P)
      (fun _ h ↦ h.1) ⟨F₀, hF₀_mem⟩
  have hRx : (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor P)))).symm
      x_obj = x :=
    (simplicialNerveVertexEquiv _).symm_apply_apply x
  let iso₀ : SSet.HomotopyCategory.mk (i.app (op ⦋0⦌) x₀_nerve) ≅ SSet.HomotopyCategory.mk x :=
    eqToIso (congrArg SSet.HomotopyCategory.mk hIx₀) ≪≫ iso₀' ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk hRx)
  exact essImage_of_commSq hSq hjK_ff iso₀ iso₁

/-- **Step 3 (positive half) of the refutation (Hub #3965)**:
For the projective model structure `P` on `FolkCat^{C_BF}`, the comparison map
`chunkEvaluationMap` from `N((countableBC2^{BF})°_P)` to `Fun(S_BF, N(countableBC2°))`
**is** a categorical equivalence. -/
theorem categoricalEquivalences_projectiveChunkEvaluationMap
    {P : ModelCategory DiagBF}
    (hP : IsProjectiveDiagramModel C_BF FolkCat P) :
    SSet.categoricalEquivalences
      (chunkEvaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
        folk_isCombinatorialModelCategory) countableBC2 s_BF) := by
  have hP_simp : letI := P; IsSimplicialModelCategory.{0} DiagBF :=
    isSimplicialModelCategory_projective_BF hP
  have hAmb : SSet.categoricalEquivalences
      (evaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
        folk_isCombinatorialModelCategory) s_BF) :=
    categoricalEquivalences_ambientProjectiveEvaluationMap hP
  let P_sub : DiagBF → Prop := fun F ↦ BifibrantFor P F ∧ ∀ c, countableBC2 (F.toEnrichedFunctor.obj c)
  let Q_sub : FolkCat → Prop := fun X ↦ BifibrantFor folkModelCategory X ∧ countableBC2 X
  have : (SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory P_sub))).Quasicategory :=
    quasicategory_nerve_fullSubcategory_folk hP_simp (fun _ h ↦ h.1)
  have : (SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor P)))).Quasicategory :=
    quasicategory_nerve_fullSubcategory_folk hP_simp (fun _ h ↦ h)
  have : (SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory Q_sub))).Quasicategory :=
    quasicategory_nerve_fullSubcategory_folk folk_isSimplicialModelCategory (fun _ h ↦ h.1)
  have : (SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor folkModelCategory)))).Quasicategory :=
    quasicategory_nerve_fullSubcategory_folk folk_isSimplicialModelCategory (fun _ h ↦ h)
  let i := ModelStructureChange.enrichedNerveMap
    (fullInclusionOfLE (P := P_sub) (P' := BifibrantFor P) (fun _ h ↦ h.1))
  let j := ModelStructureChange.enrichedNerveMap
    (fullInclusionOfLE (P := Q_sub) (P' := BifibrantFor folkModelCategory) (fun _ h ↦ h.1))
  let jK := (ihom (SSet.uliftFunctor.{1, 0}.obj S_BF)).map j
  let fChunk := chunkEvaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
    folk_isCombinatorialModelCategory) countableBC2 s_BF
  let fAmb := evaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
    folk_isCombinatorialModelCategory) s_BF
  have hSq : fChunk ≫ jK = i ≫ fAmb :=
    (evaluationMap_comp_enrichedNerveMap _ _ s_BF).trans
      (enrichedNerveMap_evaluationMap _ _ s_BF).symm
  have hi_ff : SimplicialMap.IsFullyFaithful i :=
    isFullyFaithful_nerve_fullInclusionOfLE_folk hP_simp (fun _ h ↦ h.1) (fun _ h ↦ h)
  have hj_ff : SimplicialMap.IsFullyFaithful j :=
    isFullyFaithful_nerve_fullInclusionOfLE_folk folk_isSimplicialModelCategory
      (fun _ h ↦ h.1) (fun _ h ↦ h)
  have hjK_ff : SimplicialMap.IsFullyFaithful jK :=
    isFullyFaithful_ihom_map_of_isFullyFaithful hj_ff
  have hfAmb_eq : SimplicialMap.IsCategoricalEquivalence fAmb :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences fAmb hAmb
  obtain ⟨hfAmb_ff, hfAmb_es⟩ := (SimplicialMap.isGeometricEquivalence_iff fAmb).1 hfAmb_eq
  have hfChunk_ff : SimplicialMap.IsFullyFaithful fChunk :=
    SimplicialMap.IsFullyFaithful.of_comp (hSq.symm ▸ hi_ff.comp hfAmb_ff) hjK_ff
  have hfChunk_es : SimplicialMap.IsEssentiallySurjective fChunk := ⟨fun v ↦ by
    induction v using SSet.HomotopyCategory.rec with | mk v
    exact projectiveChunkEvaluationMap_essSurj_aux hP hP_simp hfAmb_es hjK_ff hSq v⟩
  exact SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
    ((SimplicialMap.isGeometricEquivalence_iff fChunk).2 ⟨hfChunk_ff, hfChunk_es⟩)

/-- The nerve of projectively bifibrant diagrams in `countableBC2^{BF}` is nonempty
(witnessed by `orbitDiag` on the constant `BC₂` diagram). -/
theorem projectiveChunkNerve_nonempty
    {P : ModelCategory DiagBF} (hP : IsProjectiveDiagramModel C_BF FolkCat P) :
    Nonempty ((SimplicialNerve (ForgetEnrichment SSet.{0}
      (FullSubcategory fun F : DiagBF ↦
        BifibrantFor P F ∧ ∀ c, countableBC2 (F.toEnrichedFunctor.obj c)))) _⦋0⦌) := by
  let constBC2 : DiagBF := mkDiagBF folkBC2 (fun _ ↦ 𝟙 folkBC2) rfl (fun _ _ ↦ (Category.comp_id _).symm)
  let F₀ : DiagBF := orbitDiag constBC2 ⟨PUnit.unit⟩
  have hF₀ : BifibrantFor P F₀ ∧ ∀ c, countableBC2 (F₀.toEnrichedFunctor.obj c) :=
    ⟨⟨orbitDiag_isProjectivelyCofibrant hP constBC2 ⟨PUnit.unit⟩,
      isProjectivelyFibrant_of_folk hP F₀⟩,
      orbitDiag_mem_countableBC2 constBC2 ⟨PUnit.unit⟩ ⟨CategoryTheory.Equivalence.refl⟩⟩
  exact ⟨(simplicialNerveVertexEquiv _).symm ⟨F₀, hF₀⟩⟩

/-- The nerve of injectively bifibrant diagrams in `countableBC2^{BF}` has no vertices. -/
theorem injectiveChunkNerve_isEmpty
    {I : ModelCategory DiagBF} (hI : IsInjectiveDiagramModel C_BF FolkCat I) :
    IsEmpty ((SimplicialNerve (ForgetEnrichment SSet.{0}
      (FullSubcategory fun F : DiagBF ↦
        BifibrantFor I F ∧ ∀ c, countableBC2 (F.toEnrichedFunctor.obj c)))) _⦋0⦌) :=
  ⟨fun v ↦ by
    let F := simplicialNerveVertexEquiv _ v
    exact no_injectiveFibrant_in_countableBC2 hI.1 hI.2 F.val F.property.2 F.property.1.2⟩

/-- **Step 3 (negative half) of the refutation (Hub #3965)**:
For the injective model structure `I` on `FolkCat^{C_BF}`, the comparison map
`chunkEvaluationMap` from `N((countableBC2^{BF})°_I)` to `Fun(S_BF, N(countableBC2°))`
is **not** a categorical equivalence (its domain is empty while its codomain is nonempty). -/
theorem not_categoricalEquivalences_injectiveChunkEvaluationMap
    {P I : ModelCategory DiagBF}
    (hP : IsProjectiveDiagramModel C_BF FolkCat P)
    (hI : IsInjectiveDiagramModel C_BF FolkCat I) :
    ¬ SSet.categoricalEquivalences
      (chunkEvaluationMap (hI.bifibrantFor_obj folk_isSimplicialModelCategory
        folk_isCombinatorialModelCategory) countableBC2 s_BF) := by
  intro hEq
  have hES : (SSet.mapHomotopyCategory
      (chunkEvaluationMap (hI.bifibrantFor_obj folk_isSimplicialModelCategory
        folk_isCombinatorialModelCategory) countableBC2 s_BF)).EssSurj :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hEq)).2
  obtain ⟨vP⟩ := projectiveChunkNerve_nonempty hP
  let w := (chunkEvaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
    folk_isCombinatorialModelCategory) countableBC2 s_BF).app (op ⦋0⦌) vP
  obtain ⟨vI_ho, -⟩ := hES.mem_essImage (SSet.HomotopyCategory.mk w)
  induction vI_ho using SSet.HomotopyCategory.rec with | mk vI
  exact (injectiveChunkNerve_isEmpty hI).false vI

/-- No categorical equivalence exists from the projective bifibrant chunk nerve to the
injective bifibrant chunk nerve (or in the reverse direction). -/
theorem not_exists_categoricalEquivalence_projective_injective_chunk
    {P I : ModelCategory DiagBF}
    (hP : IsProjectiveDiagramModel C_BF FolkCat P)
    (hI : IsInjectiveDiagramModel C_BF FolkCat I) :
    (¬ ∃ f : SimplicialNerve (ForgetEnrichment SSet.{0}
          (FullSubcategory fun F : DiagBF ↦
            BifibrantFor P F ∧ ∀ c, countableBC2 (F.toEnrichedFunctor.obj c))) ⟶
        SimplicialNerve (ForgetEnrichment SSet.{0}
          (FullSubcategory fun F : DiagBF ↦
            BifibrantFor I F ∧ ∀ c, countableBC2 (F.toEnrichedFunctor.obj c))),
      SSet.categoricalEquivalences f) ∧
    (¬ ∃ g : SimplicialNerve (ForgetEnrichment SSet.{0}
          (FullSubcategory fun F : DiagBF ↦
            BifibrantFor I F ∧ ∀ c, countableBC2 (F.toEnrichedFunctor.obj c))) ⟶
        SimplicialNerve (ForgetEnrichment SSet.{0}
          (FullSubcategory fun F : DiagBF ↦
            BifibrantFor P F ∧ ∀ c, countableBC2 (F.toEnrichedFunctor.obj c))),
      SSet.categoricalEquivalences g) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, -⟩
    obtain ⟨vP⟩ := projectiveChunkNerve_nonempty hP
    exact (injectiveChunkNerve_isEmpty hI).false (f.app (op ⦋0⦌) vP)
  · rintro ⟨g, hg⟩
    have hES : (SSet.mapHomotopyCategory g).EssSurj :=
      ((SimplicialMap.isGeometricEquivalence_iff g).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences g hg)).2
    obtain ⟨vP⟩ := projectiveChunkNerve_nonempty hP
    obtain ⟨vI_ho, -⟩ := hES.mem_essImage (SSet.HomotopyCategory.mk vP)
    induction vI_ho using SSet.HomotopyCategory.rec with | mk vI
    exact (injectiveChunkNerve_isEmpty hI).false vI

end ProjectiveEquivalenceAndRefutation

/-! ### Section 7: Universal refutation (mixed reading) and boundary checks for HTT Remark 4.2.4.5 -/

section UniversalRefutation

open SplitUniverseQuillen SplitUniverseQuillen.ObjectPresentation
open HigherToposTheory.JoyalBergner

/-- **HTT Remark 4.2.4.5 (fixed-definition / mixed reading, comparison equivalence form)**:
keeping `W` a `C`-chunk in the projective sense of HTT Definition A.3.4.9
(`EnrichedModel.IsDiagramChunk` for the projective model structure `P` on `A^C`) and switching
only the bifibrant diagram subcategory `(W^C)°` from `P` to the injective model structure `I`,
for every combinatorial simplicial model category `A`, small simplicial category `C`, projective
and injective diagram model structures `P, I` on `A^C`, and Bergner weak equivalence
`u : ℭ[S] ⟶ C`, the comparison map `chunkEvaluationMap` is a categorical equivalence for `P`
if and only if it is one for `I`.

This is the primary reading adopted on Hub #3965 (`#issuecomment-8131863681`) and refuted by
`not_printedRemark4245ComparisonStatement`. By contrast, under the uniform / both-chunk reading
(where `W^C` is a chunk for both `P` and `I`), the equivalence holds
(`categoricalEquivalences_chunkEvaluationMap_projective_iff_injective_of_isChunk_both`), and our
counterexample `countableBC2^{BF}` is not a chunk for `I` (`not_isChunk_injective_countableBC2`).
The injective-only reading (changing the chunk hypothesis to `I` alone) is neither proved nor
refuted by this declaration. -/
def PrintedRemark4245ComparisonStatement : Prop :=
  ∀ (A : Type 1) [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    (hA : IsSimplicialModelCategory.{0} A) (hc : IsCombinatorialModelCategory.{0} A)
    (C : SmallSimplicialCategory.{0})
    (P I : ModelCategory (EnrichedFunctorCategory SSet.{0} C A))
    (hP : IsProjectiveDiagramModel C A P) (hI : IsInjectiveDiagramModel C A I)
    (W : ObjectProperty A),
    (letI := kanQuillenModelCategory.{0}; letI := P; EnrichedModel.IsDiagramChunk SSet.{0} C W) →
    ∀ (S : SSet.{0}) (u : coherentRealization.obj S ⟶ C),
      bergnerWeakEquivalences u →
      (SSet.categoricalEquivalences
          (chunkEvaluationMap (hP.bifibrantFor_obj hA hc) W
            (coherentRealizationAdjunction.homEquiv S C u)) ↔
        SSet.categoricalEquivalences
          (chunkEvaluationMap (hI.bifibrantFor_obj hA hc) W
            (coherentRealizationAdjunction.homEquiv S C u)))

/-- **HTT Remark 4.2.4.5 (fixed-definition / mixed reading, nerve equivalence form)**:
keeping `W` a `C`-chunk in the projective sense of HTT Definition A.3.4.9
(`EnrichedModel.IsDiagramChunk` for the projective model structure `P` on `A^C`) and switching
only `(W^C)°` from `P` to the injective model structure `I`, there exists a categorical
equivalence between the nerves of the projectively and injectively bifibrant diagrams in `W^C`.

This is the primary reading adopted on Hub #3965 (`#issuecomment-8131863681`) and refuted by
`not_printedRemark4245NerveEquivalenceStatement`. When `W^C` is a chunk for both `P` and `I`
(more generally, contains projective cofibrant replacements and injective fibrant replacements),
such a nerve equivalence does exist (`exists_nerve_equivalence_projective_injective_chunk`), and
our counterexample `countableBC2^{BF}` is not a chunk for `I`
(`not_isChunk_injective_countableBC2`). The injective-only reading is neither proved nor refuted
by this declaration. -/
def PrintedRemark4245NerveEquivalenceStatement : Prop :=
  ∀ (A : Type 1) [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A],
    IsSimplicialModelCategory.{0} A → IsCombinatorialModelCategory.{0} A →
    ∀ (C : SmallSimplicialCategory.{0})
      (P I : ModelCategory (EnrichedFunctorCategory SSet.{0} C A)),
      IsProjectiveDiagramModel C A P → IsInjectiveDiagramModel C A I →
      ∀ (W : ObjectProperty A),
        (letI := kanQuillenModelCategory.{0}; letI := P; EnrichedModel.IsDiagramChunk SSet.{0} C W) →
        ∃ f : SimplicialNerve (ForgetEnrichment SSet.{0}
            (FullSubcategory fun F : EnrichedFunctorCategory SSet.{0} C A ↦
              BifibrantFor P F ∧ ∀ c, W (F.toEnrichedFunctor.obj c))) ⟶
          SimplicialNerve (ForgetEnrichment SSet.{0}
            (FullSubcategory fun F : EnrichedFunctorCategory SSet.{0} C A ↦
              BifibrantFor I F ∧ ∀ c, W (F.toEnrichedFunctor.obj c))),
          SSet.categoricalEquivalences f

/-- Explicit witness bundling all components of the Hub #3965 mixed-reading counterexample on
`(FolkCat, C_BF, countableBC2, S_BF, u_BF)`. -/
theorem exists_counterexample_printedRemark4245 :
    ∃ (P I : ModelCategory (EnrichedFunctorCategory SSet.{0} C_BF FolkCat))
      (hP : IsProjectiveDiagramModel C_BF FolkCat P)
      (hI : IsInjectiveDiagramModel C_BF FolkCat I),
      (letI := kanQuillenModelCategory.{0}; letI := P
        EnrichedModel.IsDiagramChunk SSet.{0} C_BF countableBC2) ∧
      bergnerWeakEquivalences u_BF ∧
      SSet.categoricalEquivalences
        (chunkEvaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
          folk_isCombinatorialModelCategory) countableBC2 s_BF) ∧
      ¬ SSet.categoricalEquivalences
        (chunkEvaluationMap (hI.bifibrantFor_obj folk_isSimplicialModelCategory
          folk_isCombinatorialModelCategory) countableBC2 s_BF) ∧
      (¬ ∃ f : SimplicialNerve (ForgetEnrichment SSet.{0}
            (FullSubcategory fun F : EnrichedFunctorCategory SSet.{0} C_BF FolkCat ↦
              BifibrantFor P F ∧ ∀ c, countableBC2 (F.toEnrichedFunctor.obj c))) ⟶
          SimplicialNerve (ForgetEnrichment SSet.{0}
            (FullSubcategory fun F : EnrichedFunctorCategory SSet.{0} C_BF FolkCat ↦
              BifibrantFor I F ∧ ∀ c, countableBC2 (F.toEnrichedFunctor.obj c))),
        SSet.categoricalEquivalences f) := by
  obtain ⟨P, I, hP, hI⟩ := exists_projective_injective_diagramModels C_BF
    folk_isSimplicialModelCategory folk_isCombinatorialModelCategory
  have hP_fib : (letI := P; fibrations (EnrichedFunctorCategory SSet.{0} C_BF FolkCat)) =
      EnrichedFunctorCategory.projectiveFibrations :=
    projectiveFibrations_eq_of_isProjectiveDiagramModel hP
  exact ⟨P, I, hP, hI, isDiagramChunk_countableBC2 P hP_fib hP.2,
    bergnerWeakEquivalences_u_BF,
    categoricalEquivalences_projectiveChunkEvaluationMap hP,
    not_categoricalEquivalences_injectiveChunkEvaluationMap hP hI,
    (not_exists_categoricalEquivalence_projective_injective_chunk hP hI).1⟩

/-- **Formal refutation of HTT Remark 4.2.4.5 (fixed-definition / mixed reading, comparison
equivalence form)**: keeping `W` a `C`-chunk in the projective sense of HTT Definition A.3.4.9
and switching `(W^C)°` to the injective structure fails (Hub #3965 `#issuecomment-8131863681`).
Compare `categoricalEquivalences_chunkEvaluationMap_projective_iff_injective_of_isChunk_both`
for the valid both-chunk reading. -/
theorem not_printedRemark4245ComparisonStatement :
    ¬ PrintedRemark4245ComparisonStatement := by
  intro hAll
  obtain ⟨P, I, hP, hI, hChunk, hu, hProj, hNotInj, _⟩ :=
    exists_counterexample_printedRemark4245
  exact hNotInj ((hAll FolkCat folk_isSimplicialModelCategory folk_isCombinatorialModelCategory
    C_BF P I hP hI countableBC2 hChunk S_BF u_BF hu).1 hProj)

/-- **Formal refutation of HTT Remark 4.2.4.5 (fixed-definition / mixed reading, nerve
equivalence form)**: keeping `W` a `C`-chunk in the projective sense of HTT Definition A.3.4.9
and switching `(W^C)°` to the injective structure need not yield categorically equivalent bifibrant
chunk nerves (Hub #3965 `#issuecomment-8131863681`). Compare
`exists_nerve_equivalence_projective_injective_chunk` for the valid both-replacement reading. -/
theorem not_printedRemark4245NerveEquivalenceStatement :
    ¬ PrintedRemark4245NerveEquivalenceStatement := by
  intro hAll
  obtain ⟨P, I, hP, hI, hChunk, _, _, _, hNotEq⟩ :=
    exists_counterexample_printedRemark4245
  exact hNotEq (hAll FolkCat folk_isSimplicialModelCategory folk_isCombinatorialModelCategory
    C_BF P I hP hI countableBC2 hChunk)

/-- **Boundary check (mixed vs. uniform reading)**: `countableBC2^{BF}` is **not** a chunk of
`FolkCat^{BF}` for the injective model structure `I`, because an injective chunk admits injective
fibrant replacements (`EnrichedChunk.IsChunk.exists_fibrantReplacement`), whereas
`countableBC2^{BF}` is nonempty (`projectiveChunkNerve_nonempty`) and contains no injectively
fibrant object (`no_injectiveFibrant_in_countableBC2`). -/
theorem not_isChunk_injective_countableBC2
    {P I : ModelCategory (EnrichedFunctorCategory SSet.{0} C_BF FolkCat)}
    (hP : IsProjectiveDiagramModel C_BF FolkCat P)
    (hI : IsInjectiveDiagramModel C_BF FolkCat I)
    (h : letI := I
      EnrichedChunk.IsChunk SSet.{0} (EnrichedModel.diagramsIn SSet.{0} C_BF countableBC2)) :
    False := by
  obtain ⟨v⟩ := projectiveChunkNerve_nonempty hP
  let F := simplicialNerveVertexEquiv _ v
  obtain ⟨Y, _, hY, hFib, -⟩ :=
    @EnrichedChunk.IsChunk.exists_fibrantReplacement _ _ _ _ _ _ _ I _ h F.val F.property.2
  exact no_injectiveFibrant_in_countableBC2 hI.1 hI.2 Y hY hFib

/-- **Uniform / both-chunk reading of HTT Remark 4.2.4.5 (positive boundary)**: if `W^C` is a
chunk of `A^C` for **both** the projective model structure `P` and the injective model structure
`I`, then `W^C` admits both projective cofibrant replacements and injective fibrant replacements,
so the comparison map `chunkEvaluationMap` is a categorical equivalence for `P` if and only if
it is one for `I` (by `categoricalEquivalences_chunkEvaluationMap_projective_iff_injective`). -/
theorem categoricalEquivalences_chunkEvaluationMap_projective_iff_injective_of_isChunk_both
    (A : Type 1) [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    (hA : IsSimplicialModelCategory.{0} A) (hc : IsCombinatorialModelCategory.{0} A)
    (C : SmallSimplicialCategory.{0})
    (P I : ModelCategory (EnrichedFunctorCategory SSet.{0} C A))
    (hP : IsProjectiveDiagramModel C A P) (hI : IsInjectiveDiagramModel C A I)
    (W : ObjectProperty A)
    (hWP : letI := P; EnrichedChunk.IsChunk SSet.{0} (EnrichedModel.diagramsIn SSet.{0} C W))
    (hWI : letI := I; EnrichedChunk.IsChunk SSet.{0} (EnrichedModel.diagramsIn SSet.{0} C W))
    (S : SSet.{0}) (s : S ⟶ SimplicialNerve (ForgetEnrichment SSet.{0} C)) :
    SSet.categoricalEquivalences (chunkEvaluationMap (hP.bifibrantFor_obj hA hc) W s) ↔
      SSet.categoricalEquivalences (chunkEvaluationMap (hI.bifibrantFor_obj hA hc) W s) := by
  refine categoricalEquivalences_chunkEvaluationMap_projective_iff_injective hA hc hP hI ?_ ?_ s
  · intro x hx
    obtain ⟨Y, p, hY, hcof, hp⟩ :=
      @EnrichedChunk.IsChunk.exists_cofibrantReplacement _ _ _ _ _ _ _ P _ hWP x hx
    exact ⟨Y, hY, hcof, p, hp⟩
  · intro x hx
    obtain ⟨Y, j, hY, hfib, hj⟩ :=
      @EnrichedChunk.IsChunk.exists_fibrantReplacement _ _ _ _ _ _ _ I _ hWI x hx
    exact ⟨Y, hY, hfib, j, hj⟩

end UniversalRefutation

end HigherToposTheory.ChunkInjectiveRefutation
