module

public import HigherToposTheory.Chapter3.EnrichedModel.TensorLocalizationProof
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramChunkExistence

/-!
# The evaluation `C ⊗ (U^C)° → U°` for a small chunk and a cofibrant `C`

[HTT Corollary A.3.4.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=908), April 9,
2017, printed p. 890, in the case used by
[HTT Proposition A.3.6.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=921), printed
pp. 903–905.

Corollary A.3.4.14 is refuted as printed (Hub issue 3400): its counterexample has a
non-cofibrant index `C`. The proof of Proposition A.3.6.16 needs it only for a cofibrant `C` and
a small `C`-chunk `U`, and this case holds.

**Statement (`bijective_compChunkEvaluation`).** Let `S` be an excellent model category, `A` a
combinatorial `S`-enriched model category, `C` a small cofibrant `S`-enriched category, with the
projective model structure on `A^C`, and `U` a small `C`-chunk of `A`. Then for every small
`S`-enriched category `D`, composition with the evaluation `e : C ⊗ (U^C)° → U°` induces a
bijection `Hom_{hCat_S}(D, (U^C)°) → Hom_{hCat_S}(C ⊗ D, U°)`.

Here `(U^C)°` is the full subcategory of `A^C` on the fibrant-cofibrant diagrams with values in
`U` (`bifibrantPart (diagramsIn S C U)`), and the tensor product is written with `C` first, as in
Proposition A.3.4.13 (`Chapter3/EnrichedModel/EvaluationClasses`).

## Proof

The proof is the one in Hub issue 3400 (comment of December 25, 2026).

1. Injectivity. Composing with the inclusions `(U^C)° ⊂ (A^C)°` and `U° ⊂ A°` compares the map
   with the bijection of Proposition A.3.4.13 (`mk_compChunkEvaluation`). These inclusions are
   injective on `Hom_{hCat_S}` by Corollary A.3.4.11 (1) (`chunkHom_hom_injective`).
2. Surjectivity, for a cofibrant `D` (the general case follows by cofibrant replacement). By
   Proposition A.3.4.13 a map `C ⊗ D → U°` comes from an actual `S`-enriched functor
   `g : D → (A^C)°`. Its values are diagrams with values in the essential image of `U`.
   By Corollary A.3.4.11 (2) (`exists_comp_bifibrantInclusion_eq`) it suffices that each value of
   `g` is weakly equivalent to an object of `(U^C)°`.
3. That is the statement (†) (`exists_bifibrant_diagramsIn_iso`): a fibrant-cofibrant diagram
   `F` whose values are weakly equivalent to objects of `U` is weakly equivalent to an object of
   `(U^C)°`. Lemma A.3.4.15 gives a small `C`-chunk `U' ⊇ U` containing the values of `F`.
   Corollary A.3.4.11 (2) for `U° ⊂ U'°` factors `[F]` through `U°`. Because `C` is cofibrant
   and `U°` is fibrant in `Cat_S`, the factorization is an actual `S`-enriched functor
   `f : C → U°`. Lemma A.3.4.10 in `U'` makes `f` weakly equivalent to `F` in `A^C`, and `U^C`
   being a chunk of `A^C` gives a bifibrant replacement of `f` inside `U^C`.

The cofibrancy of `C` is used only in step 3, where the counterexample of Hub issue 3400 fails.

The simplicial case of this statement is also on main, in a different form, as the combination
of `StrictSimplicialDiagrams.presentedLocalizedEvaluation_bijective_of_indexRepresentatives` and
`StrictSimplicialDiagrams.hasChunkRepresentativesAfterReplacement_of_isCofibrant`
(`Chapter4/StrictEnrichedChunkIndexDescent`). Those use the Bergner model structure of
`Chapter4` and are left unchanged; the proof here uses only the general results of Section A.3.4.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)

universe w u a b

namespace HigherToposTheory.EnrichedModel.EvaluationMap

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] enrichedCategory

open EnrichedChunk DiagramCurrying
open scoped EnrichedChunk

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

/-! ### Inclusions of bifibrant parts -/

section Inclusion

variable {S : Type u} [Category.{w} S] [MonoidalCategory S]
  {B : Type b} [Category.{w} B] [EnrichedOrdinaryCategory S B] [ModelCategory B]

theorem bifibrantInclusion_refl (U : ObjectProperty B) :
    bifibrantInclusion S (le_refl U) = EnrichedFunctor.id S _ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    change 𝟙 _ ≫ eqToHom rfl = 𝟙 _
    simp)

theorem smallMap_bifibrantInclusion_refl (U : ObjectProperty B)
    [Small.{w} (bifibrantPart U).FullSubcategory] :
    smallMap (bifibrantInclusion S (le_refl U)) = 𝟙 _ := by
  rw [bifibrantInclusion_refl, smallMap_id]

end Inclusion

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]

/-! ### Corollary A.3.4.11 (1) for the inclusion of a chunk into `A°` -/

section Injective

variable (hS : IsExcellentModelCategory S) {B : Type b} [Category.{w} B]
  [EnrichedOrdinaryCategory S B] [ModelCategory B]
  (hB : IsCombinatorialModelCategory.{w} B) (hBe : IsEnrichedModelCategory S B)

include hB hBe in
/-- **HTT Corollary A.3.4.11 (1)** for the inclusion `U° ⊂ B°`: two maps `X → U°` of `hCat_S`
which give the same map `X → B°` are equal. -/
theorem chunkHom_hom_injective {X : EnrichedCat.{w, u, w} S} (U : ObjectProperty B)
    [Small.{w} U.FullSubcategory] (hU : IsChunk S U)
    {γ γ' : (hoFunctor hS).obj X ⟶
      (hoFunctor hS).obj (smallModel S (bifibrantPart U).FullSubcategory)}
    (h : (Quot.mk _ (ChunkHom.mk U hU γ) : BifibrantHom S hS X B) =
      Quot.mk _ (ChunkHom.mk U hU γ')) : γ = γ' := by
  let := hS.enrichedModel
  obtain ⟨W, _, hx, hy, -, he⟩ := chunkHom_rel_of_eq hS hB hBe h
  exact (fullyFaithful_classes hS (smallMap (bifibrantInclusion S hx))
    (fun x y ↦ smallMap_bifibrantInclusion_map_weakEquivalence hx x y) X).1 he

end Injective

/-! ### The evaluation on a chunk -/

section Evaluation

variable (hS : IsExcellentModelCategory S)
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
  (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C A)]
  (hP : IsProjectiveModel S C A)

local notation "AC" => EnrichedFunctorCategory S C A

omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [ModelCategory A] in
/-- The diagrams `C → A` with values in a small full subcategory `U` form a small set. -/
instance small_diagramsIn (U : ObjectProperty A) [Small.{w} U.FullSubcategory] :
    Small.{w} (diagramsIn S C U).FullSubcategory := by
  have : Small.{w} {F : AC // ∀ x, U (F.toEnrichedFunctor.obj x)} :=
    StrictSimplicialDiagrams.smallStrictDiagramsWithValues U
  exact small_of_injective (f := fun F : (diagramsIn S C U).FullSubcategory ↦
      (⟨F.obj, F.property⟩ : {F : AC // ∀ x, U (F.toEnrichedFunctor.obj x)}))
    (fun _ _ h ↦ ObjectProperty.FullSubcategory.ext (congrArg Subtype.val h))

include hS hA hAe hP in
omit [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S] in
/-- The values of an object of `(U^C)°` are objects of `U°`. -/
theorem diagramsIn_values (U : ObjectProperty A)
    (F : (bifibrantPart (diagramsIn S C U)).FullSubcategory) (x : C) :
    bifibrantPart U (F.obj.toEnrichedFunctor.obj x) :=
  ⟨F.property.1 x, bifibrant_values hS C hAe hA hP F.obj F.property.2.1 F.property.2.2 x⟩

/-- The evaluation `e : C ⊗ (U^C)° → U°`, `(c, F) ↦ F(c)`, for a small full subcategory
`U ⊆ A`. -/
def chunkEvaluation (U : ObjectProperty A) [Small.{w} U.FullSubcategory] :
    tensorObj S C (smallModel S (bifibrantPart (diagramsIn S C U)).FullSubcategory) ⟶
      smallModel S (bifibrantPart U).FullSubcategory :=
  evaluationHom (diagramsIn S C U) U (diagramsIn_values hS hA hAe C hP U)

/-- Composition with the evaluation `e : C ⊗ (U^C)° → U°`:
`Hom_{hCat_S}(D, (U^C)°) → Hom_{hCat_S}(C ⊗ D, U°)`, `φ ↦ e ∘ (C ⊗ φ)`. -/
def compChunkEvaluation (U : ObjectProperty A) [Small.{w} U.FullSubcategory]
    (D : EnrichedCat.{w, u, w} S)
    (φ : (hoFunctor hS).obj D ⟶
      (hoFunctor hS).obj (smallModel S (bifibrantPart (diagramsIn S C U)).FullSubcategory)) :
    (hoFunctor hS).obj (tensorObj S C D) ⟶
      (hoFunctor hS).obj (smallModel S (bifibrantPart U).FullSubcategory) :=
  tensorLeftHom φ ≫ (hoFunctor hS).map (chunkEvaluation hS hA hAe C hP U)

omit [HasLimitsOfSize.{0, 0} S] in
/-- Composition with `e` is compatible with precomposition. -/
theorem compChunkEvaluation_precomp (U : ObjectProperty A) [Small.{w} U.FullSubcategory]
    {D D' : EnrichedCat.{w, u, w} S} (p : D' ⟶ D)
    (φ : (hoFunctor hS).obj D ⟶
      (hoFunctor hS).obj (smallModel S (bifibrantPart (diagramsIn S C U)).FullSubcategory)) :
    compChunkEvaluation hS hA hAe C hP U D' ((hoFunctor hS).map p ≫ φ) =
      (hoFunctor hS).map ((tensorLeftCat C).map p) ≫ compChunkEvaluation hS hA hAe C hP U D φ := by
  rw [compChunkEvaluation, compChunkEvaluation, tensorLeftHom_comp, tensorLeftHom_map,
    Category.assoc]

omit [HasLimitsOfSize.{0, 0} S] in
/-- On an actual `S`-enriched functor `g : D → (U^C)°`, composition with `e` is the class of the
uncurried family. -/
theorem compChunkEvaluation_map_shrinkTarget (U : ObjectProperty A) [Small.{w} U.FullSubcategory]
    {D : EnrichedCat.{w, u, w} S}
    (g : EnrichedFunctor S D (bifibrantPart (diagramsIn S C U)).FullSubcategory) :
    compChunkEvaluation hS hA hAe C hP U D ((hoFunctor hS).map (shrinkTarget g)) =
      (hoFunctor hS).map (shrinkTarget (corestrict (uncurry (g.comp S
        (fullSubcategoryInclusion S _))) (bifibrantPart U)
          (fun X ↦ diagramsIn_values hS hA hAe C hP U (g.obj X.2) X.1))) := by
  rw [compChunkEvaluation, tensorLeftHom_map, ← Functor.map_comp, chunkEvaluation,
    map_shrinkTarget_comp_evaluationHom]

/-- Composition with `e` on `(U^C)°` agrees with composition with the evaluation
`C ⊗ (A^C)° → A°` of Proposition A.3.4.13, after including `(U^C)°` in `(A^C)°` and `U°` in
`A°`. -/
theorem mk_compChunkEvaluation (U : ObjectProperty A) [Small.{w} U.FullSubcategory]
    (hU : IsDiagramChunk S C U) (D : EnrichedCat.{w, u, w} S)
    (φ : (hoFunctor hS).obj D ⟶
      (hoFunctor hS).obj (smallModel S (bifibrantPart (diagramsIn S C U)).FullSubcategory)) :
    (Quot.mk _ (ChunkHom.mk U hU.1 (compChunkEvaluation hS hA hAe C hP U D φ)) :
        BifibrantHom S hS (tensorObj S C D) A) =
      compEvaluation hS hA hAe C hP D (Quot.mk _ (ChunkHom.mk (diagramsIn S C U) hU.2 φ)) := by
  let := hS.enrichedModel
  let P := diagramsIn S C U
  let E := evaluationChunk hS hA hAe C P
  obtain ⟨W, hWs, hWX, hW⟩ := exists_chunk hS hA hAe
    (Shrink.{w} U.FullSubcategory ⊕ Shrink.{w} E.FullSubcategory)
    (Sum.elim (fun i ↦ ((equivShrink _).symm i).obj) (fun i ↦ ((equivShrink _).symm i).obj))
  have hUW : U ≤ W := fun X hX ↦ by simpa using hWX (Sum.inl (equivShrink _ ⟨X, hX⟩))
  have hEW : E ≤ W := fun X hX ↦ by simpa using hWX (Sum.inr (equivShrink _ ⟨X, hX⟩))
  have hPW (F : (bifibrantPart P).FullSubcategory) (x : C) :
      bifibrantPart W (F.obj.toEnrichedFunctor.obj x) :=
    have h := diagramsIn_values hS hA hAe C hP U F x
    ⟨hUW _ h.1, h.2⟩
  refine Quot.sound ⟨W, hWs, hUW, hEW, hW, ?_⟩
  change (tensorLeftHom φ ≫ (hoFunctor hS).map (chunkEvaluation hS hA hAe C hP U)) ≫ _ =
    (tensorLeftHom φ ≫ (hoFunctor hS).map (evaluationHom P E
      (evaluationChunk_values hS hA hAe C hP P))) ≫ _
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, chunkEvaluation,
    evaluationHom_naturality (le_refl P) hUW _ hPW,
    evaluationHom_naturality (le_refl P) hEW _ hPW]

end Evaluation

/-! ### Statement (†) -/

section Dagger

variable (hS : IsExcellentModelCategory S)
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
  (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C A)]
  (hP : IsProjectiveModel S C A)

local notation "AC" => EnrichedFunctorCategory S C A

include hS hA hAe hP in
/-- **Statement (†).** Let `C` be cofibrant and `U` a small `C`-chunk. A fibrant-cofibrant
diagram `F : C → A` whose values are all weakly equivalent to objects of `U` is weakly equivalent
to a fibrant-cofibrant diagram with values in `U`. -/
theorem exists_bifibrant_diagramsIn_iso (hC : letI := hS.enrichedModel; IsCofibrant C)
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsDiagramChunk S C U)
    (F : AC) (hFc : IsCofibrant F) (hFf : IsFibrant F)
    (hF : ∀ x, ∃ Y, U Y ∧ Nonempty ((Q[A]).obj (F.toEnrichedFunctor.obj x) ≅ (Q[A]).obj Y)) :
    ∃ G : AC, bifibrantPart (diagramsIn S C U) G ∧ Nonempty ((Q[AC]).obj F ≅ (Q[AC]).obj G) := by
  let := hS.enrichedModel
  -- Lemma A.3.4.15: a small `C`-chunk `U'` containing `U` and the values of `F`.
  obtain ⟨U', hU's, hU'X, hU', -⟩ := diagramChunkEnlargement hS A hA hAe C hC hP
    (Shrink.{w} U.FullSubcategory ⊕ C)
    (Sum.elim (fun i ↦ ((equivShrink _).symm i).obj) (fun x ↦ F.toEnrichedFunctor.obj x))
  have hUU' : U ≤ U' := fun X hX ↦ by simpa using hU'X (Sum.inl (equivShrink _ ⟨X, hX⟩))
  let F' : EnrichedFunctor S C (bifibrantPart U').FullSubcategory :=
    { obj x := ⟨F.toEnrichedFunctor.obj x, hU'X (Sum.inr x),
        bifibrant_values hS C hAe hA hP F hFc hFf x⟩
      map := F.toEnrichedFunctor.map
      map_id := F.toEnrichedFunctor.map_id
      map_comp := F.toEnrichedFunctor.map_comp }
  -- Corollary A.3.4.11 (2) for `U° ⊂ U'°`.
  obtain ⟨φ, hφ⟩ := exists_comp_bifibrantInclusion_eq hS hAe C hU.1 hUU' F' hF
  -- `C` is cofibrant and `U°` is fibrant: `φ` is an actual enriched functor.
  obtain ⟨f, rfl⟩ := exists_shrinkTarget_eq hS hAe U C hC φ
  rw [← Functor.map_comp, shrinkTarget_comp_smallMap] at hφ
  -- Lemma A.3.4.10 in `U'`.
  obtain ⟨e⟩ := diagram_iso_of_localized_eq hS hAe C hP hC U' hU'.1 _ _ hφ
  rw [underlyingDiagram_comp_bifibrantInclusion] at e
  -- A bifibrant replacement of `f` in the chunk `U^C`.
  obtain ⟨T⟩ := hAe.tensored
  obtain ⟨R⟩ := hAe.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hAe.tensor T)
  have := hA.isLocallyPresentable
  obtain ⟨I, hIs, hI⟩ := hA.exists_generatingCofibrations
  have hIr : I.rlp = trivialFibrations A := by
    rw [← rlp_weakSaturation.{w}, ← hI, cofibrations_rlp]
  have hf : diagramsIn S C U (underlyingDiagram S f) := fun x ↦ (f.obj x).property.1
  obtain ⟨Y, p, hY, hYc, hp⟩ := hU.2.exists_cofibrantReplacement _ hf
  obtain ⟨Z, j, hZ, hZf, hj⟩ := hU.2.exists_fibrantReplacement Y hY
  have : Cofibration j := (cofibration_iff _).2 hj.1
  have : IsCofibrant Z := isCofibrant_of_cofibration j
  refine ⟨Z, ⟨hZ, inferInstance, hZf⟩, ⟨?_⟩⟩
  have eF : underlyingDiagram S F' = F := rfl
  exact (eqToIso (congrArg (Q[AC]).obj eF)).symm ≪≫ e.symm ≪≫
    (Localization.isoOfHom (Q[AC]) (weakEquivalences _) p hp.2).symm ≪≫
      Localization.isoOfHom (Q[AC]) (weakEquivalences _) j hj.2

end Dagger

/-! ### Values of a map into `U°` -/

section Values

variable {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

omit [SymmetricCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S] [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)] [MonoidalClosed S] in
/-- An isomorphism in the homotopy category of the small model of `U°` gives an isomorphism of
the original objects in `hA`. -/
theorem nonempty_iso_of_enrichedHo_iso (M : EnrichedModelTensors S A) [IsCofibrant (𝟙_ S)]
    {U : ObjectProperty A} [Small.{w} (bifibrantPart U).FullSubcategory]
    {x y : smallModel S (bifibrantPart U).FullSubcategory}
    (e : (ForgetEnrichment.of _
        (C := TransportEnrichment (homotopyBase S) (smallModel S (bifibrantPart U).FullSubcategory))
        x : enrichedHo (smallModel S (bifibrantPart U).FullSubcategory)) ≅
      ForgetEnrichment.of _ y) :
    Nonempty ((Q[A]).obj (originalObject S _ x).obj ≅ (Q[A]).obj (originalObject S _ y).obj) := by
  let Ub := (bifibrantPart U).FullSubcategory
  let K := (enrichedFunctorTransport (homotopyBase S) (toOriginal S Ub)).forget
  exact nonempty_localizedIso_of_iso M (K.mapIso e)

end Values

/-! ### The bijection -/

section Bijection

variable (hS : IsExcellentModelCategory S)
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
  (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C A)]
  (hP : IsProjectiveModel S C A)

local notation "AC" => EnrichedFunctorCategory S C A

/-- Composition with `e : C ⊗ (U^C)° → U°` is injective, for every small `C`-chunk `U` and
every small `D` (the cofibrancy of `C` is not needed). -/
theorem compChunkEvaluation_injective (U : ObjectProperty A) [Small.{w} U.FullSubcategory]
    (hU : IsDiagramChunk S C U) (D : EnrichedCat.{w, u, w} S) :
    Function.Injective (compChunkEvaluation hS hA hAe C hP U D) := by
  obtain ⟨hA', hAe'⟩ := diagram_isCombinatorial hS C hA hAe hP
  intro φ ψ h
  have h' := congrArg (fun γ ↦ (Quot.mk _ (ChunkHom.mk U hU.1 γ) :
    BifibrantHom S hS (tensorObj S C D) A)) h
  simp only [mk_compChunkEvaluation hS hA hAe C hP U hU D] at h'
  exact chunkHom_hom_injective hS hA' hAe' (diagramsIn S C U) hU.2
    ((bijective_compEvaluation hS hA hAe C hP D).1 h')

/-- Composition with `e : C ⊗ (U^C)° → U°` is surjective on maps out of `C ⊗ D` for a cofibrant
`D`, when `C` is cofibrant and `U` is a small `C`-chunk. -/
theorem compChunkEvaluation_surjective_of_isCofibrant
    (hC : letI := hS.enrichedModel; IsCofibrant C)
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsDiagramChunk S C U)
    (D : EnrichedCat.{w, u, w} S) (hD : letI := hS.enrichedModel; IsCofibrant D) :
    Function.Surjective (compChunkEvaluation hS hA hAe C hP U D) := by
  let := hS.enrichedModel
  have hW := hS.enrichedModel_weakEquivalences
  have : IsCofibrant (𝟙_ S) := hS.allCofibrant _
  obtain ⟨hA', hAe'⟩ := diagram_isCombinatorial hS C hA hAe hP
  let P := diagramsIn S C U
  intro γ
  -- Proposition A.3.4.13 gives a map `D → (A^C)°`, an actual enriched functor `g : D → V°`.
  obtain ⟨z, hz⟩ := (bijective_compEvaluation hS hA hAe C hP D).2
    (Quot.mk _ (ChunkHom.mk U hU.1 γ))
  induction z using Quot.ind with | mk x => ?_
  obtain ⟨V, hV, hom⟩ := x
  obtain ⟨g, rfl⟩ := exists_shrinkTarget_eq hS hAe' V D hD hom
  change compEvaluation hS hA hAe C hP D (Quot.mk _ (ChunkHom.ofFunctor hS V hV g)) = _ at hz
  have hz' := hz
  change Quot.mk _ (compEvaluationRep hS hA hAe C hP (ChunkHom.ofFunctor hS V hV g)) = _ at hz'
  rw [compEvaluationRep_ofFunctor] at hz'
  obtain ⟨Z, hZs, hEZ, hUZ, hZ, he⟩ := chunkHom_rel_of_eq hS hA hAe hz'
  change (hoFunctor hS).map (shrinkTarget _) ≫ _ = _ at he
  rw [← Functor.map_comp, shrinkTarget_comp_smallMap] at he
  -- The values of `g` are diagrams with values in the essential image of `U`.
  have hval (d : D) (c : C) : ∃ Y, U Y ∧ Nonempty ((Q[A]).obj
      ((g.obj d).obj.toEnrichedFunctor.obj c) ≅ (Q[A]).obj Y) := by
    let G : EnrichedFunctor S (tensorObj S C D) (bifibrantPart Z).FullSubcategory :=
      (corestrict (uncurry (g.comp S (fullSubcategoryInclusion S _))) (bifibrantPart _)
      (fun X ↦ evaluationChunk_values hS hA hAe C hP V (g.obj X.2) X.1)).comp S
        (bifibrantInclusion S hEZ)
    have hess := ((fullyFaithful_classes hS (smallMap (bifibrantInclusion S hUZ))
      (fun x y ↦ smallMap_bifibrantInclusion_map_weakEquivalence hUZ x y)
      (tensorObj S C D)).2 _).1 ⟨γ, he.symm⟩
    let xo : enrichedHo (tensorObj S C D) :=
      ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase S) (tensorObj S C D))
        (⟨c, d⟩ : EnrichedTensor C D)
    obtain ⟨e₁⟩ := inducedHoFunctor_map hW (shrinkTarget G)
    obtain ⟨y, ⟨e₂⟩⟩ := hess _ ⟨xo, ⟨Iso.refl _⟩⟩
    obtain ⟨e₃⟩ := nonempty_iso_of_enrichedHo_iso (hAe.modelTensors hAe.tensored.some)
      (e₂ ≪≫ e₁.app xo)
    have h₁ : (originalObject S _ ((shrinkTarget G).obj ⟨c, d⟩)).obj =
        (g.obj d).obj.toEnrichedFunctor.obj c :=
      congrArg ObjectProperty.FullSubcategory.obj ((equivShrink _).symm_apply_apply _)
    have h₂ : (originalObject S _ ((smallMap (bifibrantInclusion S hUZ)).obj
        (ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase S) _) y))).obj =
        (originalObject S _ (ForgetEnrichment.to _
          (C := TransportEnrichment (homotopyBase S) _) y)).obj :=
      congrArg ObjectProperty.FullSubcategory.obj ((equivShrink _).symm_apply_apply _)
    refine ⟨_, (originalObject S _ (ForgetEnrichment.to _
      (C := TransportEnrichment (homotopyBase S) _) y)).property.1, ⟨?_⟩⟩
    exact eqToIso (congrArg (Q[A]).obj h₁.symm) ≪≫ e₃.symm ≪≫ eqToIso (congrArg (Q[A]).obj h₂)
  -- A chunk `W` of `A^C` containing `V` and `U^C`.
  obtain ⟨W, hWs, hWX, hWc⟩ := exists_chunk hS hA' hAe'
    (Shrink.{w} V.FullSubcategory ⊕ Shrink.{w} P.FullSubcategory)
    (Sum.elim (fun i ↦ ((equivShrink _).symm i).obj) (fun i ↦ ((equivShrink _).symm i).obj))
  have hVW : V ≤ W := fun X hX ↦ by simpa using hWX (Sum.inl (equivShrink _ ⟨X, hX⟩))
  have hPW : P ≤ W := fun X hX ↦ by simpa using hWX (Sum.inr (equivShrink _ ⟨X, hX⟩))
  -- Statement (†) and Corollary A.3.4.11 (2) for `(U^C)° ⊂ W°`.
  obtain ⟨φ, hφ⟩ := exists_comp_bifibrantInclusion_eq hS hAe' D hU.2 hPW
    (g.comp S (bifibrantInclusion S hVW)) (fun d ↦ by
      obtain ⟨G, hG, eG⟩ := exists_bifibrant_diagramsIn_iso hS hA hAe C hP hC U hU
        (g.obj d).obj (g.obj d).property.2.1 (g.obj d).property.2.2 (hval d)
      exact ⟨G, hG.1, eG⟩)
  refine ⟨φ, chunkHom_hom_injective hS hA hAe U hU.1 ?_⟩
  rw [mk_compChunkEvaluation hS hA hAe C hP U hU D, ← hz]
  refine congrArg _ (Quot.sound ⟨W, hWs, hPW, hVW, hWc, ?_⟩)
  change φ ≫ _ = (hoFunctor hS).map (shrinkTarget g) ≫ _
  rw [hφ, ← Functor.map_comp, shrinkTarget_comp_smallMap]

/-- **Statement (★)** (HTT Corollary A.3.4.14 for a cofibrant index and a small chunk). Let `S`
be an excellent model category, `A` a combinatorial `S`-enriched model category, `C` a small
cofibrant `S`-enriched category, with the projective model structure on `A^C`, and `U` a small
`C`-chunk of `A`. For every small `S`-enriched category `D`, composition with the evaluation
`e : C ⊗ (U^C)° → U°` induces a bijection `Hom_{hCat_S}(D, (U^C)°) → Hom_{hCat_S}(C ⊗ D, U°)`. -/
theorem bijective_compChunkEvaluation (hC : letI := hS.enrichedModel; IsCofibrant C)
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsDiagramChunk S C U)
    (D : EnrichedCat.{w, u, w} S) :
    Function.Bijective (compChunkEvaluation hS hA hAe C hP U D) := by
  let := hS.enrichedModel
  refine ⟨compChunkEvaluation_injective hS hA hAe C hP U hU D, fun γ ↦ ?_⟩
  -- Reduce to a cofibrant replacement `p : D' → D`.
  let D' := CofibrantObject.HoCat.resolutionObj D
  let p := CofibrantObject.HoCat.pResolutionObj D
  have hp : weakEquivalences _ p := (weakEquivalence_iff _).1 inferInstance
  have hp' : weakEquivalences _ ((tensorLeftCat C).map p) := by
    rw [hS.enrichedModel_weakEquivalences] at hp ⊢
    exact tensorLeftCat_map_mem C p hp
  have : IsIso ((hoFunctor hS).map p) := Localization.inverts (toHoEnrichedCat S) _ _ hp
  have : IsIso ((hoFunctor hS).map ((tensorLeftCat C).map p)) :=
    Localization.inverts (toHoEnrichedCat S) _ _ hp'
  obtain ⟨φ', hφ'⟩ := compChunkEvaluation_surjective_of_isCofibrant hS hA hAe C hP hC U hU D'
    (inferInstance : IsCofibrant D') ((hoFunctor hS).map ((tensorLeftCat C).map p) ≫ γ)
  refine ⟨inv ((hoFunctor hS).map p) ≫ φ', (cancel_epi
    ((hoFunctor hS).map ((tensorLeftCat C).map p))).1 ?_⟩
  rw [← compChunkEvaluation_precomp, IsIso.hom_inv_id_assoc, hφ']

end Bijection

end

end HigherToposTheory.EnrichedModel.EvaluationMap
