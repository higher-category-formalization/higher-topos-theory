module

public import HigherToposTheory.Chapter3.EnrichedModel.DiagramClasses
public import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunkEnlargement
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedDiagramCurrying

/-!
# Proposition A.3.4.13: the evaluation map `(A^C)° ⊗ C → A°`

[HTT Proposition A.3.4.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=908),
April 9, 2017, printed p. 890. Let `S` be an excellent model category, `A` a combinatorial
`S`-enriched model category and `C` a small `S`-enriched category, with `A^C` carrying the
projective model structure. The evaluation map `e : (A^C)° ⊗ C → A°` has the following property:
for every small `S`-enriched category `D`, composition with `e` induces a bijection
`Hom_{hCat_S}(D, (A^C)°) → Hom_{hCat_S}(C ⊗ D, A°)` (`bijective_compEvaluation`).

We write the tensor product with `C` as the first factor, `C ⊗ D` (`EnrichedTensor C D`), so that
`e` is `C ⊗ (A^C)° → A°`, `(c, F) ↦ F(c)`.

## Formulation

As in Proposition A.3.4.12 (`Chapter3/EnrichedModel/DiagramClasses`), the large categories
`(A^C)°` and `A°` enter through chunks: `Hom_{hCat_S}(D, (A^C)°)` is `BifibrantHom S hS D (A^C)`
and `Hom_{hCat_S}(C ⊗ D, A°)` is `BifibrantHom S hS (C ⊗ D) A`. For a chunk `U ⊆ A^C` with a small
set of objects we choose a chunk `W ⊆ A` with a small set of objects containing all values of the
diagrams in `U` (Lemma A.3.4.15 for `[0]_S`, `exists_smallChunk`, with Example A.3.4.4,
`isChunk_top`). The evaluation `C ⊗ U° → W°` is `evaluationHom`, the uncurried inclusion
`U° → A^C`. Composition with `e` sends the class of a map `g : D → U°` of `hCat_S` to the class of
`C ⊗ D → C ⊗ U° → W°`. Here `C ⊗ -` is the functor `hoTensorLeft` induced on `hCat_S` by
`tensorLeftCat C`, which preserves weak equivalences (`tensorLeftCat_map_mem`). This is
`compEvaluation`; it does not depend on the choices (`compEvaluationRep_rel`).

## Proof

As in the printed proof, Proposition A.3.4.12 identifies both sides with `π₀ A^{C ⊗ D}`: the
source with `π₀ (A^C)^D` and the target with `π₀ A^{C ⊗ D}`. Currying identifies these two sets
(`uncurryClasses`, from `Chapter3/EnrichedModel/EnrichedDiagramCurrying`). On a representative
`g : D → U°` given by an actual `S`-enriched functor, composition with `e` is the uncurried
diagram (`compEvaluationRep_ofFunctor`, `underlyingDiagram_evaluate`). Such representatives
exist when `D` is cofibrant. A general `D` is reduced to a cofibrant replacement `D' → D`, using
that `C ⊗ D' → C ⊗ D` is again a weak equivalence.

The `S`-enriched model structure on `A^C` used for `(A^C)°` is the projective one; it is a
combinatorial `S`-enriched model category (`diagram_isCombinatorial`, Proposition A.3.3.2 and
Remark A.3.3.4).

The instance arguments on `S` are those under which `Hom_{hCat_S}(-, -)` is stated in
Proposition A.3.4.12; they are consequences of the excellence of `S`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory

universe w u a b

namespace HigherToposTheory.EnrichedModel.EvaluationMap

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] enrichedCategory

open EnrichedChunk DiagramCurrying
open scoped EnrichedChunk

/-! ### Full subcategories -/

section FullSubcategories

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {B : Type a} [Category.{w} B] [EnrichedOrdinaryCategory V B]

variable (V) in
/-- The inclusion of a full subcategory, the identity on mapping objects. -/
def fullSubcategoryInclusion (P : ObjectProperty B) : EnrichedFunctor V P.FullSubcategory B where
  obj X := X.obj
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp X Y Z := by
    change eComp V X.obj Y.obj Z.obj ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V X.obj Y.obj Z.obj
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

/-- An enriched functor with values in a full subcategory, as an enriched functor to it. -/
def corestrict {X : Type b} [EnrichedCategory V X] (F : EnrichedFunctor V X B)
    (P : ObjectProperty B) (hF : ∀ x, P (F.obj x)) : EnrichedFunctor V X P.FullSubcategory where
  obj x := ⟨F.obj x, hF x⟩
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

theorem corestrict_precomp {X Y : Type*} [EnrichedCategory V X] [EnrichedCategory V Y]
    (f : EnrichedFunctor V X Y) (F : EnrichedFunctor V Y B) (Q : ObjectProperty B)
    (hF : ∀ y, Q (F.obj y)) :
    f.comp V (corestrict F Q hF) = corestrict (f.comp V F) Q (fun x ↦ hF (f.obj x)) := rfl

end FullSubcategories

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]

/-! ### The tensor product with `C` on `Cat_S` and on `hCat_S` -/

section Tensor

variable (S) in
/-- The tensor product `C ⊗ D` as an object of `Cat_S`. -/
abbrev tensorObj (C D : EnrichedCat.{w, u, w} S) : EnrichedCat.{w, u, w} S :=
  EnrichedCat.of S (EnrichedTensor C D)

omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S] [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
theorem enrichedFunctor_id_comp_id (C : EnrichedCat.{w, u, w} S) :
    (EnrichedFunctor.id S C).comp S (EnrichedFunctor.id S C) = EnrichedFunctor.id S C :=
  Category.id_comp (𝟙 C)

/-- The functor `C ⊗ -` on `Cat_S`. -/
def tensorLeftCat (C : EnrichedCat.{w, u, w} S) :
    EnrichedCat.{w, u, w} S ⥤ EnrichedCat.{w, u, w} S where
  obj D := tensorObj S C D
  map g := EnrichedTensor.map S (EnrichedFunctor.id S C) g
  map_id _ := EnrichedTensor.map_id S
  map_comp f g := by
    change EnrichedTensor.map S _ (f.comp S g) = (EnrichedTensor.map S _ f).comp S _
    rw [← EnrichedTensor.map_comp, enrichedFunctor_id_comp_id]

omit [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S] [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
theorem tensorLeftCat_map {C D E : EnrichedCat.{w, u, w} S} (g : D ⟶ E) :
    (tensorLeftCat C).map g = EnrichedTensor.map S (EnrichedFunctor.id S C) g := rfl

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)] in
/-- `C ⊗ -` preserves the weak equivalences of Definition A.3.2.1: on mapping objects it is
`C(c, c') ⊗ -`, which preserves weak equivalences, and an isomorphism `e ≅ g(d)` in `hE` gives
the isomorphism `(c, e) ≅ (c, g(d))` in `h(C ⊗ E)` through the slice `{c} ⊗ E → C ⊗ E`. -/
theorem tensorLeftCat_map_mem (C : EnrichedCat.{w, u, w} S) {D E : EnrichedCat.{w, u, w} S}
    (g : D ⟶ E) (hg : enrichedWeakEquivalences S g) :
    enrichedWeakEquivalences S ((tensorLeftCat C).map g) := by
  refine ⟨fun X Y ↦ ?_, ⟨fun Y ↦ ?_⟩⟩
  · change WeakEquivalence (𝟙 _ ⊗ₘ g.map X.2 Y.2)
    rw [id_tensorHom, weakEquivalence_iff]
    exact MorphismProperty.IsMonoidal.whiskerLeft _ _ ((weakEquivalence_iff _).1 (hg.1 _ _))
  · have := hg.2
    let F := EnrichedFunctor.forget (C := TransportEnrichment (homotopyBase S) D)
      (D := TransportEnrichment (homotopyBase S) E) (transport (homotopyBase S) g)
    let y : EnrichedTensor C E :=
      ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase S) (tensorObj S C E)) Y
    let e := ForgetEnrichment.of (localizedBase S) (C := TransportEnrichment (homotopyBase S) E) y.2
    let inr : E ⟶ tensorObj S C E := EnrichedTensor.inr S y.1
    let G := EnrichedFunctor.forget (C := TransportEnrichment (homotopyBase S) E)
      (D := TransportEnrichment (homotopyBase S) (tensorObj S C E)) (transport (homotopyBase S) inr)
    exact ⟨ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase S) (tensorObj S C D))
      (⟨y.1, ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase S) D)
        (F.objPreimage e)⟩ : EnrichedTensor C D),
      ⟨G.mapIso (F.objObjPreimageIso e)⟩⟩

variable (hS : IsExcellentModelCategory S)

/-- The localization functor `Cat_S ⥤ hCat_S` for the model structure of A.3.2.4. -/
abbrev hoFunctor : EnrichedCat.{w, u, w} S ⥤ (letI := hS.enrichedModel; HoEnrichedCat S) :=
  letI := hS.enrichedModel
  toHoEnrichedCat S

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S] in
theorem tensorLeftCat_inverts (C : EnrichedCat.{w, u, w} S) :
    letI := hS.enrichedModel
    (weakEquivalences (EnrichedCat.{w, u, w} S)).IsInvertedBy
      (tensorLeftCat C ⋙ hoFunctor hS) := by
  let := hS.enrichedModel
  intro X Y f hf
  apply Localization.inverts (toHoEnrichedCat S) (weakEquivalences _)
  rw [hS.enrichedModel_weakEquivalences] at hf ⊢
  exact tensorLeftCat_map_mem C f hf

/-- The functor `C ⊗ -` on `hCat_S`. -/
def hoTensorLeft (C : EnrichedCat.{w, u, w} S) :
    (letI := hS.enrichedModel; HoEnrichedCat S) ⥤ (letI := hS.enrichedModel; HoEnrichedCat S) :=
  letI := hS.enrichedModel
  Localization.lift (tensorLeftCat C ⋙ hoFunctor hS) (tensorLeftCat_inverts hS C)
    (toHoEnrichedCat S)

/-- `C ⊗ -` on `hCat_S` is induced by `C ⊗ -` on `Cat_S`. -/
def hoTensorLeftIso (C : EnrichedCat.{w, u, w} S) :
    hoFunctor hS ⋙ hoTensorLeft hS C ≅ tensorLeftCat C ⋙ hoFunctor hS :=
  letI := hS.enrichedModel
  Localization.fac (tensorLeftCat C ⋙ hoFunctor hS) (tensorLeftCat_inverts hS C)
    (toHoEnrichedCat S)

variable {hS}

/-- `C ⊗ -` on maps `D → E` of `hCat_S`, with the actual tensor products as source and target. -/
def tensorLeftHom {C D E : EnrichedCat.{w, u, w} S}
    (f : (hoFunctor hS).obj D ⟶ (hoFunctor hS).obj E) :
    (hoFunctor hS).obj (tensorObj S C D) ⟶ (hoFunctor hS).obj (tensorObj S C E) :=
  (hoTensorLeftIso hS C).inv.app D ≫ (hoTensorLeft hS C).map f ≫ (hoTensorLeftIso hS C).hom.app E

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S] in
theorem tensorLeftHom_comp {C D E F : EnrichedCat.{w, u, w} S}
    (f : (hoFunctor hS).obj D ⟶ (hoFunctor hS).obj E)
    (g : (hoFunctor hS).obj E ⟶ (hoFunctor hS).obj F) :
    tensorLeftHom (C := C) (f ≫ g) = tensorLeftHom f ≫ tensorLeftHom g := by
  simp [tensorLeftHom]

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S] in
theorem tensorLeftHom_map {C D E : EnrichedCat.{w, u, w} S} (f : D ⟶ E) :
    tensorLeftHom (C := C) ((hoFunctor hS).map f) =
      (hoFunctor hS).map ((tensorLeftCat C).map f) := by
  let e := hoTensorLeftIso hS C
  change e.inv.app D ≫ (hoFunctor hS ⋙ hoTensorLeft hS C).map f ≫ e.hom.app E = _
  rw [← e.inv.naturality_assoc f, e.inv_hom_id_app, Category.comp_id]
  rfl

end Tensor

/-! ### The diagram categories -/

section Diagrams

variable (hS : IsExcellentModelCategory S) [MonoidalClosed S]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

omit [HasLimitsOfSize.{w, w} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S] in
include hS in
/-- **HTT Lemma A.3.4.15** for the unit category, in the form used here: every small family of
objects of a combinatorial `S`-enriched model category lies in a chunk with a small set of
objects. -/
theorem exists_chunk (hA : IsCombinatorialModelCategory.{w} A)
    (hAe : IsEnrichedModelCategory S A) (ι : Type w) (X : ι → A) :
    ∃ U : ObjectProperty A, Small.{w} U.FullSubcategory ∧ (∀ i, U (X i)) ∧ IsChunk S U := by
  obtain ⟨V, hUV, hVs, hV, -⟩ := exists_smallChunk (isChunk_top hS hA hAe) (ObjectProperty.ofObj X)
  exact ⟨V, inferInstance, fun i ↦ hUV _ (ObjectProperty.ofObj_apply X i), hV⟩

variable (C : EnrichedCat.{w, u, w} S) [P : ModelCategory (EnrichedFunctorCategory S C A)]

omit [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S] in
include hS in
/-- The values of a fibrant-cofibrant object of `A^C` (projective model structure) are
fibrant-cofibrant. -/
theorem bifibrant_values (hAe : IsEnrichedModelCategory S A)
    (hA : IsCombinatorialModelCategory.{w} A) (hP : IsProjectiveModel S C A)
    (F : EnrichedFunctorCategory S C A) (hc : IsCofibrant F) (hf : IsFibrant F) (x : C) :
    IsCofibrant (F.toEnrichedFunctor.obj x) ∧ IsFibrant (F.toEnrichedFunctor.obj x) := by
  obtain ⟨T⟩ := hAe.tensored
  obtain ⟨R⟩ := hAe.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hAe.tensor T)
  have := hA.isLocallyPresentable
  obtain ⟨I, hIs, hI⟩ := hA.exists_generatingCofibrations
  have hIr : I.rlp = trivialFibrations A := by
    rw [← rlp_weakSaturation.{w}, ← hI, cofibrations_rlp]
  have hcof : cofibrations (EnrichedFunctorCategory S C A) ≤
      EnrichedFunctorCategory.injectiveCofibrations := by
    rw [hP.cofibrations_eq]
    exact (enrichedDiagramCofibrationGeneration T R hS.allCofibrant hT _ hP.cofibrations_eq
      I hIr).2.1
  exact ⟨isCofibrant_values R hcof F x, isFibrant_values T hP.fibrations_eq.le F x⟩

omit [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
include hS in
/-- `A^C` with the projective model structure is a combinatorial `S`-enriched model category
(Proposition A.3.3.2 and Remark A.3.3.4). -/
theorem diagram_isCombinatorial (hA : IsCombinatorialModelCategory.{w} A)
    (hAe : IsEnrichedModelCategory S A) (hP : IsProjectiveModel S C A) :
    IsCombinatorialModelCategory.{w} (EnrichedFunctorCategory S C A) ∧
      IsEnrichedModelCategory S (EnrichedFunctorCategory S C A) := by
  have hPf := hP.fibrations_eq
  have hPw := hP.weakEquivalences_eq
  obtain ⟨T⟩ := hAe.tensored
  obtain ⟨R⟩ := hAe.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hAe.tensor T)
  have := hA.isLocallyPresentable
  obtain ⟨I, K, _, _, -, -, hI, hK⟩ := hA.exists_generators
  obtain ⟨P', -, -, -, -, -, hD, ⟨-, hw, hf, hcg, htg, he⟩, -⟩ :=
    exists_compatibleEnrichedDiagramModelStructures (C := C) T R hS.allCofibrant hT I K hI hK
  have hM : P' = P := modelCategory_eq_of_fibrations_weakEquivalences (hf.trans hPf.symm)
    (hw.trans hPw.symm)
  subst hM
  exact ⟨⟨hD, ⟨_, inferInstance, hcg⟩, ⟨_, inferInstance, htg⟩⟩, he⟩

omit [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
omit P in
include hS in
/-- A combinatorial `S`-enriched model category `B` admits the projective model structure on
`B^D` for every small `S`-enriched category `D` (Proposition A.3.3.2). -/
theorem exists_projectiveModel {B : Type b} [Category.{w} B] [EnrichedOrdinaryCategory S B]
    [ModelCategory B] (hB : IsCombinatorialModelCategory.{w} B) (hBe : IsEnrichedModelCategory S B)
    (D : EnrichedCat.{w, u, w} S) :
    ∃ M : ModelCategory (EnrichedFunctorCategory S D B), letI := M; IsProjectiveModel S D B := by
  obtain ⟨T⟩ := hBe.tensored
  obtain ⟨R⟩ := hBe.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hBe.tensor T)
  have := hB.isLocallyPresentable
  obtain ⟨I, K, _, _, -, -, hI, hK⟩ := hB.exists_generators
  obtain ⟨M, -, -, -, -, -, -, ⟨hc, hw, hf, -, -, -⟩, -⟩ :=
    exists_compatibleEnrichedDiagramModelStructures (C := D) T R hS.allCofibrant hT I K hI hK
  exact ⟨M, hc, hw, hf⟩

end Diagrams

/-! ### The evaluation `C ⊗ U° → W°` -/

section Evaluation

variable [MonoidalClosed S] {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A]
  [ModelCategory A] {C : EnrichedCat.{w, u, w} S} [ModelCategory (EnrichedFunctorCategory S C A)]

local notation "AC" => EnrichedFunctorCategory S C A

/-- The evaluation `C ⊗ U° → W°`, `(c, F) ↦ F(c)`, as an `S`-enriched functor, for a full
subcategory `U ⊆ A^C` and a full subcategory `W ⊆ A` containing the values of the
fibrant-cofibrant diagrams in `U`: the uncurried inclusion `U° → A^C`. -/
def evaluate (U : ObjectProperty AC) (W : ObjectProperty A)
    (hUW : ∀ (F : (bifibrantPart U).FullSubcategory) (x : C),
      bifibrantPart W (F.obj.toEnrichedFunctor.obj x)) :
    EnrichedFunctor S (EnrichedTensor C (bifibrantPart U).FullSubcategory)
      (bifibrantPart W).FullSubcategory :=
  corestrict (uncurry (fullSubcategoryInclusion S (bifibrantPart U))) (bifibrantPart W)
    (fun X ↦ hUW X.2 X.1)

/-- The evaluation `e : C ⊗ U° → W°` as a morphism of `Cat_S`. -/
def evaluationHom (U : ObjectProperty AC) [Small.{w} U.FullSubcategory]
    (W : ObjectProperty A) [Small.{w} W.FullSubcategory]
    (hUW : ∀ (F : (bifibrantPart U).FullSubcategory) (x : C),
      bifibrantPart W (F.obj.toEnrichedFunctor.obj x)) :
    tensorObj S C (smallModel S (bifibrantPart U).FullSubcategory) ⟶
      smallModel S (bifibrantPart W).FullSubcategory :=
  shrinkTarget ((EnrichedTensor.map S (EnrichedFunctor.id S C) (toOriginal S _)).comp S
    (evaluate U W hUW))

omit [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S] [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S] in
theorem tensorMap_shrinkTarget_toOriginal {D : EnrichedCat.{w, u, w} S} {B : Type b}
    [EnrichedCategory S B] [Small.{w} B] (g : EnrichedFunctor S D B) :
    ((tensorLeftCat C).map (shrinkTarget g)).comp S
        (EnrichedTensor.map S (EnrichedFunctor.id S C) (toOriginal S B)) =
      EnrichedTensor.map S (EnrichedFunctor.id S C) g := by
  rw [tensorLeftCat_map, ← EnrichedTensor.map_comp, enrichedFunctor_id_comp_id,
    shrinkTarget_toOriginal]

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
/-- On an actual `S`-enriched functor `g : D → U°`, the composite `C ⊗ D → C ⊗ U° → W°` is the
uncurried family `g`. -/
theorem map_shrinkTarget_comp_evaluationHom {D : EnrichedCat.{w, u, w} S}
    (U : ObjectProperty AC) [Small.{w} U.FullSubcategory]
    (W : ObjectProperty A) [Small.{w} W.FullSubcategory]
    (hUW : ∀ (F : (bifibrantPart U).FullSubcategory) (x : C),
      bifibrantPart W (F.obj.toEnrichedFunctor.obj x))
    (g : EnrichedFunctor S D (bifibrantPart U).FullSubcategory) :
    (tensorLeftCat C).map (shrinkTarget g) ≫ evaluationHom U W hUW =
      shrinkTarget (corestrict (uncurry (g.comp S (fullSubcategoryInclusion S _)))
        (bifibrantPart W) (fun X ↦ hUW (g.obj X.2) X.1)) := by
  rw [evaluationHom, comp_shrinkTarget, ← enrichedFunctor_comp_assoc,
    tensorMap_shrinkTarget_toOriginal, evaluate, corestrict_precomp]
  simp only [uncurry_precomp]

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
/-- The evaluations are compatible with enlarging the chunks. -/
theorem evaluationHom_naturality {U U' : ObjectProperty AC} [Small.{w} U.FullSubcategory]
    [Small.{w} U'.FullSubcategory] {W W' : ObjectProperty A} [Small.{w} W.FullSubcategory]
    [Small.{w} W'.FullSubcategory] (hU : U ≤ U') (hW : W ≤ W')
    (hUW : ∀ (F : (bifibrantPart U).FullSubcategory) (x : C),
      bifibrantPart W (F.obj.toEnrichedFunctor.obj x))
    (hUW' : ∀ (F : (bifibrantPart U').FullSubcategory) (x : C),
      bifibrantPart W' (F.obj.toEnrichedFunctor.obj x)) :
    evaluationHom U W hUW ≫ smallMap (bifibrantInclusion S hW) =
      (tensorLeftCat C).map (smallMap (bifibrantInclusion S hU)) ≫ evaluationHom U' W' hUW' := by
  have hm : EnrichedTensor.map S (EnrichedFunctor.id S C)
      ((toOriginal S (bifibrantPart U).FullSubcategory).comp S (bifibrantInclusion S hU)) =
      (EnrichedTensor.map S (EnrichedFunctor.id S C) (toOriginal S _)).comp S
        (EnrichedTensor.map S (EnrichedFunctor.id S C) (bifibrantInclusion S hU)) := by
    rw [← EnrichedTensor.map_comp, enrichedFunctor_id_comp_id]
  rw [evaluationHom, evaluationHom, shrinkTarget_comp_smallMap, comp_shrinkTarget,
    ← enrichedFunctor_comp_assoc, tensorLeftCat_map, ← EnrichedTensor.map_comp,
    enrichedFunctor_id_comp_id, smallMap_toOriginal, hm,
    enrichedFunctor_comp_assoc, enrichedFunctor_comp_assoc]
  congr 2
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun X Y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  change uncurryMap _ X Y ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ uncurryMap _ _ _
  rw [Category.comp_id, id_tensorHom_id, Category.id_comp]

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
/-- The diagram on `C ⊗ D` given by evaluating a family `g : D → U°` is the uncurried
diagram of `g`. -/
theorem underlyingDiagram_evaluate {D : EnrichedCat.{w, u, w} S}
    (U : ObjectProperty AC) (W : ObjectProperty A)
    (hUW : ∀ (F : (bifibrantPart U).FullSubcategory) (x : C),
      bifibrantPart W (F.obj.toEnrichedFunctor.obj x))
    (g : EnrichedFunctor S D (bifibrantPart U).FullSubcategory) :
    underlyingDiagram S (corestrict (uncurry (g.comp S (fullSubcategoryInclusion S _)))
        (bifibrantPart W) (fun X ↦ hUW (g.obj X.2) X.1)) =
      uncurryFunctor.obj (underlyingDiagram S g) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun X Y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  change uncurryMap (g.comp S (fullSubcategoryInclusion S _)) X Y =
    uncurryMap (underlyingDiagram S g).toEnrichedFunctor X Y
  rw [uncurryMap, uncurryMap, EnrichedFunctor.comp_map]
  erw [Category.comp_id]
  rfl

end Evaluation

/-! ### Composition with the evaluation -/

section Composition

variable (hS : IsExcellentModelCategory S) [MonoidalClosed S]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
  (C : EnrichedCat.{w, u, w} S) [P : ModelCategory (EnrichedFunctorCategory S C A)]
  (hP : IsProjectiveModel S C A)

local notation "AC" => EnrichedFunctorCategory S C A

omit [HasLimitsOfSize.{w, w} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S] in
omit P in
include hS hA hAe in
/-- A chunk of `A` with a small set of objects containing every value of every diagram of a
small full subcategory `U ⊆ A^C` (Lemma A.3.4.15). -/
theorem exists_evaluationChunk (U : ObjectProperty AC) [Small.{w} U.FullSubcategory] :
    ∃ W : ObjectProperty A, Small.{w} W.FullSubcategory ∧ IsChunk S W ∧
      ∀ F : AC, U F → ∀ x : C, W (F.toEnrichedFunctor.obj x) := by
  obtain ⟨W, hWs, hWX, hW⟩ := exists_chunk hS hA hAe (Shrink.{w} U.FullSubcategory × C)
    (fun i ↦ ((equivShrink _).symm i.1).obj.toEnrichedFunctor.obj i.2)
  refine ⟨W, hWs, hW, fun F hF x ↦ ?_⟩
  simpa using hWX (equivShrink _ ⟨F, hF⟩, x)

/-- The chosen chunk of `A` receiving the evaluation of `U`. -/
def evaluationChunk (U : ObjectProperty AC) [Small.{w} U.FullSubcategory] : ObjectProperty A :=
  (exists_evaluationChunk hS hA hAe C U).choose

instance (U : ObjectProperty AC) [Small.{w} U.FullSubcategory] :
    Small.{w} (evaluationChunk hS hA hAe C U).FullSubcategory :=
  (exists_evaluationChunk hS hA hAe C U).choose_spec.1

omit P in
omit [HasLimitsOfSize.{w, w} S] [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S] in
theorem isChunk_evaluationChunk (U : ObjectProperty AC) [Small.{w} U.FullSubcategory] :
    IsChunk S (evaluationChunk hS hA hAe C U) :=
  (exists_evaluationChunk hS hA hAe C U).choose_spec.2.1

include hP in
omit [HasLimitsOfSize.{w, w} S] [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S] in
theorem evaluationChunk_values (U : ObjectProperty AC) [Small.{w} U.FullSubcategory]
    (F : (bifibrantPart U).FullSubcategory) (x : C) :
    bifibrantPart (evaluationChunk hS hA hAe C U) (F.obj.toEnrichedFunctor.obj x) :=
  ⟨(exists_evaluationChunk hS hA hAe C U).choose_spec.2.2 F.obj F.property.1 x,
    bifibrant_values hS C hAe hA hP F.obj F.property.2.1 F.property.2.2 x⟩

/-- Composition with the evaluation `e`, on representatives: a map `g : D → U°` of `hCat_S`
goes to `C ⊗ D → C ⊗ U° → W°`, where `W` is the chosen chunk `evaluationChunk`. -/
def compEvaluationRep {D : EnrichedCat.{w, u, w} S} (x : ChunkHom S hS D AC) :
    ChunkHom S hS (tensorObj S C D) A :=
  ⟨evaluationChunk hS hA hAe C x.U, isChunk_evaluationChunk hS hA hAe C x.U,
    tensorLeftHom x.hom ≫
      (hoFunctor hS).map (evaluationHom x.U _ (evaluationChunk_values hS hA hAe C hP x.U))⟩

/-- Composition with `e` respects the identifications defining `Hom_{hCat_S}(D, (A^C)°)`. -/
theorem compEvaluationRep_rel {D : EnrichedCat.{w, u, w} S} {x y : ChunkHom S hS D AC}
    (h : x.Rel y) :
    (compEvaluationRep hS hA hAe C hP x).Rel (compEvaluationRep hS hA hAe C hP y) := by
  obtain ⟨W', hW's, hx, hy, -, he⟩ := h
  let Wx := evaluationChunk hS hA hAe C x.U
  let Wy := evaluationChunk hS hA hAe C y.U
  let Wz := evaluationChunk hS hA hAe C W'
  obtain ⟨V, hVs, hVX, hV⟩ := exists_chunk hS hA hAe
    (Shrink.{w} Wx.FullSubcategory ⊕ Shrink.{w} Wy.FullSubcategory ⊕ Shrink.{w} Wz.FullSubcategory)
    (Sum.elim (fun i ↦ ((equivShrink _).symm i).obj)
      (Sum.elim (fun i ↦ ((equivShrink _).symm i).obj) (fun i ↦ ((equivShrink _).symm i).obj)))
  have hxV : Wx ≤ V := fun X hX ↦ by simpa using hVX (Sum.inl (equivShrink _ ⟨X, hX⟩))
  have hyV : Wy ≤ V := fun X hX ↦ by simpa using hVX (Sum.inr (Sum.inl (equivShrink _ ⟨X, hX⟩)))
  have hzV : Wz ≤ V := fun X hX ↦ by simpa using hVX (Sum.inr (Sum.inr (equivShrink _ ⟨X, hX⟩)))
  have hzv (F : (bifibrantPart W').FullSubcategory) (c : C) :
      bifibrantPart V (F.obj.toEnrichedFunctor.obj c) :=
    have h := evaluationChunk_values hS hA hAe C hP W' F c
    ⟨hzV _ h.1, h.2⟩
  refine ⟨V, hVs, hxV, hyV, hV, ?_⟩
  have key (z : ChunkHom S hS D AC) (hz : z.U ≤ W')
      (hzW : evaluationChunk hS hA hAe C z.U ≤ V) :
      (compEvaluationRep hS hA hAe C hP z).hom ≫
          (hoFunctor hS).map (smallMap (bifibrantInclusion S hzW)) =
        tensorLeftHom (z.hom ≫ (hoFunctor hS).map (smallMap (bifibrantInclusion S hz))) ≫
          (hoFunctor hS).map (evaluationHom W' V hzv) := by
    change (tensorLeftHom z.hom ≫ (hoFunctor hS).map _) ≫ _ = _
    rw [Category.assoc, ← (hoFunctor hS).map_comp, evaluationHom_naturality hz hzW _ hzv,
      (hoFunctor hS).map_comp, tensorLeftHom_comp, tensorLeftHom_map, Category.assoc]
  rw [key x hx hxV, key y hy hyV, he]

/-- **Composition with the evaluation map** `e : C ⊗ (A^C)° → A°`:
`Hom_{hCat_S}(D, (A^C)°) → Hom_{hCat_S}(C ⊗ D, A°)`. -/
def compEvaluation (D : EnrichedCat.{w, u, w} S) :
    BifibrantHom S hS D AC → BifibrantHom S hS (tensorObj S C D) A :=
  Quot.lift (fun x ↦ Quot.mk _ (compEvaluationRep hS hA hAe C hP x))
    (fun _ _ h ↦ Quot.sound (compEvaluationRep_rel hS hA hAe C hP h))

/-- On the class of an actual `S`-enriched functor `g : D → U°`, composition with `e` is the
class of the evaluation `C ⊗ D → W°` of the family `g`. -/
theorem compEvaluationRep_ofFunctor {D : EnrichedCat.{w, u, w} S} (U : ObjectProperty AC)
    [Small.{w} U.FullSubcategory] (hU : IsChunk S U)
    (g : EnrichedFunctor S D (bifibrantPart U).FullSubcategory) :
    compEvaluationRep hS hA hAe C hP (ChunkHom.ofFunctor hS U hU g) =
      ChunkHom.ofFunctor hS (evaluationChunk hS hA hAe C U) (isChunk_evaluationChunk hS hA hAe C U)
        (corestrict (uncurry (g.comp S (fullSubcategoryInclusion S _))) (bifibrantPart _)
          (fun X ↦ evaluationChunk_values hS hA hAe C hP U (g.obj X.2) X.1)) := by
  change ChunkHom.mk (evaluationChunk hS hA hAe C U) (isChunk_evaluationChunk hS hA hAe C U)
      (tensorLeftHom ((hoFunctor hS).map (shrinkTarget g)) ≫
        (hoFunctor hS).map (evaluationHom U _ (evaluationChunk_values hS hA hAe C hP U))) =
    ChunkHom.mk _ _ ((hoFunctor hS).map (shrinkTarget _))
  rw [tensorLeftHom_map, ← (hoFunctor hS).map_comp, map_shrinkTarget_comp_evaluationHom]

/-- Precomposition with a map `D' → D` of `hCat_S` on `Hom_{hCat_S}(-, B°)`. -/
def BifibrantHom.precomp {B : Type b} [Category.{w} B] [EnrichedOrdinaryCategory S B]
    [ModelCategory B] {D D' : EnrichedCat.{w, u, w} S}
    (f : (hoFunctor hS).obj D' ⟶ (hoFunctor hS).obj D) :
    BifibrantHom S hS D B → BifibrantHom S hS D' B :=
  Quot.lift (fun x ↦ Quot.mk _ ⟨x.U, x.isChunk, f ≫ x.hom⟩)
    (fun x y ⟨W, hW, hx, hy, hWc, he⟩ ↦ Quot.sound ⟨W, hW, hx, hy, hWc, by
      change (f ≫ x.hom) ≫ _ = (f ≫ y.hom) ≫ _
      rw [Category.assoc, Category.assoc, he]⟩)

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
theorem BifibrantHom.precomp_precomp {B : Type b} [Category.{w} B]
    [EnrichedOrdinaryCategory S B] [ModelCategory B] {D D' D'' : EnrichedCat.{w, u, w} S}
    (f : (hoFunctor hS).obj D'' ⟶ (hoFunctor hS).obj D')
    (g : (hoFunctor hS).obj D' ⟶ (hoFunctor hS).obj D) (z : BifibrantHom S hS D B) :
    precomp hS f (precomp hS g z) = precomp hS (f ≫ g) z := by
  induction z using Quot.ind with | mk x => ?_
  obtain ⟨U, hU, hom⟩ := x
  exact congrArg (Quot.mk _) (congrArg (ChunkHom.mk U hU) (Category.assoc _ _ _).symm)

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
theorem BifibrantHom.precomp_id {B : Type b} [Category.{w} B]
    [EnrichedOrdinaryCategory S B] [ModelCategory B] {D : EnrichedCat.{w, u, w} S}
    (z : BifibrantHom S hS D B) : precomp hS (𝟙 _) z = z := by
  induction z using Quot.ind with | mk x => ?_
  obtain ⟨U, hU, hom⟩ := x
  exact congrArg (Quot.mk _) (congrArg (ChunkHom.mk U hU) (Category.id_comp _))

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
/-- Precomposition with an isomorphism of `hCat_S` is bijective. -/
theorem BifibrantHom.precomp_bijective {B : Type b} [Category.{w} B]
    [EnrichedOrdinaryCategory S B] [ModelCategory B] {D D' : EnrichedCat.{w, u, w} S}
    (f : (hoFunctor hS).obj D' ⟶ (hoFunctor hS).obj D) [IsIso f] :
    Function.Bijective (precomp (B := B) hS f) :=
  Function.bijective_iff_has_inverse.2 ⟨precomp hS (inv f),
    fun z ↦ by rw [precomp_precomp, IsIso.inv_hom_id, precomp_id],
    fun z ↦ by rw [precomp_precomp, IsIso.hom_inv_id, precomp_id]⟩

/-- Composition with `e` commutes with precomposition along `p : D' → D` and `C ⊗ p`. -/
theorem compEvaluation_precomp {D D' : EnrichedCat.{w, u, w} S} (p : D' ⟶ D)
    (z : BifibrantHom S hS D AC) :
    compEvaluation hS hA hAe C hP D' (BifibrantHom.precomp hS ((hoFunctor hS).map p) z) =
      BifibrantHom.precomp hS ((hoFunctor hS).map ((tensorLeftCat C).map p))
        (compEvaluation hS hA hAe C hP D z) := by
  induction z using Quot.ind with | mk x => ?_
  obtain ⟨U, hU, hom⟩ := x
  refine congrArg (Quot.mk _) (congrArg (ChunkHom.mk _ _) ?_)
  change tensorLeftHom ((hoFunctor hS).map p ≫ hom) ≫ _ = _ ≫ tensorLeftHom hom ≫ _
  rw [tensorLeftHom_comp, tensorLeftHom_map, Category.assoc]

end Composition

/-! ### Currying on weak equivalence classes -/

section Currying

variable [MonoidalClosed S]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  {C : EnrichedCat.{w, u, w} S} [ModelCategory (EnrichedFunctorCategory S C A)]
  (hP : IsProjectiveModel S C A) {D : EnrichedCat.{w, u, w} S}
  [ModelCategory (EnrichedFunctorCategory S D (EnrichedFunctorCategory S C A))]
  (hPD : IsProjectiveModel S D (EnrichedFunctorCategory S C A))
  [ModelCategory (EnrichedFunctorCategory S (tensorObj S C D) A)]
  (hPCD : IsProjectiveModel S (tensorObj S C D) A)

/-- A functor preserving weak equivalences preserves isomorphism in the homotopy categories. -/
theorem nonempty_iso_map_of_weakEquivalences {X Y : Type*} [Category* X] [Category* Y]
    [ModelCategory X] [ModelCategory Y] (F : X ⥤ Y)
    (hF : ∀ ⦃a b : X⦄ (f : a ⟶ b), weakEquivalences X f → weakEquivalences Y (F.map f))
    {a b : X} (e : Nonempty ((weakEquivalences X).Q.obj a ≅ (weakEquivalences X).Q.obj b)) :
    Nonempty ((weakEquivalences Y).Q.obj (F.obj a) ≅ (weakEquivalences Y).Q.obj (F.obj b)) := by
  obtain ⟨e⟩ := e
  have hinv : (weakEquivalences X).IsInvertedBy (F ⋙ (weakEquivalences Y).Q) :=
    fun _ _ f hf ↦ Localization.inverts (weakEquivalences Y).Q (weakEquivalences Y) _ (hF f hf)
  let G := Localization.lift (F ⋙ (weakEquivalences Y).Q) hinv (weakEquivalences X).Q
  let i := Localization.fac (F ⋙ (weakEquivalences Y).Q) hinv (weakEquivalences X).Q
  exact ⟨(i.app a).symm ≪≫ G.mapIso e ≪≫ i.app b⟩

include hP hPD hPCD

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
theorem uncurry_weakEquivalences
    {F G : EnrichedFunctorCategory S D (EnrichedFunctorCategory S C A)}
    (f : F ⟶ G) (hf : weakEquivalences _ f) :
    weakEquivalences (EnrichedFunctorCategory S (tensorObj S C D) A) (uncurryFunctor.map f) := by
  rw [hPD.weakEquivalences_eq] at hf
  rw [hPCD.weakEquivalences_eq]
  intro q
  change weakEquivalences A (component (uncurryFunctor.map f) q)
  rw [component_uncurryFunctor_map]
  have h := hf q.2
  rw [hP.weakEquivalences_eq] at h
  exact h q.1

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
theorem curry_weakEquivalences {F G : EnrichedFunctorCategory S (tensorObj S C D) A}
    (f : F ⟶ G) (hf : weakEquivalences _ f) :
    weakEquivalences (EnrichedFunctorCategory S D (EnrichedFunctorCategory S C A))
      (curryFunctor.map f) := by
  rw [hPCD.weakEquivalences_eq] at hf
  rw [hPD.weakEquivalences_eq]
  intro d
  rw [hP.weakEquivalences_eq]
  intro x
  rw [component_component_curryFunctor_map]
  exact hf ⟨x, d⟩

/-- Currying identifies `π₀ (A^C)^D` with `π₀ A^{C ⊗ D}`. -/
def uncurryClasses : DiagramClasses S D (EnrichedFunctorCategory S C A) ≃
    DiagramClasses S (tensorObj S C D) A where
  toFun := Quotient.map uncurryFunctor.obj (fun _ _ h ↦
    nonempty_iso_map_of_weakEquivalences _ (fun _ _ f hf ↦
      uncurry_weakEquivalences hP hPD hPCD f hf) h)
  invFun := Quotient.map curryFunctor.obj (fun _ _ h ↦
    nonempty_iso_map_of_weakEquivalences _ (fun _ _ f hf ↦
      curry_weakEquivalences hP hPD hPCD f hf) h)
  left_inv z := by
    induction z using Quotient.ind with | _ F => ?_
    exact congrArg (Quotient.mk _) (curryFunctor_obj_uncurryFunctor_obj F)
  right_inv z := by
    induction z using Quotient.ind with | _ F => ?_
    exact congrArg (Quotient.mk _) (uncurryFunctor_obj_curryFunctor_obj F)

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
theorem uncurryClasses_mk
    (F : EnrichedFunctorCategory S D (EnrichedFunctorCategory S C A)) :
    uncurryClasses hP hPD hPCD (Quotient.mk _ F) = Quotient.mk _ (uncurryFunctor.obj F) :=
  rfl

end Currying

/-! ### Proposition A.3.4.13 -/

section Proposition

variable (hS : IsExcellentModelCategory S) [MonoidalClosed S]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
  (C : EnrichedCat.{w, u, w} S) [P : ModelCategory (EnrichedFunctorCategory S C A)]
  (hP : IsProjectiveModel S C A)

/-- **HTT Proposition A.3.4.13** for a cofibrant `D`: composition with `e` is the bijection
`Hom_{hCat_S}(D, (A^C)°) ≃ π₀ (A^C)^D ≃ π₀ A^{C ⊗ D} ≃ Hom_{hCat_S}(C ⊗ D, A°)`
given by Proposition A.3.4.12 and currying. -/
theorem compEvaluation_eq_of_isCofibrant (D : EnrichedCat.{w, u, w} S)
    [ModelCategory (EnrichedFunctorCategory S D (EnrichedFunctorCategory S C A))]
    (hPD : IsProjectiveModel S D (EnrichedFunctorCategory S C A))
    [ModelCategory (EnrichedFunctorCategory S (tensorObj S C D) A)]
    (hPCD : IsProjectiveModel S (tensorObj S C D) A)
    (hD : letI := hS.enrichedModel; IsCofibrant D) :
    ∃ (φD : DiagramClasses S D (EnrichedFunctorCategory S C A) ≃
        BifibrantHom S hS D (EnrichedFunctorCategory S C A))
      (φCD : DiagramClasses S (tensorObj S C D) A ≃ BifibrantHom S hS (tensorObj S C D) A),
      compEvaluation hS hA hAe C hP D = φCD ∘ uncurryClasses hP hPD hPCD ∘ φD.symm := by
  obtain ⟨hA', hAe'⟩ := diagram_isCombinatorial hS C hA hAe hP
  obtain ⟨φD, hφD⟩ := exists_diagramClasses_equiv hS hA' hAe' D hPD
  obtain ⟨φCD, hφCD⟩ := exists_diagramClasses_equiv hS hA hAe (tensorObj S C D) hPCD
  refine ⟨φD, φCD, funext fun z ↦ ?_⟩
  induction z using Quot.ind with | mk x => ?_
  obtain ⟨U, hU, hom⟩ := x
  obtain ⟨g, rfl⟩ := exists_shrinkTarget_eq hS hAe' U D hD hom
  have e₁ : φD.symm (Quot.mk _ (ChunkHom.ofFunctor hS U hU g)) =
      Quotient.mk _ (underlyingDiagram S g) :=
    φD.symm_apply_eq.2 (hφD U hU g).symm
  change Quot.mk _ (compEvaluationRep hS hA hAe C hP (ChunkHom.ofFunctor hS U hU g)) =
    φCD (uncurryClasses hP hPD hPCD (φD.symm (Quot.mk _ (ChunkHom.ofFunctor hS U hU g))))
  rw [e₁, uncurryClasses_mk, ← underlyingDiagram_evaluate U (evaluationChunk hS hA hAe C U)
    (evaluationChunk_values hS hA hAe C hP U) g, hφCD, compEvaluationRep_ofFunctor]

/-- **HTT Proposition A.3.4.13.** Let `S` be an excellent model category, `A` a combinatorial
`S`-enriched model category and `C` a small `S`-enriched category, with `A^C` carrying the
projective model structure. For every small `S`-enriched category `D`, composition with the
evaluation map `e : C ⊗ (A^C)° → A°` induces a bijection
`Hom_{hCat_S}(D, (A^C)°) → Hom_{hCat_S}(C ⊗ D, A°)`. -/
theorem bijective_compEvaluation (D : EnrichedCat.{w, u, w} S) :
    Function.Bijective (compEvaluation hS hA hAe C hP D) := by
  let := hS.enrichedModel
  obtain ⟨hA', hAe'⟩ := diagram_isCombinatorial hS C hA hAe hP
  let D' := CofibrantObject.HoCat.resolutionObj D
  let p := CofibrantObject.HoCat.pResolutionObj D
  have hp : weakEquivalences _ p := (weakEquivalence_iff _).1 inferInstance
  have hp' : weakEquivalences _ ((tensorLeftCat C).map p) := by
    rw [hS.enrichedModel_weakEquivalences] at hp ⊢
    exact tensorLeftCat_map_mem C p hp
  obtain ⟨PD, hPD⟩ := exists_projectiveModel hS hA' hAe' D'
  obtain ⟨PCD, hPCD⟩ := exists_projectiveModel hS hA hAe (tensorObj S C D')
  obtain ⟨φD, φCD, h⟩ := compEvaluation_eq_of_isCofibrant hS hA hAe C hP D' hPD hPCD
    (inferInstance : IsCofibrant D')
  have h' : Function.Bijective (compEvaluation hS hA hAe C hP D') := by
    rw [h]
    exact (φCD.bijective.comp (uncurryClasses hP hPD hPCD).bijective).comp φD.symm.bijective
  have : IsIso ((hoFunctor hS).map p) := Localization.inverts (toHoEnrichedCat S) _ _ hp
  have : IsIso ((hoFunctor hS).map ((tensorLeftCat C).map p)) :=
    Localization.inverts (toHoEnrichedCat S) _ _ hp'
  have hcomm : BifibrantHom.precomp hS ((hoFunctor hS).map ((tensorLeftCat C).map p)) ∘
      compEvaluation hS hA hAe C hP D = compEvaluation hS hA hAe C hP D' ∘
        BifibrantHom.precomp hS ((hoFunctor hS).map p) :=
    funext fun z ↦ (compEvaluation_precomp hS hA hAe C hP p z).symm
  have hb := h'.comp (BifibrantHom.precomp_bijective (B := EnrichedFunctorCategory S C A) hS
    ((hoFunctor hS).map p))
  rw [← hcomm] at hb
  exact (Function.Bijective.of_comp_iff' (BifibrantHom.precomp_bijective hS _) _).1 hb

end Proposition

end

end HigherToposTheory.EnrichedModel.EvaluationMap
