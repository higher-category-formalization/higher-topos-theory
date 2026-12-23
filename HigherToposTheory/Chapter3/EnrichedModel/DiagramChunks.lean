module

public import HigherToposTheory.Chapter3.EnrichedModel.ChunkPathCategory
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
public import HigherToposTheory.Chapter1.EnrichedDiagramCofibrationGeneration

/-!
# Chunks of diagram categories and homotopy classes of maps to `U°`

[HTT Definition A.3.4.9 and Lemma A.3.4.10]
(https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=906), April 9, 2017, printed
pp. 888–889.

A full subcategory `U` of a combinatorial `S`-enriched model category `A` is a
`C`-chunk if it is a chunk of `A` and the diagrams `C → A` with values in `U` form a
chunk of `A^C` with its projective model structure. For a cofibrant `C`, two maps
`f, f' : C → U°` have the same class in the homotopy category `hCat_S` exactly when they
are weakly equivalent as objects of `A^C`.

The printed proof uses two results that are not formalized here. They enter as named
hypotheses, each stating the printed result (or a part of it):

* `PathObjectTheorem`: HTT Theorem A.3.4.8, that `π, π' : P(U) → U°` and `τ : U° → P(U)`
  make `P(U)` a path object for `U°` in `Cat_S` (for chunks with a small set of objects).
* `LocallyFibrantIsFibrant`: the "if" direction of HTT Theorem A.3.2.24 (1), that a
  locally fibrant `S`-enriched category is fibrant in `Cat_S`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory.EnrichedFunctorCategory

universe w u a

namespace HigherToposTheory.EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Pointwise properties of the projective model structure -/

section Pointwise

variable {S : Type u} [Category.{w} S] [MonoidalCategory S]
  {C : Type w} [EnrichedCategory S C] {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A]
  [ModelCategory A] [ModelCategory (EnrichedFunctorCategory S C A)]

local notation "D" => EnrichedFunctorCategory S C A

/-- A fibrant diagram in a model structure with componentwise fibrations has fibrant
values. -/
theorem isFibrant_values (T : EnrichedTensors S A)
    (hfib : fibrations D ≤ EnrichedFunctorCategory.projectiveFibrations)
    (F : D) [IsFibrant F] (x : C) : IsFibrant (F.toEnrichedFunctor.obj x) := by
  let E := evaluation (V := S) (A := A) x
  let : E.IsRightAdjoint := (T.freeEvaluationAdjunction x).isRightAdjoint
  have ht := IsTerminal.isTerminalObj E (⊤_ D) terminalIsTerminal
  rw [isFibrant_iff_of_isTerminal (E.map (terminal.from F)) ht]
  exact (fibration_iff _).2 (hfib _ ((fibration_iff _).1 inferInstance) x)

/-- A diagram with fibrant values is fibrant in the projective model structure. -/
theorem isFibrant_of_values (T : EnrichedTensors S A)
    (hfib : fibrations D = EnrichedFunctorCategory.projectiveFibrations)
    (F : D) (hF : ∀ x : C, IsFibrant (F.toEnrichedFunctor.obj x)) : IsFibrant F := by
  apply (fibration_iff _).2
  rw [hfib]
  intro x
  let E := evaluation (V := S) (A := A) x
  let : E.IsRightAdjoint := (T.freeEvaluationAdjunction x).isRightAdjoint
  have ht := IsTerminal.isTerminalObj E (⊤_ D) terminalIsTerminal
  exact (fibration_iff _).1 ((isFibrant_iff_of_isTerminal (E.map (terminal.from F)) ht).1 (hF x))

/-- A cofibrant diagram in a model structure whose cofibrations are componentwise has
cofibrant values. -/
theorem isCofibrant_values [BraidedCategory S] (R : EnrichedCotensors S A)
    (hcof : cofibrations D ≤ EnrichedFunctorCategory.injectiveCofibrations) (P : D)
    [IsCofibrant P] (x : C) :
    IsCofibrant (P.toEnrichedFunctor.obj x) := by
  let (X : A) : ((eHomFunctor S A).flip.obj X).IsRightAdjoint :=
    (R.cotensorParameterAdjunction X).isRightAdjoint
  let := evaluation_preservesColimitsOfShape (J := Discrete PEmpty.{1}) (V := S) (A := A) x
  let E := evaluation (V := S) (A := A) x
  have hi := IsInitial.isInitialObj E (⊥_ D) initialIsInitial
  rw [isCofibrant_iff_of_isInitial (E.map (initial.to P)) hi]
  exact (cofibration_iff _).2 (hcof _ ((cofibration_iff _).1 inferInstance) x)

/-- A fibration to a product of two diagrams indexed by `Fin 2` is, at every object, a
fibration to the binary product of the values. -/
theorem fibration_prod_lift_component (T : EnrichedTensors S A)
    (hfib : fibrations D ≤ EnrichedFunctorCategory.projectiveFibrations) {M : D}
    (f : Fin 2 → D) (g : ∀ i, M ⟶ f i)
    (h : fibrations D (Pi.lift g)) (x : C) :
    Fibration (prod.lift (component (g 0) x) (component (g 1) x)) := by
  let E := evaluation (V := S) (A := A) x
  let : E.IsRightAdjoint := (T.freeEvaluationAdjunction x).isRightAdjoint
  apply fibration_prod_lift_of_pi (fun i ↦ E.obj (f i)) (fun i ↦ component (g i) x)
  have e : Pi.lift (fun i ↦ component (g i) x) = E.map (Pi.lift g) ≫ piComparison E f := by
    rw [map_lift_piComparison]
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ (hfib _ h x) (MorphismProperty.of_isIso _ _)

end Pointwise

/-! ### Enriched functors to `U°` and to `P(U)` as diagrams -/

section Spans

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [HasPullbacks S] [HasBinaryProducts S]
  {C : Type w} [EnrichedCategory S C] {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A]
  [ModelCategory A] {U : ObjectProperty A}

local notation "D" => EnrichedFunctorCategory S C A

variable (S) in
/-- An enriched functor to `U°`, as an object of `A^C`. -/
def underlyingDiagram (F : EnrichedFunctor S C (bifibrantPart U).FullSubcategory) : D :=
  EnrichedFunctorCategory.of
    { obj x := (F.obj x).obj
      map := F.map
      map_id := F.map_id
      map_comp := F.map_comp }

/-- The apexes of an enriched functor to `P(U)`, as an object of `A^C`. -/
def apexDiagram (H : EnrichedFunctor S C (ChunkPaths S U)) : D :=
  EnrichedFunctorCategory.of
    { obj x := (H.obj x).val.apex
      map x y := H.map x y ≫ ChunkSpan.apexMap S _ _
      map_id x := by rw [← Category.assoc, H.map_id]; exact ChunkPaths.eId_apexMap _
      map_comp x y z := by
        rw [← Category.assoc, H.map_comp, Category.assoc, ChunkPaths.eComp_apexMap,
          ← tensorHom_comp_tensorHom_assoc] }

/-- The left legs of an enriched functor to `P(U)`, as a map of diagrams. -/
def diagramLeft (H : EnrichedFunctor S C (ChunkPaths S U)) :
    apexDiagram H ⟶ underlyingDiagram S (H.comp S (pathLeft S U)) :=
  homOfOrdinaryComponents (fun x ↦ (H.obj x).val.l) (fun x y ↦
    (Category.assoc _ _ _).trans ((congrArg (fun t ↦ H.map x y ≫ t)
      (ChunkSpan.comm_left (V := S) (H.obj x).val (H.obj y).val)).trans
        (Category.assoc _ _ _).symm))

/-- The right legs of an enriched functor to `P(U)`, as a map of diagrams. -/
def diagramRight (H : EnrichedFunctor S C (ChunkPaths S U)) :
    apexDiagram H ⟶ underlyingDiagram S (H.comp S (pathRight S U)) :=
  homOfOrdinaryComponents (fun x ↦ (H.obj x).val.r) (fun x y ↦
    (Category.assoc _ _ _).trans ((congrArg (fun t ↦ H.map x y ≫ t)
      (ChunkSpan.comm_right (V := S) (H.obj x).val (H.obj y).val)).trans
        (Category.assoc _ _ _).symm))

variable (S) in
/-- A span `F ← M → G` of diagrams which is pointwise an object of `P(U)` is an enriched
functor to `P(U)`. -/
def spanFunctor (F G : EnrichedFunctor S C (bifibrantPart U).FullSubcategory) (M : D)
    (l : M ⟶ underlyingDiagram S F) (r : M ⟶ underlyingDiagram S G)
    (h : ∀ x, ChunkSpan.IsPath U ⟨M.toEnrichedFunctor.obj x, (F.obj x).obj, (G.obj x).obj,
      component l x, component r x⟩) :
    EnrichedFunctor S C (ChunkPaths S U) where
  obj x := ⟨⟨M.toEnrichedFunctor.obj x, (F.obj x).obj, (G.obj x).obj, component l x,
    component r x⟩, h x⟩
  map x y := ChunkSpan.homLift (M.toEnrichedFunctor.map x y) (F.map x y) (G.map x y)
    (component_naturality l x y) (component_naturality r x y)
  map_id x := by
    apply ChunkSpan.hom_ext
    · rw [ChunkPaths.eId_apexMap, Category.assoc, ChunkSpan.homLift_apex]
      exact M.toEnrichedFunctor.map_id x
    · rw [ChunkPaths.eId_leftMap, Category.assoc, ChunkSpan.homLift_left]
      exact F.map_id x
    · rw [ChunkPaths.eId_rightMap, Category.assoc, ChunkSpan.homLift_right]
      exact G.map_id x
  map_comp x y z := by
    apply ChunkSpan.hom_ext
    · rw [Category.assoc, Category.assoc, ChunkPaths.eComp_apexMap, ChunkSpan.homLift_apex,
        tensorHom_comp_tensorHom_assoc, ChunkSpan.homLift_apex, ChunkSpan.homLift_apex]
      exact M.toEnrichedFunctor.map_comp x y z
    · rw [Category.assoc, Category.assoc, ChunkPaths.eComp_leftMap, ChunkSpan.homLift_left,
        tensorHom_comp_tensorHom_assoc, ChunkSpan.homLift_left, ChunkSpan.homLift_left]
      exact F.map_comp x y z
    · rw [Category.assoc, Category.assoc, ChunkPaths.eComp_rightMap, ChunkSpan.homLift_right,
        tensorHom_comp_tensorHom_assoc, ChunkSpan.homLift_right, ChunkSpan.homLift_right]
      exact G.map_comp x y z

theorem spanFunctor_comp_pathLeft (F G : EnrichedFunctor S C (bifibrantPart U).FullSubcategory)
    (M : D) (l : M ⟶ underlyingDiagram S F) (r : M ⟶ underlyingDiagram S G) (h) :
    (spanFunctor S F G M l r h).comp S (pathLeft S U) = F :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
    rw [eqToHom_refl, Category.comp_id]
    exact ChunkSpan.homLift_left (V := S) _ _ _ (component_naturality l x y)
      (component_naturality r x y))

theorem spanFunctor_comp_pathRight (F G : EnrichedFunctor S C (bifibrantPart U).FullSubcategory)
    (M : D) (l : M ⟶ underlyingDiagram S F) (r : M ⟶ underlyingDiagram S G) (h) :
    (spanFunctor S F G M l r h).comp S (pathRight S U) = G :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
    rw [eqToHom_refl, Category.comp_id]
    exact ChunkSpan.homLift_right (V := S) _ _ _ (component_naturality l x y)
      (component_naturality r x y))

end Spans

/-! ### `C`-chunks and Lemma A.3.4.10 -/

section Lemma

open EnrichedChunk
open scoped EnrichedChunk

attribute [local instance] enrichedCategory

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]

variable (S) in
/-- The diagrams with values in a full subcategory. -/
def diagramsIn (C : Type w) [EnrichedCategory S C] {A : Type a} [Category.{w} A]
    [EnrichedOrdinaryCategory S A] (U : ObjectProperty A) :
    ObjectProperty (EnrichedFunctorCategory S C A) :=
  fun F ↦ ∀ x, U (F.toEnrichedFunctor.obj x)

variable (S) in
/-- The model structure on `A^C` is the projective model structure: its weak
equivalences and fibrations are defined componentwise, and its cofibrations are the
maps with the left lifting property against componentwise trivial fibrations. -/
structure IsProjectiveModel (C : Type w) [EnrichedCategory S C] (A : Type a) [Category.{w} A]
    [EnrichedOrdinaryCategory S A] [ModelCategory A]
    [ModelCategory (EnrichedFunctorCategory S C A)] : Prop where
  cofibrations_eq : cofibrations (EnrichedFunctorCategory S C A) =
    EnrichedFunctorCategory.projectiveCofibrations
  weakEquivalences_eq : weakEquivalences (EnrichedFunctorCategory S C A) =
    EnrichedFunctorCategory.diagramWeakEquivalences
  fibrations_eq : fibrations (EnrichedFunctorCategory S C A) =
    EnrichedFunctorCategory.projectiveFibrations

variable (S) in
/-- **HTT Definition A.3.4.9.** A full subcategory `U` of `A` is a `C`-chunk if it is a
chunk of `A` and the diagrams `C → A` with values in `U` form a chunk of `A^C`, for the
projective model structure (supplied as the instance on `A^C`, see `IsProjectiveModel`)
and the enrichment of `A^C` by enriched natural transformations. -/
def IsDiagramChunk [MonoidalClosed S] (C : Type w) [EnrichedCategory S C] {A : Type a}
    [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    [ModelCategory (EnrichedFunctorCategory S C A)] (U : ObjectProperty A) : Prop :=
  IsChunk S U ∧ IsChunk S (diagramsIn S C U)

variable (S) in
/-- **HTT Theorem A.3.4.8**, for chunks with a small set of objects (as an explicit
hypothesis). The functors `π, π' : P(U) → U°` and `τ : U° → P(U)` of Notation A.3.4.7
make `P(U)` a path object for `U°` in `Cat_S`: `τ` is a weak equivalence and `π × π'` is
a fibration. (`τ` is a section of `π` and of `π'` by `pathSection_comp_pathLeft` and
`pathSection_comp_pathRight`.) Here `τ` is built from any enriched functorial
factorization of A.3.4.1(a). -/
def PathObjectTheorem (hS : IsExcellentModelCategory S) : Prop :=
  letI := hS.enrichedModel
  ∀ (A : Type a) [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A],
    IsCombinatorialModelCategory.{w} A → IsEnrichedModelCategory S A →
    ∀ (U : ObjectProperty A) [Small.{w} U.FullSubcategory], IsChunk S U →
    ∀ K : FanFactorization S U 2,
      WeakEquivalence (smallMap (pathSection S U K)) ∧
        Fibration (prod.lift (smallMap (pathLeft S U)) (smallMap (pathRight S U)))

variable (S) in
/-- **HTT Theorem A.3.2.24 (1)**, the "if" direction (as an explicit hypothesis): a
locally fibrant `S`-enriched category is a fibrant object of `Cat_S`. -/
def LocallyFibrantIsFibrant (hS : IsExcellentModelCategory S) : Prop :=
  letI := hS.enrichedModel
  ∀ C : EnrichedCat.{w, u, w} S, IsLocallyFibrant S C → IsFibrant C

/-- The path object of `U°` in `Cat_S` given by Theorem A.3.4.8. -/
def chunkPathObject (hS : IsExcellentModelCategory S) {A : Type a} [Category.{w} A]
    [EnrichedOrdinaryCategory S A] [ModelCategory A] (U : ObjectProperty A)
    [Small.{w} U.FullSubcategory] (K : FanFactorization S U 2)
    (hτ : letI := hS.enrichedModel; WeakEquivalence (smallMap (pathSection S U K))) :
    letI := hS.enrichedModel
    PathObject (smallModel S (bifibrantPart U).FullSubcategory) :=
  letI := hS.enrichedModel
  { P := smallModel S (ChunkPaths S U)
    p₀ := smallMap (pathLeft S U)
    p₁ := smallMap (pathRight S U)
    ι := smallMap (pathSection S U K)
    ι_p₀ := by rw [smallMap_comp, pathSection_comp_pathLeft, smallMap_id]
    ι_p₁ := by rw [smallMap_comp, pathSection_comp_pathRight, smallMap_id]
    weakEquivalence_ι := hτ }

private theorem exists_homotopy_in_good_path {M : Type*} [Category* M] [ModelCategory M]
    {X Y : M} [IsCofibrant X] (P : PathObject Y) [P.IsGood] {f g : X ⟶ Y}
    (h : RightHomotopyRel f g) : Nonempty (P.RightHomotopy f g) := by
  obtain ⟨P', hP', ⟨h'⟩⟩ := h.exists_very_good_pathObject
  let := hP'
  let sq : CommSq P.ι P'.ι P.p P'.p := ⟨by apply prod.hom_ext <;> simp⟩
  exact ⟨{
    h := h'.h ≫ sq.lift
    h₀ := by rw [Category.assoc, ← P.p_fst, sq.fac_right_assoc, P'.p_fst]; exact h'.h₀
    h₁ := by rw [Category.assoc, ← P.p_snd, sq.fac_right_assoc, P'.p_snd]; exact h'.h₁ }⟩

omit [SymmetricCategory S] [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
/-- The bifibrant part of a full subcategory of an `S`-enriched model category is locally
fibrant. -/
theorem isLocallyFibrant_smallModel {A : Type a} [Category.{w} A]
    [EnrichedOrdinaryCategory S A] [ModelCategory A] (hAe : IsEnrichedModelCategory S A)
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] :
    IsLocallyFibrant S (smallModel S (bifibrantPart U).FullSubcategory) := by
  intro x y
  have : IsCofibrant (originalObject S _ x).obj := (originalObject S _ x).property.2.1
  have : IsFibrant (originalObject S _ y).obj := (originalObject S _ y).property.2.2
  exact (hAe.modelTensors hAe.tensored.some).hom_isFibrant

omit [HasLimitsOfSize.{w, w} S] in
/-- **HTT Lemma A.3.4.10**, (1) ⇒ (2). If two maps `f, f' : C → U°` from a cofibrant `C`
have the same class in `hCat_S`, then they are weakly equivalent as objects of `A^C`. -/
theorem diagram_iso_of_localized_eq (hS : IsExcellentModelCategory S)
    (h8 : PathObjectTheorem.{w, u, a} S hS) (h24 : LocallyFibrantIsFibrant S hS)
    {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
    (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C A)]
    (hP : IsProjectiveModel S C A) (hC : letI := hS.enrichedModel; IsCofibrant C)
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsChunk S U)
    (f f' : EnrichedFunctor S C (bifibrantPart U).FullSubcategory)
    (he : letI := hS.enrichedModel
      (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map (shrinkTarget f) =
        (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map (shrinkTarget f')) :
    Nonempty ((weakEquivalences (EnrichedFunctorCategory S C A)).Q.obj (underlyingDiagram S f) ≅
      (weakEquivalences (EnrichedFunctorCategory S C A)).Q.obj (underlyingDiagram S f')) := by
  let := hS.enrichedModel
  obtain ⟨K⟩ := hU.fan 2
  obtain ⟨hτ, hp⟩ := h8 A hA hAe U hU K
  let B := smallModel S (bifibrantPart U).FullSubcategory
  let PO : PathObject B := chunkPathObject hS U K hτ
  have : PO.IsGood := ⟨hp⟩
  have : IsFibrant B := h24 B (isLocallyFibrant_smallModel hAe U)
  have := hC
  have hr := (RightHomotopyRel.iff_map_eq (weakEquivalences (EnrichedCat.{w, u, w} S)).Q
    C B).2 he
  obtain ⟨k⟩ := exists_homotopy_in_good_path PO hr
  let H := k.h.comp S (toOriginal S (ChunkPaths S U))
  have hl : H.comp S (pathLeft S U) = f := by
    rw [enrichedFunctor_comp_assoc, ← smallMap_toOriginal, ← enrichedFunctor_comp_assoc,
      ← enrichedCat_comp_eq]
    change (k.h ≫ PO.p₀).comp S _ = f
    rw [k.h₀, shrinkTarget_toOriginal]
  have hr' : H.comp S (pathRight S U) = f' := by
    rw [enrichedFunctor_comp_assoc, ← smallMap_toOriginal, ← enrichedFunctor_comp_assoc,
      ← enrichedCat_comp_eq]
    change (k.h ≫ PO.p₁).comp S _ = f'
    rw [k.h₁, shrinkTarget_toOriginal]
  rw [← hl, ← hr']
  let Q' := (weakEquivalences (EnrichedFunctorCategory S C A)).Q
  have wl : weakEquivalences _ (diagramLeft H) := by
    rw [hP.weakEquivalences_eq]
    intro x
    rw [diagramLeft, component_homOfOrdinaryComponents, ← weakEquivalence_iff]
    exact (H.obj x).property.2.2.2.1
  have wr : weakEquivalences _ (diagramRight H) := by
    rw [hP.weakEquivalences_eq]
    intro x
    rw [diagramRight, component_homOfOrdinaryComponents, ← weakEquivalence_iff]
    exact (H.obj x).property.2.2.2.2.1
  exact ⟨(Localization.isoOfHom Q' _ _ wl).symm ≪≫ Localization.isoOfHom Q' _ _ wr⟩

/-- **HTT Lemma A.3.4.10**, (2) ⇒ (1). If two maps `f, f' : C → U°` are weakly equivalent
as objects of `A^C`, where `U` is a `C`-chunk, then they have the same class in
`hCat_S`. -/
theorem localized_eq_of_diagram_iso (hS : IsExcellentModelCategory S)
    (h8 : PathObjectTheorem.{w, u, a} S hS)
    {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
    [MonoidalClosed S] (C : EnrichedCat.{w, u, w} S)
    [ModelCategory (EnrichedFunctorCategory S C A)] (hP : IsProjectiveModel S C A)
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsDiagramChunk S C U)
    (f f' : EnrichedFunctor S C (bifibrantPart U).FullSubcategory)
    (e : (weakEquivalences (EnrichedFunctorCategory S C A)).Q.obj (underlyingDiagram S f) ≅
      (weakEquivalences (EnrichedFunctorCategory S C A)).Q.obj (underlyingDiagram S f')) :
    letI := hS.enrichedModel
    (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map (shrinkTarget f) =
      (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map (shrinkTarget f') := by
  let := hS.enrichedModel
  -- The pointwise behaviour of the projective model structure.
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
  let Q' := (weakEquivalences (EnrichedFunctorCategory S C A)).Q
  let F := underlyingDiagram S f
  let F' := underlyingDiagram S f'
  have hF : diagramsIn S C U F := fun x ↦ (f.obj x).property.1
  have hF' : diagramsIn S C U F' := fun x ↦ (f'.obj x).property.1
  have : IsFibrant F' := isFibrant_of_values T hP.fibrations_eq F' (fun x ↦ (f'.obj x).property.2.2)
  -- A cofibrant replacement `α : Z → F` in the chunk `U^C`.
  obtain ⟨K₀⟩ := hU.2.cofan 0
  let D₀ : Families (diagramsIn S C U) (CofanShape 0) := ⟨(Functor.const _).obj F, fun _ ↦ hF⟩
  let Z := K₀.middle.obj D₀
  let α : Z ⟶ F := K₀.right.component S D₀
  have hα : trivialFibrations _ α := K₀.trivialFibration D₀
  have hZ : IsCofibrant Z := by
    let hInit : IsInitial (∐ fun i : Fin 0 ↦ (Functor.const _).obj F |>.obj
        (WithTerminal.of (Discrete.mk i))) :=
      IsInitial.ofUniqueHom (fun Y ↦ Sigma.desc (fun j ↦ Fin.elim0 j))
        (fun _ _ ↦ Sigma.hom_ext _ _ (fun j ↦ Fin.elim0 j))
    exact (isCofibrant_iff_of_isInitial _ hInit).2 ((cofibration_iff _).2 (K₀.cofibration D₀))
  -- The weak equivalence `β : Z → F'` obtained from (2).
  have : IsIso (Q'.map α) := Localization.inverts Q' _ _ hα.2
  obtain ⟨β, hβ⟩ := map_surjective_of_isLocalization Q' Z F' (Q'.map α ≫ e.hom)
  have hβw : weakEquivalences _ β := by
    rw [← weakEquivalence_iff, weakEquivalence_iff_localization_isIso]
    change IsIso (Q'.map β)
    rw [hβ]
    infer_instance
  -- The factorization of `(α, β) : Z → F × F'` in the chunk `U^C`.
  let g : Fin 2 → EnrichedFunctorCategory S C A := fun i ↦ Fin.cases F (fun _ ↦ F') i
  let legs : ∀ i, Z ⟶ g i := fun i ↦ Fin.cases (motive := fun i ↦ Z ⟶ g i) α (fun _ ↦ β) i
  let D₂ : Families (diagramsIn S C U) (FanShape 2) :=
    ⟨WithInitial.lift (Discrete.functor g) (fun j ↦ legs j.as) (by
      rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩
      simp), by
      rintro (⟨⟨i⟩⟩ | _)
      · fin_cases i
        · exact hF
        · exact hF'
      · exact K₀.middle_mem D₀⟩
  obtain ⟨K₂⟩ := hU.2.fan 2
  let M := K₂.middle.obj D₂
  let r (i : Fin 2) : M ⟶ g i := (K₂.right i).component S D₂
  have hj : trivialCofibrations _ (K₂.left.component S D₂) := K₂.trivialCofibration D₂
  have : Cofibration (K₂.left.component S D₂) := (cofibration_iff _).2 hj.1
  have : IsCofibrant ((EnrichedChunk.evaluation S _ WithInitial.star).obj D₂) := hZ
  have : IsCofibrant M := isCofibrant_of_cofibration (K₂.left.component S D₂)
  have hrw (i : Fin 2) : weakEquivalences _ (r i) := by
    refine MorphismProperty.of_precomp _ (K₂.left.component S D₂) (r i) hj.2 ?_
    have h := K₂.factors D₂ i
    change K₂.left.component S D₂ ≫ r i = legs i at h
    rw [h]
    fin_cases i
    · exact hα.2
    · exact hβw
  have hfib (x : C) : Fibration (prod.lift (component (r 0) x) (component (r 1) x)) :=
    fibration_prod_lift_component T hP.fibrations_eq.le g r (K₂.fibration D₂) x
  have hpath (x : C) : ChunkSpan.IsPath U ⟨M.toEnrichedFunctor.obj x, (f.obj x).obj,
      (f'.obj x).obj, component (r 0) x, component (r 1) x⟩ := by
    have : IsFibrant ((g 0).toEnrichedFunctor.obj x ⨯ (g 1).toEnrichedFunctor.obj x) := by
      have : IsFibrant ((g 1).toEnrichedFunctor.obj x) := (f'.obj x).property.2.2
      have : IsFibrant ((g 0).toEnrichedFunctor.obj x) := (f.obj x).property.2.2
      exact isFibrant_of_fibration (prod.fst : (g 0).toEnrichedFunctor.obj x ⨯
        (g 1).toEnrichedFunctor.obj x ⟶ _)
    have hw (i : Fin 2) : WeakEquivalence (component (r i) x) := by
      have h := hrw i
      rw [hP.weakEquivalences_eq] at h
      exact (weakEquivalence_iff _).2 (h x)
    exact ⟨⟨K₂.middle_mem D₂ x, isCofibrant_values R hcof M x,
      isFibrant_of_fibration (prod.lift (component (r 0) x) (component (r 1) x))⟩,
      (f.obj x).property, (f'.obj x).property, hw 0, hw 1, hfib x⟩
  let H := spanFunctor S f f' M (r 0) (r 1) hpath
  -- Both endpoints of `H` have the same class, since `π` and `π'` have a common section
  -- `τ` which is a weak equivalence.
  have h₁ : shrinkTarget H ≫ smallMap (pathLeft S U) = shrinkTarget f := by
    rw [shrinkTarget_comp_smallMap, spanFunctor_comp_pathLeft]
  have h₂ : shrinkTarget H ≫ smallMap (pathRight S U) = shrinkTarget f' := by
    rw [shrinkTarget_comp_smallMap, spanFunctor_comp_pathRight]
  obtain ⟨K⟩ := hU.1.fan 2
  let L := (weakEquivalences (EnrichedCat.{w, u, w} S)).Q
  have : IsIso (L.map (smallMap (pathSection S U K))) :=
    Localization.inverts L _ _ ((weakEquivalence_iff _).1 (h8 A hA hAe U hU.1 K).1)
  have hπ : L.map (smallMap (pathLeft S U)) = L.map (smallMap (pathRight S U)) := by
    rw [← cancel_epi (L.map (smallMap (pathSection S U K))), ← L.map_comp, ← L.map_comp,
      smallMap_comp, smallMap_comp, pathSection_comp_pathLeft, pathSection_comp_pathRight]
  rw [← h₁, ← h₂, L.map_comp, L.map_comp, hπ]

/-- **HTT Lemma A.3.4.10.** Let `S` be an excellent model category, `A` a combinatorial
`S`-enriched model category, `C` a cofibrant small `S`-enriched category and `U ⊆ A` a
`C`-chunk (with a small set of objects, so that `U°` is an object of `Cat_S`). For
`f, f' : C → U°` the following are equivalent:
1. the classes of `f` and `f'` in `Hom_{hCat_S}(C, U°)` coincide;
2. `f` and `f'` are weakly equivalent as objects of `A^C`.

Theorem A.3.4.8 and one direction of Theorem A.3.2.24 (1) enter as the named hypotheses
`PathObjectTheorem` and `LocallyFibrantIsFibrant`. -/
theorem localized_eq_iff_diagram_iso (hS : IsExcellentModelCategory S)
    (h8 : PathObjectTheorem.{w, u, a} S hS) (h24 : LocallyFibrantIsFibrant S hS)
    {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
    [MonoidalClosed S] (C : EnrichedCat.{w, u, w} S)
    [ModelCategory (EnrichedFunctorCategory S C A)] (hP : IsProjectiveModel S C A)
    (hC : letI := hS.enrichedModel; IsCofibrant C)
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsDiagramChunk S C U)
    (f f' : EnrichedFunctor S C (bifibrantPart U).FullSubcategory) :
    letI := hS.enrichedModel
    (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map (shrinkTarget f) =
        (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map (shrinkTarget f') ↔
      Nonempty ((weakEquivalences (EnrichedFunctorCategory S C A)).Q.obj (underlyingDiagram S f) ≅
        (weakEquivalences (EnrichedFunctorCategory S C A)).Q.obj (underlyingDiagram S f')) :=
  ⟨diagram_iso_of_localized_eq hS h8 h24 hA hAe C hP hC U hU.1 f f',
    fun ⟨e⟩ ↦ localized_eq_of_diagram_iso hS h8 hA hAe C hP U hU f f' e⟩

end Lemma

end

end HigherToposTheory.EnrichedModel
