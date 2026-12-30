module

public import HigherToposTheory.Chapter3.EnrichedModel.TensorHomotopyColimit
public import HigherToposTheory.Chapter1.WeakExponentials
public import HigherToposTheory.Chapter1.HomotopyColimitMultiplicationInvariance
public import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput

/-!
# Products in `Cat_S` for a Cartesian excellent `S`

[HTT Proposition A.3.6.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=921), April 2017,
printed pp. 903–905: inputs of its proof.

Let `S` be an excellent model category whose monoidal structure is the Cartesian product. The
printed proof of Proposition A.3.6.16 applies Proposition A.3.6.15 to the model category
`A = Cat_S`. This file proves the hypotheses of A.3.6.15 that concern `Cat_S` and products in it.

* When `S` is Cartesian, the tensor product `C ⊗ D` of `S`-enriched categories, with the
  projections induced by those of `S` on the Hom objects `C(c, c') × D(d, d')`, is a categorical
  product in `Cat_S` (`isLimitTensorFan`, `prodIsoTensorObj`).
* Tensoring with `D` preserves weak equivalences (`weakEquivalence_enrichedTensorRight_map`), so
  the product of any two objects of `Cat_S` is a homotopy product
  (`IsExcellentModelCategory.presentsHomotopyProduct_prod`): compare it with the product of
  fibrant replacements.
* Condition (i). With Lemma A.3.5.14, `C[W⁻¹] ← (C × D)[W'⁻¹] → D` presents a homotopy product
  (`IsExcellentModelCategory.presentsHomotopyProduct_tensorLocalization`). This is the form in
  which the printed proof uses A.3.5.14 for `P(a, b) = (U_f^{C_a} × C_b)[V_{a,b}⁻¹]`.
* Condition (iii). For projectively cofibrant poset diagrams `F, F'` with maps `F' ⟶ F` and
  `F' ⟶ Y` that are pointwise products up to weak equivalence, `F'` is a projectively cofibrant
  replacement of `a ↦ F(a) × Y`. Theorem A.3.5.15 says that `colim F × Y` is a homotopy colimit
  of this diagram. So `colim F' ⟶ colim F × Y` is a weak equivalence and `colim F'` is a
  homotopy product of `colim F` and `Y`
  (`IsExcellentModelCategory.multiplicationPreservesHomotopyColimits`). This holds for every
  object `Y`, not only the fibrant ones required by Definition A.3.6.5
  (`IsExcellentModelCategory.multiplicationPreservesHomotopyColimitsForAll`).
* Condition (iv). The homotopy colimit test `IsHomotopyColimit` used for hypothesis (b) of A.3.6.16
  (and by Theorem A.3.5.15) gives the form `ModelIsHomotopyColimit` of A.3.6.15
  (`IsHomotopyColimit.modelIsHomotopyColimit`).
* The combinatorial hypothesis of A.3.6.15: the model structure of A.3.2.4 on `Cat_S` has small
  generating sets for both lifting classes
  (`IsExcellentModelCategory.enrichedModel_exists_rlpGenerators`).

Proposition A.3.6.16 itself is proved in `Chapter3/EnrichedModel/ChunkDiagramHomotopyLimit`
(`IsExcellentModelCategory.isHomotopyLimit_chunkLocalizationDiagram`), which builds the diagrams
`a ↦ U_f^{C_a}[W_a⁻¹]` and `(a, b) ↦ P(a, b)` with their evaluation maps. Condition (ii) of the
printed proof is Corollary A.3.4.14, which is refuted as printed (Hub issue 3400; the
counterexample has a non-cofibrant indexing category). The case needed there, a cofibrant `C_a`
and a small `C_a`-chunk, is `EvaluationMap.bijective_compChunkEvaluation` in
`Chapter3/EnrichedModel/CofibrantChunkEvaluation`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

/-! ### The tensor product is the product -/

namespace EnrichedTensor

variable (V : Type u) [Category.{w} V] [CartesianMonoidalCategory V] [BraidedCategory V]
  {C : Type*} [EnrichedCategory V C] {D : Type*} [EnrichedCategory V D]

/-- The first projection `C ⊗ D ⟶ C`, given on Hom objects by the first projection of `S`. -/
@[simps]
def projFst : EnrichedFunctor V (EnrichedTensor C D) C where
  obj X := X.1
  map X Y := CartesianMonoidalCategory.fst _ _
  map_id X := by
    change ((λ_ (𝟙_ V)).inv ≫ (eId V X.1 ⊗ₘ eId V X.2)) ≫ CartesianMonoidalCategory.fst _ _ =
      eId V X.1
    simp
  map_comp X Y Z := by
    change (tensorμ _ _ _ _ ≫ (eComp V X.1 Y.1 Z.1 ⊗ₘ eComp V X.2 Y.2 Z.2)) ≫
      CartesianMonoidalCategory.fst _ _ =
        (CartesianMonoidalCategory.fst _ _ ⊗ₘ CartesianMonoidalCategory.fst _ _) ≫ eComp V _ _ _
    simp

/-- The second projection `C ⊗ D ⟶ D`, given on Hom objects by the second projection of `S`. -/
@[simps]
def projSnd : EnrichedFunctor V (EnrichedTensor C D) D where
  obj X := X.2
  map X Y := CartesianMonoidalCategory.snd _ _
  map_id X := by
    change ((λ_ (𝟙_ V)).inv ≫ (eId V X.1 ⊗ₘ eId V X.2)) ≫ CartesianMonoidalCategory.snd _ _ =
      eId V X.2
    simp
  map_comp X Y Z := by
    change (tensorμ _ _ _ _ ≫ (eComp V X.1 Y.1 Z.1 ⊗ₘ eComp V X.2 Y.2 Z.2)) ≫
      CartesianMonoidalCategory.snd _ _ =
        (CartesianMonoidalCategory.snd _ _ ⊗ₘ CartesianMonoidalCategory.snd _ _) ≫ eComp V _ _ _
    simp

/-- The functor into `C ⊗ D` with the two given components. -/
@[simps]
def pair {E : Type*} [EnrichedCategory V E] (F : EnrichedFunctor V E C)
    (G : EnrichedFunctor V E D) : EnrichedFunctor V E (EnrichedTensor C D) where
  obj e := ⟨F.obj e, G.obj e⟩
  map e e' := CartesianMonoidalCategory.lift (F.map e e') (G.map e e')
  map_id e := by
    change eId V e ≫ CartesianMonoidalCategory.lift (F.map e e) (G.map e e) =
      (λ_ (𝟙_ V)).inv ≫ (eId V (F.obj e) ⊗ₘ eId V (G.obj e))
    ext <;> simp
  map_comp e e' e'' := by
    change eComp V e e' e'' ≫ CartesianMonoidalCategory.lift (F.map e e'') (G.map e e'') =
      (CartesianMonoidalCategory.lift (F.map e e') (G.map e e') ⊗ₘ
          CartesianMonoidalCategory.lift (F.map e' e'') (G.map e' e'')) ≫
        tensorμ _ _ _ _ ≫ (eComp V _ _ _ ⊗ₘ eComp V _ _ _)
    ext <;> simp

end EnrichedTensor

section Product

variable {V : Type u} [Category.{w} V] [CartesianMonoidalCategory V] [BraidedCategory V]

/-- The first projection `C ⊗ D ⟶ C` in `Cat_S`. -/
def tensorFst (C D : EnrichedCat.{w,u,w} V) : tensorObj C D ⟶ C :=
  EnrichedTensor.projFst V (C := C) (D := D)

/-- The second projection `C ⊗ D ⟶ D` in `Cat_S`. -/
def tensorSnd (C D : EnrichedCat.{w,u,w} V) : tensorObj C D ⟶ D :=
  EnrichedTensor.projSnd V (C := C) (D := D)

/-- The map into `C ⊗ D` with the two given components. -/
def tensorLift {C D E : EnrichedCat.{w,u,w} V} (F : E ⟶ C) (G : E ⟶ D) : E ⟶ tensorObj C D :=
  EnrichedTensor.pair V (C := C) (D := D) F G

@[reassoc (attr := simp)]
theorem tensorLift_fst {C D E : EnrichedCat.{w,u,w} V} (F : E ⟶ C) (G : E ⟶ D) :
    tensorLift F G ≫ tensorFst C D = F := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦ ?_
  change (CartesianMonoidalCategory.lift (F.map X Y) (G.map X Y) ≫
    CartesianMonoidalCategory.fst _ _) ≫ 𝟙 _ = F.map X Y
  simp

@[reassoc (attr := simp)]
theorem tensorLift_snd {C D E : EnrichedCat.{w,u,w} V} (F : E ⟶ C) (G : E ⟶ D) :
    tensorLift F G ≫ tensorSnd C D = G := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦ ?_
  change (CartesianMonoidalCategory.lift (F.map X Y) (G.map X Y) ≫
    CartesianMonoidalCategory.snd _ _) ≫ 𝟙 _ = G.map X Y
  simp

theorem tensorLift_fst_snd {C D E : EnrichedCat.{w,u,w} V} (m : E ⟶ tensorObj C D) :
    tensorLift (m ≫ tensorFst C D) (m ≫ tensorSnd C D) = m := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦ ?_
  change CartesianMonoidalCategory.lift (m.map X Y ≫ CartesianMonoidalCategory.fst _ _)
    (m.map X Y ≫ CartesianMonoidalCategory.snd _ _) ≫ 𝟙 _ = m.map X Y
  ext <;> simp <;> rfl

/-- Maps into `C ⊗ D` are determined by their two components. -/
theorem tensor_hom_ext {C D E : EnrichedCat.{w,u,w} V} {m m' : E ⟶ tensorObj C D}
    (h₁ : m ≫ tensorFst C D = m' ≫ tensorFst C D) (h₂ : m ≫ tensorSnd C D = m' ≫ tensorSnd C D) :
    m = m' := by
  rw [← tensorLift_fst_snd m, h₁, h₂, tensorLift_fst_snd]

/-- The projections are natural. -/
@[reassoc (attr := simp)]
theorem tensorMap_fst {C C' D D' : EnrichedCat.{w,u,w} V} (F : C ⟶ C') (G : D ⟶ D') :
    tensorMap F G ≫ tensorFst C' D' = tensorFst C D ≫ F := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦ ?_
  change ((F.map X.1 Y.1 ⊗ₘ G.map X.2 Y.2) ≫ CartesianMonoidalCategory.fst _ _) ≫ 𝟙 _ =
    CartesianMonoidalCategory.fst _ _ ≫ F.map X.1 Y.1
  simp

/-- The projections are natural. -/
@[reassoc (attr := simp)]
theorem tensorMap_snd {C C' D D' : EnrichedCat.{w,u,w} V} (F : C ⟶ C') (G : D ⟶ D') :
    tensorMap F G ≫ tensorSnd C' D' = tensorSnd C D ≫ G := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦ ?_
  change ((F.map X.1 Y.1 ⊗ₘ G.map X.2 Y.2) ≫ CartesianMonoidalCategory.snd _ _) ≫ 𝟙 _ =
    CartesianMonoidalCategory.snd _ _ ≫ G.map X.2 Y.2
  simp

/-- The binary fan `C ← C ⊗ D → D`. -/
def tensorFan (C D : EnrichedCat.{w,u,w} V) : BinaryFan C D :=
  BinaryFan.mk (tensorFst C D) (tensorSnd C D)

/-- When `S` is Cartesian, `C ⊗ D` is the product of `C` and `D` in `Cat_S`. -/
def isLimitTensorFan (C D : EnrichedCat.{w,u,w} V) : IsLimit (tensorFan C D) :=
  BinaryFan.isLimitMk (fun s ↦ tensorLift s.fst s.snd) (fun s ↦ tensorLift_fst _ _)
    (fun s ↦ tensorLift_snd _ _) fun s m h₁ h₂ ↦ by
      rw [← h₁, ← h₂, tensorLift_fst_snd]

variable [HasBinaryProducts (EnrichedCat.{w,u,w} V)]

/-- The chosen product `C ⨯ D` is isomorphic to `C ⊗ D`, compatibly with the projections. -/
def prodIsoTensorObj (C D : EnrichedCat.{w,u,w} V) : C ⨯ D ≅ tensorObj C D :=
  (prodIsProd C D).conePointUniqueUpToIso (isLimitTensorFan C D)

@[reassoc (attr := simp)]
theorem prodIsoTensorObj_hom_fst (C D : EnrichedCat.{w,u,w} V) :
    (prodIsoTensorObj C D).hom ≫ tensorFst C D = prod.fst :=
  (prodIsProd C D).conePointUniqueUpToIso_hom_comp (isLimitTensorFan C D) ⟨WalkingPair.left⟩

@[reassoc (attr := simp)]
theorem prodIsoTensorObj_hom_snd (C D : EnrichedCat.{w,u,w} V) :
    (prodIsoTensorObj C D).hom ≫ tensorSnd C D = prod.snd :=
  (prodIsProd C D).conePointUniqueUpToIso_hom_comp (isLimitTensorFan C D) ⟨WalkingPair.right⟩

@[reassoc (attr := simp)]
theorem prodIsoTensorObj_inv_fst (C D : EnrichedCat.{w,u,w} V) :
    (prodIsoTensorObj C D).inv ≫ prod.fst = tensorFst C D := by
  rw [Iso.inv_comp_eq, prodIsoTensorObj_hom_fst]

@[reassoc (attr := simp)]
theorem prodIsoTensorObj_inv_snd (C D : EnrichedCat.{w,u,w} V) :
    (prodIsoTensorObj C D).inv ≫ prod.snd = tensorSnd C D := by
  rw [Iso.inv_comp_eq, prodIsoTensorObj_hom_snd]

theorem prod_lift_comp_prodIsoTensorObj {C D E : EnrichedCat.{w,u,w} V} (F : E ⟶ C)
    (G : E ⟶ D) : prod.lift F G ≫ (prodIsoTensorObj C D).hom = tensorLift F G :=
  tensor_hom_ext (by simp) (by simp)

theorem prod_map_id_comp_prodIsoTensorObj {C C' : EnrichedCat.{w,u,w} V} (F : C ⟶ C')
    (D : EnrichedCat.{w,u,w} V) :
    prod.map F (𝟙 D) ≫ (prodIsoTensorObj C' D).hom =
      (prodIsoTensorObj C D).hom ≫ tensorMap F (𝟙 D) :=
  tensor_hom_ext (by simp) (by simp)

end Product

/-! ### Projective cofibrancy and homotopy colimits in the two forms of the Book -/

section Generic

variable {M : Type*} [Category M] [ModelCategory M] {J : Type*} [SmallCategory J]
  [HasInitial (J ⥤ M)]

/-- The two forms of projective cofibrancy of a diagram agree: the map from the chosen initial
diagram and the map from the constant diagram at the initial object. -/
theorem _root_.HigherToposTheory.isProjectivelyCofibrant_iff_projectivelyCofibrant (F : J ⥤ M) :
    IsProjectivelyCofibrant F ↔ ProjectivelyCofibrant F := by
  let I := Functor.isInitialConst J (initialIsInitial (C := M))
  have e : I.to F = (I.uniqueUpToIso initialIsInitial).hom ≫ initial.to F := I.hom_ext _ _
  have e' : initial.to F = (I.uniqueUpToIso initialIsInitial).inv ≫ I.to F :=
    initialIsInitial.hom_ext _ _
  unfold IsProjectivelyCofibrant ProjectivelyCofibrant
  constructor
  · intro hF
    rw [e']
    exact MorphismProperty.comp_mem
      (W := (projectiveFibrations J M ⊓ diagramWeakEquivalences J M).llp)
      _ _ (MorphismProperty.llp_of_isIso _ _) hF
  · intro hF
    rw [e]
    exact MorphismProperty.comp_mem
      (W := (projectiveFibrations J M ⊓ diagramWeakEquivalences J M).llp)
      _ _ (MorphismProperty.llp_of_isIso _ _) hF

omit [HasInitial (J ⥤ M)] in
/-- The homotopy colimit test `IsHomotopyColimit` of the Book gives the form
`ModelIsHomotopyColimit` used by HTT Proposition A.3.6.15 (condition (iv)). -/
theorem _root_.HigherToposTheory.IsHomotopyColimit.modelIsHomotopyColimit [HasColimitsOfShape J M] {F : J ⥤ M}
    {c : Cocone F} (hc : IsHomotopyColimit c) : WeakExponentialLimit.ModelIsHomotopyColimit c := by
  obtain ⟨R, hR⟩ := hc
  exact ⟨R.diagram, R.hom, (isProjectivelyCofibrant_iff_projectivelyCofibrant _).1 R.cofibrant,
    R.weakEquivalence, hR⟩

end Generic

/-! ### Products are homotopy products -/

section Excellent

variable {V : Type u} [Category.{w} V] [CartesianMonoidalCategory V] [SymmetricCategory V]
  [ModelCategory V]

/-- `Cat_S` is locally presentable when `S` is excellent. -/
theorem IsExcellentModelCategory.isLocallyPresentable_enrichedCat
    (h : IsExcellentModelCategory V) : IsLocallyPresentable.{w} (EnrichedCat.{w, u, w} V) := by
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  exact EnrichedCocompleteness.locallyPresentable

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [(weakEquivalences V).IsMonoidal]

/-- The model structure of HTT Proposition A.3.2.4 on `Cat_S` has small sets of generating
cofibrations and trivial cofibrations, in the form of the hypotheses of HTT Proposition
A.3.6.15 (`WeakExponentialLimit.ModelHypotheses.generators`). -/
theorem IsExcellentModelCategory.enrichedModel_exists_rlpGenerators
    (h : IsExcellentModelCategory V) :
    letI := h.enrichedModel
    ∃ (I G : MorphismProperty (EnrichedCat.{w, u, w} V)), IsSmall.{w} I ∧ IsSmall.{w} G ∧
      I.rlp = trivialFibrations (EnrichedCat.{w, u, w} V) ∧
      G.rlp = fibrations (EnrichedCat.{w, u, w} V) := by
  let := h.enrichedModel
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  obtain ⟨I, S, T, k, _, _, hI, _⟩ := h.exists_generators
  obtain ⟨P, _, hP⟩ := h.enrichedModel_exists_trivialCofibrationGenerators
  have hC : cofibrations (EnrichedCat.{w, u, w} V) =
      weakSaturation.{w} (ofHoms (enrichedGenerator.{w, w, u} S T k)) :=
    h.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations k hI).symm
  refine ⟨ofHoms (enrichedGenerator.{w, w, u} S T k), P, inferInstance, inferInstance, ?_, ?_⟩
  · rw [← rlp_weakSaturation.{w}, ← hC, cofibrations_rlp]
  · rw [← rlp_weakSaturation.{w}, ← hP, trivialCofibrations_rlp]

/-- Multiplying with a fixed object preserves weak equivalences in `Cat_S`, on the left. -/
theorem IsExcellentModelCategory.weakEquivalence_prod_map_id (h : IsExcellentModelCategory V) :
    letI := h.enrichedModel
    ∀ {C C' : EnrichedCat.{w, u, w} V} (F : C ⟶ C') (D : EnrichedCat.{w, u, w} V),
      WeakEquivalence F → WeakEquivalence (prod.map F (𝟙 D)) := by
  let := h.enrichedModel
  intro C C' F D hF
  have hT := weakEquivalence_enrichedTensorRight_map h.enrichedModel_weakEquivalences D F
  have e : prod.map F (𝟙 D) =
      (prodIsoTensorObj C D).hom ≫ tensorMap F (𝟙 D) ≫ (prodIsoTensorObj C' D).inv := by
    rw [← Category.assoc, ← prod_map_id_comp_prodIsoTensorObj, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [e]
  infer_instance

/-- Multiplying with a fixed object preserves weak equivalences in `Cat_S`, on the right. -/
theorem IsExcellentModelCategory.weakEquivalence_prod_map_id_left
    (h : IsExcellentModelCategory V) :
    letI := h.enrichedModel
    ∀ (C : EnrichedCat.{w, u, w} V) {D D' : EnrichedCat.{w, u, w} V} (G : D ⟶ D'),
      WeakEquivalence G → WeakEquivalence (prod.map (𝟙 C) G) := by
  let := h.enrichedModel
  intro C D D' G hG
  have := h.weakEquivalence_prod_map_id G C hG
  have e : prod.map (𝟙 C) G ≫ (prod.braiding C D').hom =
      (prod.braiding C D).hom ≫ prod.map G (𝟙 C) := by
    ext <;> simp
  rw [← weakEquivalence_postcomp_iff _ (prod.braiding C D').hom, e]
  infer_instance

/-- In `Cat_S`, for `S` excellent and Cartesian, the product of any two objects is a homotopy
product: it is weakly equivalent to the product of fibrant replacements. -/
theorem IsExcellentModelCategory.presentsHomotopyProduct_prod (h : IsExcellentModelCategory V) :
    letI := h.enrichedModel
    ∀ C D : EnrichedCat.{w, u, w} V,
      PresentsHomotopyProduct (prod.fst : C ⨯ D ⟶ C) (prod.snd : C ⨯ D ⟶ D) := by
  let := h.enrichedModel
  intro C D
  let iC := FibrantObject.HoCat.iResolutionObj C
  let iD := FibrantObject.HoCat.iResolutionObj D
  have h₁ := h.weakEquivalence_prod_map_id iC D inferInstance
  have h₂ := h.weakEquivalence_prod_map_id_left (FibrantObject.HoCat.resolutionObj C) iD
    inferInstance
  have e : prod.map iC iD = prod.map iC (𝟙 D) ≫ prod.map (𝟙 _) iD := by
    ext <;> simp
  have : WeakEquivalence (prod.map iC iD) := by
    rw [e]
    infer_instance
  rw [presentsHomotopyProduct_iff_of_weakEquivalence (a' := prod.fst) (b' := prod.snd)
    (prod.map iC iD) iC iD (by simp) (by simp)]
  exact fibrantProduct_isHomotopyProduct _ _

/-- In `Cat_S`, for `S` excellent and Cartesian, `C ← C ⊗ D → D` presents a homotopy product. -/
theorem IsExcellentModelCategory.presentsHomotopyProduct_tensor
    (h : IsExcellentModelCategory V) :
    letI := h.enrichedModel
    ∀ C D : EnrichedCat.{w, u, w} V, PresentsHomotopyProduct (tensorFst C D) (tensorSnd C D) := by
  let := h.enrichedModel
  intro C D
  rw [presentsHomotopyProduct_iff_of_weakEquivalence (a' := prod.fst) (b' := prod.snd)
    (prodIsoTensorObj C D).inv (𝟙 C) (𝟙 D) (by simp) (by simp)]
  exact h.presentsHomotopyProduct_prod C D

/-- **Condition (i) in the proof of HTT Proposition A.3.6.16.** Let `S` be excellent and
Cartesian, attach the walking arrow as in HTT Section A.3.5 and let `ψ` be a family of morphisms
of `C`. Then `C[W⁻¹] ← (C × D)[W'⁻¹] → D`, where `W'` consists of the morphisms `w × id_d`,
presents `(C × D)[W'⁻¹]` as a homotopy product of `C[W⁻¹]` and `D` in `Cat_S`. This combines
HTT Lemma A.3.5.14 (`weakEquivalence_tensorLocalizationMap`) with
`IsExcellentModelCategory.presentsHomotopyProduct_tensor`. -/
theorem IsExcellentModelCategory.presentsHomotopyProduct_tensorLocalization
    (h : IsExcellentModelCategory V) {E : EnrichedCat.{w, u, w} V}
    (i : walkingArrow (𝟙_ V) ⟶ E) (e : E ⟶ walkingIsomorphism V)
    (he : i ≫ e = walkingArrowToIsomorphism V)
    (hi : letI := h.enrichedModel; Cofibration i)
    (hwe : letI := h.enrichedModel; WeakEquivalence e)
    {C : EnrichedCat.{w, u, w} V} {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))
    (D : EnrichedCat.{w, u, w} V) :
    letI := h.enrichedModel
    PresentsHomotopyProduct (tensorLocalizationMap i ψ D ≫ tensorFst _ D)
      (tensorLocalizationMap i ψ D ≫ tensorSnd _ D) := by
  let := h.enrichedModel
  have := weakEquivalence_tensorLocalizationMap h i e he hi hwe ψ D
  rw [presentsHomotopyProduct_iff_of_weakEquivalence (a' := tensorFst _ D)
    (b' := tensorSnd _ D) (tensorLocalizationMap i ψ D) (𝟙 _) (𝟙 _) (by simp) (by simp)]
  exact h.presentsHomotopyProduct_tensor _ _

/-! ### Condition (iii) of A.3.6.15 for `Cat_S` -/

/-- **Condition (iii) in the proof of HTT Proposition A.3.6.16.** Let `S` be an excellent model
category whose monoidal structure is the Cartesian product. Then multiplication in `Cat_S`
preserves homotopy colimits in the sense of condition (∗) of HTT Definition A.3.6.5, for every
object `Y`: for projectively cofibrant diagrams `F, F'` indexed by a partially ordered set and
maps `a : F' ⟶ F`, `b : F' ⟶ Y` whose components `F'(j) ⟶ F(j) × Y` are weak equivalences,
`colim F ← colim F' → Y` presents a homotopy product. The proof uses HTT Theorem A.3.5.15
(`IsExcellentModelCategory.isHomotopyColimit_tensorRight`). -/
theorem IsExcellentModelCategory.multiplicationPreservesHomotopyColimits
    (h : IsExcellentModelCategory V) :
    letI := h.enrichedModel
    letI := h.isLocallyPresentable_enrichedCat
    ∀ Y : EnrichedCat.{w, u, w} V, MultiplicationPreservesHomotopyColimits.{w} Y := by
  let := h.enrichedModel
  let := h.isLocallyPresentable_enrichedCat
  intro Y J _ F F' hF hF' a b hab
  have := h.hasColimitsOfSize_enrichedCat
  -- `F'` is a projectively cofibrant replacement of `j ↦ F(j) × Y`.
  let φ : F' ⟶ F ⋙ enrichedTensorRight Y :=
    { app := fun j ↦ tensorLift (a.app j) (b.app j)
      naturality := fun j j' f ↦ tensor_hom_ext (by simp [a.naturality])
        (by simp) }
  have hφ (j : J) : WeakEquivalence (φ.app j) := by
    change WeakEquivalence (tensorLift (a.app j) (b.app j))
    rw [← prod_lift_comp_prodIsoTensorObj]
    have := hab j
    infer_instance
  let R : ProjectiveCofibrantReplacement (F ⋙ enrichedTensorRight Y) :=
    ⟨F', φ, (diagramWeakEquivalences_iff _).2 hφ,
      (isProjectivelyCofibrant_iff_projectivelyCofibrant _).2 hF'⟩
  -- Theorem A.3.5.15 makes the comparison `colim F' ⟶ colim F ⊗ Y` a weak equivalence.
  let c := (enrichedTensorRight Y).mapCocone (colimit.cocone F)
  have hc : IsHomotopyColimit c :=
    h.isHomotopyColimit_tensorRight F ((isProjectivelyCofibrant_iff_projectivelyCofibrant _).2 hF) Y
  obtain ⟨I, P, _, _, hI', hP'⟩ := h.enrichedModel_exists_rlpGenerators
  have hR : WeakEquivalence (R.comparison c) :=
    (isHomotopyColimit_iff_of_projectiveReplacement hI' hP' c R).1 hc
  rw [presentsHomotopyProduct_iff_of_weakEquivalence (a' := tensorFst (colimit F) Y)
    (b' := tensorSnd (colimit F) Y) (R.comparison c) (𝟙 _) (𝟙 _) ?_ ?_]
  · exact h.presentsHomotopyProduct_tensor _ _
  · refine colimit.hom_ext fun j ↦ ?_
    rw [Category.comp_id, ι_colimMap, R.ι_comparison_assoc]
    change a.app j ≫ colimit.ι F j =
      tensorLift (a.app j) (b.app j) ≫ tensorMap (colimit.ι F j) (𝟙 Y) ≫ tensorFst _ Y
    simp
  · refine colimit.hom_ext fun j ↦ ?_
    rw [Category.comp_id, colimitToConstant, colimit.ι_desc, R.ι_comparison_assoc]
    change b.app j =
      tensorLift (a.app j) (b.app j) ≫ tensorMap (colimit.ι F j) (𝟙 Y) ≫ tensorSnd _ Y
    simp

/-- **Condition (iii) of HTT Proposition A.3.6.15 for `Cat_S`.** For `S` excellent and
Cartesian, multiplication in `Cat_S` preserves homotopy colimits in the sense of HTT Definition
A.3.6.5, as used in the proof of HTT Proposition A.3.6.16. -/
theorem IsExcellentModelCategory.multiplicationPreservesHomotopyColimitsForAll
    (h : IsExcellentModelCategory V) :
    letI := h.enrichedModel
    letI := h.isLocallyPresentable_enrichedCat
    MultiplicationPreservesHomotopyColimitsForAll.{w} (EnrichedCat.{w, u, w} V) :=
  fun Y _ ↦ h.multiplicationPreservesHomotopyColimits Y

end Excellent

end

end HigherToposTheory.EnrichedModel
