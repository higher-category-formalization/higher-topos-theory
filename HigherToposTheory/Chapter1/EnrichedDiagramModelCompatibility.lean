module

public import HigherToposTheory.Chapter1.EnrichedDiagramModels
public import HigherToposTheory.Chapter1.EnrichedDiagramTensors
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Compatibility of the enriched diagram model structures

HTT Remark A.3.3.4. The injective proof evaluates the tensor pushout-product.
The projective proof evaluates the cotensor pullback map and uses the tensor–cotensor
adjunction to transpose lifts.
-/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Category Limits Opposite MorphismProperty HomotopicalAlgebra

universe u v w a h

namespace HigherToposTheory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]

namespace EnrichedCotensors

variable (S : EnrichedCotensors V A) (T : EnrichedTensors V A)

/-- Cotensoring is contravariant in the parameter. Its restriction maps are the
right mates of the tensor parameter maps. -/
@[expose] def cotensorMateBifunctor : Vᵒᵖ ⥤ A ⥤ A where
  obj K := S.cotensorCoefficient T K.unop
  map {K L} j := conjugateEquiv (S.tensorCotensorAdjunction T K.unop)
    (S.tensorCotensorAdjunction T L.unop) (T.tensorBifunctor.flip.map j.unop)
  map_id K := by erw [unop_id, CategoryTheory.Functor.map_id, conjugateEquiv_id]
  map_comp j k := by erw [unop_comp, CategoryTheory.Functor.map_comp, conjugateEquiv_comp]

/-- The two-variable adjunction for the chosen tensors and cotensors. -/
def tensorCotensorParametrizedAdjunction :
    T.tensorBifunctor.flip ⊣₂ S.cotensorMateBifunctor T :=
  ParametrizedAdjunction.mk' (S.tensorCotensorAdjunction T) (by
    intro K L j X Y f
    apply ((S.tensorCotensorAdjunction T K).homEquiv X Y).symm.injective
    erw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_comp, assoc]
    change _ = (T.tensorCoefficient K).map
        ((S.tensorCotensorAdjunction T L).homEquiv X Y f) ≫
      ((T.tensorCoefficient K).map
        ((conjugateEquiv (S.tensorCotensorAdjunction T L) (S.tensorCotensorAdjunction T K)
          (T.tensorBifunctor.flip.map j)).app Y) ≫ _)
    erw [conjugateEquiv_counit, (T.tensorBifunctor.flip.map j).naturality_assoc,
      ← Adjunction.homEquiv_counit, Equiv.symm_apply_apply])

@[simp]
theorem tensorCotensorAdjunction_homEquiv_apply (K : V) (X Y : A) (f : T.tensor X K ⟶ Y) :
    (S.tensorCotensorAdjunction T K).homEquiv X Y f = S.tensorCotensorHomEquiv T K X Y f := by
  unfold tensorCotensorAdjunction Adjunction.adjunctionOfEquivRight
  erw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The restriction map is the transpose of tensoring the parameter map followed by
the counit at the larger parameter. -/
theorem cotensorMateBifunctor_map_app {K L : V} (j : K ⟶ L) (Y : A) :
    ((S.cotensorMateBifunctor T).map j.op).app Y =
      S.tensorCotensorHomEquiv T K (S.cotensor Y L) Y
        ((T.tensorParameter (S.cotensor Y L)).map j ≫ (S.tensorCotensorAdjunction T L).counit.app Y) := by
  erw [← tensorCotensorAdjunction_homEquiv_apply, ← Equiv.symm_apply_eq, Adjunction.homEquiv_counit]
  exact conjugateEquiv_counit _ _ _ _

end EnrichedCotensors

namespace EnrichedTensors

variable [ModelCategory V] [ModelCategory A] {T : EnrichedTensors V A}
  (S : EnrichedCotensors V A)

/-- The cotensor form of the pushout-product axiom, for a supplied pullback square. -/
theorem IsModelCompatible.cotensor_fibration (hT : T.IsModelCompatible)
    {K L : V} {X Y : A} (j : K ⟶ L) (p : X ⟶ Y)
    (Q : (S.cotensorMateBifunctor T).PullbackObjObj j p)
    (hj : cofibrations V j) (hp : fibrations A p) :
    fibrations A Q.π ∧
      ((weakEquivalences V j ∨ weakEquivalences A p) → weakEquivalences A Q.π) := by
  let adj := S.tensorCotensorParametrizedAdjunction T
  constructor
  · rw [← trivialCofibrations_rlp]
    intro U W i hi
    let P := Functor.PushoutObjObj.ofHasPushout T.tensorBifunctor i j
    have h := hT i j P hi.1 hj
    exact (adj.hasLiftingProperty_iff P.flip Q).mp
      (hasLiftingProperty_of_wfs (W₁ := trivialCofibrations A) _ _ ⟨h.1, h.2 (Or.inl hi.2)⟩ hp)
  · intro hw
    suffices ht : trivialFibrations A Q.π from ht.2
    rw [← cofibrations_rlp]
    intro U W i hi
    let P := Functor.PushoutObjObj.ofHasPushout T.tensorBifunctor i j
    have h := hT i j P hi hj
    apply (adj.hasLiftingProperty_iff P.flip Q).mp
    rcases hw with hw | hw
    · exact hasLiftingProperty_of_wfs (W₁ := trivialCofibrations A) _ _ ⟨h.1, h.2 (Or.inr hw)⟩ hp
    · exact hasLiftingProperty_of_wfs (W₂ := trivialFibrations A) _ _ h.1 ⟨hp, hw⟩

end EnrichedTensors

namespace EnrichedFunctorCategory

variable [BraidedCategory V] [MonoidalClosed V]
  {C : Type w} [EnrichedCategory V C] [HasProductsOfShape C V] [HasProductsOfShape (C × C) V]
  [HasEqualizers V]

local notation "D" => EnrichedFunctorCategory V C A

variable (T : EnrichedTensors V A) (S : EnrichedCotensors V A)

/-- Evaluation carries a cotensor restriction map to the target restriction map. -/
@[simp]
theorem diagramCotensors_parameterMap_component {K L : V} (j : K ⟶ L) (G : D) (x : C) :
    component ((((diagramCotensors S).cotensorMateBifunctor (diagramTensors T)).map j.op).app G) x =
      ((S.cotensorMateBifunctor T).map j.op).app (G.toEnrichedFunctor.obj x) := by
  erw [EnrichedCotensors.cotensorMateBifunctor_map_app, EnrichedCotensors.cotensorMateBifunctor_map_app,
    diagramTensorCotensorHomEquiv_component, component_comp, diagramTensors_parameterMap_component]
  congr 2
  let F : D := (diagramCotensors S).cotensor G L
  let adj := (diagramCotensors (C := C) S).tensorCotensorAdjunction (diagramTensors T) L
  let adj' := S.tensorCotensorAdjunction T L
  apply (adj'.homEquiv (F.toEnrichedFunctor.obj x) (G.toEnrichedFunctor.obj x)).injective
  have eq := diagramTensorCotensorHomEquiv_component T S F G L (adj.counit.app G) x
  have h (B : A) : (adj'.homEquiv _ B) (adj'.counit.app B) = 𝟙 _ :=
    ((adj'.homEquiv _ B).symm_apply_eq.mp (adj'.homEquiv_symm_id B)).symm
  have hd : (adj.homEquiv F G) (adj.counit.app G) = 𝟙 F :=
    ((adj.homEquiv F G).symm_apply_eq.mp (adj.homEquiv_symm_id G)).symm
  erw [← EnrichedCotensors.tensorCotensorAdjunction_homEquiv_apply (diagramCotensors S) (diagramTensors T)
      L F G (adj.counit.app G),
    ← EnrichedCotensors.tensorCotensorAdjunction_homEquiv_apply S T L _ _ (component (adj.counit.app G) x),
    hd, component_id] at eq
  exact eq.symm.trans (h (G.toEnrichedFunctor.obj x)).symm

include S in
/-- The diagram tensor preserves colimits separately in both variables, as a left
adjoint to the enriched hom in one variable and the cotensor in the other. -/
theorem diagramTensorBifunctor_isLeftAdjoint (F : D) (K : V) :
    ((diagramTensors T).tensorBifunctor.obj F).IsLeftAdjoint ∧
    ((diagramTensors (C := C) T).tensorBifunctor.flip.obj K).IsLeftAdjoint :=
  ⟨((diagramTensors T).tensorParameterAdjunction F).isLeftAdjoint,
   ((diagramCotensors (C := C) S).tensorCotensorParametrizedAdjunction (diagramTensors T)).adj K
      |>.isLeftAdjoint⟩

section Model

variable [ModelCategory V] [ModelCategory A] [ModelCategory (EnrichedFunctorCategory V C A)]

include S in
/-- Evaluation of a supplied tensor pushout square, using its original inclusions and comparison. -/
def evaluateTensorPushout {F G : D} {K L : V} {i : F ⟶ G} {j : K ⟶ L}
    (P : (diagramTensors T).tensorBifunctor.PushoutObjObj i j) (x : C) :
    T.tensorBifunctor.PushoutObjObj (component i x) j where
  pt := P.pt.toEnrichedFunctor.obj x
  inl := component P.inl x
  inr := component P.inr x
  isPushout := by
    let (B : A) : ((eHomFunctor V A).flip.obj B).IsRightAdjoint :=
      (S.cotensorParameterAdjunction B).isRightAdjoint
    let : PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (A := A) x) :=
      evaluation_preservesColimitsOfShape x
    have eq := P.isPushout.map (evaluation x)
    change IsPushout (component ((diagramTensors T).coefficientMap i K) x)
      (component (((diagramTensors T).tensorParameter F).map j) x)
      (component P.inl x) (component P.inr x) at eq
    erw [diagramTensors_coefficientMap_component, diagramTensors_parameterMap_component] at eq
    exact eq
  ι := component P.ι x
  inl_ι := by
    rw [← component_comp, P.inl_ι]
    exact diagramTensors_parameterMap_component T G j x
  inr_ι := by
    rw [← component_comp, P.inr_ι]
    exact diagramTensors_coefficientMap_component T i L x

include T in
/-- Evaluation of a supplied cotensor pullback square, using its original projections and comparison. -/
def evaluateCotensorPullback {F G : D} {K L : V} {j : K ⟶ L} {p : F ⟶ G}
    (Q : ((diagramCotensors S).cotensorMateBifunctor (diagramTensors T)).PullbackObjObj j p) (x : C) :
    (S.cotensorMateBifunctor T).PullbackObjObj j (component p x) where
  pt := Q.pt.toEnrichedFunctor.obj x
  fst := component Q.fst x
  snd := component Q.snd x
  isPullback := by
    let (B : A) : (eCoyoneda V B).IsRightAdjoint := (T.tensorParameterAdjunction B).isRightAdjoint
    let : Enriched.HasConicalLimitsOfShape WalkingCospan V A := ⟨fun _ ↦ {}⟩
    let : PreservesLimitsOfShape WalkingCospan (evaluation (V := V) (A := A) x) :=
      evaluation_preservesLimitsOfShape x
    have eq := Q.isPullback.map (evaluation x)
    change IsPullback (component Q.fst x) (component Q.snd x)
      (component (((diagramCotensors S).cotensorCoefficient (diagramTensors T) K).map p) x)
      (component ((((diagramCotensors S).cotensorMateBifunctor (diagramTensors T)).map j.op).app G) x) at eq
    erw [diagramCotensors_coefficientMap_component, diagramCotensors_parameterMap_component] at eq
    exact eq
  π := component Q.π x
  π_fst := by
    rw [← component_comp, Q.π_fst]
    exact diagramCotensors_parameterMap_component T S j F x
  π_snd := by
    rw [← component_comp, Q.π_snd]
    exact diagramCotensors_coefficientMap_component T S p L x

include S in
/-- The original injective structure satisfies the tensor pushout-product axiom. -/
theorem diagramTensors_isModelCompatible_injective (hT : T.IsModelCompatible)
    (hcof : cofibrations D = injectiveCofibrations)
    (hweak : weakEquivalences D = diagramWeakEquivalences) :
    (diagramTensors (C := C) T).IsModelCompatible := by
  intro F G K L i j P hi hj
  have hc (x : C) : cofibrations A (component i x) := (hcof ▸ hi : injectiveCofibrations i) x
  have h (x : C) := hT (component i x) j (evaluateTensorPushout T S P x) (hc x) hj
  constructor
  · rw [hcof]
    exact fun x ↦ (h x).1
  · rw [hweak]
    intro hw x
    exact (h x).2 (hw.imp (fun h ↦ h x) id)

include S in
/-- The original projective structure satisfies the cotensor fibration test, with
triviality when either input is weak. -/
theorem diagramCotensors_fibration_projective (hT : T.IsModelCompatible)
    (hfib : fibrations D = projectiveFibrations)
    (hweak : weakEquivalences D = diagramWeakEquivalences)
    {K L : V} {F G : D} (j : K ⟶ L) (p : F ⟶ G)
    (Q : ((diagramCotensors S).cotensorMateBifunctor (diagramTensors T)).PullbackObjObj j p)
    (hj : cofibrations V j) (hp : fibrations D p) :
    fibrations D Q.π ∧
      ((weakEquivalences V j ∨ weakEquivalences D p) → weakEquivalences D Q.π) := by
  have hf (x : C) : fibrations A (component p x) := (hfib ▸ hp : projectiveFibrations p) x
  have h (x : C) :=
    hT.cotensor_fibration S j (component p x) (evaluateCotensorPullback T S Q x) hj (hf x)
  constructor
  · rw [hfib]
    exact fun x ↦ (h x).1
  · rw [hweak]
    intro hw x
    exact (h x).2 (hw.imp id (fun h ↦ h x))

include S in
/-- The original projective structure satisfies the tensor pushout-product axiom.
The proof uses the cotensor map for the supplied tensor square via the two-variable adjunction. -/
theorem diagramTensors_isModelCompatible_projective (hT : T.IsModelCompatible)
    (hfib : fibrations D = projectiveFibrations)
    (hweak : weakEquivalences D = diagramWeakEquivalences) :
    (diagramTensors (C := C) T).IsModelCompatible := by
  intro F G K L i j P hi hj
  let R := (diagramCotensors (C := C) S).cotensorMateBifunctor (diagramTensors T)
  let adj := (diagramCotensors (C := C) S).tensorCotensorParametrizedAdjunction (diagramTensors T)
  constructor
  · rw [← trivialFibrations_llp]
    intro X Y p hp
    let Q := Functor.PullbackObjObj.ofHasPullback R j p
    have h := diagramCotensors_fibration_projective T S hT hfib hweak j p Q hj hp.1
    exact (adj.hasLiftingProperty_iff P.flip Q).mpr
      (hasLiftingProperty_of_wfs (W₂ := trivialFibrations D) _ _ hi ⟨h.1, h.2 (Or.inr hp.2)⟩)
  · intro hw
    suffices ht : trivialCofibrations D P.ι from ht.2
    rw [← fibrations_llp]
    intro X Y p hp
    let Q := Functor.PullbackObjObj.ofHasPullback R j p
    have h := diagramCotensors_fibration_projective T S hT hfib hweak j p Q hj hp
    apply (adj.hasLiftingProperty_iff P.flip Q).mpr
    rcases hw with hw | hw
    · exact hasLiftingProperty_of_wfs (W₁ := trivialCofibrations D) _ _ ⟨hi, hw⟩ h.1
    · exact hasLiftingProperty_of_wfs (W₂ := trivialFibrations D) _ _ hi ⟨h.1, h.2 (Or.inl hw)⟩

end Model

include S in
/-- HTT Remark A.3.3.4. The original projective and injective combinatorial structures
from Proposition A.3.3.2 are compatible with the same pointwise enriched tensors and cotensors. -/
theorem exists_compatibleEnrichedDiagramModelStructures [ModelCategory V] [ModelCategory A]
    [IsLocallyPresentable.{w} A] (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    ∃ (P M : ModelCategory D) (K L : MorphismProperty D) (_ : IsSmall.{w} K) (_ : IsSmall.{w} L),
      IsLocallyPresentable.{w} D ∧
      (letI := P
       cofibrations D = projectiveCofibrations ∧
       weakEquivalences D = diagramWeakEquivalences ∧
       fibrations D = projectiveFibrations ∧
       cofibrations D = weakSaturation.{w} (evaluationGenerators (fun x : C ↦ T.freeEvaluation x) I) ∧
       trivialCofibrations D =
         weakSaturation.{w} (evaluationGenerators (fun x : C ↦ T.freeEvaluation x) J) ∧
       (diagramTensors (C := C) T).IsModelCompatible) ∧
      (letI := M
       cofibrations D = injectiveCofibrations ∧
       weakEquivalences D = diagramWeakEquivalences ∧
       fibrations D = injectiveFibrations ∧
       cofibrations D = weakSaturation.{w} K ∧
       trivialCofibrations D = weakSaturation.{w} L ∧
       (diagramTensors (C := C) T).IsModelCompatible) := by
  obtain ⟨P, M, K, L, hK, hL, hD, hP, hM⟩ :=
    exists_enrichedDiagramModelStructures (C := C) T S hV hT I J hI hJ
  refine ⟨P, M, K, L, hK, hL, hD, ?_, ?_⟩
  · let := P
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2,
      diagramTensors_isModelCompatible_projective T S hT hP.2.2.1 hP.2.1⟩
  · let := M
    exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2,
      diagramTensors_isModelCompatible_injective T S hT hM.1 hM.2.1⟩

end EnrichedFunctorCategory

end HigherToposTheory
