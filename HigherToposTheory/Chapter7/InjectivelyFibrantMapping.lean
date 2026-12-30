module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Mapping complexes into injectively fibrant diagrams

Let `F` be a diagram of simplicial sets which is fibrant for the injective model structure.
Precomposition with an objectwise weak equivalence `P ⟶ Q` is then a weak equivalence
`Map(Q, F) ⟶ Map(P, F)` of mapping complexes, without any cofibrancy condition on `P` and `Q`
(`weakEquivalence_mappingPrecomp_of_isInjectivelyFibrant`). This is the injective counterpart
of `weakEquivalence_mappingPrecomp`, and part of the statement that the injective model
structure is simplicial, see
[HTT Remark A.3.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=888).
-/

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] kanQuillenModelCategory

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

variable {C : Type u} [SmallCategory C]

/-- An injectively fibrant diagram of simplicial sets has Kan complexes as its values. -/
theorem kanComplex_obj_of_isInjectivelyFibrant {F : C ⥤ SSet.{u}} (hF : IsInjectivelyFibrant F)
    (c : C) : (F.obj c).KanComplex := by
  let t := Functor.isTerminalConst C (terminalIsTerminal (C := SSet.{u}))
  have h : Fibration ((t.from F).app c) := by
    rw [fibration_iff, ← trivialCofibrations_rlp]
    intro X Y i hi
    apply ((evaluationAdjunctionRight SSet.{u} c).hasLiftingProperty_iff i (t.from F)).1
    apply hF
    have hd (d : C) : trivialCofibrations SSet.{u} (((evaluationLeftAdjoint _ c).map i).app d) := by
      rw [← fibrations_llp]
      intro A B p hp
      have : HasLiftingProperty i p := by
        rw [← fibrations_llp] at hi
        exact hi _ hp
      change HasLiftingProperty (Limits.Sigma.map fun _ : c ⟶ d ↦ i) p
      infer_instance
    exact ⟨fun d ↦ (hd d).1, fun d ↦ (hd d).2⟩
  exact (isFibrant_iff_of_isTerminal _ terminalIsTerminal).2 h

/-- The square whose gap map is the objectwise pushout-product of `f` and `i`. -/
private theorem tensor_square {P Q : C ⥤ SSet.{u}} (f : P ⟶ Q) {K L : SSet.{u}} (i : K ⟶ L) :
    presheafTensorMapLeft f K ≫ presheafTensorMapRight Q i =
      presheafTensorMapRight P i ≫ presheafTensorMapLeft f L := by
  apply NatTrans.ext
  funext c
  exact (whisker_exchange (f.app c) i).symm

/-- The objectwise pushout-product of an objectwise trivial cofibration and a monomorphism is an
objectwise trivial cofibration. -/
private theorem pushoutProduct_trivialCofibration {P Q : C ⥤ SSet.{u}} (f : P ⟶ Q)
    (hf : ∀ c, trivialCofibrations SSet.{u} (f.app c)) {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    (c : C) :
    trivialCofibrations SSet.{u} ((pushout.desc (presheafTensorMapRight Q i)
      (presheafTensorMapLeft f L) (tensor_square f i)).app c) := by
  let e := (evaluation C SSet.{u}).obj c
  have h := (IsPushout.of_hasPushout (presheafTensorMapLeft f K)
    (presheafTensorMapRight P i)).map e
  let S : (curriedTensor SSet.{u}).PushoutObjObj (f.app c) i :=
    { pt := (pushout (presheafTensorMapLeft f K) (presheafTensorMapRight P i)).obj c
      inl := (pushout.inl (presheafTensorMapLeft f K) (presheafTensorMapRight P i)).app c
      inr := (pushout.inr (presheafTensorMapLeft f K) (presheafTensorMapRight P i)).app c
      isPushout := h
      ι := (pushout.desc (presheafTensorMapRight Q i)
        (presheafTensorMapLeft f L) (tensor_square f i)).app c
      inl_ι := NatTrans.congr_app (pushout.inl_desc _ _ (tensor_square f i)) c
      inr_ι := NatTrans.congr_app (pushout.inr_desc _ _ (tensor_square f i)) c }
  exact (kanQuillen_cartesian_pushoutProduct S ((cofibration_iff _).2 (hf c).1)
    ((modelCategoryQuillen.cofibration_iff i).2 inferInstance)).2
      (.inl ((weakEquivalence_iff _).2 (hf c).2))

private theorem mappingPrecomp_of_trivialCofibration {F P Q : C ⥤ SSet.{u}}
    (hF : IsInjectivelyFibrant F) (f : P ⟶ Q)
    (hf : ∀ c, trivialCofibrations SSet.{u} (f.app c)) :
    simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp F f) := by
  have h : (monomorphisms SSet.{u}).rlp (simplicialPresheafMappingPrecomp F f) := by
    intro K L i hi
    let : Mono i := hi
    constructor
    intro a b sq
    let eP := simplicialPresheafMappingHomEquiv P F
    let eQ := simplicialPresheafMappingHomEquiv Q F
    have w : presheafTensorMapLeft f K ≫ eQ K a = presheafTensorMapRight P i ≫ eP L b := by
      rw [← simplicialPresheafMappingHomEquiv_precomp, sq.w,
        simplicialPresheafMappingHomEquiv_parameter]
    let j := pushout.desc (presheafTensorMapRight Q i) (presheafTensorMapLeft f L)
      (tensor_square f i)
    let t := Functor.isTerminalConst C (terminalIsTerminal (C := SSet.{u}))
    have hj := pushoutProduct_trivialCofibration f hf i
    let : HasLiftingProperty j (t.from F) := hF j ⟨fun c ↦ (hj c).1, fun c ↦ (hj c).2⟩
    let sq' : CommSq (pushout.desc (eQ K a) (eP L b) w) j (t.from F) (t.from _) :=
      ⟨t.hom_ext _ _⟩
    refine ⟨⟨(eQ L).symm sq'.lift, ?_, ?_⟩⟩
    · apply (eQ K).injective
      rw [simplicialPresheafMappingHomEquiv_parameter, Equiv.apply_symm_apply,
        ← pushout.inl_desc _ _ (tensor_square f i), Category.assoc, sq'.fac_left,
        pushout.inl_desc]
    · apply (eP L).injective
      rw [simplicialPresheafMappingHomEquiv_precomp, Equiv.apply_symm_apply,
        ← pushout.inr_desc _ _ (tensor_square f i), Category.assoc, sq'.fac_left,
        pushout.inr_desc]
  rw [← modelCategoryQuillen.cofibrations_eq, cofibrations_rlp] at h
  exact h.2

/-- Precomposition with an objectwise weak equivalence is a weak equivalence of mapping complexes
into an injectively fibrant diagram. -/
theorem weakEquivalence_mappingPrecomp_of_isInjectivelyFibrant {F P Q : C ⥤ SSet.{u}}
    (hF : IsInjectivelyFibrant F) (f : P ⟶ Q)
    (hf : ∀ c, simplicialGeometricWeakEquivalences (f.app c)) :
    simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp F f) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  have hI : SSet.modelCategoryQuillen.I.{u}.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  obtain ⟨M, _, _, _, _, hcof, hweak, _, _⟩ := exists_injectiveDiagramModelCategory C SSet.{u}
    SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J hI
    SSet.modelCategoryQuillen.fibrations_eq.symm
  let := M
  have cof (X : C ⥤ SSet.{u}) : IsCofibrant X := by
    rw [isCofibrant_iff_of_isInitial _ (Functor.isInitialConst C initialIsInitial),
      cofibration_iff, hcof]
    intro c
    rw [initial.hom_ext (((Functor.isInitialConst C initialIsInitial).to X).app c)
      (initial.to (X.obj c))]
    exact (cofibration_iff _).1 ((modelCategoryQuillen.cofibration_iff _).2 inferInstance)
  have triv {X Y : C ⥤ SSet.{u}} (g : X ⟶ Y) [Cofibration g] [WeakEquivalence g] :
      simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp F g) := by
    have hg := mem_trivialCofibrations g
    rw [trivialCofibrations, hcof, hweak] at hg
    exact mappingPrecomp_of_trivialCofibration hF g fun c ↦ ⟨hg.1 c, hg.2 c⟩
  have : WeakEquivalence f := (weakEquivalence_iff f).2 (hweak ▸ hf)
  let := cof P
  let := cof Q
  obtain ⟨h⟩ := (inferInstance : Nonempty (CofibrantBrownFactorization f))
  have hp : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp F h.p) :=
    simplicialGeometricWeakEquivalences.of_postcomp _ _ (triv h.s) (by
      rw [← simplicialPresheafMappingPrecomp_comp, h.s_p, simplicialPresheafMappingPrecomp_id]
      exact simplicialGeometricWeakEquivalences.id_mem _)
  rw [← h.fac, simplicialPresheafMappingPrecomp_comp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hp (triv h.i)

end

end HigherToposTheory
