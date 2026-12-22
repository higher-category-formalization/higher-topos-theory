module

public import HigherToposTheory.Chapter1.BousfieldLocalizationGenerators
public import HigherToposTheory.Chapter3.MarkedAnodyne

import all HigherToposTheory.Chapter1.BousfieldLocalizationGenerators
import all HigherToposTheory.Chapter1.LocalEquivalenceMappingFibrations
public import HigherToposTheory.Chapter1.CofibrantBousfieldGenerators
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import HigherToposTheory.Chapter1.SimplicialQuillenAdjunctionCriterion

/-!
# Closure properties of the local equivalences

[HTT Proposition A.3.7.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=926),
April 2017, printed pp. 908–910. This file holds the parts of the proof which work for an
arbitrary class `S` of maps in a left proper simplicial model category. Neither smallness of
`S` nor presentability of the category is used. For `W` the class of `S`-equivalences and `Cof`
the class of cofibrations:

* `Cof ⊓ W` is a left lifting class, hence weakly saturated;
* `W` is stable under cobase change along cofibrations;
* `Cof ⊓ W` is stable under tensoring with a simplicial set, and under the pushout-product
  with a monomorphism of simplicial sets;
* an `S`-equivalence between fibrant local objects is a weak equivalence of the original model.

The class `W` is `bousfieldWeakEquivalences`, defined for a class of maps in the original
category, as in the source.
-/

public section

open CategoryTheory CategoryTheory.Functor HomotopicalAlgebra Limits MonoidalCategory
open MonoidalClosed MorphismProperty Opposite SSet

universe w s v u

namespace HigherToposTheory

noncomputable section

variable {C : Type u} [Category.{v} C] [EnrichedOrdinaryCategory SSet.{s} C]

local notation "preₘ" => eHomWhiskerRight SSet

private theorem mono_whiskerLeft (K : SSet.{s}) {U V : SSet.{s}} (k : U ⟶ V) [Mono k] :
    Mono (K ◁ k) where
  right_cancellation f g h := by
    apply CartesianMonoidalCategory.hom_ext
    · simpa using congrArg (· ≫ CartesianMonoidalCategory.fst _ _) h
    · apply (cancel_mono k).1
      simpa using congrArg (· ≫ CartesianMonoidalCategory.snd _ _) h

/-- Enriched composition is balanced: a map `f` between the middle objects may be moved
from the first factor to the second. -/
@[reassoc]
theorem eHomWhiskerLeft_whiskerRight_eComp {X Y Y' Z : C} (f : Y ⟶ Y') :
    eHomWhiskerLeft SSet.{s} X f ▷ _ ≫ eComp SSet.{s} X Y' Z =
      _ ◁ eHomWhiskerRight SSet.{s} f Z ≫ eComp SSet.{s} X Y Z := by
  dsimp only [eHomWhiskerLeft, eHomWhiskerRight]
  simp only [MonoidalCategory.whiskerLeft_comp_assoc, comp_whiskerRight_assoc, whisker_assoc_symm,
    triangle_assoc_comp_left_inv_assoc, e_assoc', Category.assoc]

private theorem uncurried_naturality {A B P Q : C} {K : SSet.{s}} (i : A ⟶ B) (f : P ⟶ Q) (X : C)
    (a : K ⟶ (A ⟶[SSet.{s}] P)) (b : K ⟶ (B ⟶[SSet.{s}] Q))
    (h : a ≫ eHomWhiskerLeft SSet.{s} A f = b ≫ eHomWhiskerRight SSet.{s} i Q) :
    K ◁ eHomWhiskerRight SSet.{s} f X ≫ (a ⊗ₘ 𝟙 (P ⟶[SSet.{s}] X)) ≫ eComp SSet.{s} A P X =
      ((b ⊗ₘ 𝟙 (Q ⟶[SSet.{s}] X)) ≫ eComp SSet.{s} B Q X) ≫ eHomWhiskerRight SSet.{s} i X := by
  rw [tensorHom_id, tensorHom_id, Category.assoc, eComp_eHomWhiskerRight,
    ← comp_whiskerRight_assoc, ← h, comp_whiskerRight_assoc,
    eHomWhiskerLeft_whiskerRight_eComp, whisker_exchange_assoc]

namespace SimplicialTensorCotensor

variable (T : SimplicialTensorCotensor (C := C))

/-- The comparison from maps out of a tensor to the simplicial mapping space, whose
invertibility expresses that the tensor is an enriched one. -/
def tensorMappingComparison (A : C) (K : SSet.{s}) (X : C) :
    (((T.tensor.obj A).obj K) ⟶[SSet.{s}] X) ⟶ (ihom K).obj (A ⟶[SSet.{s}] X) :=
  curry ((((T.tensorHom.adj A).unit.app K) ⊗ₘ 𝟙 (((T.tensor.obj A).obj K) ⟶[SSet.{s}] X)) ≫
    eComp SSet.{s} A ((T.tensor.obj A).obj K) X)

instance (A : C) (K : SSet.{s}) (X : C) : IsIso (T.tensorMappingComparison A K X) :=
  T.isIso_tensor A X K

/-- The comparison is natural in the original object. -/
theorem tensorMappingComparison_naturality {A B : C} (i : A ⟶ B) (K : SSet.{s}) (X : C) :
    eHomWhiskerRight SSet.{s} ((T.tensor.map i).app K) X ≫ T.tensorMappingComparison A K X =
      T.tensorMappingComparison B K X ≫ (ihom K).map (eHomWhiskerRight SSet.{s} i X) := by
  let a : K ⟶ (A ⟶[SSet.{s}] ((T.tensor.obj A).obj K)) := (T.tensorHom.adj A).unit.app K
  let b : K ⟶ (B ⟶[SSet.{s}] ((T.tensor.obj B).obj K)) := (T.tensorHom.adj B).unit.app K
  have hunit : a ≫ eHomWhiskerLeft SSet.{s} A ((T.tensor.map i).app K) =
      b ≫ eHomWhiskerRight SSet.{s} i ((T.tensor.obj B).obj K) := by
    have h₁ := T.tensorHom.homEquiv_naturality_one i (𝟙 ((T.tensor.obj B).obj K))
    have h₂ := (T.tensorHom.adj A).homEquiv_unit (f := (T.tensor.map i).app K)
    have h₃ : T.tensorHom.homEquiv (𝟙 ((T.tensor.obj B).obj K)) = b :=
      (T.tensorHom.adj B).homEquiv_id K
    rw [Category.comp_id] at h₁
    exact h₂.symm.trans (h₁.trans (congrArg (· ≫ _) h₃))
  exact (curry_natural_left _ _).symm.trans
    ((congrArg curry (uncurried_naturality i ((T.tensor.map i).app K) X a b hunit)).trans
      (curry_natural_right _ _))

/-- If precomposition with `i` into `X` is a trivial Kan fibration, then so is precomposition
with `i ⊗ K`. -/
theorem precomp_tensor_rlp_monomorphisms {A B : C} (i : A ⟶ B) (K : SSet.{s}) (X : C)
    (h : (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet.{s} i X)) :
    (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet.{s} ((T.tensor.map i).app K) X) := by
  let e : Arrow.mk (eHomWhiskerRight SSet.{s} ((T.tensor.map i).app K) X) ≅
      Arrow.mk ((ihom K).map (eHomWhiskerRight SSet.{s} i X)) :=
    Arrow.isoMk (asIso (T.tensorMappingComparison B K X))
      (asIso (T.tensorMappingComparison A K X)) (T.tensorMappingComparison_naturality i K X).symm
  refine ((monomorphisms SSet.{s}).rlp.arrow_mk_iso_iff e).2 ?_
  intro U V k hk
  let : Mono k := hk
  apply ((ihom.adjunction K).hasLiftingProperty_iff k _).1
  exact h _ (mono_whiskerLeft K k)

end SimplicialTensorCotensor

variable [ModelCategory C] (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
  (S : MorphismProperty C)

set_option quotPrecheck false in
local notation "Qₘ" => (weakEquivalences C).Q

/-- The maps in `S` are `S`-equivalences. -/
theorem le_bousfieldWeakEquivalences : S ≤ bousfieldWeakEquivalences T hT S :=
  fun _ _ i hi X _ hX ↦ (isFibrantMappingLocal_bousfieldGenerators_iff T hT S X).1 hX i hi

/-- The original weak equivalences are `S`-equivalences. -/
theorem weakEquivalences_le_bousfieldWeakEquivalences :
    weakEquivalences C ≤ bousfieldWeakEquivalences T hT S := by
  intro _ _ i hi X _ _
  have : IsIso ((Qₘ).map i) := Localization.inverts _ _ i hi
  exact (derivedMappingInto T hT X).map_isIso _

/-- The `S`-equivalences satisfy two-out-of-three. -/
instance hasTwoOutOfThreeProperty_bousfieldWeakEquivalences :
    (bousfieldWeakEquivalences T hT S).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg X _ hX := by
    have := hf X hX
    have := hg X hX
    rw [Functor.map_comp, op_comp, Functor.map_comp]
    infer_instance
  of_postcomp f g hg hfg X _ hX := by
    have h₁ := hg X hX
    have h₂ := hfg X hX
    rw [Functor.map_comp, op_comp, Functor.map_comp] at h₂
    exact (isIso_comp_left_iff _ _).1 h₂
  of_precomp f g hf hfg X _ hX := by
    have h₁ := hf X hX
    have h₂ := hfg X hX
    rw [Functor.map_comp, op_comp, Functor.map_comp] at h₂
    exact (isIso_comp_right_iff _ _).1 h₂

section LeftLiftingClass

/-- Precomposition with `i` into a fixed target `X` lifts against `j` exactly when the
pushout-product of `i` and `j` extends over maps into `X`. -/
theorem hasLiftingProperty_pushoutProduct_terminal_iff {A B X : C} {K L : SSet.{s}}
    (i : A ⟶ B) (j : K ⟶ L) :
    HasLiftingProperty (T.pushoutProduct i j) (terminal.from X) ↔
      HasLiftingProperty j (eHomWhiskerRight SSet.{s} i X) := by
  let : ((eHomFunctor SSet.{s} C).obj (op A)).IsRightAdjoint := (T.tensorHom.adj A).isRightAdjoint
  let : ((eHomFunctor SSet.{s} C).obj (op B)).IsRightAdjoint := (T.tensorHom.adj B).isRightAdjoint
  exact T.tensorHom.hasLiftingProperty_iff _
    (PullbackObjObj.ofIsTerminal (eHomFunctor SSet.{s} C) i (terminal.from X) terminalIsTerminal)

/-- The maps against which one tests that a map is both a cofibration and an `S`-equivalence:
the trivial fibrations of the original model, and the cotensor comparisons
`X ^ L ⟶ X ^ K ×_{1 ^ K} 1 ^ L`, up to isomorphism the restrictions `X ^ L ⟶ X ^ K`, for `X`
fibrant and `S`-local and `K ⟶ L` a monomorphism of simplicial sets. -/
inductive bousfieldLiftingTests : MorphismProperty C where
  | trivialFibration {X Y : C} (p : X ⟶ Y) (hp : trivialFibrations C p) :
      bousfieldLiftingTests p
  | cotensor (X : C) [IsFibrant X] (hX : IsFibrantMappingLocal T hT (bousfieldGenerators S) X)
      {K L : SSet.{s}} (j : K ⟶ L) (hj : Mono j) :
      bousfieldLiftingTests (T.cotensorComparison j (terminal.from X))

/-- HTT A.3.7.1 describes the cofibrations which are `S`-equivalences by a single left lifting
property. The class `S` is arbitrary. -/
theorem cofibrations_inf_bousfieldWeakEquivalences_eq_llp (hL : IsLeftProper C) :
    cofibrations C ⊓ bousfieldWeakEquivalences T hT S = (bousfieldLiftingTests T hT S).llp := by
  ext A B i
  constructor
  · rintro ⟨hc, hw⟩ _ _ p hp
    let : Cofibration i := (cofibration_iff i).2 hc
    cases hp with
    | trivialFibration p hp =>
      rw [← cofibrations_rlp] at hp
      exact hp i hc
    | cotensor X hX j hj =>
      apply (T.hasLiftingProperty_cotensorComparison i j (terminal.from X)).1
      exact (hasLiftingProperty_pushoutProduct_terminal_iff T i j).2
        ((isDerivedLocalEquivalence_iff_mapping_trivialKanFibration T hT hL _ i).1 hw X hX j hj)
  · intro h
    have hc : cofibrations C i := by
      rw [← trivialFibrations_llp]
      exact fun _ _ p hp ↦ h p (.trivialFibration p hp)
    let : Cofibration i := (cofibration_iff i).2 hc
    refine ⟨hc, (isDerivedLocalEquivalence_iff_mapping_trivialKanFibration T hT hL _ i).2 ?_⟩
    intro X _ hX K L j hj
    exact (hasLiftingProperty_pushoutProduct_terminal_iff T i j).1
      ((T.hasLiftingProperty_cotensorComparison i j (terminal.from X)).2
        (h _ (.cotensor X hX j hj)))

/-- The cofibrations which are `S`-equivalences form a weakly saturated class. -/
theorem isWeaklySaturated_cofibrations_inf_bousfieldWeakEquivalences (hL : IsLeftProper C) :
    IsWeaklySaturated.{w} (cofibrations C ⊓ bousfieldWeakEquivalences T hT S) := by
  rw [cofibrations_inf_bousfieldWeakEquivalences_eq_llp T hT S hL]
  infer_instance

end LeftLiftingClass

/-- Part (2) of HTT A.3.7.3 for an arbitrary class `S`: the `S`-equivalences are stable under
cobase change along the original cofibrations. -/
theorem isStableUnderCobaseChangeAgainst_bousfieldWeakEquivalences (hL : IsLeftProper C) :
    (bousfieldWeakEquivalences T hT S).IsStableUnderCobaseChangeAgainst (cofibrations C) := by
  let W := bousfieldWeakEquivalences T hT S
  let := isWeaklySaturated_cofibrations_inf_bousfieldWeakEquivalences.{0} T hT S hL
  constructor
  intro A B i hi
  constructor
  intro A' B' i' j' j sq hj
  -- Factor `j` and push out the two factors in turn along `i`.
  let d := factorizationData (cofibrations C) (trivialFibrations C) j
  have hp : weakEquivalences C d.p := d.hp.2
  have hd : W d.i := W.of_postcomp _ _
    (weakEquivalences_le_bousfieldWeakEquivalences T hT S _ hp) (by rw [d.fac]; exact hj)
  have t := IsPushout.of_hasPushout d.i i
  have sq' : IsPushout (d.i ≫ d.p) i i' j' := by rw [d.fac]; exact sq.flip
  let u := sq'.of_left' t
  have h₁ : W (pushout.inr d.i i) :=
    ((cofibrations C ⊓ W).of_isPushout t.flip ⟨d.hi, hd⟩).2
  have hc : cofibrations C (pushout.inl d.i i) := (cofibrations C).of_isPushout t hi
  have h₂ := weakEquivalences_le_bousfieldWeakEquivalences T hT S _
    ((hL.isStableUnderCobaseChangeAlong _ hc).of_isPushout u.flip hp)
  have h := W.comp_mem _ _ h₁ h₂
  rwa [t.inr_desc] at h

/-! ### Tensors and pushout-products -/

/-- Tensoring with a simplicial set preserves the cofibrations which are `S`-equivalences. -/
theorem cofibrations_inf_bousfieldWeakEquivalences_tensor (hL : IsLeftProper C) {A B : C}
    (i : A ⟶ B) (hi : (cofibrations C ⊓ bousfieldWeakEquivalences T hT S) i) (K : SSet.{s}) :
    (cofibrations C ⊓ bousfieldWeakEquivalences T hT S) ((T.tensor.map i).app K) := by
  let : Cofibration i := (cofibration_iff i).2 hi.1
  let := T.cofibration_tensorObject hT.1 K i
  refine ⟨mem_cofibrations _, ?_⟩
  apply (isDerivedLocalEquivalence_iff_mapping_trivialKanFibration T hT hL _ _).2
  intro X _ hX
  exact T.precomp_tensor_rlp_monomorphisms i K X
    ((isDerivedLocalEquivalence_iff_mapping_trivialKanFibration T hT hL _ i).1 hi.2 X hX)

/-- The simplicial part of HTT A.3.7.3 for an arbitrary class `S`: the pushout-product of a
cofibration which is an `S`-equivalence with a monomorphism of simplicial sets is again a
cofibration and an `S`-equivalence. -/
theorem cofibrations_inf_bousfieldWeakEquivalences_pushoutProduct (hL : IsLeftProper C) {A B : C}
    (i : A ⟶ B) (hi : (cofibrations C ⊓ bousfieldWeakEquivalences T hT S) i)
    {K L : SSet.{s}} (j : K ⟶ L) [Mono j] :
    (cofibrations C ⊓ bousfieldWeakEquivalences T hT S) (T.pushoutProduct i j) := by
  let := isWeaklySaturated_cofibrations_inf_bousfieldWeakEquivalences.{0} T hT S hL
  let P := PushoutObjObj.ofHasPushout T.tensor i j
  have hK := cofibrations_inf_bousfieldWeakEquivalences_tensor T hT S hL i hi K
  have hL' := cofibrations_inf_bousfieldWeakEquivalences_tensor T hT S hL i hi L
  have hP := (cofibrations C ⊓ bousfieldWeakEquivalences T hT S).of_isPushout P.isPushout.flip hK
  refine ⟨(cofibration_iff _).1 (hT.1 i j ((cofibration_iff i).2 hi.1) inferInstance), ?_⟩
  exact (bousfieldWeakEquivalences T hT S).of_precomp P.inr P.ι hP.2 (by rw [P.inr_ι]; exact hL'.2)

/-! ### Fibrant local objects -/

/-- An `S`-equivalence between `S`-local fibrant objects is a weak equivalence of the original
model. -/
theorem weakEquivalence_of_bousfieldWeakEquivalences (hL : IsLeftProper C) {X Y : C}
    [IsFibrant X] [IsFibrant Y] (hX : IsFibrantMappingLocal T hT (bousfieldGenerators S) X)
    (hY : IsFibrantMappingLocal T hT (bousfieldGenerators S) Y) (f : X ⟶ Y)
    (hf : bousfieldWeakEquivalences T hT S f) : WeakEquivalence f := by
  let W := bousfieldWeakEquivalences T hT S
  let d := factorizationData (cofibrations C) (trivialFibrations C) f
  let : IsFibrant d.Z := isFibrant_of_fibration d.p
  have hZ := (isFibrantMappingLocal_iff_of_weakEquivalence T hT _ d.p).2 hY
  have hd : W d.i := W.of_postcomp _ _
    (weakEquivalences_le_bousfieldWeakEquivalences T hT S _ d.hp.2) (by rw [d.fac]; exact hf)
  have h := (isDerivedLocalEquivalence_iff_mapping_trivialKanFibration T hT hL _ d.i).1 hd
  have : WeakEquivalence d.i :=
    T.weakEquivalence_of_precomp_rlp_monomorphisms_of_replacement hT d.i (𝟙 _) (𝟙 _) d.i
      (by simp) (h X hX) (h d.Z hZ)
  rw [← d.fac]
  infer_instance

/-- A fibrant object is `S`-local if maps into it extend along the pushout-products of the
boundary inclusions with cofibrant replacements of the maps in `S`. The replacement
`CofibrantGeneratorReplacement.ofHom` of HTT A.3.7.5 is a cofibration between cofibrant
objects, weakly equivalent to the given map. -/
theorem isFibrantMappingLocal_of_hasLiftingProperty (X : C) [IsFibrant X]
    (h : ∀ ⦃A B : C⦄ (f : A ⟶ B), S f → ∀ n : ℕ, HasLiftingProperty
      (T.pushoutProduct (CofibrantGeneratorReplacement.ofHom f).hom (boundary.{s} n).ι)
      (terminal.from X)) :
    IsFibrantMappingLocal T hT (bousfieldGenerators S) X := by
  rw [isFibrantMappingLocal_bousfieldGenerators_iff]
  intro A B f hf
  let r := CofibrantGeneratorReplacement.ofHom f
  apply (r.isIso_map_op_iff (derivedMappingInto T hT X)).2
  apply (isIso_derivedMappingInto_map_iff T hT X r.hom).2
  let : ModelCategory SSet.{s} := kanQuillenModelCategory
  refine (weakEquivalence_iff (eHomWhiskerRight SSet.{s} r.hom X)).1 (weakOfRlp ?_)
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact (hasLiftingProperty_pushoutProduct_terminal_iff T r.hom _).1 (h f hf n)

/-- The cofibrant replacement of a map in `S` is a cofibration and an `S`-equivalence. -/
theorem cofibrations_inf_bousfieldWeakEquivalences_ofHom {A B : C} (f : A ⟶ B) (hf : S f) :
    (cofibrations C ⊓ bousfieldWeakEquivalences T hT S)
      (CofibrantGeneratorReplacement.ofHom f).hom := by
  let r := CofibrantGeneratorReplacement.ofHom f
  let W := bousfieldWeakEquivalences T hT S
  have hr {U V : C} (g : U ⟶ V) [WeakEquivalence g] : W g :=
    weakEquivalences_le_bousfieldWeakEquivalences T hT S g (mem_weakEquivalences g)
  refine ⟨mem_cofibrations r.hom, W.of_postcomp r.hom r.right (hr _) ?_⟩
  rw [r.square]
  exact W.comp_mem _ _ (hr _) (le_bousfieldWeakEquivalences T hT S f hf)

open scoped Simplicial in
/-- Part (3) of HTT A.3.7.3 for an arbitrary class `S`, in terms of lifting: maps into `X`
extend along every cofibration which is an `S`-equivalence exactly when `X` is fibrant in the
original model and `S`-local. -/
theorem rlp_cofibrations_inf_bousfieldWeakEquivalences_iff (hL : IsLeftProper C) (X : C) :
    (cofibrations C ⊓ bousfieldWeakEquivalences T hT S).rlp (terminal.from X) ↔
      ∃ _ : IsFibrant X, IsFibrantMappingLocal T hT (bousfieldGenerators S) X := by
  constructor
  · intro h
    have hX : IsFibrant X := by
      rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp]
      exact antitone_rlp (inf_le_inf_left _
        (weakEquivalences_le_bousfieldWeakEquivalences T hT S)) _ h
    refine ⟨hX, isFibrantMappingLocal_of_hasLiftingProperty T hT S X fun A B f hf n ↦ ?_⟩
    exact h _ (cofibrations_inf_bousfieldWeakEquivalences_pushoutProduct T hT S hL _
      (cofibrations_inf_bousfieldWeakEquivalences_ofHom T hT S f hf) _)
  · rintro ⟨_, hX⟩ A B i ⟨hc, hw⟩
    let : Cofibration i := (cofibration_iff i).2 hc
    have hLift :=
      (isDerivedLocalEquivalence_iff_mapping_trivialKanFibration T hT hL _ i).1 hw X hX
    let a := initial.to (Δ[0] : SSet.{s})
    let : HasLiftingProperty a (eHomWhiskerRight SSet.{s} i X) := hLift a (by infer_instance)
    constructor
    intro f g sq
    let r : CommSq (initial.to _) a (eHomWhiskerRight SSet.{s} i X) (mappingVertexEquiv A X f) :=
      ⟨initialIsInitial.hom_ext _ _⟩
    refine ⟨⟨⟨(mappingVertexEquiv B X).symm r.lift, ?_, terminalIsTerminal.hom_ext _ _⟩⟩⟩
    apply (mappingVertexEquiv A X).injective
    rw [mappingVertexEquiv_pre, Equiv.apply_symm_apply]
    exact r.fac_right

end

end HigherToposTheory
