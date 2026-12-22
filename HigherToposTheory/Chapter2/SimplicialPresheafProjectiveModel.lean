module

public import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
public import HigherToposTheory.Chapter1.EnrichedDiagramModels
public import HigherToposTheory.Chapter1.EnrichedDiagramQuillenRestriction
public import HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
public import HigherToposTheory.Chapter2.CoherentDiagramProjective
public import HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
import all HigherToposTheory.Chapter1.EnrichedDiagramModels
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
import HigherToposTheory.Chapter1.GeometricKanLifting
import Mathlib.AlgebraicTopology.ModelCategory.Transport
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Projective model structure on simplicial diagrams and presheaves

Specialize [HTT Proposition A.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=888)
and [HTT Proposition A.3.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=889)
to the Cartesian self-enrichment of simplicial sets with the Kan–Quillen model
structure, and transport the resulting projective model structure along the
canonical equivalence between `SimplicialPresheafDiagram B` and
`EnrichedFunctorCategory SSet.{u} Bᵒᵖ SSet.{u}`.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- The Cartesian self-enrichment of `SSet.{u}` as an `EnrichedOrdinaryCategory`. -/
@[expose, instance_reducible]
def simplicialSelfEnrichedOrdinary : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

/-- The Cartesian self-enrichment of `SSet.{u}` as an `EnrichedCategory`. -/
@[expose, instance_reducible]
def simplicialSelfEnriched : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

scoped[SimplicialSelfEnrichment] attribute [instance 2000]
  HigherToposTheory.simplicialSelfEnrichedOrdinary
  HigherToposTheory.simplicialSelfEnriched

open scoped SimplicialSelfEnrichment

/-- Self-enriched tensors on `SSet.{u}` given by the Cartesian product `X ⊗ K`. -/
@[expose] def simplicialEnrichedTensors : EnrichedTensors SSet.{u} SSet.{u} where
  tensor X K := X ⊗ K
  unit X K := MonoidalClosed.curry (𝟙 (X ⊗ K))
  represents X Y K L := by
    let e : (L ⟶ (ihom (X ⊗ K)).obj Y) ≃ (K ⊗ L ⟶ (ihom X).obj Y) :=
      ((ihom.adjunction (X ⊗ K)).homEquiv L Y).symm.trans
        ((Iso.homCongr (α_ X K L) (Iso.refl Y)).trans
          ((ihom.adjunction X).homEquiv (K ⊗ L) Y))
    suffices h : (fun f : L ⟶ (ihom (X ⊗ K)).obj Y ↦
        (MonoidalClosed.curry (𝟙 (X ⊗ K)) ⊗ₘ f) ≫ MonoidalClosed.comp X (X ⊗ K) Y) = e by
      exact h ▸ e.bijective
    funext f
    apply ((ihom.adjunction X).homEquiv (K ⊗ L) Y).symm.injective
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Iso.homCongr_apply,
      Iso.refl_hom, Category.comp_id]
    change MonoidalClosed.uncurry ((MonoidalClosed.curry (𝟙 (X ⊗ K)) ⊗ₘ f) ≫
      MonoidalClosed.comp X (X ⊗ K) Y) = (α_ X K L).inv ≫ MonoidalClosed.uncurry f
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
      MonoidalClosed.compTranspose, MonoidalClosed.uncurry_eq, tensorHom_def,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      associator_inv_naturality_middle_assoc, ← whisker_exchange_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc]
    have h1 : (X ◁ MonoidalClosed.curry (𝟙 (X ⊗ K))) ≫ (ihom.ev X).app (X ⊗ K) = 𝟙 (X ⊗ K) := by
      rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    rw [h1, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- Self-enriched cotensors on `SSet.{u}` given by the internal hom `(ihom K).obj Y`. -/
@[expose] def simplicialEnrichedCotensors : EnrichedCotensors SSet.{u} SSet.{u} where
  cotensor Y K := (ihom K).obj Y
  counit Y K := MonoidalClosed.curry ((β_ ((ihom K).obj Y) K).hom ≫ (ihom.ev K).app Y)
  represents Y X K L := by
    let e : (L ⟶ (ihom X).obj ((ihom K).obj Y)) ≃ (L ⊗ K ⟶ (ihom X).obj Y) :=
      ((ihom.adjunction X).homEquiv L ((ihom K).obj Y)).symm.trans
        (((ihom.adjunction K).homEquiv (X ⊗ L) Y).symm.trans
          ((Iso.homCongr (β_ K (X ⊗ L)) (Iso.refl Y)).trans
            ((Iso.homCongr (α_ X L K) (Iso.refl Y)).trans
              ((ihom.adjunction X).homEquiv (L ⊗ K) Y))))
    suffices h : (fun f : L ⟶ (ihom X).obj ((ihom K).obj Y) ↦
        (f ⊗ₘ MonoidalClosed.curry ((β_ ((ihom K).obj Y) K).hom ≫ (ihom.ev K).app Y)) ≫
          MonoidalClosed.comp X ((ihom K).obj Y) Y) = e by
      exact h ▸ e.bijective
    funext f
    apply ((ihom.adjunction X).homEquiv (L ⊗ K) Y).symm.injective
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Iso.homCongr_apply,
      Iso.refl_hom, Category.comp_id]
    let Z : SSet.{u} := (ihom K).obj Y
    let W : SSet.{u} := (ihom X).obj Z
    let U : SSet.{u} := (ihom Z).obj Y
    let g : K ⟶ U := MonoidalClosed.curry ((β_ Z K).hom ≫ (ihom.ev K).app Y)
    have h2 : (Z ◁ g) ≫ (ihom.ev Z).app Y = (β_ Z K).hom ≫ (ihom.ev K).app Y := by
      rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    have hbraid : (β_ (X ⊗ L) K).hom = (β_ K (X ⊗ L)).inv := by
      rw [← Category.comp_id (β_ (X ⊗ L) K).hom, ← (β_ K (X ⊗ L)).hom_inv_id,
        ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
    change MonoidalClosed.uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp X Z Y) =
      (α_ X L K).inv ≫ (β_ K (X ⊗ L)).inv ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry f)
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
      MonoidalClosed.compTranspose, tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc]
    calc
      X ◁ (f ▷ K) ≫ X ◁ (W ◁ g) ≫ (α_ X W U).inv ≫ (ihom.ev X).app Z ▷ U ≫ (ihom.ev Z).app Y
        = X ◁ (f ▷ K) ≫ (α_ X W K).inv ≫ ((X ⊗ W) ◁ g) ≫
            (ihom.ev X).app Z ▷ U ≫ (ihom.ev Z).app Y := by
          rw [associator_inv_naturality_right_assoc]
      _ = (α_ X L K).inv ≫ ((X ◁ f) ▷ K) ≫ ((X ⊗ W) ◁ g) ≫
            (ihom.ev X).app Z ▷ U ≫ (ihom.ev Z).app Y := by
          rw [associator_inv_naturality_middle_assoc]
      _ = (α_ X L K).inv ≫ ((X ◁ f) ▷ K) ≫ ((ihom.ev X).app Z ▷ K) ≫
            (Z ◁ g) ≫ (ihom.ev Z).app Y := by
          rw [whisker_exchange_assoc]
          rfl
      _ = (α_ X L K).inv ≫ (MonoidalClosed.uncurry f ▷ K) ≫
            (β_ Z K).hom ≫ (ihom.ev K).app Y := by
          rw [h2, ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_eq]
      _ = (α_ X L K).inv ≫ (β_ (X ⊗ L) K).hom ≫ (K ◁ MonoidalClosed.uncurry f) ≫
            (ihom.ev K).app Y := by
          rw [BraidedCategory.braiding_naturality_left_assoc]
      _ = (α_ X L K).inv ≫ (β_ K (X ⊗ L)).inv ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry f) := by
          rw [hbraid, ← MonoidalClosed.uncurry_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialEnrichedTensors_tensorParameter_map (X : SSet.{u}) {K L : SSet.{u}}
    (k : K ⟶ L) :
    (simplicialEnrichedTensors.tensorParameter X).map k = X ◁ k := by
  have heq : simplicialEnrichedTensors.homEquiv X K (X ⊗ L)
      ((simplicialEnrichedTensors.tensorParameter X).map k) =
      simplicialEnrichedTensors.homEquiv X K (X ⊗ L) (X ◁ k) := by
    rw [EnrichedTensors.homEquiv_apply, EnrichedTensors.unit_tensorParameter_map,
      EnrichedTensors.homEquiv_apply]
    apply ((ihom.adjunction X).homEquiv K (X ⊗ L)).symm.injective
    change MonoidalClosed.uncurry (k ≫ MonoidalClosed.curry (𝟙 (X ⊗ L))) =
      MonoidalClosed.uncurry (MonoidalClosed.curry (𝟙 (X ⊗ K)) ≫ (ihom X).map (X ◁ k))
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.comp_id,
      MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Category.id_comp]
  exact (simplicialEnrichedTensors.homEquiv X K (X ⊗ L)).injective heq

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialEnrichedTensors_coefficientMap {X Y : SSet.{u}} (f : X ⟶ Y)
    (K : SSet.{u}) :
    simplicialEnrichedTensors.coefficientMap f K = f ▷ K := by
  have heq : simplicialEnrichedTensors.homEquiv X K (Y ⊗ K)
      (simplicialEnrichedTensors.coefficientMap f K) =
      simplicialEnrichedTensors.homEquiv X K (Y ⊗ K) (f ▷ K) := by
    rw [EnrichedTensors.homEquiv_apply, EnrichedTensors.unit_coefficientMap,
      EnrichedTensors.homEquiv_apply]
    apply ((ihom.adjunction X).homEquiv K (Y ⊗ K)).symm.injective
    change MonoidalClosed.uncurry (MonoidalClosed.curry (𝟙 (Y ⊗ K)) ≫ (pre f).app (Y ⊗ K)) =
      MonoidalClosed.uncurry (MonoidalClosed.curry (𝟙 (X ⊗ K)) ≫ (ihom X).map (f ▷ K))
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, Category.comp_id,
      MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Category.id_comp]
  exact (simplicialEnrichedTensors.homEquiv X K (Y ⊗ K)).injective heq

set_option backward.isDefEq.respectTransparency false in
/-- The tensor bifunctor of `simplicialEnrichedTensors` is naturally isomorphic to
`curriedTensor SSet.{u}`. -/
private def simplicialEnrichedTensors_bifunctorIso :
    simplicialEnrichedTensors.{u}.tensorBifunctor ≅ curriedTensor SSet.{u} :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun K ↦ Iso.refl (X ⊗ K)) (fun {K L} k ↦ by
    change (simplicialEnrichedTensors.tensorParameter X).map k ≫ 𝟙 (X ⊗ L) = 𝟙 (X ⊗ K) ≫ (X ◁ k)
    rw [simplicialEnrichedTensors_tensorParameter_map]
    exact (Category.comp_id (X ◁ k)).trans (Category.id_comp (X ◁ k)).symm))
    (fun {X Y} f ↦ by
      apply NatTrans.ext
      funext K
      change simplicialEnrichedTensors.coefficientMap f K ≫ 𝟙 (Y ⊗ K) = 𝟙 (X ⊗ K) ≫ (f ▷ K)
      rw [simplicialEnrichedTensors_coefficientMap]
      exact (Category.comp_id (f ▷ K)).trans (Category.id_comp (f ▷ K)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The self-enriched tensor on `SSet.{u}` satisfies the pushout-product axiom for
the Kan–Quillen model structure. -/
theorem simplicialEnrichedTensors_isModelCompatible :
    letI := kanQuillenModelCategory.{u}
    simplicialEnrichedTensors.{u}.IsModelCompatible := by
  let := kanQuillenModelCategory.{u}
  intro X Y K L i j P hi hj
  let e := simplicialEnrichedTensors_bifunctorIso.{u}
  let Q : (curriedTensor SSet.{u}).PushoutObjObj i j :=
    { pt := P.pt
      inl := (e.inv.app Y).app K ≫ P.inl
      inr := (e.inv.app X).app L ≫ P.inr
      isPushout := P.isPushout.of_iso ((e.app X).app K) ((e.app Y).app K) ((e.app X).app L)
        (Iso.refl _)
        (NatTrans.congr_app (e.hom.naturality i) K)
        (by simp)
        (by simp) (by simp)
      ι := P.ι ≫ (e.hom.app Y).app L
      inl_ι := by
        rw [Category.assoc, ← Category.assoc P.inl, P.inl_ι]
        have h := (e.hom.app Y).naturality j
        change (e.inv.app Y).app K ≫ ((simplicialEnrichedTensors.tensorBifunctor.obj Y).map j ≫
          (e.hom.app Y).app L) = _
        rw [h]
        simp
      inr_ι := by
        rw [Category.assoc, ← Category.assoc P.inr, P.inr_ι]
        have h := NatTrans.congr_app (e.hom.naturality i) L
        simp only [NatTrans.comp_app] at h
        change (e.inv.app X).app L ≫ (((simplicialEnrichedTensors.tensorBifunctor.map i).app L) ≫
          (e.hom.app Y).app L) = _
        rw [h]
        simp }
  have hQ := kanQuillen_cartesian_pushoutProduct Q
    ((cofibration_iff i).2 hi) ((cofibration_iff j).2 hj)
  have hiso : Arrow.mk P.ι ≅ Arrow.mk Q.ι :=
    Arrow.isoMk (Iso.refl _) ((e.app Y).app L) (by simp [Q])
  refine ⟨((cofibrations SSet.{u}).arrow_mk_iso_iff hiso).2 ((cofibration_iff _).1 hQ.1), fun hw ↦ ?_⟩
  have hW : WeakEquivalence i ∨ WeakEquivalence j :=
    hw.imp (weakEquivalence_iff _).2 (weakEquivalence_iff _).2
  exact ((weakEquivalences SSet.{u}).arrow_mk_iso_iff hiso).2 (hQ.2 hW).2

/-- The category of simplicial functors `C → SSet.{u}` with the Cartesian
self-enrichment of `SSet.{u}`. -/
abbrev SimplicialDiagramCategory (C : SmallSimplicialCategory.{u}) :=
  @EnrichedFunctorCategory SSet.{u} _ _ C SSet.{u} _ simplicialSelfEnriched.{u}

/-- The projective Kan–Quillen model structure on `SimplicialDiagramCategory C`
from HTT Proposition A.3.3.2. -/
theorem exists_simplicialDiagramProjectiveModel (C : SmallSimplicialCategory.{u}) :
    letI := kanQuillenModelCategory.{u}
    ∃ M : ModelCategory (SimplicialDiagramCategory C), letI := M
      IsLocallyPresentable.{u} (SimplicialDiagramCategory C) ∧
      cofibrations (SimplicialDiagramCategory C) =
        EnrichedFunctorCategory.projectiveCofibrations ∧
      weakEquivalences (SimplicialDiagramCategory C) =
        EnrichedFunctorCategory.diagramWeakEquivalences ∧
      fibrations (SimplicialDiagramCategory C) =
        EnrichedFunctorCategory.projectiveFibrations ∧
      cofibrations (SimplicialDiagramCategory C) =
        weakSaturation.{u} (EnrichedFunctorCategory.evaluationGenerators
          (fun x : C ↦ simplicialEnrichedTensors.freeEvaluation x) SSet.modelCategoryQuillen.I) ∧
      trivialCofibrations (SimplicialDiagramCategory C) =
        weakSaturation.{u} (EnrichedFunctorCategory.evaluationGenerators
          (fun x : C ↦ simplicialEnrichedTensors.freeEvaluation x) SSet.modelCategoryQuillen.J) := by
  let := kanQuillenModelCategory.{u}
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  have hV : ∀ K : SSet.{u}, IsCofibrant K := fun K ↦ by
    rw [isCofibrant_iff, cofibration_iff, SSet.modelCategoryQuillen.cofibrations_eq]
    exact (initialIsInitial (C := SSet.{u})).mono_from (initial.to K)
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  have hJ : SSet.modelCategoryQuillen.J.rlp = fibrations SSet.{u} :=
    SSet.modelCategoryQuillen.fibrations_eq.symm
  exact EnrichedFunctorCategory.exists_projectiveEnrichedDiagramModel
    simplicialEnrichedTensors simplicialEnrichedCotensors hV
    simplicialEnrichedTensors_isModelCompatible
    SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J hI hJ

/-! ## Equivalence between `SimplicialPresheafDiagram` and `SimplicialDiagramCategory` -/

section PresheafEquivalence

variable (B : SmallSimplicialCategory.{u})

set_option backward.isDefEq.respectTransparency false in
/-- Action naturality for a simplicial presheaf transformation agrees with
enriched naturality in `EnrichedFunctorCategory`. -/
theorem action_naturality_iff_enriched {F G : SimplicialPresheaf B}
    (m : ∀ x : B, F.value x ⟶ G.value x) :
    (∀ x y : B, F.action x y ≫ m x = (x ⟶[SSet.{u}] y) ◁ m y ≫ G.action x y) ↔
      (∀ x y : Bᵒᵖ, F.map x y ≫ eHomWhiskerLeft SSet.{u} (F.obj x) (m y.unop) =
        G.map x y ≫ eHomWhiskerRight SSet.{u} (m x.unop) (G.obj y)) := by
  constructor
  · intro h x y
    have hxy := h y.unop x.unop
    apply ((ihom.adjunction (F.obj x)).homEquiv (x ⟶[SSet.{u}] y) (G.obj y)).symm.injective
    change MonoidalClosed.uncurry (F.map x y ≫ (ihom (F.obj x)).map (m y.unop)) =
      MonoidalClosed.uncurry (G.map x y ≫ (pre (m x.unop)).app (G.obj y))
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app]
    have hbraid : (β_ (F.obj x) (x ⟶[SSet.{u}] y)).hom ≫
        ((x ⟶[SSet.{u}] y) ◁ m x.unop ≫ G.action y.unop x.unop) =
        (m x.unop ▷ (x ⟶[SSet.{u}] y)) ≫ MonoidalClosed.uncurry (G.map x y) := by
      rw [← BraidedCategory.braiding_naturality_left_assoc]
      change (m x.unop ▷ (y.unop ⟶[SSet.{u}] x.unop)) ≫
        (β_ (G.value x.unop) (y.unop ⟶[SSet.{u}] x.unop)).hom ≫
        (β_ (y.unop ⟶[SSet.{u}] x.unop) (G.value x.unop)).hom ≫
        MonoidalClosed.uncurry (G.map x y) = _
      rw [SymmetricCategory.symmetry_assoc]
      rfl
    rw [← hbraid]
    have hF : (β_ (F.obj x) (x ⟶[SSet.{u}] y)).hom ≫ F.action y.unop x.unop =
        MonoidalClosed.uncurry (F.map x y) := by
      change (β_ (F.value x.unop) (y.unop ⟶[SSet.{u}] x.unop)).hom ≫
        (β_ (y.unop ⟶[SSet.{u}] x.unop) (F.value x.unop)).hom ≫
        MonoidalClosed.uncurry (F.map x y) = _
      rw [SymmetricCategory.symmetry_assoc]
    rw [← hF, Category.assoc]
    exact congrArg ((β_ (F.obj x) (x ⟶[SSet.{u}] y)).hom ≫ ·) hxy
  · intro h x y
    have hxy := h (op y) (op x)
    have hleft : eHomWhiskerLeft SSet.{u} (F.obj (op y)) (m x) = (ihom (F.value y)).map (m x) := by
      apply ((ihom.adjunction (F.value y)).homEquiv _ _).symm.injective
      change MonoidalClosed.uncurry ((ρ_ _).inv ≫ (𝟙 _ ⊗ₘ MonoidalClosed.curry ((ρ_ _).hom ≫ m x)) ≫
        MonoidalClosed.comp (F.value y) (F.value x) (G.value x)) =
        MonoidalClosed.uncurry (𝟙 _ ≫ (ihom (F.value y)).map (m x))
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_id_eq_ev,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
        MonoidalClosed.compTranspose, tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_inv_naturality_right_assoc, MonoidalCategory.id_whiskerRight,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, whisker_exchange_assoc]
      have hev : (F.value x ◁ MonoidalClosed.curry ((ρ_ (F.value x)).hom ≫ m x)) ≫
          (ihom.ev (F.value x)).app (G.value x) = (ρ_ (F.value x)).hom ≫ m x := by
        rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
      let H := (ihom (F.value y)).obj (F.value x)
      change F.value y ◁ (ρ_ H).inv ≫ (α_ (F.value y) H (𝟙_ SSet.{u})).inv ≫
        (ihom.ev (F.value y)).app (F.value x) ▷ 𝟙_ SSet.{u} ≫
        (F.value x ◁ MonoidalClosed.curry ((ρ_ (F.value x)).hom ≫ m x) ≫
          (ihom.ev (F.value x)).app (G.value x)) = _
      have hr : (ihom.ev (F.value y)).app (F.value x) ▷ 𝟙_ SSet.{u} ≫ (ρ_ (F.value x)).hom =
          (ρ_ (F.value y ⊗ H)).hom ≫ (ihom.ev (F.value y)).app (F.value x) :=
        MonoidalCategory.rightUnitor_naturality _
      rw [hev, reassoc_of% hr]
      simp
    have hright : eHomWhiskerRight SSet.{u} (m y) (G.obj (op x)) = (pre (m y)).app (G.value x) := by
      apply ((ihom.adjunction (F.value y)).homEquiv _ _).symm.injective
      change MonoidalClosed.uncurry ((λ_ _).inv ≫ (MonoidalClosed.curry ((ρ_ _).hom ≫ m y) ⊗ₘ 𝟙 _) ≫
        MonoidalClosed.comp (F.value y) (G.value y) (G.value x)) =
        MonoidalClosed.uncurry (𝟙 _ ≫ (pre (m y)).app (G.value x))
      rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_id_eq_ev,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
        MonoidalClosed.compTranspose, tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc,
        MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        associator_inv_naturality_middle_assoc]
      have hev : (F.value y ◁ MonoidalClosed.curry ((ρ_ (F.value y)).hom ≫ m y)) ≫
          (ihom.ev (F.value y)).app (G.value y) = (ρ_ (F.value y)).hom ≫ m y := by
        rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
      rw [← MonoidalCategory.comp_whiskerRight_assoc, hev]
      simp
    rw [hleft, hright] at hxy
    have hu := congrArg MonoidalClosed.uncurry hxy
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app] at hu
    change (β_ (x ⟶[SSet.{u}] y) (F.value y)).hom ≫ MonoidalClosed.uncurry (F.map (op y) (op x)) ≫
      m x = (x ⟶[SSet.{u}] y) ◁ m y ≫ (β_ (x ⟶[SSet.{u}] y) (G.value y)).hom ≫
      MonoidalClosed.uncurry (G.map (op y) (op x))
    rw [hu]
    exact (BraidedCategory.braiding_naturality_right_assoc (x ⟶[SSet.{u}] y) (m y) _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Forward functor from `SimplicialPresheafDiagram B` to
`SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Bᵒᵖ)`. -/
abbrev simplicialPresheafToDiagram :
    SimplicialPresheafDiagram B ⥤ SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Bᵒᵖ) where
  obj F := EnrichedFunctorCategory.of F.presheaf
  map {F G} a :=
    EnrichedFunctorCategory.homOfOrdinaryComponents (fun x ↦ SimplicialPresheafDiagram.component a x.unop)
      ((action_naturality_iff_enriched B (fun x ↦ SimplicialPresheafDiagram.component a x)).1
        (fun x y ↦ SimplicialPresheaf.Transformation.action_naturality a x y))
  map_id F := by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro x
    rw [EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_id, SimplicialPresheafDiagram.component_id]
    rfl
  map_comp {F G H} a b := by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro x
    rw [EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_comp,
      EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      SimplicialPresheafDiagram.component_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Inverse functor from `SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Bᵒᵖ)`
to `SimplicialPresheafDiagram B`. -/
abbrev simplicialDiagramToPresheaf :
    SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Bᵒᵖ) ⥤ SimplicialPresheafDiagram B where
  obj F := ⟨F.toEnrichedFunctor⟩
  map {F G} a :=
    SimplicialPresheaf.Transformation.ofAction (fun x ↦ EnrichedFunctorCategory.component a (op x))
      ((action_naturality_iff_enriched B (fun x ↦ EnrichedFunctorCategory.component a (op x))).2
        (fun x y ↦ EnrichedFunctorCategory.component_naturality a x y))
  map_id F := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [SimplicialPresheafDiagram.component, SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheafDiagram.component_id, EnrichedFunctorCategory.component_id]
  map_comp {F G H} a b := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [SimplicialPresheafDiagram.component_comp]
    change SimplicialPresheaf.Transformation.mapValue (SimplicialPresheaf.Transformation.ofAction _ _) x =
      SimplicialPresheaf.Transformation.mapValue (SimplicialPresheaf.Transformation.ofAction _ _) x ≫
      SimplicialPresheaf.Transformation.mapValue (SimplicialPresheaf.Transformation.ofAction _ _) x
    simp only [SimplicialPresheaf.Transformation.mapValue_ofAction,
      EnrichedFunctorCategory.component_comp]

set_option backward.isDefEq.respectTransparency false in
theorem simplicialPresheafToDiagram_map_component
    {F G : SimplicialPresheafDiagram B} (a : F ⟶ G) (x : B) :
    EnrichedFunctorCategory.component ((simplicialPresheafToDiagram B).map a) (op x) =
      SimplicialPresheafDiagram.component a x :=
  EnrichedFunctorCategory.component_homOfOrdinaryComponents (V := SSet.{u})
    (fun z : Bᵒᵖ ↦ SimplicialPresheafDiagram.component a z.unop)
    ((action_naturality_iff_enriched B (fun x ↦ SimplicialPresheafDiagram.component a x)).1
      (fun x y ↦ SimplicialPresheaf.Transformation.action_naturality a x y)) (op x)

set_option backward.isDefEq.respectTransparency false in
theorem simplicialDiagramToPresheaf_map_component
    {F G : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Bᵒᵖ)} (a : F ⟶ G) (x : B) :
    SimplicialPresheafDiagram.component ((simplicialDiagramToPresheaf B).map a) x =
      EnrichedFunctorCategory.component a (op x) :=
  SimplicialPresheaf.Transformation.mapValue_ofAction
    (fun z : B ↦ EnrichedFunctorCategory.component a (op z)) _ x

set_option backward.isDefEq.respectTransparency false in
/-- Canonical equivalence identifying `SimplicialPresheafDiagram B` with
`SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Bᵒᵖ)`, preserving objects and components. -/
@[expose] def simplicialPresheafDiagramEquiv :
    SimplicialPresheafDiagram B ≌ SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Bᵒᵖ) where
  functor := simplicialPresheafToDiagram B
  inverse := simplicialDiagramToPresheaf B
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun a ↦ by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
      Iso.refl_hom, Iso.refl_hom, SimplicialPresheafDiagram.component_id,
      SimplicialPresheafDiagram.component_id, Category.comp_id, Category.id_comp,
      Functor.id_map, Functor.comp_map, simplicialDiagramToPresheaf_map_component,
      simplicialPresheafToDiagram_map_component])
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun a ↦ by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro x
    rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_comp,
      Iso.refl_hom, Iso.refl_hom, EnrichedFunctorCategory.component_id,
      EnrichedFunctorCategory.component_id, Category.comp_id, Category.id_comp,
      Functor.id_map, Functor.comp_map]
    exact (simplicialPresheafToDiagram_map_component B _ x.unop).trans
      (simplicialDiagramToPresheaf_map_component B a x.unop))
  functor_unitIso_comp F := by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro x
    rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_id]
    change EnrichedFunctorCategory.component ((simplicialPresheafToDiagram B).map (𝟙 F)) x ≫
      EnrichedFunctorCategory.component (𝟙 ((simplicialPresheafToDiagram B).obj F)) x = _
    rw [(simplicialPresheafToDiagram B).map_id, EnrichedFunctorCategory.component_id,
      Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem simplicialPresheafDiagramEquiv_functor_map_component
    {F G : SimplicialPresheafDiagram B} (a : F ⟶ G) (x : B) :
    EnrichedFunctorCategory.component ((simplicialPresheafDiagramEquiv B).functor.map a) (op x) =
      SimplicialPresheafDiagram.component a x :=
  simplicialPresheafToDiagram_map_component B a x

set_option backward.isDefEq.respectTransparency false in
theorem simplicialPresheafDiagramEquiv_inverse_map_component
    {F G : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Bᵒᵖ)} (a : F ⟶ G) (x : B) :
    SimplicialPresheafDiagram.component ((simplicialPresheafDiagramEquiv B).inverse.map a) x =
      EnrichedFunctorCategory.component a (op x) :=
  simplicialDiagramToPresheaf_map_component B a x

/-- Double opposition from `C` to `(Cᵒᵖ)ᵒᵖ`, inverse to `doubleOppositeToOriginal C`. -/
abbrev originalToDoubleOpposite (C : SmallSimplicialCategory.{u}) :
    EnrichedFunctor SSet.{u} C (Cᵒᵖ)ᵒᵖ where
  obj x := op (op x)
  map _ _ := 𝟙 _
  map_id x := Category.comp_id (eId SSet.{u} x)
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫
      eComp SSet.{u} (op (op x)) (op (op y)) (op (op z))
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp, eComp_op_eq, eComp_op_eq]
    exact (SymmetricCategory.symmetry_assoc (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)
      (eComp SSet.{u} x y z)).symm

set_option backward.isDefEq.respectTransparency false in
@[expose] def doubleOppositeUnitHom (C : SmallSimplicialCategory.{u})
    (F : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} (EnrichedCat.of SSet.{u} Cᵒᵖ)ᵒᵖ)) :
    F ⟶ (EnrichedFunctorCategory.restriction SSet.{u} (originalToDoubleOpposite C) ⋙
      EnrichedFunctorCategory.restriction SSet.{u} (doubleOppositeToOriginal C)).obj F :=
  EnrichedFunctorCategory.homOfOrdinaryComponents (fun _ ↦ 𝟙 _) (fun _ _ ↦ by
    change _ ≫ eHomWhiskerLeft SSet.{u} _ (𝟙 _) =
      (𝟙 _ ≫ 𝟙 _ ≫ _) ≫ eHomWhiskerRight SSet.{u} (𝟙 _) _
    rw [Category.id_comp, Category.id_comp, eHomWhiskerLeft_id, eHomWhiskerRight_id]
    rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem doubleOppositeUnitHom_component (C : SmallSimplicialCategory.{u})
    (F : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} (EnrichedCat.of SSet.{u} Cᵒᵖ)ᵒᵖ))
    (x : (EnrichedCat.of SSet.{u} Cᵒᵖ)ᵒᵖ) :
    EnrichedFunctorCategory.component (doubleOppositeUnitHom C F) x = 𝟙 _ :=
  EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ x

set_option backward.isDefEq.respectTransparency false in
@[expose] def doubleOppositeUnitInv (C : SmallSimplicialCategory.{u})
    (F : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} (EnrichedCat.of SSet.{u} Cᵒᵖ)ᵒᵖ)) :
    (EnrichedFunctorCategory.restriction SSet.{u} (originalToDoubleOpposite C) ⋙
      EnrichedFunctorCategory.restriction SSet.{u} (doubleOppositeToOriginal C)).obj F ⟶ F :=
  EnrichedFunctorCategory.homOfOrdinaryComponents (fun _ ↦ 𝟙 _) (fun _ _ ↦ by
    change (𝟙 _ ≫ 𝟙 _ ≫ _) ≫ eHomWhiskerLeft SSet.{u} _ (𝟙 _) =
      _ ≫ eHomWhiskerRight SSet.{u} (𝟙 _) _
    rw [Category.id_comp, Category.id_comp, eHomWhiskerLeft_id, eHomWhiskerRight_id]
    rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem doubleOppositeUnitInv_component (C : SmallSimplicialCategory.{u})
    (F : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} (EnrichedCat.of SSet.{u} Cᵒᵖ)ᵒᵖ))
    (x : (EnrichedCat.of SSet.{u} Cᵒᵖ)ᵒᵖ) :
    EnrichedFunctorCategory.component (doubleOppositeUnitInv C F) x = 𝟙 _ :=
  EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ x

set_option backward.isDefEq.respectTransparency false in
@[expose] def doubleOppositeCounitHom (C : SmallSimplicialCategory.{u})
    (F : SimplicialDiagramCategory C) :
    (EnrichedFunctorCategory.restriction SSet.{u} (doubleOppositeToOriginal C) ⋙
      EnrichedFunctorCategory.restriction SSet.{u} (originalToDoubleOpposite C)).obj F ⟶ F :=
  EnrichedFunctorCategory.homOfOrdinaryComponents (fun _ ↦ 𝟙 _) (fun _ _ ↦ by
    change (𝟙 _ ≫ 𝟙 _ ≫ _) ≫ eHomWhiskerLeft SSet.{u} _ (𝟙 _) =
      _ ≫ eHomWhiskerRight SSet.{u} (𝟙 _) _
    rw [Category.id_comp, Category.id_comp, eHomWhiskerLeft_id, eHomWhiskerRight_id]
    rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem doubleOppositeCounitHom_component (C : SmallSimplicialCategory.{u})
    (F : SimplicialDiagramCategory C) (x : C) :
    EnrichedFunctorCategory.component (doubleOppositeCounitHom C F) x = 𝟙 _ :=
  EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ x

set_option backward.isDefEq.respectTransparency false in
@[expose] def doubleOppositeCounitInv (C : SmallSimplicialCategory.{u})
    (F : SimplicialDiagramCategory C) :
    F ⟶ (EnrichedFunctorCategory.restriction SSet.{u} (doubleOppositeToOriginal C) ⋙
      EnrichedFunctorCategory.restriction SSet.{u} (originalToDoubleOpposite C)).obj F :=
  EnrichedFunctorCategory.homOfOrdinaryComponents (fun _ ↦ 𝟙 _) (fun _ _ ↦ by
    change _ ≫ eHomWhiskerLeft SSet.{u} _ (𝟙 _) =
      (𝟙 _ ≫ 𝟙 _ ≫ _) ≫ eHomWhiskerRight SSet.{u} (𝟙 _) _
    rw [Category.id_comp, Category.id_comp, eHomWhiskerLeft_id, eHomWhiskerRight_id]
    rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem doubleOppositeCounitInv_component (C : SmallSimplicialCategory.{u})
    (F : SimplicialDiagramCategory C) (x : C) :
    EnrichedFunctorCategory.component (doubleOppositeCounitInv C F) x = 𝟙 _ :=
  EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ x

set_option backward.isDefEq.respectTransparency false in
/-- Equivalence between double-opposite and covariant simplicial diagrams on `C`. -/
@[expose] def doubleOppositeDiagramEquiv (C : SmallSimplicialCategory.{u}) :
    SimplicialDiagramCategory (EnrichedCat.of SSet.{u} (EnrichedCat.of SSet.{u} Cᵒᵖ)ᵒᵖ) ≌
      SimplicialDiagramCategory C where
  functor := EnrichedFunctorCategory.restriction SSet.{u} (originalToDoubleOpposite C)
  inverse := EnrichedFunctorCategory.restriction SSet.{u} (doubleOppositeToOriginal C)
  unitIso := NatIso.ofComponents (fun F ↦
    { hom := doubleOppositeUnitHom C F
      inv := doubleOppositeUnitInv C F
      hom_inv_id := EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
        rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_id]
        exact (congrArg₂ (· ≫ ·) (doubleOppositeUnitHom_component C F x)
          (doubleOppositeUnitInv_component C F x)).trans (Category.id_comp _))
      inv_hom_id := EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
        rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_id]
        exact (congrArg₂ (· ≫ ·) (doubleOppositeUnitInv_component C F x)
          (doubleOppositeUnitHom_component C F x)).trans (Category.id_comp _)) })
    (fun a ↦ EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
      rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_comp,
        Functor.comp_map, EnrichedFunctorCategory.restriction_map_component,
        EnrichedFunctorCategory.restriction_map_component, Functor.id_map]
      exact (congrArg (EnrichedFunctorCategory.component a x ≫ ·)
        (doubleOppositeUnitHom_component C _ x)).trans
        ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
          (congrArg (· ≫ EnrichedFunctorCategory.component a x)
            (doubleOppositeUnitHom_component C _ x).symm)))))
  counitIso := NatIso.ofComponents (fun F ↦
    { hom := doubleOppositeCounitHom C F
      inv := doubleOppositeCounitInv C F
      hom_inv_id := EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
        rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_id]
        exact (congrArg₂ (· ≫ ·) (doubleOppositeCounitHom_component C F x)
          (doubleOppositeCounitInv_component C F x)).trans (Category.id_comp _))
      inv_hom_id := EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
        rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_id]
        exact (congrArg₂ (· ≫ ·) (doubleOppositeCounitInv_component C F x)
          (doubleOppositeCounitHom_component C F x)).trans (Category.id_comp _)) })
    (fun a ↦ EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
      rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_comp,
        Functor.comp_map, EnrichedFunctorCategory.restriction_map_component,
        EnrichedFunctorCategory.restriction_map_component, Functor.id_map]
      exact (congrArg (EnrichedFunctorCategory.component a x ≫ ·)
        (doubleOppositeCounitHom_component C _ x)).trans
        ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
          (congrArg (· ≫ EnrichedFunctorCategory.component a x)
            (doubleOppositeCounitHom_component C _ x).symm)))))
  functor_unitIso_comp F := EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
    rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_id]
    change EnrichedFunctorCategory.component
        ((EnrichedFunctorCategory.restriction SSet.{u} (originalToDoubleOpposite C)).map
          (doubleOppositeUnitHom C F)) x ≫
      EnrichedFunctorCategory.component
        (doubleOppositeCounitHom C
          ((EnrichedFunctorCategory.restriction SSet.{u} (originalToDoubleOpposite C)).obj F)) x = 𝟙 _
    rw [EnrichedFunctorCategory.restriction_map_component]
    exact (congrArg₂ (· ≫ ·) (doubleOppositeUnitHom_component C F (op (op x)))
      (doubleOppositeCounitHom_component C _ x)).trans (Category.id_comp _))

/-- Canonical equivalence identifying `SimplicialPresheafDiagram (EnrichedCat.of SSet.{u} Cᵒᵖ)`
with the covariant enriched functor category `SimplicialDiagramCategory C`. -/
@[expose] def covariantDiagramEquiv (C : SmallSimplicialCategory.{u}) :
    SimplicialPresheafDiagram (EnrichedCat.of SSet.{u} Cᵒᵖ) ≌ SimplicialDiagramCategory C :=
  (simplicialPresheafDiagramEquiv (EnrichedCat.of SSet.{u} Cᵒᵖ)).trans
    (doubleOppositeDiagramEquiv C)

set_option backward.isDefEq.respectTransparency false in
theorem covariantDiagramEquiv_functor_map_component (C : SmallSimplicialCategory.{u})
    {F G : SimplicialPresheafDiagram (EnrichedCat.of SSet.{u} Cᵒᵖ)} (a : F ⟶ G) (x : C) :
    EnrichedFunctorCategory.component ((covariantDiagramEquiv C).functor.map a) x =
      SimplicialPresheafDiagram.component a (op x) :=
  (EnrichedFunctorCategory.restriction_map_component (originalToDoubleOpposite C) _ x).trans
    (simplicialPresheafDiagramEquiv_functor_map_component _ a (op x))

end PresheafEquivalence

/-! ## Projective model classes and model structure on `SimplicialPresheafDiagram B` -/

private theorem hasLiftingProperty_map_of_equivalence {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) [HasLiftingProperty i p] :
    HasLiftingProperty (E.functor.map i) (E.functor.map p) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let f' := E.functor.preimage f
  let g' := E.functor.preimage g
  have hf' : E.functor.map f' = f := E.functor.map_preimage f
  have hg' : E.functor.map g' = g := E.functor.map_preimage g
  have hsq : CommSq f' i p g' := ⟨E.functor.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, hf', hg']
    exact sq.w)⟩
  refine CommSq.HasLift.mk' ⟨E.functor.map hsq.lift, ?_, ?_⟩
  · rw [← Functor.map_comp, hsq.fac_left, hf']
  · rw [← Functor.map_comp, hsq.fac_right, hg']

namespace SimplicialPresheafDiagram

variable (B : SmallSimplicialCategory.{u})

theorem projectiveTrivialFibrations_eq_inf :
    projectiveTrivialFibrations B = projectiveFibrations B ⊓ projectiveWeakEquivalences B := by
  ext F G a
  change (∀ x : B, (monomorphisms SSet.{u}).rlp (component a x)) ↔
    (∀ x : B, SSet.modelCategoryQuillen.J.rlp (component a x)) ∧
      (∀ x : B, simplicialGeometricWeakEquivalences (component a x))
  rw [← forall_and]
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun ⟨hf, hw⟩ ↦ ?_⟩
  · have hf : SSet.modelCategoryQuillen.J.rlp (component a x) :=
      antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ h
    let : Fibration (component a x) := (SSet.modelCategoryQuillen.fibration_iff _).2 hf
    exact ⟨hf, (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 h⟩
  · let : Fibration (component a x) := (SSet.modelCategoryQuillen.fibration_iff _).2 hf
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2 hw

set_option backward.isDefEq.respectTransparency false in
/-- The projective Kan–Quillen model structure on `SimplicialPresheafDiagram B`,
transported from HTT Proposition A.3.3.2 on `SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Bᵒᵖ)`. -/
theorem exists_projectiveModelCategory :
    ∃ M : ModelCategory (SimplicialPresheafDiagram B), letI := M
      cofibrations (SimplicialPresheafDiagram B) = projectiveCofibrations B ∧
      weakEquivalences (SimplicialPresheafDiagram B) = projectiveWeakEquivalences B ∧
      fibrations (SimplicialPresheafDiagram B) = projectiveFibrations B := by
  let := kanQuillenModelCategory.{u}
  obtain ⟨M, _, _, hW, hF, _, _⟩ :=
    exists_simplicialDiagramProjectiveModel (EnrichedCat.of SSet.{u} Bᵒᵖ)
  let := M
  let E := simplicialPresheafDiagramEquiv B
  let : CategoryWithCofibrations (SimplicialPresheafDiagram B) := ⟨projectiveCofibrations B⟩
  let : CategoryWithFibrations (SimplicialPresheafDiagram B) := ⟨projectiveFibrations B⟩
  let : CategoryWithWeakEquivalences (SimplicialPresheafDiagram B) := ⟨projectiveWeakEquivalences B⟩
  have hWeq : projectiveWeakEquivalences B =
      (weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Bᵒᵖ))).inverseImage E.functor := by
    rw [hW]
    ext F G a
    change (∀ x : B, simplicialGeometricWeakEquivalences (component a x)) ↔
      ∀ x : Bᵒᵖ, simplicialGeometricWeakEquivalences (EnrichedFunctorCategory.component (E.functor.map a) x)
    exact ⟨fun h x ↦ by
      have eq := simplicialPresheafDiagramEquiv_functor_map_component B a x.unop
      exact eq.symm ▸ h x.unop,
      fun h x ↦ by
      have eq := simplicialPresheafDiagramEquiv_functor_map_component B a x
      exact eq ▸ h (op x)⟩
  have hFeq : projectiveFibrations B =
      (fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Bᵒᵖ))).inverseImage E.functor := by
    rw [hF]
    ext F G a
    change (∀ x : B, SSet.modelCategoryQuillen.J.rlp (component a x)) ↔
      ∀ x : Bᵒᵖ, fibrations SSet.{u} (EnrichedFunctorCategory.component (E.functor.map a) x)
    rw [SSet.modelCategoryQuillen.fibrations_eq]
    exact ⟨fun h x ↦ by
      have eq := simplicialPresheafDiagramEquiv_functor_map_component B a x.unop
      exact eq.symm ▸ h x.unop,
      fun h x ↦ by
      have eq := simplicialPresheafDiagramEquiv_functor_map_component B a x
      exact eq ▸ h (op x)⟩
  have hCeq : projectiveCofibrations B =
      (cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Bᵒᵖ))).inverseImage E.functor := by
    rw [projectiveCofibrations, projectiveTrivialFibrations_eq_inf, hWeq, hFeq,
      ← trivialFibrations_llp]
    ext F G a
    change (∀ {X Y : SimplicialPresheafDiagram B} (p : X ⟶ Y),
      fibrations _ (E.functor.map p) ∧ weakEquivalences _ (E.functor.map p) →
        HasLiftingProperty a p) ↔
      ∀ {X Y : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Bᵒᵖ)} (p : X ⟶ Y),
        trivialFibrations _ p → HasLiftingProperty (E.functor.map a) p
    constructor
    · intro h X Y p hp
      have hp' := h (E.inverse.map p)
        ⟨(fibrations _).arrow_mk_iso_iff (Arrow.isoOfNatIso E.counitIso (Arrow.mk p)) |>.2 hp.1,
          (weakEquivalences _).arrow_mk_iso_iff (Arrow.isoOfNatIso E.counitIso (Arrow.mk p)) |>.2 hp.2⟩
      let := hp'
      exact (HasLiftingProperty.iff_of_arrow_iso_right (E.functor.map a)
        (Arrow.isoOfNatIso E.counitIso (Arrow.mk p))).1
          (hasLiftingProperty_map_of_equivalence E a (E.inverse.map p))
    · intro h X Y p hp
      let := h (E.functor.map p) hp
      have hlift : HasLiftingProperty (E.inverse.map (E.functor.map a))
          (E.inverse.map (E.functor.map p)) :=
        hasLiftingProperty_map_of_equivalence E.symm (E.functor.map a) (E.functor.map p)
      exact (HasLiftingProperty.iff_of_arrow_iso_left (Arrow.isoOfNatIso E.unitIso (Arrow.mk a)) _).2
        ((HasLiftingProperty.iff_of_arrow_iso_right _
          (Arrow.isoOfNatIso E.unitIso (Arrow.mk p))).2 hlift)
  exact ⟨ModelCategory.transport E hCeq hFeq hWeq, rfl, rfl, rfl⟩

/-- A simplicial presheaf is projectively fibrant if and only if all of its values
are Kan complexes. -/
theorem isFibrant_iff_kanComplex [ModelCategory (SimplicialPresheafDiagram B)]
    (hF : fibrations (SimplicialPresheafDiagram B) = projectiveFibrations B)
    (F : SimplicialPresheafDiagram B) :
    IsFibrant F ↔ ∀ x : B, (F.presheaf.value x).KanComplex := by
  let t := toTerminalDiagram F
  let ht := terminalDiagramIsTerminal B
  let hp (x : B) : IsTerminal ((terminalDiagram B).presheaf.value x) :=
    CartesianMonoidalCategory.isTerminalTensorUnit
  rw [isFibrant_iff_of_isTerminal t ht, fibration_iff, hF]
  constructor
  · intro h x
    have hx : Fibration (component t x) := (SSet.modelCategoryQuillen.fibration_iff _).2 (h x)
    exact (isFibrant_iff_of_isTerminal _ (hp x)).2 hx
  · intro h x
    exact (SSet.modelCategoryQuillen.fibration_iff _).1
      ((isFibrant_iff_of_isTerminal _ (hp x)).1 (h x))

set_option backward.isDefEq.respectTransparency false in
/-- Enriched left Kan extension and restriction form a Quillen adjunction for the
projective model structures on simplicial presheaves. -/
theorem isQuillenAdjunction_extendAdjunction {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
    [ModelCategory (SimplicialPresheafDiagram B)] [ModelCategory (SimplicialPresheafDiagram D)]
    (hWB : weakEquivalences (SimplicialPresheafDiagram B) = projectiveWeakEquivalences B)
    (hFB : fibrations (SimplicialPresheafDiagram B) = projectiveFibrations B)
    (hWD : weakEquivalences (SimplicialPresheafDiagram D) = projectiveWeakEquivalences D)
    (hFD : fibrations (SimplicialPresheafDiagram D) = projectiveFibrations D) :
    IsQuillenAdjunction (extendAdjunction i) where
  map_cofibration _ _ f hf := by
    rw [← trivialFibrations_llp] at hf ⊢
    intro X Y p hp
    apply ((extendAdjunction i).hasLiftingProperty_iff f p).2
    apply hf
    rw [trivialFibrations, hFD, hWD] at hp
    rw [trivialFibrations, hFB, hWB]
    exact ⟨fun x ↦ by
      have h : component ((restrict i).map p) x = component p (i.obj x) := restrict_component i p x
      exact h ▸ hp.1 (i.obj x),
      fun x ↦ by
      have h : component ((restrict i).map p) x = component p (i.obj x) := restrict_component i p x
      exact h ▸ hp.2 (i.obj x)⟩
  map_trivialCofibration _ _ f hf := by
    rw [← fibrations_llp] at hf ⊢
    intro X Y p hp
    apply ((extendAdjunction i).hasLiftingProperty_iff f p).2
    apply hf
    rw [hFD] at hp
    rw [hFB]
    exact fun x ↦ by
      have h : component ((restrict i).map p) x = component p (i.obj x) := restrict_component i p x
      exact h ▸ hp (i.obj x)

end SimplicialPresheafDiagram

end

end HigherToposTheory
