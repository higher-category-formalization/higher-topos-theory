module

public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter1.SimplicialSetProjectivePosetColimits
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Weak exponentials in simplicial model categories

[HTT Proposition A.3.6.10 and Remark A.3.6.11, pp. 900–901]
(https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=918).
-/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomotopicalAlgebra
open MorphismProperty Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

universe s v u

noncomputable section

variable {C : Type u} [Category.{v} C] [ModelCategory C]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private theorem iso_Q_map {A B : C} (f : A ⟶ B) [WeakEquivalence f] :
    IsIso ((Q[C]).map f) :=
  (weakEquivalence_iff_localization_isIso f).1 inferInstance

/-- A pair of projections presents a product in the weak-equivalence localization. -/
@[expose] def PresentsHomotopyProduct {V A B : C} (a : V ⟶ A) (b : V ⟶ B) : Prop :=
  Nonempty (IsLimit (BinaryFan.mk ((Q[C]).map a) ((Q[C]).map b)))

/-- The universal property of a product, calculated on localized hom sets. -/
theorem presentsHomotopyProduct_iff {V A B : C} (a : V ⟶ A) (b : V ⟶ B) :
    PresentsHomotopyProduct a b ↔
      ∀ D : (weakEquivalences C).Localization, Function.Bijective
        (fun f : D ⟶ (Q[C]).obj V ↦ (f ≫ (Q[C]).map a, f ≫ (Q[C]).map b)) := by
  constructor
  · rintro ⟨h⟩ D
    refine ⟨fun f g eq ↦ BinaryFan.IsLimit.hom_ext h
      (congrArg Prod.fst eq) (congrArg Prod.snd eq), ?_⟩
    rintro ⟨x, y⟩
    exact ⟨BinaryFan.IsLimit.lift h x y, Prod.ext (BinaryFan.IsLimit.lift_fst h x y)
      (BinaryFan.IsLimit.lift_snd h x y)⟩
  · intro h
    refine ⟨BinaryFan.isLimitMk (fun c ↦ ((h c.pt).2 (c.fst, c.snd)).choose)
      (fun c ↦ congrArg Prod.fst (((h c.pt).2 (c.fst, c.snd)).choose_spec))
      (fun c ↦ congrArg Prod.snd (((h c.pt).2 (c.fst, c.snd)).choose_spec)) ?_⟩
    intro c f h₁ h₂
    exact (h c.pt).1 ((Prod.ext h₁ h₂).trans (((h c.pt).2 (c.fst, c.snd)).choose_spec).symm)

private theorem presentsHomotopyProduct_congr {V V' A A' B : C}
    {a : V ⟶ A} {a' : V' ⟶ A'} {b : V ⟶ B} {b' : V' ⟶ B}
    (i : V ⟶ V') (j : A ⟶ A') [WeakEquivalence i] [WeakEquivalence j]
    (ha : i ≫ a' = a ≫ j) (hb : i ≫ b' = b) :
    PresentsHomotopyProduct a b ↔ PresentsHomotopyProduct a' b' := by
  have := iso_Q_map i
  have := iso_Q_map j
  simp only [presentsHomotopyProduct_iff]
  apply forall_congr'
  intro D
  let source := Iso.homCongr (Iso.refl D) (asIso ((Q[C]).map i))
  let target := (Iso.homCongr (Iso.refl D) (asIso ((Q[C]).map j))).prodCongr
    (Equiv.refl (D ⟶ (Q[C]).obj B))
  have eq : (fun f : D ⟶ (Q[C]).obj V' ↦ (f ≫ (Q[C]).map a', f ≫ (Q[C]).map b')) =
      target ∘ (fun f ↦ (f ≫ (Q[C]).map a, f ≫ (Q[C]).map b)) ∘ source.symm := by
    funext f
    have ha' := congrArg (Q[C]).map ha
    have hb' := congrArg (Q[C]).map hb
    simp only [Functor.map_comp] at ha' hb'
    simp [source, target, Iso.homCongr, Category.assoc, ← ha', ← hb']
  rw [eq, target.bijective.of_comp_iff', Function.Bijective.of_comp_iff _ source.symm.bijective]


private theorem product_fibrant (A B : C) [IsFibrant A] [IsFibrant B] :
    IsFibrant (A ⨯ B) :=
  isFibrant_of_fibration (prod.fst : A ⨯ B ⟶ A)

/-- The strict product of two fibrant objects computes their homotopy product. -/
theorem fibrantProduct_isHomotopyProduct (A B : C) [IsFibrant A] [IsFibrant B] :
    PresentsHomotopyProduct (prod.fst : A ⨯ B ⟶ A) (prod.snd : A ⨯ B ⟶ B) := by
  rw [presentsHomotopyProduct_iff]
  intro D
  let A₀ := (Q[C]).objPreimage D
  let R := CofibrantObject.HoCat.resolutionObj A₀
  let r := CofibrantObject.HoCat.pResolutionObj A₀
  have := iso_Q_map r
  let e : (Q[C]).obj R ≅ D := asIso ((Q[C]).map r) ≪≫ (Q[C]).objObjPreimageIso D
  have : IsFibrant (A ⨯ B) := product_fibrant A B
  have h : Function.Bijective (fun f : (Q[C]).obj R ⟶ (Q[C]).obj (A ⨯ B) ↦
      (f ≫ (Q[C]).map prod.fst, f ≫ (Q[C]).map prod.snd)) := by
    constructor
    · intro f g eq
      obtain ⟨f, rfl⟩ := map_surjective_of_isLocalization (Q[C]) R _ f
      obtain ⟨g, rfl⟩ := map_surjective_of_isLocalization (Q[C]) R _ g
      obtain ⟨I, _⟩ := Cylinder.exists_very_good R
      have hf : LeftHomotopyRel (f ≫ prod.fst) (g ≫ prod.fst) :=
        (LeftHomotopyRel.iff_map_eq (Q[C]) R A).2
          (by simpa only [Functor.map_comp] using congrArg Prod.fst eq)
      have hg : LeftHomotopyRel (f ≫ prod.snd) (g ≫ prod.snd) :=
        (LeftHomotopyRel.iff_map_eq (Q[C]) R B).2
          (by simpa only [Functor.map_comp] using congrArg Prod.snd eq)
      let H := hf.leftHomotopy I
      let J := hg.leftHomotopy I
      apply (LeftHomotopyRel.iff_map_eq (Q[C]) R (A ⨯ B)).1
      refine ⟨I, ⟨{ h := prod.lift H.h J.h, h₀ := ?_, h₁ := ?_ }⟩⟩
      · ext <;> simp [H.h₀, J.h₀]
      · ext <;> simp [H.h₁, J.h₁]
    · rintro ⟨f, g⟩
      obtain ⟨f, rfl⟩ := map_surjective_of_isLocalization (Q[C]) R _ f
      obtain ⟨g, rfl⟩ := map_surjective_of_isLocalization (Q[C]) R _ g
      exact ⟨(Q[C]).map (prod.lift f g), by simp [← Functor.map_comp]⟩
  let pre := fun X : C ↦ Iso.homCongr e.symm (Iso.refl ((Q[C]).obj X))
  have eq : (fun f : D ⟶ (Q[C]).obj (A ⨯ B) ↦
      (f ≫ (Q[C]).map prod.fst, f ≫ (Q[C]).map prod.snd)) =
      ((pre A).prodCongr (pre B)).symm ∘
        (fun f ↦ (f ≫ (Q[C]).map prod.fst, f ≫ (Q[C]).map prod.snd)) ∘ pre (A ⨯ B) := by
    funext f
    apply Prod.ext <;> simp [pre, Iso.homCongr]
  rw [eq]
  exact ((Equiv.bijective _).comp h).comp (Equiv.bijective _)

/-- A cone over two fibrant objects presents their homotopy product exactly when
its map to their strict product is a weak equivalence. -/
theorem presentsHomotopyProduct_iff_weakEquivalence {V A B : C}
    [IsFibrant A] [IsFibrant B] (a : V ⟶ A) (b : V ⟶ B) :
    PresentsHomotopyProduct a b ↔ WeakEquivalence (prod.lift a b) := by
  constructor
  · rintro ⟨h⟩
    obtain ⟨h'⟩ := fibrantProduct_isHomotopyProduct A B
    let e := h.conePointUniqueUpToIso h'
    have he : e.hom = (Q[C]).map (prod.lift a b) := by
      apply BinaryFan.IsLimit.hom_ext h'
      · change e.hom ≫ (Q[C]).map prod.fst = (Q[C]).map (prod.lift a b) ≫ (Q[C]).map prod.fst
        rw [← Functor.map_comp, prod.lift_fst]
        exact h.conePointUniqueUpToIso_hom_comp h' ⟨WalkingPair.left⟩
      · change e.hom ≫ (Q[C]).map prod.snd = (Q[C]).map (prod.lift a b) ≫ (Q[C]).map prod.snd
        rw [← Functor.map_comp, prod.lift_snd]
        exact h.conePointUniqueUpToIso_hom_comp h' ⟨WalkingPair.right⟩
    exact (weakEquivalence_iff_localization_isIso _).2 (he ▸ inferInstance)
  · intro h
    exact (presentsHomotopyProduct_congr (prod.lift a b) (𝟙 A)
      (by simp) (by simp)).2 (fibrantProduct_isHomotopyProduct A B)

/-- A standard evaluation span as in HTT A.3.6.2. -/
structure StandardWeakExponentialSpan (X Y Z : C) where
  P : C
  projection : P ⟶ Z ⨯ Y
  evaluation : P ⟶ X
  fibrantX : IsFibrant X
  fibrantY : IsFibrant Y
  fibrantZ : IsFibrant Z
  trivialProjection : trivialFibrations C projection

namespace StandardWeakExponentialSpan

variable {X Y Z : C} (E : StandardWeakExponentialSpan X Y Z)

private theorem weakEquivalence_projection : WeakEquivalence E.projection :=
  ((mem_trivialFibrations_iff _).1 E.trivialProjection).2

private def productLift {D : (weakEquivalences C).Localization}
    (f : D ⟶ (Q[C]).obj Z) (g : D ⟶ (Q[C]).obj Y) : D ⟶ (Q[C]).obj (Z ⨯ Y) :=
  letI := E.fibrantZ
  letI := E.fibrantY
  BinaryFan.IsLimit.lift (fibrantProduct_isHomotopyProduct Z Y).some f g

private theorem productLift_fst {D : (weakEquivalences C).Localization}
    (f : D ⟶ (Q[C]).obj Z) (g : D ⟶ (Q[C]).obj Y) :
    E.productLift f g ≫ (Q[C]).map prod.fst = f := by
  unfold productLift
  apply BinaryFan.IsLimit.lift_fst

private theorem productLift_snd {D : (weakEquivalences C).Localization}
    (f : D ⟶ (Q[C]).obj Z) (g : D ⟶ (Q[C]).obj Y) :
    E.productLift f g ≫ (Q[C]).map prod.snd = g := by
  unfold productLift
  apply BinaryFan.IsLimit.lift_snd

/-- Evaluation in the homotopy category on the given homotopy-product cone. -/
def localizedEvaluation {W V : C} (a : V ⟶ W) (b : V ⟶ Y)
    (f : (Q[C]).obj W ⟶ (Q[C]).obj Z) : (Q[C]).obj V ⟶ (Q[C]).obj X :=
  letI := E.weakEquivalence_projection
  letI := iso_Q_map E.projection
  E.productLift ((Q[C]).map a ≫ f) ((Q[C]).map b) ≫
    CategoryTheory.inv ((Q[C]).map E.projection) ≫ (Q[C]).map E.evaluation

/-- Compute evaluation from any lift through the localized projection. -/
theorem localizedEvaluation_of_lift {W V : C} (a : V ⟶ W) (b : V ⟶ Y)
    (f : (Q[C]).obj W ⟶ (Q[C]).obj Z) (l : (Q[C]).obj V ⟶ (Q[C]).obj E.P)
    (ha : l ≫ (Q[C]).map E.projection ≫ (Q[C]).map prod.fst = (Q[C]).map a ≫ f)
    (hb : l ≫ (Q[C]).map E.projection ≫ (Q[C]).map prod.snd = (Q[C]).map b) :
    E.localizedEvaluation a b f = l ≫ (Q[C]).map E.evaluation := by
  let := E.fibrantY
  let := E.fibrantZ
  let := E.weakEquivalence_projection
  have := iso_Q_map E.projection
  have hl : l ≫ (Q[C]).map E.projection =
      E.productLift ((Q[C]).map a ≫ f) ((Q[C]).map b) := by
    apply ((presentsHomotopyProduct_iff _ _).1 (fibrantProduct_isHomotopyProduct Z Y) _).1
    apply Prod.ext
    · simpa only [Category.assoc, productLift_fst] using ha
    · simpa only [Category.assoc, productLift_snd] using hb
  unfold localizedEvaluation
  rw [← hl, Category.assoc, IsIso.hom_inv_id_assoc]

/-- The exponential bijection for the standard span in the homotopy category.
A homotopy-product cone supplies the product with the fixed argument.
Every object of the homotopy category can be tested on a fibrant
representative, where the strict product with `Y` gives such a cone. -/
@[expose] def IsWeakExponential : Prop :=
  ∀ ⦃W V : C⦄ (a : V ⟶ W) (b : V ⟶ Y),
    PresentsHomotopyProduct a b → Function.Bijective (E.localizedEvaluation a b)

variable [EnrichedOrdinaryCategory SSet.{s} C]


/-- The projection from a tensor induced by the terminal simplicial point. -/
@[expose] def tensorProjection (T : SimplicialTensorCotensor (C := C)) (V : C) (K : SSet.{s}) :
    (T.tensor.obj V).obj K ⟶ V :=
  (T.tensor.obj V).map (stdSimplex.isTerminalObj₀.from K) ≫ (T.tensorPointIso V).hom

/-- The left leg of the strict mapping-space pullback, obtained by multiplying
with the fixed argument and restricting to the supplied presentation. -/
@[expose] def mappingProductLeg (T : SimplicialTensorCotensor (C := C)) {W V : C}
    (q : V ⟶ W ⨯ Y) :
    (W ⟶[SSet.{s}] Z) ⟶ (V ⟶[SSet.{s}] (Z ⨯ Y)) :=
  T.tensorHom.homEquiv (prod.lift
    ((T.tensor.map (q ≫ prod.fst)).app _ ≫ (T.tensorHom.adj W).counit.app Z)
    (tensorProjection T V _ ≫ q ≫ prod.snd))

/-- The literal pullback of mapping complexes in A.3.6.10. -/
abbrev mappingPullback (T : SimplicialTensorCotensor (C := C)) {W V : C}
    (q : V ⟶ W ⨯ Y) : SSet.{s} :=
  pullback (mappingProductLeg (Z := Z) T q) (((eHomFunctor SSet.{s} C).obj (op V)).map E.projection)

/-- Evaluation on the second leg of the original strict pullback. -/
@[expose] def mappingPullbackComparison (T : SimplicialTensorCotensor (C := C)) {W V : C}
    (q : V ⟶ W ⨯ Y) : E.mappingPullback T q ⟶ (V ⟶[SSet.{s}] X) :=
  pullback.snd _ _ ≫ ((eHomFunctor SSet.{s} C).obj (op V)).map E.evaluation


open scoped SSet.modelCategoryQuillen

local instance : ModelCategory SSet.{s} := kanQuillenModelCategory

private theorem simplicialCofibrant (K : SSet.{s}) : IsCofibrant K :=
  (modelCategoryQuillen.cofibration_iff _).2 inferInstance

private theorem tensorLeftQuillen (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) (W : C) [IsCofibrant W] :
    IsQuillenAdjunction (T.tensorHom.adj W) := by
  constructor
  · intro A B j hj
    let : Mono j := (modelCategoryQuillen.cofibration_iff j).1 ((cofibration_iff j).2 hj)
    exact (cofibration_iff _).1 (T.cofibration_tensorParameter hT.1 W j)
  · intro A B j hj
    let i := initial.to W
    let P := PushoutObjObj.ofIsInitialLeft T.tensor i j initialIsInitial
    let Q := PushoutObjObj.ofHasPushout T.tensor i j
    let e := Q.isPushout.isoIsPushout _ _ P.isPushout
    have w : e.hom ≫ P.ι = Q.ι := by
      apply Q.hom_ext <;> simp [e]
    have hQ : trivialCofibrations C Q.ι := hT.2 i j inferInstance
      ((modelCategoryQuillen.cofibration_iff j).1 ((mem_trivialCofibrations_iff j).1 hj).1)
      (Or.inr ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).2
        ⟨(modelCategoryQuillen.cofibration_iff j).1 ((mem_trivialCofibrations_iff j).1 hj).1,
          (weakEquivalence_iff j).1 ((mem_trivialCofibrations_iff j).1 hj).2⟩))
    let e' : Arrow.mk Q.ι ≅ Arrow.mk P.ι :=
      Arrow.isoMk e (Iso.refl _) (by
        change e.hom ≫ P.ι = Q.ι ≫ 𝟙 _
        rw [Category.comp_id]
        exact w)
    exact ((trivialCofibrations C).arrow_mk_iso_iff e').1 hQ

private theorem mappingFibration (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) (W : C) [IsCofibrant W] {A B : C} (f : A ⟶ B)
    [Fibration f] : Fibration (((eHomFunctor SSet.{s} C).obj (op W)).map f) := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro U V j hj
  apply ((T.tensorHom.adj W).hasLiftingProperty_iff j f).1
  have h := (tensorLeftQuillen T hT W).map_trivialCofibration j hj
  obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff _).1 h
  infer_instance

private theorem mappingTrivialFibration (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) (W : C) [IsCofibrant W] {A B : C} (f : A ⟶ B)
    (hf : trivialFibrations C f) :
    trivialFibrations SSet.{s} (((eHomFunctor SSet.{s} C).obj (op W)).map f) := by
  rw [← cofibrations_rlp]
  intro U V j hj
  apply ((T.tensorHom.adj W).hasLiftingProperty_iff j f).1
  rw [← cofibrations_rlp] at hf
  exact hf _ ((tensorLeftQuillen T hT W).map_cofibration j hj)

private theorem mappingFibrant (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) (W A : C) [IsCofibrant W] [IsFibrant A] :
    IsFibrant (W ⟶[SSet.{s}] A) := by
  let G := (eHomFunctor SSet.{s} C).obj (op W)
  let : G.IsRightAdjoint := (T.tensorHom.adj W).isRightAdjoint
  exact (isFibrant_iff_of_isTerminal (G.map (terminal.from A))
    (IsTerminal.isTerminalObj G _ terminalIsTerminal)).2
      (mappingFibration T hT W (terminal.from A))

/-- The mapping-space fibration induced by the projection of the standard span,
and its base change to the strict pullback of A.3.6.10 (HTT A.3.6.11). -/
theorem mappingPullback_trivialFibrations (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) {W V : C} [IsCofibrant V] (q : V ⟶ W ⨯ Y) :
    trivialFibrations SSet.{s} (((eHomFunctor SSet.{s} C).obj (op V)).map E.projection) ∧
    trivialFibrations SSet.{s}
      (pullback.fst (mappingProductLeg (Z := Z) T q)
        (((eHomFunctor SSet.{s} C).obj (op V)).map E.projection)) := by
  have hp := mappingTrivialFibration T hT V E.projection E.trivialProjection
  exact ⟨hp, MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip hp⟩

/-- The domain of the original comparison is Kan for cofibrant test objects. -/
theorem mappingPullback_kanComplex (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) {W V : C} [IsCofibrant W] [IsCofibrant V]
    (q : V ⟶ W ⨯ Y) : (E.mappingPullback T q).KanComplex := by
  let := E.fibrantZ
  let := mappingFibrant T hT W Z
  let l := pullback.fst (mappingProductLeg (Z := Z) T q)
    (((eHomFunctor SSet.{s} C).obj (op V)).map E.projection)
  have : Fibration l :=
    ((mem_trivialFibrations_iff _).1 (E.mappingPullback_trivialFibrations T hT q).2).1
  exact isFibrant_of_fibration l

private def localizedTensorHomEquiv (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) (W : C) [IsCofibrant W] (K : SSet.{s}) (A : C) [IsFibrant A] :
    ((Q[SSet.{s}]).obj K ⟶ (Q[SSet.{s}]).obj (W ⟶[SSet.{s}] A)) ≃
    ((Q[C]).obj ((T.tensor.obj W).obj K) ⟶ (Q[C]).obj A) := by
  letI := simplicialCofibrant K
  let h := tensorLeftQuillen T hT W
  exact (Iso.homCongr (Iso.refl _) (asIso (h.rightComparison.app A))).trans
    ((h.derivedAdjunction.homEquiv _ _).symm.trans
      (Iso.homCongr (asIso (h.leftComparison.app K)) (Iso.refl _)))

set_option backward.isDefEq.respectTransparency false in
private theorem localizedTensorHomEquiv_map (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) (W : C) [IsCofibrant W] {K : SSet.{s}} {A : C} [IsFibrant A]
    (f : K ⟶ (W ⟶[SSet.{s}] A)) :
    localizedTensorHomEquiv T hT W K A ((Q[SSet.{s}]).map f) =
      (Q[C]).map ((T.tensorHom.adj W).homEquiv K A |>.symm f) := by
  let := simplicialCofibrant K
  let h := tensorLeftQuillen T hT W
  let g := ((T.tensorHom.adj W).homEquiv K A).symm f
  have e : h.derivedAdjunction.homEquiv _ _
      (h.leftComparison.app K ≫ (Q[C]).map g) =
      (Q[SSet.{s}]).map f ≫ h.rightComparison.app A :=
    (h.derived_homEquiv g).trans (by
      change _ ≫ _ = _
      rw [show (T.tensorHom.adj W).homEquiv K A g = f from Equiv.apply_symm_apply _ _])
  unfold localizedTensorHomEquiv
  change CategoryTheory.inv (h.leftComparison.app K) ≫
    (h.derivedAdjunction.homEquiv _ _).symm
      (𝟙 _ ≫ (Q[SSet.{s}]).map f ≫ h.rightComparison.app A) ≫ 𝟙 _ = (Q[C]).map g
  rw [Category.id_comp, Category.comp_id, ← e, Equiv.symm_apply_apply, IsIso.inv_hom_id_assoc]

end StandardWeakExponentialSpan

open StandardWeakExponentialSpan

section HomotopyColimits

variable [EnrichedOrdinaryCategory SSet.{s} C] [IsLocallyPresentable.{s} C]

open scoped SSet.modelCategoryQuillen
local instance weakExponentialColimitKanModel : ModelCategory SSet.{s} := kanQuillenModelCategory

/-- The initial map into a diagram has the projective lifting property. -/
abbrev ProjectivelyCofibrant {J : Type s} [SmallCategory J]
    {D : Type*} [Category* D] [ModelCategory D] [HasInitial (J ⥤ D)] (F : J ⥤ D) :=
  projectiveCofibrations J D (initial.to F)

/-- The map from the colimit induced by a natural transformation to a constant diagram. -/
@[expose] def colimitToConstant {J : Type s} [SmallCategory J] (F : J ⥤ C) {Y : C}
    (b : F ⟶ (Functor.const J).obj Y) : colimit F ⟶ Y :=
  colimit.desc F ⟨Y, b⟩

/-- The poset-diagram condition of HTT A.3.6.5 on projectively cofibrant
diagrams. The two natural transformations are the components of the map
to the pointwise product with the constant diagram at `Y`. The source's
second cofibrancy condition, called “strongly cofibrant” in A.3.6.5, is
used on a projectively cofibrant diagram as in the proof of A.3.6.10. -/
@[expose] def MultiplicationPreservesHomotopyColimits (Y : C) : Prop :=
  ∀ (J : Type s) [PartialOrder J] (F F' : J ⥤ C),
    ProjectivelyCofibrant F → ProjectivelyCofibrant F' →
    ∀ (a : F' ⟶ F) (b : F' ⟶ (Functor.const J).obj Y),
      (∀ j, WeakEquivalence (prod.lift (a.app j) (b.app j))) →
      PresentsHomotopyProduct (colimMap a) (colimitToConstant F' b)

private theorem projectiveCofibrant_iff_lifts {J : Type s} [SmallCategory J]
    {D : Type*} [Category* D] [ModelCategory D] [HasInitial (J ⥤ D)] (F : J ⥤ D) :
    ProjectivelyCofibrant F ↔
      ∀ ⦃A B : J ⥤ D⦄ (p : A ⟶ B), (∀ j, trivialFibrations D (p.app j)) →
        ∀ f : F ⟶ B, ∃ l : F ⟶ A, l ≫ p = f := by
  constructor
  · intro h A B p hp f
    have h' : HasLiftingProperty (initial.to F) p := h p
      ⟨fun j ↦ (hp j).1, fun j ↦ (hp j).2⟩
    let sq : CommSq (initial.to A) (initial.to F) p f := ⟨initial.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩
  · intro h A B p hp
    refine ⟨fun {_ f} sq ↦ ?_⟩
    obtain ⟨l, hl⟩ := h p (fun j ↦ ⟨hp.1 j, hp.2 j⟩) f
    exact ⟨⟨{ l := l, fac_left := initial.hom_ext _ _, fac_right := hl }⟩⟩

private theorem tensorDiagram_projectivelyCofibrant (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) (W : C) [IsCofibrant W] {J : Type s} [SmallCategory J]
    {F : J ⥤ SSet.{s}} (hF : ProjectivelyCofibrant F) :
    ProjectivelyCofibrant (F ⋙ T.tensor.obj W) := by
  rw [projectiveCofibrant_iff_lifts] at hF ⊢
  intro A B p hp f
  let R := (eHomFunctor SSet.{s} C).obj (op W)
  let adj := (T.tensorHom.adj W).whiskerRight J
  obtain ⟨l, hl⟩ := hF (whiskerRight p R) (fun j ↦
    mappingTrivialFibration T hT W (p.app j) (hp j)) (adj.homEquiv _ _ f)
  refine ⟨(adj.homEquiv _ _).symm l, (adj.homEquiv _ _).injective ?_⟩
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
  exact hl

/-- The left projection of the product comparison after tensoring. -/
abbrev tensorProductFst (T : SimplicialTensorCotensor (C := C)) {W V Y : C}
    (q : V ⟶ W ⨯ Y) (K : SSet.{s}) :=
  (T.tensor.map (q ≫ prod.fst)).app K

/-- The right projection of the product comparison after tensoring. -/
abbrev tensorProductSnd (T : SimplicialTensorCotensor (C := C)) {W V Y : C}
    (q : V ⟶ W ⨯ Y) (K : SSet.{s}) :=
  tensorProjection T V K ≫ q ≫ prod.snd

omit [ModelCategory C] [IsLocallyPresentable.{s} C] in
private theorem tensorProjection_naturality (T : SimplicialTensorCotensor (C := C))
    (V : C) {K L : SSet.{s}} (f : K ⟶ L) :
    (T.tensor.obj V).map f ≫ tensorProjection T V L = tensorProjection T V K := by
  unfold tensorProjection
  rw [← Category.assoc, ← Functor.map_comp, stdSimplex.isTerminalObj₀.hom_ext
    (f ≫ stdSimplex.isTerminalObj₀.from L) (stdSimplex.isTerminalObj₀.from K)]

omit [ModelCategory C] [IsLocallyPresentable.{s} C] in
private theorem tensorPointIso_hom_naturality (T : SimplicialTensorCotensor (C := C))
    {A B : C} (f : A ⟶ B) :
    (T.tensor.map f).app Δ[0] ≫ (T.tensorPointIso B).hom = (T.tensorPointIso A).hom ≫ f := by
  rw [← cancel_epi (T.tensorPointIso A).inv, ← Category.assoc,
    T.tensorPointIso_inv_naturality f, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

variable (I G : MorphismProperty C) [IsSmall.{s} I] [IsSmall.{s} G]
  (hI : I.rlp = trivialFibrations C) (hG : G.rlp = fibrations C)

include hI hG in
private theorem colimit_tensorProduct {J : Type s} [PartialOrder J]
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    {W V Y : C} [IsCofibrant W] [IsCofibrant V] [IsFibrant Y] (q : V ⟶ W ⨯ Y)
    (hY : MultiplicationPreservesHomotopyColimits Y)
    (F : J ⥤ SSet.{s}) (hF : ProjectivelyCofibrant F)
    (hobj : ∀ j, PresentsHomotopyProduct (tensorProductFst T q (F.obj j))
      (tensorProductSnd T q (F.obj j))) :
    PresentsHomotopyProduct (tensorProductFst T q (colimit F))
      (tensorProductSnd T q (colimit F)) := by
  let A := F ⋙ T.tensor.obj W
  let B := F ⋙ T.tensor.obj V
  let := projectiveDiagramModelCategory J C I G hI hG
  have ⟨hfib, hweak, hcof⟩ := projectiveDiagramModelCategory_classes (J := J) I G hI hG
  let R := FibrantObject.HoCat.resolutionObj A
  let i : A ⟶ R := FibrantObject.HoCat.iResolutionObj A
  have hR : ProjectivelyCofibrant R := by
    have : IsCofibrant A := (cofibration_iff _).2
      (hcof ▸ tensorDiagram_projectivelyCofibrant T hT W hF)
    change projectiveCofibrations J C (initial.to R)
    rw [← hcof]
    exact (cofibration_iff _).1 (isCofibrant_of_cofibration i)
  have hRi (j : J) : IsFibrant (R.obj j) := by
    have hp : projectiveFibrations J C (terminal.from R) :=
      hfib ▸ (fibration_iff _).1 (inferInstance : IsFibrant R)
    exact (isFibrant_iff_of_isTerminal _ (IsTerminal.isTerminalObj
      ((evaluation J C).obj j) _ terminalIsTerminal)).2 ((fibration_iff _).2 (hp j))
  have hi (j : J) : WeakEquivalence (i.app j) :=
    (weakEquivalence_iff _).2
      ((show diagramWeakEquivalences J C i from hweak ▸ (weakEquivalence_iff i).1 inferInstance) j)
  let a : B ⟶ A := whiskerLeft F (T.tensor.map (q ≫ prod.fst))
  let b : B ⟶ (Functor.const J).obj Y :=
    { app := fun j ↦ tensorProductSnd T q (F.obj j)
      naturality := fun j k f ↦ by
        change (T.tensor.obj V).map (F.map f) ≫
          tensorProjection T V (F.obj k) ≫ q ≫ prod.snd = _ ≫ 𝟙 Y
        rw [← Category.assoc, tensorProjection_naturality, Category.comp_id] }
  let := hRi
  have (j : J) : IsFibrant (((Functor.const J).obj Y).obj j) := ‹IsFibrant Y›
  have hr := hY J R B hR (tensorDiagram_projectivelyCofibrant T hT V hF) (a ≫ i) b
    (fun j ↦ (presentsHomotopyProduct_iff_weakEquivalence _ _).1
      ((presentsHomotopyProduct_congr (a := a.app j) (b := b.app j)
        (𝟙 (B.obj j)) (i.app j) (Category.id_comp _) (Category.id_comp _)).1 (hobj j)))
  have hci : WeakEquivalence (colimMap i) := by
    have hi' : trivialCofibrations (J ⥤ C) i := mem_trivialCofibrations i
    have hL : trivialCofibrations C (colimMap i) := by
      rw [← fibrations_llp]
      intro L M p hp
      apply (colimConstAdj (J := J) (C := C)).hasLiftingProperty_iff i p |>.2
      rw [← fibrations_llp] at hi'
      exact hi' _ (hfib ▸ (show projectiveFibrations J C ((Functor.const J).map p) from fun _ ↦ hp))
    exact (mem_trivialCofibrations_iff _).1 hL |>.2
  have hB : PresentsHomotopyProduct (colimMap a) (colimitToConstant B b) :=
    (presentsHomotopyProduct_congr (𝟙 _) (colimMap i) (by
      rw [Category.id_comp]
      exact colim.map_comp a i) (by simp)).2 hr
  let eV := preservesColimitIso (T.tensor.obj V) F
  let eW := preservesColimitIso (T.tensor.obj W) F
  refine (presentsHomotopyProduct_congr eV.inv eW.inv ?_ ?_).1 hB
  · apply colimit.hom_ext
    intro j
    rw [ι_preservesColimitIso_inv_assoc, ι_colimMap_assoc, ι_preservesColimitIso_inv]
    exact (T.tensor.map (q ≫ prod.fst)).naturality (colimit.ι F j)
  · apply colimit.hom_ext
    intro j
    rw [ι_preservesColimitIso_inv_assoc]
    change (T.tensor.obj V).map (colimit.ι F j) ≫
      tensorProjection T V (colimit F) ≫ q ≫ prod.snd = _
    rw [← Category.assoc, tensorProjection_naturality]
    exact (colimit.ι_desc ⟨Y, b⟩ j).symm

include hI hG in
/-- The actual tensor comparison `β_K` presents the product in the homotopy
category, by the projective-poset detection of HTT A.3.6.9. -/
theorem tensorProduct_presentsHomotopyProduct
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    {W V Y : C} [IsCofibrant W] [IsCofibrant V] [IsFibrant Y] (q : V ⟶ W ⨯ Y)
    (hq : PresentsHomotopyProduct (q ≫ prod.fst) (q ≫ prod.snd))
    (hY : MultiplicationPreservesHomotopyColimits Y) (K : SSet.{s}) :
    PresentsHomotopyProduct (tensorProductFst T q K) (tensorProductSnd T q K) := by
  let S := fun L : SSet.{s} ↦
    PresentsHomotopyProduct (tensorProductFst T q L) (tensorProductSnd T q L)
  refine simplicialSet_mem_of_projectivePosetColimits S ?_ ?_ ?_ K
  · refine (presentsHomotopyProduct_congr (T.tensorPointIso V).hom (T.tensorPointIso W).hom
      (tensorPointIso_hom_naturality T (q ≫ prod.fst)).symm ?_).2 hq
    simp [tensorProductSnd, tensorProjection]
  · intro A B f hf
    have := T.weakEquivalence_tensorParameter hT.1 (X := V) (T.weakEquivalence_simplexProjection hT V) f hf
    have := T.weakEquivalence_tensorParameter hT.1 (X := W) (T.weakEquivalence_simplexProjection hT W) f hf
    apply presentsHomotopyProduct_congr ((T.tensor.obj V).map f) ((T.tensor.obj W).map f)
    · exact (T.tensor.map (q ≫ prod.fst)).naturality f
    · rw [tensorProductSnd, tensorProductSnd, ← Category.assoc, tensorProjection_naturality]
  · intro J _ F hF hobj
    let := projectiveKanQuillenModelCategory J
    apply colimit_tensorProduct I G hI hG T hT q hY F _ hobj
    change projectiveCofibrations J SSet (initial.to F)
    rw [← projectiveKanQuillenModelCategory_cofibrations J]
    exact (cofibration_iff _).1 hF

end HomotopyColimits

namespace StandardWeakExponentialSpan

open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen
local instance : ModelCategory SSet.{s} := kanQuillenModelCategory

variable [EnrichedOrdinaryCategory SSet.{s} C]
variable {X Y Z : C} (E : StandardWeakExponentialSpan X Y Z)

private abbrev transpose (T : SimplicialTensorCotensor (C := C)) {W A : C} {K : SSet.{s}}
    (f : K ⟶ (W ⟶[SSet.{s}] A)) : (T.tensor.obj W).obj K ⟶ A :=
  T.tensorHom.homEquiv.symm f

set_option backward.isDefEq.respectTransparency false in
/-- Transposing the left leg gives the pair of maps obtained by restricting
along the two original product projections. -/
theorem mappingProductLeg_homEquiv_symm (T : SimplicialTensorCotensor (C := C))
    {W V : C} {K : SSet.{s}} (q : V ⟶ W ⨯ Y) (f : K ⟶ (W ⟶[SSet.{s}] Z)) :
    T.tensorHom.homEquiv.symm (f ≫ mappingProductLeg (Z := Z) T q) =
      prod.lift (tensorProductFst T q K ≫ T.tensorHom.homEquiv.symm f) (tensorProductSnd T q K) := by
  unfold mappingProductLeg
  rw [T.tensorHom.homEquiv_symm_naturality_two, Equiv.symm_apply_apply]
  apply prod.hom_ext
  · simp only [Category.assoc, prod.lift_fst, T.tensorHom.homEquiv_eq,
      Adjunction.homEquiv_counit, tensorProductFst]
    rw [← Category.assoc, ← Category.assoc, (T.tensor.map (q ≫ prod.fst)).naturality f,
      Category.assoc]
  · simp only [Category.assoc, prod.lift_snd, tensorProductSnd]
    rw [← Category.assoc, tensorProjection_naturality]

omit [EnrichedOrdinaryCategory SSet.{s} C] in
private theorem localizedEvaluation_naturality {W W' V V' : C}
    {a : V ⟶ W} {a' : V' ⟶ W'} {b : V ⟶ Y} {b' : V' ⟶ Y}
    (i : V ⟶ V') (j : W ⟶ W') (ha : i ≫ a' = a ≫ j) (hb : i ≫ b' = b)
    (f : (Q[C]).obj W' ⟶ (Q[C]).obj Z) :
    (Q[C]).map i ≫ E.localizedEvaluation a' b' f =
      E.localizedEvaluation a b ((Q[C]).map j ≫ f) := by
  unfold localizedEvaluation
  simp only [← Category.assoc]
  congr 1
  congr 1
  let := E.fibrantY
  let := E.fibrantZ
  apply ((presentsHomotopyProduct_iff _ _).1 (fibrantProduct_isHomotopyProduct Z Y) _).1
  apply Prod.ext
  · simp only [Category.assoc, productLift_fst, ← Functor.map_comp_assoc, ha]
  · simp only [Category.assoc, productLift_snd, ← Functor.map_comp, hb]

omit [EnrichedOrdinaryCategory SSet.{s} C] in
private theorem localizedEvaluation_iff_bijective_of_weakEquivalence {W W' V V' : C}
    {a : V ⟶ W} {a' : V' ⟶ W'} {b : V ⟶ Y} {b' : V' ⟶ Y}
    (i : V ⟶ V') (j : W ⟶ W') [WeakEquivalence i] [WeakEquivalence j]
    (ha : i ≫ a' = a ≫ j) (hb : i ≫ b' = b) :
    Function.Bijective (E.localizedEvaluation a b) ↔
      Function.Bijective (E.localizedEvaluation a' b') := by
  have := iso_Q_map i
  have := iso_Q_map j
  let d := Iso.homCongr (asIso ((Q[C]).map j)).symm (Iso.refl ((Q[C]).obj Z))
  let e := Iso.homCongr (asIso ((Q[C]).map i)).symm (Iso.refl ((Q[C]).obj X))
  have h : e ∘ E.localizedEvaluation a' b' = E.localizedEvaluation a b ∘ d := by
    funext f
    simpa [d, e, Iso.homCongr] using E.localizedEvaluation_naturality i j ha hb f
  have h' := congrArg Function.Bijective h
  rw [e.bijective.of_comp_iff', Function.Bijective.of_comp_iff _ d.bijective] at h'
  exact Iff.of_eq h'.symm

set_option backward.isDefEq.respectTransparency false in
private theorem map_comparison_bijective_iff (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) {W V : C} [IsCofibrant W] [IsCofibrant V]
    (q : V ⟶ W ⨯ Y) (K : SSet.{s}) :
    Function.Bijective
      (fun f : (Q[SSet.{s}]).obj K ⟶ (Q[SSet.{s}]).obj (E.mappingPullback T q) ↦
        f ≫ (Q[SSet.{s}]).map (E.mappingPullbackComparison T q)) ↔
    Function.Bijective (E.localizedEvaluation (tensorProductFst T q K)
      (tensorProductSnd T q K)) := by
  let := E.fibrantX
  let := E.fibrantY
  let := E.fibrantZ
  let := product_fibrant Z Y
  have : Fibration E.projection := (mem_trivialFibrations_iff _).1 E.trivialProjection |>.1
  let := isFibrant_of_fibration E.projection
  let := E.weakEquivalence_projection
  have := iso_Q_map E.projection
  let := E.mappingPullback_kanComplex T hT q
  let := simplicialCofibrant K
  let l := pullback.fst (mappingProductLeg (Z := Z) T q)
    (((eHomFunctor SSet.{s} C).obj (op V)).map E.projection)
  let r := pullback.snd (mappingProductLeg (Z := Z) T q)
    (((eHomFunctor SSet.{s} C).obj (op V)).map E.projection)
  have : WeakEquivalence l :=
    (mem_trivialFibrations_iff _).1 (E.mappingPullback_trivialFibrations T hT q).2 |>.2
  have := iso_Q_map l
  let d := (Iso.homCongr (Iso.refl ((Q[SSet.{s}]).obj K))
    (asIso ((Q[SSet.{s}]).map l))).trans (localizedTensorHomEquiv T hT W K Z)
  let e := localizedTensorHomEquiv T hT V K X
  have h : e ∘ (fun f ↦ f ≫ (Q[SSet.{s}]).map (E.mappingPullbackComparison T q)) =
      E.localizedEvaluation (tensorProductFst T q K) (tensorProductSnd T q K) ∘ d := by
    funext f
    obtain ⟨f, rfl⟩ := map_surjective_of_isLocalization (Q[SSet.{s}]) K _ f
    change e ((Q[SSet.{s}]).map f ≫ (Q[SSet.{s}]).map (E.mappingPullbackComparison T q)) =
      E.localizedEvaluation _ _ (d ((Q[SSet.{s}]).map f))
    simp only [d, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, asIso_hom, Category.id_comp,
      ← Functor.map_comp, localizedTensorHomEquiv_map, e]
    change (Q[C]).map (transpose T (f ≫ (r ≫
      ((eHomFunctor SSet.{s} C).obj (op V)).map E.evaluation))) =
      E.localizedEvaluation (tensorProductFst T q K) (tensorProductSnd T q K)
        ((Q[C]).map (transpose T (f ≫ l)))
    rw [← Category.assoc]
    have he : transpose T ((f ≫ r) ≫
        ((eHomFunctor SSet.{s} C).obj (op V)).map E.evaluation) =
        transpose T (f ≫ r) ≫ E.evaluation :=
      T.tensorHom.homEquiv_symm_naturality_three E.evaluation (f ≫ r)
    rw [he, (Q[C]).map_comp]
    have eq : transpose T (f ≫ r) ≫ E.projection =
        prod.lift (tensorProductFst T q K ≫ transpose T (f ≫ l)) (tensorProductSnd T q K) := by
      calc
        _ = transpose T ((f ≫ r) ≫ ((eHomFunctor SSet.{s} C).obj (op V)).map E.projection) :=
          (T.tensorHom.homEquiv_symm_naturality_three E.projection (f ≫ r)).symm
        _ = transpose T ((f ≫ l) ≫ mappingProductLeg (Z := Z) T q) := by
          rw [Category.assoc, Category.assoc]
          exact congrArg (fun k ↦ transpose T (f ≫ k))
            (pullback.condition (f := mappingProductLeg (Z := Z) T q)
              (g := ((eHomFunctor SSet.{s} C).obj (op V)).map E.projection)).symm
        _ = _ := mappingProductLeg_homEquiv_symm T q (f ≫ l)
    unfold localizedEvaluation
    rw [← Category.assoc]
    refine congrArg (fun k ↦ k ≫ (Q[C]).map E.evaluation) ?_
    apply (cancel_mono ((Q[C]).map E.projection)).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← Functor.map_comp, eq]
    apply ((presentsHomotopyProduct_iff _ _).1 (fibrantProduct_isHomotopyProduct Z Y) _).1
    apply Prod.ext
    · simp only [productLift_fst]
      rw [← Functor.map_comp, prod.lift_fst, Functor.map_comp]
    · simp only [← Functor.map_comp, prod.lift_snd, productLift_snd]
  have hb := congrArg Function.Bijective h
  rw [e.bijective.of_comp_iff', Function.Bijective.of_comp_iff _ d.bijective] at hb
  exact Iff.of_eq hb

private theorem homotopyInverse_iff_iso {A B : SSet.{s}} [A.KanComplex] [B.KanComplex]
    (f : A ⟶ B) : HasSimplicialHomotopyInverse f ↔ IsIso ((Q[SSet.{s}]).map f) := by
  constructor
  · intro h
    exact (weakEquivalence_iff_localization_isIso f).1
      ((weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_of_homotopyInverse h))
  · intro h
    let Q := Q[SSet.{s}]
    have hQ : Q.IsLocalization simplicialGeometricWeakEquivalences :=
      inferInstanceAs (Q.IsLocalization (weakEquivalences SSet.{s}))
    obtain ⟨g, hg⟩ := surjective_map_into_kan_of_geometric_localization Q
      (CategoryTheory.inv (Q.map f))
    refine ⟨g, (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).1 ?_,
      (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).1 ?_⟩
    · rw [Q.map_comp, hg, Q.map_id, IsIso.hom_inv_id]
    · rw [Q.map_comp, hg, Q.map_id, IsIso.inv_hom_id]

/-- In A.3.6.11 the projection from the strict pullback is a simplicial
homotopy equivalence between Kan complexes. -/
theorem mappingPullback_fst_hasSimplicialHomotopyInverse
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    {W V : C} [IsCofibrant W] [IsCofibrant V] (q : V ⟶ W ⨯ Y) :
    HasSimplicialHomotopyInverse (pullback.fst (mappingProductLeg (Z := Z) T q)
      (((eHomFunctor SSet.{s} C).obj (op V)).map E.projection)) := by
  let := E.fibrantZ
  let := mappingFibrant T hT W Z
  let := E.mappingPullback_kanComplex T hT q
  exact (homotopyInverse_iff_iso _).2 ((weakEquivalence_iff_localization_isIso _).1
    ((mem_trivialFibrations_iff _).1 (E.mappingPullback_trivialFibrations T hT q).2).2)

private theorem isWeakExponential_of_mappingPullback
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    (h : ∀ ⦃W V : C⦄ [IsCofibrant W] [IsCofibrant V] (q : V ⟶ W ⨯ Y),
      PresentsHomotopyProduct (q ≫ prod.fst) (q ≫ prod.snd) →
      HasSimplicialHomotopyInverse (E.mappingPullbackComparison T q)) :
    E.IsWeakExponential := by
  intro W V a b hab
  let j := CofibrantObject.HoCat.pResolutionObj W
  let i := CofibrantObject.HoCat.pResolutionObj V
  let sq : CommSq (initial.to _) (initial.to _) j (i ≫ a) := ⟨initial.hom_ext _ _⟩
  let q := prod.lift sq.lift (i ≫ b)
  have ha : i ≫ a = (q ≫ prod.fst) ≫ j := by rw [prod.lift_fst]; exact sq.fac_right.symm
  have hb : i ≫ b = q ≫ prod.snd := by rw [prod.lift_snd]
  have hq := (presentsHomotopyProduct_congr i j ha hb).2 hab
  let := E.fibrantX
  let := mappingFibrant T hT (CofibrantObject.HoCat.resolutionObj V) X
  let := E.mappingPullback_kanComplex T hT q
  have hf := (homotopyInverse_iff_iso (E.mappingPullbackComparison T q)).1 (h q hq)
  have hm := (E.map_comparison_bijective_iff T hT q (Δ[0] : SSet.{s})).1 (by
    let e := Iso.homCongr (Iso.refl ((Q[SSet.{s}]).obj (Δ[0] : SSet.{s})))
      (asIso ((Q[SSet.{s}]).map (E.mappingPullbackComparison T q)))
    simpa [e, Iso.homCongr] using e.bijective)
  have hm' : Function.Bijective (E.localizedEvaluation (q ≫ prod.fst) (q ≫ prod.snd)) :=
    (E.localizedEvaluation_iff_bijective_of_weakEquivalence
      (T.tensorPointIso _).hom (T.tensorPointIso _).hom
      (tensorPointIso_hom_naturality T (q ≫ prod.fst)).symm
      (by simp [tensorProductSnd, tensorProjection])).1 hm
  exact (E.localizedEvaluation_iff_bijective_of_weakEquivalence i j ha hb).1 hm'

/-- **HTT Proposition A.3.6.10.** A standard span is a weak exponential
exactly when the original strict mapping-space pullback comparison is a
homotopy equivalence for every supplied cofibrant homotopy-product presentation. -/
theorem isWeakExponential_iff_mappingPullback
    [IsLocallyPresentable.{s} C] (I G : MorphismProperty C) [IsSmall.{s} I] [IsSmall.{s} G]
    (hI : I.rlp = trivialFibrations C) (hG : G.rlp = fibrations C)
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    (hY : MultiplicationPreservesHomotopyColimits Y) :
    E.IsWeakExponential ↔
      ∀ ⦃W V : C⦄ [IsCofibrant W] [IsCofibrant V] (q : V ⟶ W ⨯ Y),
        PresentsHomotopyProduct (q ≫ prod.fst) (q ≫ prod.snd) →
        HasSimplicialHomotopyInverse (E.mappingPullbackComparison T q) := by
  refine ⟨?_, E.isWeakExponential_of_mappingPullback T hT⟩
  intro h W V _ _ q hq
  let := E.fibrantX
  let := E.fibrantY
  let := mappingFibrant T hT V X
  let := E.mappingPullback_kanComplex T hT q
  apply (homotopyInverse_iff_iso _).2
  apply isIso_of_yoneda_map_bijective
  intro D
  let K := (Q[SSet.{s}]).objPreimage D
  let e := (Q[SSet.{s}]).objObjPreimageIso D
  let f := (Q[SSet.{s}]).map (E.mappingPullbackComparison T q)
  have hb : Function.Bijective (fun g : (Q[SSet.{s}]).obj K ⟶ _ ↦ g ≫ f) :=
    (E.map_comparison_bijective_iff T hT q K).2
      (h _ _ (tensorProduct_presentsHomotopyProduct I G hI hG T hT q hq hY K))
  let pre := fun A : (weakEquivalences SSet.{s}).Localization ↦ Iso.homCongr e.symm (Iso.refl A)
  have eq : (fun g : D ⟶ _ ↦ g ≫ f) = (pre _).symm ∘ (fun g ↦ g ≫ f) ∘ pre _ := by
    funext g
    simp [pre, Iso.homCongr]
  change Function.Bijective (fun g : D ⟶ _ ↦ g ≫ f)
  rw [eq]
  exact ((Equiv.bijective _).comp hb).comp (Equiv.bijective _)

end StandardWeakExponentialSpan


end

end HigherToposTheory
