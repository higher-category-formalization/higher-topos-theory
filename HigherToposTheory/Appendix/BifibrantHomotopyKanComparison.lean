module

public import HigherToposTheory.Chapter1.EnrichedRightKanCanonical
public import HigherToposTheory.Chapter1.LocallyFibrantRepresentedKan
public import HigherToposTheory.Chapter1.TrivialModelStructure
public import HigherToposTheory.Chapter3.EnrichedModel.BifibrantFullSubcategories
import HigherToposTheory.Chapter3.EnrichedModel.TrivialExcellentModelCategory
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Bifibrant comparison for enriched homotopy Kan extensions

[HTT Remark A.3.3.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=896),
April 9, 2017, printed p. 878.

Given an excellent model category `V` and a combinatorial `V`-enriched model category `A`:
1. The full `V`-enriched subcategory `BifibrantSubcategory A` of fibrant-cofibrant objects
   is locally fibrant over `V` (`isLocallyFibrant_bifibrantSubcategory`).
2. For diagrams valued in `BifibrantSubcategory A`, the represented mapping-object criterion
   of Remark A.3.3.13 (`IsRepresentedHomotopyRightKan`) agrees with the model-categorical
   derived right Kan extension criterion (`IsHomotopyRightKan`) on the ambient diagrams in `A`
   (`isRepresentedHomotopyRightKan_bifibrant_iff`).
3. When `V` is Cartesian monoidal, the represented conical homotopy-limit and conical
   homotopy-colimit criteria on `BifibrantSubcategory A` agree with the model-categorical
   enriched homotopy right and left Kan extension criteria along the projection to the point
   (`isRepresentedConicalHomotopyLimit_bifibrant_iff` and
   `isRepresentedConicalHomotopyColimit_bifibrant_iff`).
4. Taking all objects of `A` as probes instead of `BifibrantSubcategory A` fails in general,
   even when `A` is locally fibrant over `V`: `AllWeakModelSet` enriched over
   `TrivialModelSet` separates the ambient represented test from the model-categorical test
   (`ambient_representedHomotopyRightKan_disagreement`).
-/

public section

open CategoryTheory Category Limits MorphismProperty MonoidalCategory MonoidalClosed
  Opposite HomotopicalAlgebra
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedModel
open scoped MonoidalClosed

universe u v w a h

namespace HigherToposTheory.BifibrantHomotopyKanComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Bifibrant full enriched subcategory and local fibrancy -/

section BifibrantSubcategory

/-- The full subcategory `A°` of fibrant-cofibrant objects of a model category `A`,
realized via `EnrichedModel.bifibrantPart ⊤` so that `ObjectProperty.FullSubcategory`
inherits its `V`-enriched ordinary category structure directly from `A`. -/
abbrev BifibrantSubcategory (A : Type a) [Category.{h} A] [ModelCategory A] : Type a :=
  (EnrichedModel.bifibrantPart (⊤ : ObjectProperty A)).FullSubcategory

theorem bifibrantSubcategory_isCofibrant {A : Type a} [Category.{h} A] [ModelCategory A]
    (X : BifibrantSubcategory A) : IsCofibrant X.obj :=
  X.property.2.1

theorem bifibrantSubcategory_isFibrant {A : Type a} [Category.{h} A] [ModelCategory A]
    (X : BifibrantSubcategory A) : IsFibrant X.obj :=
  X.property.2.2

/-- Construct an object of `BifibrantSubcategory A` from a cofibrant and fibrant object of `A`. -/
@[expose] def BifibrantSubcategory.mk {A : Type a} [Category.{h} A] [ModelCategory A]
    (X : A) [IsCofibrant X] [IsFibrant X] : BifibrantSubcategory A :=
  ⟨X, trivial, inferInstance, inferInstance⟩

/-- The canonical `V`-enriched inclusion functor `A° ⟶ A`, acting as the identity on all
enriched Hom objects. -/
@[expose] def bifibrantEnrichedInclusion (V : Type u) [Category.{v} V] [MonoidalCategory V]
    (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A] :
    EnrichedFunctor V (BifibrantSubcategory A) A where
  obj X := X.obj
  map X Y := 𝟙 (X.obj ⟶[V] Y.obj)
  map_id X := Category.comp_id _
  map_comp X Y Z := by
    change eComp V X.obj Y.obj Z.obj ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V X.obj Y.obj Z.obj
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

/-- Pushforward of `V`-enriched diagrams from `A°` into the ambient category `A`,
retaining the original enriched Hom maps without extra identity compositions so that
restriction and constant-diagram operations commute with it definitionally. -/
@[expose] def bifibrantDiagramInclusion {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type w} [EnrichedCategory V C]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A] :
    EnrichedFunctorCategory V C (BifibrantSubcategory A) ⥤ EnrichedFunctorCategory V C A where
  obj P := EnrichedFunctorCategory.of
    { obj x := (P.toEnrichedFunctor.obj x).obj
      map x y := P.toEnrichedFunctor.map x y
      map_id x := P.toEnrichedFunctor.map_id x
      map_comp x y z := P.toEnrichedFunctor.map_comp x y z }
  map α := homOfOrdinaryComponents (fun x ↦ (component α x).hom)
    (fun x y ↦ component_naturality α x y)
  map_id P := ordinaryComponent_ext (fun x ↦ by
    simp only [component_homOfOrdinaryComponents, component_id]
    rfl)
  map_comp α β := ordinaryComponent_ext (fun x ↦ by
    simp only [component_homOfOrdinaryComponents, component_comp]
    rfl)

@[simp]
theorem component_bifibrantDiagramInclusion_map
    {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type w} [EnrichedCategory V C]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    {P Q : EnrichedFunctorCategory V C (BifibrantSubcategory A)} (α : P ⟶ Q) (x : C) :
    component (bifibrantDiagramInclusion.map α) x = (component α x).hom := by
  dsimp only [bifibrantDiagramInclusion]
  exact component_homOfOrdinaryComponents _ _ x

/-- Diagram pushforward from `A°` to `A` commutes definitionally on objects with enriched
diagram restriction. -/
theorem bifibrantDiagramInclusion_restriction_obj
    {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (f : EnrichedFunctor V C D)
    (G₀ : EnrichedFunctorCategory V D (BifibrantSubcategory A)) :
    bifibrantDiagramInclusion.obj ((homTestRestriction (BifibrantSubcategory A) f).obj G₀) =
      (homTestRestriction A f).obj (bifibrantDiagramInclusion.obj G₀) :=
  rfl

/-- `bifibrantDiagramInclusion` is fully faithful on enriched natural transformations. -/
def bifibrantDiagramInclusionFullyFaithful
    {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type w} [EnrichedCategory V C]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A] :
    (bifibrantDiagramInclusion (V := V) (C := C) (A := A)).FullyFaithful where
  preimage {P Q} β :=
    homOfOrdinaryComponents (fun x ↦ ObjectProperty.homMk (component β x))
      (fun x y ↦ component_naturality β x y)
  map_preimage {P Q} β := ordinaryComponent_ext (fun x ↦ by
    rw [component_bifibrantDiagramInclusion_map, component_homOfOrdinaryComponents]
    rfl)
  preimage_map {P Q} α := ordinaryComponent_ext (fun x ↦ by
    rw [component_homOfOrdinaryComponents, component_bifibrantDiagramInclusion_map]
    ext
    rfl)

/-- In any `V`-enriched model category `A` over a monoidal model category `V`,
the full enriched subcategory `A°` of bifibrant objects is locally fibrant over `V`
(discharging the local fibrancy hypothesis of HTT Remark A.3.3.13). -/
theorem isLocallyFibrant_bifibrantSubcategory
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
    [IsMonoidalModelCategory V]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hA_enr : IsEnrichedModelCategory V A) :
    EnrichedModel.IsLocallyFibrant V (BifibrantSubcategory A) := by
  intro X Y
  obtain ⟨T⟩ := hA_enr.tensored
  let M := hA_enr.modelTensors T
  have : IsCofibrant X.obj := X.property.2.1
  have : IsFibrant Y.obj := Y.property.2.2
  exact M.hom_isFibrant

/-- Local fibrancy stated directly for `EnrichedModel.bifibrantFullSubcategory V ⊤`. -/
theorem isLocallyFibrant_bifibrantFullSubcategory
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
    [IsMonoidalModelCategory V]
    {A : Type a} [Category.{v} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hA_enr : IsEnrichedModelCategory V A) :
    EnrichedModel.IsLocallyFibrant V
      (EnrichedModel.bifibrantFullSubcategory V (⊤ : ObjectProperty A)) :=
  isLocallyFibrant_bifibrantSubcategory hA_enr

/-- Specialization of `isLocallyFibrant_bifibrantSubcategory` to an excellent base `V`. -/
theorem isLocallyFibrant_bifibrantSubcategory_of_isExcellent
    {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V] [ModelCategory V]
    (hV : IsExcellentModelCategory V)
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hA_enr : letI := isMonoidalModelCategory_of_isExcellent hV; IsEnrichedModelCategory V A) :
    EnrichedModel.IsLocallyFibrant V (BifibrantSubcategory A) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  exact isLocallyFibrant_bifibrantSubcategory hA_enr

end BifibrantSubcategory

/-! ### Adjunction invariance and Positive Agreement #1 (Homotopy right Kan extensions on `A°`) -/

section HomotopyRightKanAgreement

/-- Any two right adjoints to the same left adjoint define equivalent `IsHomotopyRightKan`
predicates, via the canonical conjugate isomorphism of right adjoints. -/
theorem isHomotopyRightKan_iff_of_same_leftAdjoint
    {B' : Type*} [Category* B'] [ModelCategory B']
    {B : Type*} [Category* B] [ModelCategory B]
    {L : B' ⥤ B} {R₁ R₂ : B ⥤ B'} (adj₁ : L ⊣ R₁) (adj₂ : L ⊣ R₂)
    {F : B} {G : B'} (η : L.obj G ⟶ F) :
    IsHomotopyRightKan adj₁ η ↔ IsHomotopyRightKan adj₂ η := by
  let u : R₁ ≅ R₂ := adj₁.rightAdjointUniq adj₂
  have hEquiv (F' : B) (α : L.obj G ⟶ F') :
      adj₁.homEquiv G F' α ≫ u.hom.app F' = adj₂.homEquiv G F' α := by
    apply (adj₂.homEquiv G F').symm.injective
    rw [Equiv.symm_apply_apply, adj₂.homEquiv_counit, Functor.map_comp, Category.assoc]
    have hCounit : L.map (u.hom.app F') ≫ adj₂.counit.app F' = adj₁.counit.app F' :=
      NatTrans.congr_app (Adjunction.rightAdjointUniq_hom_counit adj₁ adj₂) F'
    rw [hCounit, ← adj₁.homEquiv_counit, Equiv.symm_apply_apply]
  unfold IsHomotopyRightKan
  refine exists_congr fun F' ↦ exists_congr fun _ ↦ exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [← hEquiv F' (η ≫ i), weakEquivalence_postcomp_iff]

/-- Every self-enriched functor category into a closed monoidal category with a terminal object
has a terminal object. -/
theorem hasTerminal_enrichedFunctorCategory_self
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V] [HasTerminal V]
    {C : Type w} [EnrichedCategory V C] :
    HasTerminal (EnrichedFunctorCategory V C V) := by
  let (B : V) : (eCoyoneda V B).IsRightAdjoint :=
    ((selfEnrichedTensors V).tensorParameterAdjunction B).isRightAdjoint
  let : Enriched.HasConicalLimitsOfShape (Discrete PEmpty.{1}) V V :=
    ⟨fun _ ↦ { toHasLimit := inferInstance }⟩
  exact hasLimitsOfShape_of_hasConicalLimits

scoped instance instHasTerminalEnrichedFunctorCategorySelf
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V] [HasTerminal V]
    {C : Type w} [EnrichedCategory V C] :
    HasTerminal (EnrichedFunctorCategory V C V) :=
  hasTerminal_enrichedFunctorCategory_self

/-- Restriction of `V`-valued enriched diagrams along `f` is a left adjoint whenever `V` is an
excellent model category. -/
theorem homTestRestriction_self_isLeftAdjoint_of_isExcellent
    {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V] [ModelCategory V]
    (hV : IsExcellentModelCategory V)
    {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    (f : EnrichedFunctor V C D) :
    (homTestRestriction V f).IsLeftAdjoint := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  exact restriction_isLeftAdjoint_of_combinatorial hV_comb isEnrichedModelCategory_self f

/-- Over an excellent base `V`, the intrinsic represented right Kan predicate
`IsRepresentedHomotopyRightKan` on any `V`-enriched ordinary category `B` coincides with the
probe-by-probe model-categorical `IsHomotopyRightKan` test in `canonicalInjectiveDiagramModel`. -/
theorem isRepresentedHomotopyRightKan_iff_forall_isHomotopyRightKan
    {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V] [ModelCategory V]
    (hV : IsExcellentModelCategory V)
    {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    {B : Type a} [Category.{h} B] [EnrichedOrdinaryCategory V B]
    (f : EnrichedFunctor V C D)
    {F : EnrichedFunctorCategory V C B} {G : EnrichedFunctorCategory V D B}
    (θ : (homTestRestriction B f).obj G ⟶ F) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI : (homTestRestriction V f).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV f
    letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    let adjV := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self f
    IsRepresentedHomotopyRightKan θ ↔
      ∀ b : B, IsHomotopyRightKan adjV (representedHomKanTransformation b θ) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let : (homTestRestriction V f).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV f
  let := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  let := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  have hCV : HasInjectiveClasses (V := V) (C := C) (A := V) :=
    canonicalInjectiveDiagramModel_hasInjectiveClasses hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
  have hDV : HasInjectiveClasses (V := V) (C := D) (A := V) :=
    canonicalInjectiveDiagramModel_hasInjectiveClasses hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
  have hFibC : ∀ P : EnrichedFunctorCategory V C V,
      Fibration (terminal.from P) ↔ representedInjectivelyFibrant P := by
    refine representedInjectivelyFibrant_iff_of_model_lifting hCV.cof hCV.weq ?_
    intro X Y p
    rw [fibration_iff, ← trivialCofibrations_rlp]
    constructor
    · intro hp I J i hiC hiW
      exact hp i ⟨(cofibration_iff i).1 hiC, (weakEquivalence_iff i).1 hiW⟩
    · intro hp I J i hi
      exact hp i ((cofibration_iff i).2 hi.1) ((weakEquivalence_iff i).2 hi.2)
  refine (representedHomotopyRightKan_iff_injectiveRealization hCV.weq hDV.weq hFibC θ).trans ?_
  refine forall_congr' fun b ↦ ?_
  unfold IsHomotopyRightKan
  refine exists_congr fun P ↦ ?_
  simp only [isFibrant_iff]
  rfl

private theorem representedHomKanTransformation_bifibrant_eq
    {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
    {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (f : EnrichedFunctor V C D)
    {F₀ : EnrichedFunctorCategory V C (BifibrantSubcategory A)}
    {G₀ : EnrichedFunctorCategory V D (BifibrantSubcategory A)}
    (θ₀ : (homTestRestriction (BifibrantSubcategory A) f).obj G₀ ⟶ F₀)
    (a₀ : BifibrantSubcategory A) :
    representedHomKanTransformation a₀ θ₀ =
      representedHomKanTransformation (f := f)
        (F := bifibrantDiagramInclusion.obj F₀) (G := bifibrantDiagramInclusion.obj G₀)
        a₀.obj (bifibrantDiagramInclusion.map θ₀) := by
  apply ordinaryComponent_ext
  intro x
  rw [representedKan_originalLeg, representedKan_originalLeg,
    component_bifibrantDiagramInclusion_map]
  rfl

/-- **HTT Remark A.3.3.14** (positive right Kan comparison on `A°`).
For an excellent model category `V`, a combinatorial `V`-enriched model category `A`, an enriched
functor `f : C ⟶ D`, and diagrams `F₀, G₀` valued in the bifibrant full subcategory `A°` with a
map `θ₀ : f^* G₀ ⟶ F₀`, the represented homotopy right Kan extension test of Remark A.3.3.13 on
`A°` agrees with the model-categorical homotopy right Kan extension test on the pushed-forward
diagrams in `A`. -/
theorem isRepresentedHomotopyRightKan_bifibrant_iff
    {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V] [ModelCategory V]
    (hV : IsExcellentModelCategory V)
    {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : letI := isMonoidalModelCategory_of_isExcellent hV; IsEnrichedModelCategory V A)
    (f : EnrichedFunctor V C D)
    {F₀ : EnrichedFunctorCategory V C (BifibrantSubcategory A)}
    {G₀ : EnrichedFunctorCategory V D (BifibrantSubcategory A)}
    (θ₀ : (homTestRestriction (BifibrantSubcategory A) f).obj G₀ ⟶ F₀) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    letI : (homTestRestriction V f).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV f
    letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
    letI := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hA_comb hA_enr
    IsRepresentedHomotopyRightKan θ₀ ↔
      IsHomotopyRightKan (canonicalExtensionRightAdjunction hA_comb hA_enr f)
        (G := bifibrantDiagramInclusion.obj G₀) (F := bifibrantDiagramInclusion.obj F₀)
        (bifibrantDiagramInclusion.map θ₀) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let : (homTestRestriction V f).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV f
  let := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
  let := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hA_comb hA_enr
  let := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  let := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  let adjA := canonicalExtensionRightAdjunction hA_comb hA_enr f
  let adjV := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self f
  let F := bifibrantDiagramInclusion.obj F₀
  let G := bifibrantDiagramInclusion.obj G₀
  let θ : (homTestRestriction A f).obj G ⟶ F := bifibrantDiagramInclusion.map θ₀
  let η : G ⟶ (canonicalExtensionRight hA_comb hA_enr f).obj F := adjA.homEquiv G F θ
  have hF : ∀ x : C, IsFibrant (F.toEnrichedFunctor.obj x) :=
    fun x ↦ (F₀.toEnrichedFunctor.obj x).property.2.2
  have hG : ∀ y : D, IsFibrant (G.toEnrichedFunctor.obj y) :=
    fun y ↦ (G₀.toEnrichedFunctor.obj y).property.2.2
  have hTFAE := isHomotopyRightKan_tfae_canonical_general hV_comb hV.allCofibrant
    hA_comb hA_enr f η hF hG
  dsimp only at hTFAE
  have h13 : IsHomotopyRightKan adjA ((adjA.homEquiv G F).symm η) ↔
      ∀ (a : A) [IsCofibrant a] [IsFibrant a],
        IsHomotopyRightKan adjV
          ((adjV.homEquiv _ _).symm (representedHomKanMap a adjA adjV η)) :=
    hTFAE.out 1 3
  have hη : (adjA.homEquiv G F).symm η = θ := Equiv.symm_apply_apply _ _
  have hRep : IsRepresentedHomotopyRightKan θ₀ ↔
      ∀ b : BifibrantSubcategory A,
        IsHomotopyRightKan adjV (representedHomKanTransformation b θ₀) :=
    isRepresentedHomotopyRightKan_iff_forall_isHomotopyRightKan hV f θ₀
  have h13' : IsHomotopyRightKan adjA θ ↔
      ∀ (a : A) [IsCofibrant a] [IsFibrant a],
        IsHomotopyRightKan adjV
          ((adjV.homEquiv _ _).symm (representedHomKanMap a adjA adjV η)) :=
    hη ▸ h13
  refine hRep.trans (Iff.trans ?_ h13'.symm)
  constructor
  · intro h a haC haF
    let a₀ : BifibrantSubcategory A := ⟨a, trivial, haC, haF⟩
    have ha₀ := h a₀
    rw [representedHomKanTransformation_bifibrant_eq f θ₀ a₀] at ha₀
    unfold representedHomKanMap
    rw [hη, Equiv.symm_apply_apply]
    exact ha₀
  · intro h a₀
    let : IsCofibrant a₀.obj := a₀.property.2.1
    let : IsFibrant a₀.obj := a₀.property.2.2
    have ha := h a₀.obj
    unfold representedHomKanMap at ha
    rw [hη, Equiv.symm_apply_apply] at ha
    rw [representedHomKanTransformation_bifibrant_eq f θ₀ a₀]
    exact ha

end HomotopyRightKanAgreement

/-! ### Dual enriched homotopy left Kan extensions and conical homotopy limits/colimits on `A°` -/

section HomotopyLeftKan

/-- The model-categorical enriched homotopy left Kan extension predicate, dual to
`IsHomotopyRightKan`: there exists a weak equivalence `q : P' ⟶ P` from a cofibrant object `P'`
such that the left-adjunction transpose of `q ≫ θ` is a weak equivalence. -/
def IsEnrichedHomotopyLeftKan
    {B : Type*} [Category* B] [ModelCategory B]
    {B' : Type*} [Category* B'] [ModelCategory B']
    {L : B ⥤ B'} {R : B' ⥤ B} (adj : L ⊣ R) {P : B} {G : B'} (θ : P ⟶ R.obj G) : Prop :=
  ∃ (P' : B) (_ : IsCofibrant P') (q : P' ⟶ P), WeakEquivalence q ∧
    WeakEquivalence ((adj.homEquiv P' G).symm (q ≫ θ))

/-- Unfolding `IsEnrichedHomotopyLeftKan` on the mate of `η : L.obj P ⟶ G` gives the direct
cofibrant-replacement composite `L.map q ≫ η`. -/
theorem isEnrichedHomotopyLeftKan_iff
    {B : Type*} [Category* B] [ModelCategory B]
    {B' : Type*} [Category* B'] [ModelCategory B']
    {L : B ⥤ B'} {R : B' ⥤ B} (adj : L ⊣ R) {P : B} {G : B'} (η : L.obj P ⟶ G) :
    IsEnrichedHomotopyLeftKan adj (adj.homEquiv P G η) ↔
      ∃ (P' : B) (_ : IsCofibrant P') (q : P' ⟶ P), WeakEquivalence q ∧
        WeakEquivalence (L.map q ≫ η) := by
  unfold IsEnrichedHomotopyLeftKan
  refine exists_congr fun P' ↦ exists_congr fun _ ↦ exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]

/-- For a Quillen adjunction `adj : L ⊣ R`, `IsEnrichedHomotopyLeftKan` can be tested on any
chosen cofibrant replacement `q : P' ⟶ P`. -/
theorem isEnrichedHomotopyLeftKan_iff_of_replacement
    {B B' : Type*} [Category* B] [Category* B'] [ModelCategory B] [ModelCategory B']
    {L : B ⥤ B'} {R : B' ⥤ B} {adj : L ⊣ R} (hq : IsQuillenAdjunction adj)
    {P' P : B} {G : B'} (θ : P ⟶ R.obj G) (q : P' ⟶ P)
    [IsCofibrant P'] [WeakEquivalence q] :
    IsEnrichedHomotopyLeftKan adj θ ↔
      WeakEquivalence ((adj.homEquiv P' G).symm (q ≫ θ)) := by
  let r := CofibrantObject.HoCat.pResolutionObj P
  have test {X : B} [IsCofibrant X] (j : X ⟶ P) [WeakEquivalence j] :
      WeakEquivalence ((adj.homEquiv _ G).symm (r ≫ θ)) ↔
        WeakEquivalence ((adj.homEquiv X G).symm (j ≫ θ)) := by
    let s : CommSq (initial.to _) (initial.to X) r j := ⟨initialIsInitial.hom_ext _ _⟩
    have : WeakEquivalence s.lift := weakEquivalence_of_postcomp_of_fac s.fac_right
    have : WeakEquivalence (L.map s.lift) := hq.map_cofibrant_weakEquivalence _
    rw [← weakEquivalence_precomp_iff (L.map s.lift), ← adj.homEquiv_naturality_left_symm,
      ← Category.assoc, s.fac_right]
  constructor
  · rintro ⟨X, hX, j, hj, hh⟩
    exact (test q).1 ((test j).2 hh)
  · exact fun h ↦ ⟨P', inferInstance, q, inferInstance, h⟩

/-- Any two left adjoints to the same right adjoint define equivalent
`IsEnrichedHomotopyLeftKan` predicates. -/
theorem isEnrichedHomotopyLeftKan_iff_of_same_rightAdjoint
    {B : Type*} [Category* B] [ModelCategory B]
    {B' : Type*} [Category* B'] [ModelCategory B']
    {L₁ L₂ : B ⥤ B'} {R : B' ⥤ B} (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R)
    {P : B} {G : B'} (θ : P ⟶ R.obj G) :
    IsEnrichedHomotopyLeftKan adj₁ θ ↔ IsEnrichedHomotopyLeftKan adj₂ θ := by
  let u : L₁ ≅ L₂ := adj₁.leftAdjointUniq adj₂
  have hEquiv (P' : B) (α : P' ⟶ R.obj G) :
      u.inv.app P' ≫ (adj₁.homEquiv P' G).symm α = (adj₂.homEquiv P' G).symm α := by
    apply (adj₂.homEquiv P' G).injective
    rw [Equiv.apply_symm_apply, adj₂.homEquiv_unit, Functor.map_comp, ← Category.assoc]
    have hUnit : adj₂.unit.app P' ≫ R.map (u.inv.app P') = adj₁.unit.app P' := by
      apply (cancel_mono (R.map (u.hom.app P'))).1
      rw [Category.assoc, ← R.map_comp, Iso.inv_hom_id_app]
      erw [R.map_id, Category.comp_id]
      exact (Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ P').symm
    rw [hUnit, ← adj₁.homEquiv_unit, Equiv.apply_symm_apply]
  unfold IsEnrichedHomotopyLeftKan
  refine exists_congr fun P' ↦ exists_congr fun _ ↦ exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  rw [← hEquiv P' (q ≫ θ), weakEquivalence_precomp_iff]

/-- Restriction `f^* : A^D ⥤ A^C` is a right adjoint for every combinatorial `V`-enriched model
category `A` (HTT Proposition A.3.3.7). -/
theorem restriction_isRightAdjoint_of_combinatorial
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
    [IsMonoidalModelCategory V]
    {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    (f : EnrichedFunctor V C D) :
    (restriction A f).IsRightAdjoint := by
  have := hA_comb.isLocallyPresentable
  exact restriction_isRightAdjoint hA_enr.tensored.some hA_enr.cotensored.some f

/-- Canonical enriched left Kan extension `f_! : A^C ⥤ A^D` of HTT Proposition A.3.3.7,
depending only on `IsCombinatorialModelCategory` and `IsEnrichedModelCategory`. -/
def canonicalExtensionLeft
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
    [IsMonoidalModelCategory V]
    {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    (f : EnrichedFunctor V C D) :
    EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V D A :=
  letI := restriction_isRightAdjoint_of_combinatorial hA_comb hA_enr f
  (restriction A f).leftAdjoint

/-- Canonical enriched left Kan adjunction `f_! ⊣ f^*` of HTT Proposition A.3.3.7. -/
def canonicalExtensionLeftAdjunction
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
    [IsMonoidalModelCategory V]
    {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    (f : EnrichedFunctor V C D) :
    canonicalExtensionLeft hA_comb hA_enr f ⊣ restriction A f :=
  letI := restriction_isRightAdjoint_of_combinatorial hA_comb hA_enr f
  Adjunction.ofIsRightAdjoint _

/-- `canonicalExtensionLeftAdjunction` is a Quillen adjunction between the canonical projective
enriched diagram model structures of HTT Proposition A.3.3.2. -/
theorem canonicalExtensionLeftAdjunction_isQuillen
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
    [IsMonoidalModelCategory V]
    {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hVcof : ∀ K : V, IsCofibrant K)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    (f : EnrichedFunctor V C D) :
    letI := canonicalProjectiveDiagramModel (C := C) hVcof hA_comb hA_enr
    letI := canonicalProjectiveDiagramModel (C := D) hVcof hA_comb hA_enr
    IsQuillenAdjunction (canonicalExtensionLeftAdjunction hA_comb hA_enr f) := by
  have := hA_comb.isLocallyPresentable
  let := canonicalProjectiveDiagramModel (C := C) hVcof hA_comb hA_enr
  let := canonicalProjectiveDiagramModel (C := D) hVcof hA_comb hA_enr
  have hSpecC :=
    (exists_projectiveEnrichedDiagramModel_of_combinatorial (C := C) hVcof hA_comb hA_enr).choose_spec
  have hSpecD :=
    (exists_projectiveEnrichedDiagramModel_of_combinatorial (C := D) hVcof hA_comb hA_enr).choose_spec
  exact extensionLeft_isQuillen_projective hA_enr.tensored.some hA_enr.cotensored.some f
    hSpecC.2.2.1 hSpecD.2.2.1 hSpecC.2.1 hSpecD.2.1

end HomotopyLeftKan

section ConicalAgreement

scoped instance conicalPointEnrichedCategory
    {W : Type u} [Category.{v} W] [CartesianMonoidalCategory W] :
    EnrichedCategory W PUnit.{w + 1} :=
  conicalPointEnrichment CartesianMonoidalCategory.isTerminalTensorUnit

/-- **HTT Remark A.3.3.14** (conical homotopy limit agreement on `A°`).
Over a Cartesian monoidal excellent model category `V`, a cone `θ₀` over a diagram `P₀` in the
bifibrant full subcategory `A°` satisfies the represented conical homotopy limit criterion of
Remark A.3.3.13 if and only if its pushforward to `A` is a model-categorical homotopy right Kan
extension along the canonical projection `C ⟶ PUnit` in the injective diagram model structure. -/
theorem isRepresentedConicalHomotopyLimit_bifibrant_iff
    {V : Type u} [Category.{w} V] [CartesianMonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V] [ModelCategory V]
    (hV : IsExcellentModelCategory V)
    {C : Type w} [EnrichedCategory V C]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : letI := isMonoidalModelCategory_of_isExcellent hV; IsEnrichedModelCategory V A)
    {P₀ : EnrichedFunctorCategory V C (BifibrantSubcategory A)}
    {a₀ : BifibrantSubcategory A}
    (θ₀ : conicalConstantDiagram a₀ ⟶ P₀) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := C))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
    letI := canonicalInjectiveDiagramModel (C := PUnit.{w + 1}) hV.allCofibrant hA_comb hA_enr
    IsRepresentedConicalHomotopyLimit θ₀ ↔
      IsHomotopyRightKan
        (canonicalExtensionRightAdjunction hA_comb hA_enr (conicalIndexToPoint (W := V) (J := C)))
        (G := conicalPointDiagram a₀.obj) (F := bifibrantDiagramInclusion.obj P₀)
        (bifibrantDiagramInclusion.map θ₀) :=
  isRepresentedHomotopyRightKan_bifibrant_iff hV hA_comb hA_enr
    (conicalIndexToPoint (W := V) (J := C)) θ₀

/-! #### Opposite cotensor-to-tensor bridge for conical homotopy colimits -/

section OppositeCotensorBridge

/-- Chosen cotensors in `A` induce enriched tensors in `Aᵒᵖ` over any braided base `V`. -/
private def oppositeEnrichedTensors
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    (S : EnrichedCotensors V A) : EnrichedTensors V Aᵒᵖ where
  tensor Y K := op (S.cotensor Y.unop K)
  unit Y K := S.counit Y.unop K
  represents Y X K L := by
    have hEq :
        (fun f : L ⟶ (op (S.cotensor Y.unop K) ⟶[V] X) ↦
          (S.counit Y.unop K ⊗ₘ f) ≫ eComp V Y (op (S.cotensor Y.unop K)) X) =
        (fun g : L ⊗ K ⟶ (X.unop ⟶[V] Y.unop) ↦ (β_ K L).hom ≫ g) ∘
          (fun f : L ⟶ (X.unop ⟶[V] S.cotensor Y.unop K) ↦
            (f ⊗ₘ S.counit Y.unop K) ≫ eComp V X.unop (S.cotensor Y.unop K) Y.unop) := by
      funext f
      dsimp only [Function.comp_apply]
      change (S.counit Y.unop K ⊗ₘ f) ≫ eComp V (op Y.unop) (op (S.cotensor Y.unop K)) (op X.unop) =
        (β_ K L).hom ≫ (f ⊗ₘ S.counit Y.unop K) ≫ eComp V X.unop (S.cotensor Y.unop K) Y.unop
      exact tensorHom_eComp_op_eq (V := V) (S.counit Y.unop K) f
    rw [hEq]
    refine Function.Bijective.comp ?_ (S.represents Y.unop X.unop K L)
    exact ⟨fun a b hab ↦ (cancel_epi (β_ K L).hom).1 hab,
      fun b ↦ ⟨(β_ K L).inv ≫ b, Iso.hom_inv_id_assoc _ _⟩⟩

private theorem oppositeEnrichedTensors_tensorParameter_map
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A) (b : A) {K L : V} (k : K ⟶ L) :
    (((oppositeEnrichedTensors S).tensorParameter (op b)).map k).unop =
      ((S.cotensorBifunctor T).map k.op).app b := by
  let Top := oppositeEnrichedTensors S
  apply Quiver.Hom.op_inj
  apply (S.homEquiv b K (op (S.cotensor b L))).injective
  simp only [S.homEquiv_apply, Quiver.Hom.unop_op]
  rw [S.counit_cotensorBifunctor_map T k b]
  have hUnit := Top.unit_tensorParameter_map (op b) k
  change S.counit b K ≫ eHomWhiskerLeft V (op b) ((Top.tensorParameter (op b)).map k) =
    k ≫ S.counit b L at hUnit
  have hWhisk :
      eHomWhiskerLeft V (op b) ((Top.tensorParameter (op b)).map k) =
        eHomWhiskerRight V (((Top.tensorParameter (op b)).map k).unop) b := by
    simpa only [Quiver.Hom.op_unop] using
      whiskerLeft_opposite (((Top.tensorParameter (op b)).map k).unop) b
  rw [← hWhisk]
  exact hUnit

private def oppositeEnrichedDiagramFunctor
    (V : Type u) [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
    (C : Type w) [EnrichedCategory V C]
    (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A] :
    (EnrichedFunctorCategory V C A)ᵒᵖ ⥤ EnrichedFunctorCategory V Cᵒᵖ Aᵒᵖ where
  obj P := oppositeEnrichedDiagram P.unop
  map {P Q} f := oppositeEnrichedDiagramMap f.unop
  map_id P := ordinaryComponent_ext (fun x ↦ by
    rw [component_oppositeEnrichedDiagramMap, unop_id, component_id, op_id, component_id]
    rfl)
  map_comp {P Q R} f g := ordinaryComponent_ext (fun x ↦ by
    rw [component_comp, component_oppositeEnrichedDiagramMap, unop_comp, component_comp,
      op_comp, component_oppositeEnrichedDiagramMap, component_oppositeEnrichedDiagramMap])

private def oppositeEnrichedDiagramInverseObj
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
    {C : Type w} [EnrichedCategory V C]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    (Q : EnrichedFunctorCategory V Cᵒᵖ Aᵒᵖ) : EnrichedFunctorCategory V C A :=
  EnrichedFunctorCategory.of
    { obj x := (Q.toEnrichedFunctor.obj (op x)).unop
      map x y := Q.toEnrichedFunctor.map (op y) (op x)
      map_id x := Q.toEnrichedFunctor.map_id (op x)
      map_comp x y z := by
        have h := Q.toEnrichedFunctor.map_comp (op z) (op y) (op x)
        change eComp V (op z) (op y) (op x) ≫ Q.toEnrichedFunctor.map (op z) (op x) =
          (Q.toEnrichedFunctor.map (op z) (op y) ⊗ₘ
            Q.toEnrichedFunctor.map (op y) (op x)) ≫
            eComp V (op (Q.toEnrichedFunctor.obj (op z)).unop)
              (op (Q.toEnrichedFunctor.obj (op y)).unop)
              (op (Q.toEnrichedFunctor.obj (op x)).unop) at h
        rw [eComp_op_eq (V := V), Category.assoc, tensorHom_eComp_op_eq (V := V)] at h
        exact (cancel_epi (β_ _ _).hom).1 h }

private def oppositeEnrichedDiagramInverse
    (V : Type u) [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
    (C : Type w) [EnrichedCategory V C]
    (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A] :
    EnrichedFunctorCategory V Cᵒᵖ Aᵒᵖ ⥤ (EnrichedFunctorCategory V C A)ᵒᵖ where
  obj Q := op (oppositeEnrichedDiagramInverseObj Q)
  map {Q R} g :=
    (homOfOrdinaryComponents (F := oppositeEnrichedDiagramInverseObj R)
      (G := oppositeEnrichedDiagramInverseObj Q)
      (fun x ↦ (component g (op x)).unop) (fun x y ↦ by
        have hn := component_naturality g (op y) (op x)
        have hL :
            eHomWhiskerLeft V (Q.toEnrichedFunctor.obj (op y)) (component g (op x)) =
              eHomWhiskerRight V (component g (op x)).unop
                (Q.toEnrichedFunctor.obj (op y)).unop := by
          simpa only [Quiver.Hom.op_unop] using
            whiskerLeft_opposite (component g (op x)).unop
              (Q.toEnrichedFunctor.obj (op y)).unop
        have hR :
            eHomWhiskerRight V (component g (op y)) (R.toEnrichedFunctor.obj (op x)) =
              eHomWhiskerLeft V (R.toEnrichedFunctor.obj (op x)).unop
                (component g (op y)).unop := by
          simpa only [Quiver.Hom.op_unop] using
            whiskerRight_opposite (component g (op y)).unop
              (R.toEnrichedFunctor.obj (op x)).unop
        rw [hL, hR] at hn
        exact hn.symm)).op
  map_id Q := Quiver.Hom.unop_inj (ordinaryComponent_ext (fun x ↦ by
    rw [Quiver.Hom.unop_op, component_homOfOrdinaryComponents, component_id, unop_id,
      unop_id, component_id]
    rfl))
  map_comp {Q R S} f g := Quiver.Hom.unop_inj (ordinaryComponent_ext (fun x ↦ by
    rw [Quiver.Hom.unop_op, component_homOfOrdinaryComponents, component_comp, unop_comp,
      unop_comp, component_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op,
      component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]))

/-- Equivalence `(A^C)ᵒᵖ ≌ (Aᵒᵖ)^{Cᵒᵖ}` assembling `oppositeEnrichedDiagram` and
`oppositeEnrichedDiagramMap`. -/
private def oppositeEnrichedDiagramEquiv
    (V : Type u) [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
    (C : Type w) [EnrichedCategory V C]
    (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A] :
    (EnrichedFunctorCategory V C A)ᵒᵖ ≌ EnrichedFunctorCategory V Cᵒᵖ Aᵒᵖ where
  functor := oppositeEnrichedDiagramFunctor V C A
  inverse := oppositeEnrichedDiagramInverse V C A
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ Quiver.Hom.unop_inj
    (ordinaryComponent_ext (fun x ↦ by
      dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
        Iso.refl_hom, oppositeEnrichedDiagramFunctor, oppositeEnrichedDiagramInverse]
      rw [Category.id_comp, Category.comp_id, Quiver.Hom.unop_op,
        component_homOfOrdinaryComponents, component_oppositeEnrichedDiagramMap,
        Quiver.Hom.unop_op])))
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun g ↦
    ordinaryComponent_ext (fun x ↦ by
      dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
        Iso.refl_hom, oppositeEnrichedDiagramFunctor, oppositeEnrichedDiagramInverse]
      rw [Category.id_comp, Category.comp_id, component_oppositeEnrichedDiagramMap,
        Quiver.Hom.unop_op, component_homOfOrdinaryComponents, Quiver.Hom.op_unop]))
  functor_unitIso_comp P := by
    change (oppositeEnrichedDiagramFunctor V C A).map (𝟙 P) ≫ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

private def oppositeEnrichedPointFunctorObj
    {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    (P : EnrichedFunctorCategory V PUnit.{w + 1} A) :
    letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
    EnrichedFunctorCategory V PUnit.{w + 1} Aᵒᵖ :=
  letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
  EnrichedFunctorCategory.of
    { obj _ := op (P.toEnrichedFunctor.obj PUnit.unit)
      map _ _ := P.toEnrichedFunctor.map PUnit.unit PUnit.unit
      map_id _ := P.toEnrichedFunctor.map_id PUnit.unit
      map_comp _ _ _ := by
        change (λ_ (𝟙_ V)).hom ≫ P.toEnrichedFunctor.map PUnit.unit PUnit.unit =
          (P.toEnrichedFunctor.map PUnit.unit PUnit.unit ⊗ₘ
            P.toEnrichedFunctor.map PUnit.unit PUnit.unit) ≫
            eComp V (op (P.toEnrichedFunctor.obj PUnit.unit))
              (op (P.toEnrichedFunctor.obj PUnit.unit))
              (op (P.toEnrichedFunctor.obj PUnit.unit))
        rw [tensorHom_eComp_op_eq (V := V)]
        have hB : (β_ (𝟙_ V) (𝟙_ V)).hom = 𝟙 _ :=
          CartesianMonoidalCategory.hom_ext _ _
            (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _)
            (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _)
        change _ = (β_ (𝟙_ V) (𝟙_ V)).hom ≫ _
        rw [hB, Category.id_comp]
        exact P.toEnrichedFunctor.map_comp PUnit.unit PUnit.unit PUnit.unit }

private def oppositeEnrichedPointInverseObj
    {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    (Q : letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
      EnrichedFunctorCategory V PUnit.{w + 1} Aᵒᵖ) :
    EnrichedFunctorCategory V PUnit.{w + 1} A :=
  letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
  EnrichedFunctorCategory.of
    { obj _ := (Q.toEnrichedFunctor.obj PUnit.unit).unop
      map _ _ := Q.toEnrichedFunctor.map PUnit.unit PUnit.unit
      map_id _ := Q.toEnrichedFunctor.map_id PUnit.unit
      map_comp _ _ _ := by
        have h := Q.toEnrichedFunctor.map_comp PUnit.unit PUnit.unit PUnit.unit
        change (λ_ (𝟙_ V)).hom ≫ Q.toEnrichedFunctor.map PUnit.unit PUnit.unit =
          (Q.toEnrichedFunctor.map PUnit.unit PUnit.unit ⊗ₘ
            Q.toEnrichedFunctor.map PUnit.unit PUnit.unit) ≫
            eComp V (op (Q.toEnrichedFunctor.obj PUnit.unit).unop)
              (op (Q.toEnrichedFunctor.obj PUnit.unit).unop)
              (op (Q.toEnrichedFunctor.obj PUnit.unit).unop) at h
        rw [tensorHom_eComp_op_eq (V := V)] at h
        have hB : (β_ (𝟙_ V) (𝟙_ V)).hom = 𝟙 _ :=
          CartesianMonoidalCategory.hom_ext _ _
            (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _)
            (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _)
        change _ = (β_ (𝟙_ V) (𝟙_ V)).hom ≫ _ at h
        rw [hB, Category.id_comp] at h
        exact h }

private def oppositeEnrichedPointFunctor
    (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V]
    (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A] :
    letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
    (EnrichedFunctorCategory V PUnit.{w + 1} A)ᵒᵖ ⥤ EnrichedFunctorCategory V PUnit.{w + 1} Aᵒᵖ :=
  letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
  { obj P := oppositeEnrichedPointFunctorObj P.unop
    map {P Q} f := homOfOrdinaryComponents
      (F := oppositeEnrichedPointFunctorObj P.unop)
      (G := oppositeEnrichedPointFunctorObj Q.unop)
      (fun _ ↦ (component f.unop PUnit.unit).op)
      (fun _ _ ↦ by
        change P.unop.toEnrichedFunctor.map PUnit.unit PUnit.unit ≫
            eHomWhiskerLeft V (op (P.unop.toEnrichedFunctor.obj PUnit.unit))
              (component f.unop PUnit.unit).op =
          Q.unop.toEnrichedFunctor.map PUnit.unit PUnit.unit ≫
            eHomWhiskerRight V (component f.unop PUnit.unit).op
              (op (Q.unop.toEnrichedFunctor.obj PUnit.unit))
        rw [whiskerLeft_opposite, whiskerRight_opposite]
        exact (component_naturality f.unop PUnit.unit PUnit.unit).symm)
    map_id P := ordinaryComponent_ext (fun _ ↦ by
      rw [component_homOfOrdinaryComponents, unop_id, component_id, op_id, component_id]
      rfl)
    map_comp f g := ordinaryComponent_ext (fun _ ↦ by
      rw [component_comp, component_homOfOrdinaryComponents, unop_comp, component_comp,
        op_comp, component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]) }

private theorem component_oppositeEnrichedPointFunctor_map
    {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    {P Q : (EnrichedFunctorCategory V PUnit.{w + 1} A)ᵒᵖ} (f : P ⟶ Q) (x : PUnit.{w + 1}) :
    letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
    component ((oppositeEnrichedPointFunctor V A).map f) x = (component f.unop PUnit.unit).op := by
  let : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
  dsimp only [oppositeEnrichedPointFunctor]
  exact component_homOfOrdinaryComponents _ _ x

private def oppositeEnrichedPointInverse
    (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V]
    (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A] :
    letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
    EnrichedFunctorCategory V PUnit.{w + 1} Aᵒᵖ ⥤ (EnrichedFunctorCategory V PUnit.{w + 1} A)ᵒᵖ :=
  letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
  { obj Q := op (oppositeEnrichedPointInverseObj Q)
    map {Q R} g :=
      (homOfOrdinaryComponents
        (F := oppositeEnrichedPointInverseObj R)
        (G := oppositeEnrichedPointInverseObj Q)
        (fun _ ↦ (component g PUnit.unit).unop) (fun _ _ ↦ by
          have hn := component_naturality g PUnit.unit PUnit.unit
          have hL :
              eHomWhiskerLeft V (Q.toEnrichedFunctor.obj PUnit.unit) (component g PUnit.unit) =
                eHomWhiskerRight V (component g PUnit.unit).unop
                  (Q.toEnrichedFunctor.obj PUnit.unit).unop := by
            simpa only [Quiver.Hom.op_unop] using
              whiskerLeft_opposite (component g PUnit.unit).unop
                (Q.toEnrichedFunctor.obj PUnit.unit).unop
          have hR :
              eHomWhiskerRight V (component g PUnit.unit) (R.toEnrichedFunctor.obj PUnit.unit) =
                eHomWhiskerLeft V (R.toEnrichedFunctor.obj PUnit.unit).unop
                  (component g PUnit.unit).unop := by
            simpa only [Quiver.Hom.op_unop] using
              whiskerRight_opposite (component g PUnit.unit).unop
                (R.toEnrichedFunctor.obj PUnit.unit).unop
          rw [hL, hR] at hn
          exact hn.symm)).op
    map_id Q := Quiver.Hom.unop_inj (ordinaryComponent_ext (fun _ ↦ by
      rw [Quiver.Hom.unop_op, component_homOfOrdinaryComponents, component_id, unop_id,
        unop_id, component_id]
      rfl))
    map_comp f g := Quiver.Hom.unop_inj (ordinaryComponent_ext (fun _ ↦ by
      rw [Quiver.Hom.unop_op, component_homOfOrdinaryComponents, component_comp, unop_comp,
        unop_comp, component_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op,
        component_homOfOrdinaryComponents, component_homOfOrdinaryComponents])) }

/-- Equivalence `(A^{PUnit})ᵒᵖ ≌ (Aᵒᵖ)^{PUnit}` keeping the terminal index category `PUnit.{w+1}`
un-opposited, matching `conicalPointDiagram (op a)` in `LocallyFibrantRepresentedKan`. -/
private def oppositeEnrichedPointEquiv
    (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V]
    (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A] :
    letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
    (EnrichedFunctorCategory V PUnit.{w + 1} A)ᵒᵖ ≌ EnrichedFunctorCategory V PUnit.{w + 1} Aᵒᵖ :=
  letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
  { functor := oppositeEnrichedPointFunctor V A
    inverse := oppositeEnrichedPointInverse V A
    unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ Quiver.Hom.unop_inj
      (ordinaryComponent_ext (fun x ↦ by
        cases x
        dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
          Iso.refl_hom, oppositeEnrichedPointFunctor, oppositeEnrichedPointInverse]
        rw [Category.id_comp, Category.comp_id, Quiver.Hom.unop_op,
          component_homOfOrdinaryComponents, component_homOfOrdinaryComponents,
          Quiver.Hom.unop_op])))
    counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun g ↦
      ordinaryComponent_ext (fun x ↦ by
        cases x
        dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
          Iso.refl_hom, oppositeEnrichedPointFunctor, oppositeEnrichedPointInverse]
        rw [Category.id_comp, Category.comp_id, component_homOfOrdinaryComponents,
          Quiver.Hom.unop_op, component_homOfOrdinaryComponents, Quiver.Hom.op_unop]))
    functor_unitIso_comp P := by
      change (oppositeEnrichedPointFunctor V A).map (𝟙 P) ≫ 𝟙 _ = 𝟙 _
      rw [CategoryTheory.Functor.map_id, Category.comp_id] }

/-- In an enriched model category `A` over `V`, precomposition `eHomWhiskerRight V f b` with any
weak equivalence `f : X ⟶ X'` between cofibrant objects into a fibrant object `b` is a weak
equivalence in `V` (Ken Brown's lemma on `(eHomFunctor V A).flip.obj b`). -/
private theorem weakEquivalence_eHomWhiskerRight_of_cofibrant
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
    [IsMonoidalModelCategory V]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hA_enr : IsEnrichedModelCategory V A)
    {X X' : A} [IsCofibrant X] [IsCofibrant X'] (b : A) [IsFibrant b]
    (f : X ⟶ X') [WeakEquivalence f] :
    WeakEquivalence (eHomWhiskerRight V f b) := by
  have hPull : PullbackComparisonModelAxiom (eHomFunctor V A) :=
    (isEnrichedModelCategory_iff_pullbackComparison.1 hA_enr).2.2
  have hTrivCof : ∀ {U W : A} (j : U ⟶ W), Cofibration j → WeakEquivalence j →
      WeakEquivalence (eHomWhiskerRight V j b) := by
    intro U W j hjC hjW
    obtain ⟨T⟩ := hA_enr.tensored
    have : ∀ Z : A, ((eHomFunctor V A).obj (op Z)).IsRightAdjoint :=
      fun Z ↦ (T.tensorParameterAdjunction Z).isRightAdjoint
    let P := Functor.PullbackObjObj.ofIsTerminal (eHomFunctor V A) j (terminal.from b)
      terminalIsTerminal
    have hFib : Fibration (terminal.from b) := inferInstance
    have hTriv := (hPull j (terminal.from b) P hjC hFib).2 (Or.inl hjW)
    exact ((mem_trivialFibrations_iff P.π).1 hTriv).2
  let d := factorizationData (cofibrations A) (trivialFibrations A) (coprod.desc f (𝟙 X'))
  have hi : Cofibration d.i := (cofibration_iff _).2 d.hi
  obtain ⟨hpF, hpW⟩ := (mem_trivialFibrations_iff d.p).1 d.hp
  have _ : Fibration d.p := hpF
  have _ : WeakEquivalence d.p := hpW
  have hInl : Cofibration (coprod.inl : X ⟶ X ⨿ X') := by
    rw [cofibration_iff, ← trivialFibrations_llp]
    intro U W p hp
    obtain ⟨hp1, hp2⟩ := (mem_trivialFibrations_iff p).1 hp
    have _ : Fibration p := hp1
    have _ : WeakEquivalence p := hp2
    constructor
    intro u v sq
    let sq' : CommSq (initial.to U) (initial.to X') p (coprod.inr ≫ v) :=
      ⟨initialIsInitial.hom_ext _ _⟩
    exact ⟨⟨{ l := coprod.desc u sq'.lift
              fac_left := coprod.inl_desc _ _
              fac_right := coprod.hom_ext
                (by rw [coprod.inl_desc_assoc, sq.w])
                (by rw [coprod.inr_desc_assoc, sq'.fac_right]) }⟩⟩
  have hInr : Cofibration (coprod.inr : X' ⟶ X ⨿ X') := by
    rw [cofibration_iff, ← trivialFibrations_llp]
    intro U W p hp
    obtain ⟨hp1, hp2⟩ := (mem_trivialFibrations_iff p).1 hp
    have _ : Fibration p := hp1
    have _ : WeakEquivalence p := hp2
    constructor
    intro u v sq
    let sq' : CommSq (initial.to U) (initial.to X) p (coprod.inl ≫ v) :=
      ⟨initialIsInitial.hom_ext _ _⟩
    exact ⟨⟨{ l := coprod.desc sq'.lift u
              fac_left := coprod.inr_desc _ _
              fac_right := coprod.hom_ext
                (by rw [coprod.inl_desc_assoc, sq'.fac_right])
                (by rw [coprod.inr_desc_assoc, sq.w]) }⟩⟩
  let i₁ : X ⟶ d.Z := coprod.inl ≫ d.i
  let i₂ : X' ⟶ d.Z := coprod.inr ≫ d.i
  have hi₁C : Cofibration i₁ := inferInstance
  have hi₂C : Cofibration i₂ := inferInstance
  have hfac₁ : i₁ ≫ d.p = f := by
    change (coprod.inl ≫ d.i) ≫ d.p = f
    rw [Category.assoc, d.fac, coprod.inl_desc]
  have hfac₂ : i₂ ≫ d.p = 𝟙 X' := by
    change (coprod.inr ≫ d.i) ≫ d.p = 𝟙 X'
    rw [Category.assoc, d.fac, coprod.inr_desc]
  have hi₁W : WeakEquivalence i₁ := weakEquivalence_of_postcomp_of_fac hfac₁
  have hi₂W : WeakEquivalence i₂ := weakEquivalence_of_postcomp_of_fac hfac₂
  have hw₁ : WeakEquivalence (eHomWhiskerRight V i₁ b) := hTrivCof i₁ hi₁C hi₁W
  have hw₂ : WeakEquivalence (eHomWhiskerRight V i₂ b) := hTrivCof i₂ hi₂C hi₂W
  have hComp₂ : eHomWhiskerRight V d.p b ≫ eHomWhiskerRight V i₂ b = 𝟙 (X' ⟶[V] b) := by
    rw [← eHomWhiskerRight_comp, hfac₂, eHomWhiskerRight_id]
  have hwP : WeakEquivalence (eHomWhiskerRight V d.p b) :=
    weakEquivalence_of_postcomp_of_fac hComp₂
  have hComp₁ : eHomWhiskerRight V d.p b ≫ eHomWhiskerRight V i₁ b = eHomWhiskerRight V f b := by
    rw [← eHomWhiskerRight_comp, hfac₁]
  rw [← hComp₁]
  infer_instance

/-- Dual Yoneda detection of weak equivalences between cofibrant objects in an enriched model
category: if `X` and `Y` are cofibrant in `A` and `eHomWhiskerRight V d b` is a weak equivalence
in `V` for every bifibrant `b ∈ A°`, then `d : X ⟶ Y` is a weak equivalence in `A`. -/
private theorem weakEquivalence_of_bifibrant_precomp
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
    [IsCofibrant (𝟙_ V)]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (M : EnrichedModelTensors V A)
    {X Y : A} [IsCofibrant X] [IsCofibrant Y] (d : X ⟶ Y)
    (hd : ∀ (b : A) [IsCofibrant b] [IsFibrant b],
      WeakEquivalence (eHomWhiskerRight V d b)) :
    WeakEquivalence d := by
  let L := MorphismProperty.Q (weakEquivalences A)
  let LV := MorphismProperty.Q (weakEquivalences V)
  apply (weakEquivalence_iff_localization_isIso d).2
  have hAll : ∀ W : (weakEquivalences A).Localization,
      Function.Bijective (fun z : L.obj Y ⟶ W ↦ L.map d ≫ z) := by
    intro W
    let I : BifibrantObject A ⥤ _ := BifibrantObject.ι ⋙ L
    let : I.EssSurj := Localization.essSurj I (weakEquivalences (BifibrantObject A))
    let b := I.objPreimage W
    let e : L.obj b.1 ≅ W := I.objObjPreimageIso W
    have hb : Function.Bijective (fun z : L.obj Y ⟶ L.obj b.1 ↦ L.map d ≫ z) := by
      let eY := M.unitLocalizedHomEquiv Y b.1
      let eX := M.unitLocalizedHomEquiv X b.1
      have hw : IsIso (LV.map (eHomWhiskerRight V d b.1)) :=
        (weakEquivalence_iff_localization_isIso _).1 (hd b.1)
      let eH := Iso.homCongr (Iso.refl (LV.obj (𝟙_ V)))
        (asIso (LV.map (eHomWhiskerRight V d b.1)))
      convert ((eY.trans eH).trans eX.symm).bijective using 1
      funext z
      obtain ⟨f, rfl⟩ := map_surjective_of_isLocalization (X := Y) (Y := b.1) L z
      apply eX.injective
      change eX (L.map d ≫ L.map f) = eX (eX.symm (eH (eY (L.map f))))
      rw [Equiv.apply_symm_apply, ← L.map_comp]
      simp only [eH, Iso.homCongr_apply, Iso.refl_inv, asIso_hom, Category.id_comp]
      rw [M.unitLocalizedHomEquiv_map, M.unitLocalizedHomEquiv_map, ← Functor.map_comp]
      congr 1
      exact eHomEquiv_comp_eHomWhiskerRight d f
    let q₁ : (L.obj Y ⟶ W) ≃ (L.obj Y ⟶ L.obj b.1) :=
      Iso.homCongr (Iso.refl (L.obj Y)) e.symm
    let q₂ : (L.obj X ⟶ L.obj b.1) ≃ (L.obj X ⟶ W) :=
      Iso.homCongr (Iso.refl (L.obj X)) e
    convert ((q₁.trans (Equiv.ofBijective _ hb)).trans q₂).bijective using 1
    funext z
    simp [q₁, q₂, Iso.homCongr, Category.assoc]
  obtain ⟨g, hg⟩ := (hAll (L.obj X)).2 (𝟙 (L.obj X))
  dsimp only at hg
  have hgd : g ≫ L.map d = 𝟙 (L.obj Y) :=
    (hAll (L.obj Y)).1 (by dsimp only; rw [← Category.assoc, hg, Category.id_comp, Category.comp_id])
  exact ⟨g, hg, hgd⟩

/-- A projectively cofibrant enriched diagram in a combinatorial `V`-enriched model category over
an all-cofibrant base `V` is objectwise cofibrant in `A`. -/
private theorem isCofibrant_component_of_projective
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V] [ModelCategory V]
    [IsMonoidalModelCategory V]
    {C : Type w} [EnrichedCategory V C]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hVcof : ∀ K : V, IsCofibrant K)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    (P : EnrichedFunctorCategory V C A)
    (hP : letI := canonicalProjectiveDiagramModel (C := C) hVcof hA_comb hA_enr; IsCofibrant P)
    (x : C) :
    IsCofibrant (P.toEnrichedFunctor.obj x) := by
  have := hA_comb.isLocallyPresentable
  let Mproj := canonicalProjectiveDiagramModel (C := C) hVcof hA_comb hA_enr
  let := Mproj
  have hSpec :=
    (exists_projectiveEnrichedDiagramModel_of_combinatorial (C := C) hVcof hA_comb hA_enr).choose_spec
  obtain ⟨T⟩ := hA_enr.tensored
  obtain ⟨S⟩ := hA_enr.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff S).1 (hA_enr.tensor T)
  obtain ⟨I, _, _, _, _, _, hI, _⟩ := hA_comb.exists_generators
  have hLe : (EnrichedFunctorCategory.projectiveCofibrations :
      MorphismProperty (EnrichedFunctorCategory V C A)) ≤
      EnrichedFunctorCategory.injectiveCofibrations :=
    (enrichedDiagramCofibrationGeneration T S hVcof hT Mproj hSpec.1 I hI).2.1
  have hCofInit : cofibrations (EnrichedFunctorCategory V C A) (initial.to P) :=
    (cofibration_iff _).1 ((isCofibrant_iff P).1 hP)
  rw [hSpec.1] at hCofInit
  have hInj : cofibrations A (component (initial.to P) x) := hLe (initial.to P) hCofInit x
  have : ∀ X : A, ((eHomFunctor V A).flip.obj X).IsRightAdjoint :=
    fun X ↦ (S.cotensorParameterAdjunction X).isRightAdjoint
  have : ∀ (D : Discrete PEmpty.{1} ⥤ A) (B : A),
      PreservesLimit D.op ((eHomFunctor V A).flip.obj B) :=
    fun _ _ ↦ inferInstance
  have := evaluation_preservesColimitsOfShape (J := Discrete PEmpty.{1}) (V := V) (C := C)
    (A := A) x
  let E := evaluation (V := V) (C := C) (A := A) x
  have hi := IsInitial.isInitialObj E (⊥_ EnrichedFunctorCategory V C A) initialIsInitial
  exact (isCofibrant_iff_of_isInitial (E.map (initial.to P)) hi).2 ((cofibration_iff _).2 hInj)

/-- If `P'` is projectively cofibrant in `A^C` and `b` is fibrant in `A`, then the contravariant
mapping diagram `x ↦ Map_A(P'(x), b)` in `V^{Cᵒᵖ}` is injectively fibrant. -/
private theorem representedInjectivelyFibrant_opposite_of_projectiveCofibrant
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
    [ModelCategory V] [IsMonoidalModelCategory V]
    {C : Type w} [EnrichedCategory V C]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hVcof : ∀ K : V, IsCofibrant K)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    (P' : EnrichedFunctorCategory V C A)
    (hP' : letI := canonicalProjectiveDiagramModel (C := C) hVcof hA_comb hA_enr; IsCofibrant P')
    (b : A) [IsFibrant b] :
    representedInjectivelyFibrant ((representedHom (op b)).obj (oppositeEnrichedDiagram P')) := by
  let := canonicalProjectiveDiagramModel (C := C) hVcof hA_comb hA_enr
  have hSpec :=
    (exists_projectiveEnrichedDiagramModel_of_combinatorial (C := C) hVcof hA_comb hA_enr).choose_spec
  obtain ⟨T⟩ := hA_enr.tensored
  obtain ⟨S⟩ := hA_enr.cotensored
  have hCotPull : PullbackComparisonModelAxiom (S.cotensorBifunctor T) :=
    hA_enr.cotensor_pullbackComparison T S
  let Top := oppositeEnrichedTensors S
  let eqv := oppositeEnrichedDiagramEquiv V C A
  let adjCot : (pointwiseTensor (C := Cᵒᵖ) Top (op b) ⋙ eqv.inverse) ⊣
      (eqv.functor ⋙ representedHom (op b)) :=
    (pointwiseTensorHomAdjunction (C := Cᵒᵖ) Top (op b)).comp eqv.symm.toAdjunction
  let termOp : EnrichedFunctorCategory V C A := ⊥_ EnrichedFunctorCategory V C A
  have hTermOp : IsTerminal (op termOp : (EnrichedFunctorCategory V C A)ᵒᵖ) :=
    terminalOpOfInitial initialIsInitial
  have hTermImg : IsTerminal ((eqv.functor ⋙ representedHom (op b)).obj (op termOp)) := by
    have : (eqv.functor ⋙ representedHom (op b)).IsRightAdjoint := adjCot.isRightAdjoint
    exact IsTerminal.isTerminalObj (eqv.functor ⋙ representedHom (op b)) (op termOp) hTermOp
  intro X Y j hjC hjW
  let qMap : (eqv.functor ⋙ representedHom (op b)).obj (op P') ⟶
      (eqv.functor ⋙ representedHom (op b)).obj (op termOp) :=
    (eqv.functor ⋙ representedHom (op b)).map (initial.to P').op
  suffices hLift : HasLiftingProperty j qMap by
    let eTerm : (eqv.functor ⋙ representedHom (op b)).obj (op termOp) ≅
        ⊤_ EnrichedFunctorCategory V Cᵒᵖ V :=
      hTermImg.uniqueUpToIso terminalIsTerminal
    have hComp : qMap ≫ eTerm.hom =
        terminal.from ((representedHom (op b)).obj (oppositeEnrichedDiagram P')) :=
      terminalIsTerminal.hom_ext _ _
    rw [← hComp]
    exact inferInstance
  apply (adjCot.hasLiftingProperty_iff j (initial.to P').op).1
  let u : ((pointwiseTensor (C := Cᵒᵖ) Top (op b) ⋙ eqv.inverse).obj Y).unop ⟶
      ((pointwiseTensor (C := Cᵒᵖ) Top (op b) ⋙ eqv.inverse).obj X).unop :=
    ((pointwiseTensor (C := Cᵒᵖ) Top (op b) ⋙ eqv.inverse).map j).unop
  suffices hLiftA : HasLiftingProperty (initial.to P') u by
    constructor
    intro f g sq
    let sqA : CommSq g.unop (initial.to P') u f.unop :=
      ⟨by simpa only [unop_comp, Quiver.Hom.unop_op] using congrArg Quiver.Hom.unop sq.w.symm⟩
    obtain ⟨l⟩ := (hLiftA.sq_hasLift sqA).exists_lift
    exact ⟨⟨{ l := l.l.op
              fac_left := Quiver.Hom.unop_inj l.fac_right
              fac_right := Quiver.Hom.unop_inj l.fac_left }⟩⟩
  have hCofP' : cofibrations (EnrichedFunctorCategory V C A) (initial.to P') :=
    (cofibration_iff _).1 ((isCofibrant_iff P').1 hP')
  have hTrivFibU : trivialFibrations (EnrichedFunctorCategory V C A) u := by
    change fibrations _ u ∧ weakEquivalences _ u
    rw [hSpec.2.2.1, hSpec.2.1]
    have hPt (x : C) : trivialFibrations A (component u x) := by
      have hCompU : component u x = ((S.cotensorBifunctor T).map (component j (op x)).op).app b := by
        dsimp only [u, eqv, oppositeEnrichedDiagramEquiv, oppositeEnrichedDiagramInverse,
          Functor.comp_map]
        rw [Quiver.Hom.unop_op, component_homOfOrdinaryComponents, component_pointwiseTensor_map]
        exact oppositeEnrichedTensors_tensorParameter_map T S b (component j (op x))
      rw [hCompU]
      have : ∀ K : V, ((S.cotensorBifunctor T).obj (op K)).IsRightAdjoint :=
        fun K ↦ (S.tensorCotensorAdjunction T K).isRightAdjoint
      let Ppb := Functor.PullbackObjObj.ofIsTerminal (S.cotensorBifunctor T)
        (component j (op x)) (terminal.from b) terminalIsTerminal
      exact (hCotPull (component j (op x)) (terminal.from b) Ppb
        ((cofibration_iff _).2 (hjC (op x))) inferInstance).2
        (Or.inl ((weakEquivalence_iff _).2 (hjW (op x))))
    exact ⟨fun x ↦ (hPt x).1, fun x ↦ (hPt x).2⟩
  rw [← cofibrations_rlp] at hTrivFibU
  exact hTrivFibU _ hCofP'

end OppositeCotensorBridge

/-- **HTT Remark A.3.3.14** (conical homotopy colimit agreement on `A°`).
Over a Cartesian monoidal excellent model category `V`, a cocone `θ₀` under a diagram `P₀` in the
bifibrant full subcategory `A°` satisfies the represented conical homotopy colimit criterion of
Remark A.3.3.13 if and only if its pushforward to `A` is a model-categorical enriched homotopy left
Kan extension along the canonical projection `C ⟶ PUnit` in the projective diagram model
structure. -/
theorem isRepresentedConicalHomotopyColimit_bifibrant_iff
    {V : Type u} [Category.{w} V] [CartesianMonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V] [ModelCategory V]
    (hV : IsExcellentModelCategory V)
    {C : Type w} [EnrichedCategory V C]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : letI := isMonoidalModelCategory_of_isExcellent hV; IsEnrichedModelCategory V A)
    {P₀ : EnrichedFunctorCategory V C (BifibrantSubcategory A)}
    {a₀ : BifibrantSubcategory A}
    (θ₀ : P₀ ⟶ conicalConstantDiagram a₀) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := Cᵒᵖ))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    letI := canonicalProjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
    letI := canonicalProjectiveDiagramModel (C := PUnit.{w + 1}) hV.allCofibrant hA_comb hA_enr
    IsRepresentedConicalHomotopyColimit θ₀ ↔
      IsEnrichedHomotopyLeftKan
        (canonicalExtensionLeftAdjunction hA_comb hA_enr (conicalIndexToPoint (W := V) (J := C)))
        (P := bifibrantDiagramInclusion.obj P₀) (G := conicalPointDiagram a₀.obj)
        (bifibrantDiagramInclusion.map θ₀) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
  let fC : EnrichedFunctor V C PUnit.{w + 1} := conicalIndexToPoint (W := V) (J := C)
  let fCop : EnrichedFunctor V Cᵒᵖ PUnit.{w + 1} := conicalIndexToPoint (W := V) (J := Cᵒᵖ)
  let : (homTestRestriction V fCop).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV fCop
  let MprojC := canonicalProjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
  let MprojPt := canonicalProjectiveDiagramModel (C := PUnit.{w + 1}) hV.allCofibrant hA_comb hA_enr
  let MinjVCop := canonicalInjectiveDiagramModel (C := Cᵒᵖ) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  let MinjVPt := canonicalInjectiveDiagramModel (C := PUnit.{w + 1}) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  let adjLeft := canonicalExtensionLeftAdjunction hA_comb hA_enr fC
  let adjV := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self fCop
  have qLeft : (letI := MprojC; letI := MprojPt; IsQuillenAdjunction adjLeft) :=
    canonicalExtensionLeftAdjunction_isQuillen hV.allCofibrant hA_comb hA_enr fC
  have hCV : (letI := MinjVCop; HasInjectiveClasses (V := V) (C := Cᵒᵖ) (A := V)) :=
    canonicalInjectiveDiagramModel_hasInjectiveClasses hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
  have hDV : (letI := MinjVPt; HasInjectiveClasses (V := V) (C := PUnit.{w + 1}) (A := V)) :=
    canonicalInjectiveDiagramModel_hasInjectiveClasses hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
  have qV : (letI := MinjVCop; letI := MinjVPt; IsQuillenAdjunction adjV) := by
    let := MinjVCop; let := MinjVPt
    have := hV_comb.isLocallyPresentable
    exact extensionRight_isQuillen_injective (selfEnrichedTensors V)
      (selfEnrichedCotensors IsMonoidalModelCategory.tensorRight_isLeftAdjoint)
      fCop hCV.cof hDV.cof hCV.weq hDV.weq
  let P : EnrichedFunctorCategory V C A := bifibrantDiagramInclusion.obj P₀
  let θ : P ⟶ conicalConstantDiagram a₀.obj := bifibrantDiagramInclusion.map θ₀
  let P' : EnrichedFunctorCategory V C A :=
    letI := MprojC; CofibrantObject.HoCat.resolutionObj P
  let q : P' ⟶ P :=
    letI := MprojC; CofibrantObject.HoCat.pResolutionObj P
  have hP'cof : (letI := MprojC; IsCofibrant P') := by
    let := MprojC
    exact inferInstanceAs (IsCofibrant (CofibrantObject.HoCat.resolutionObj P))
  have hqWeq : (letI := MprojC; WeakEquivalence q) := by
    let := MprojC
    exact inferInstanceAs (WeakEquivalence (CofibrantObject.HoCat.pResolutionObj P))
  let δ : (canonicalExtensionLeft hA_comb hA_enr fC).obj P' ⟶ conicalPointDiagram a₀.obj :=
    (adjLeft.homEquiv P' (conicalPointDiagram a₀.obj)).symm (q ≫ θ)
  have hLeftIff :
      (letI := MprojC; letI := MprojPt; IsEnrichedHomotopyLeftKan adjLeft θ) ↔
        (letI := MprojPt; WeakEquivalence δ) := by
    let := MprojC; let := MprojPt
    exact isEnrichedHomotopyLeftKan_iff_of_replacement qLeft θ q
  let eqvC := oppositeEnrichedDiagramEquiv V C A
  let eqvPt : (EnrichedFunctorCategory V PUnit.{w + 1} A)ᵒᵖ ≌
      EnrichedFunctorCategory V PUnit.{w + 1} Aᵒᵖ :=
    oppositeEnrichedPointEquiv V A
  let Rop : EnrichedFunctorCategory V Cᵒᵖ Aᵒᵖ ⥤ EnrichedFunctorCategory V PUnit.{w + 1} Aᵒᵖ :=
    eqvC.inverse ⋙ (canonicalExtensionLeft hA_comb hA_enr fC).op ⋙ eqvPt.functor
  let hResIso : eqvPt.inverse ⋙ (restriction A fC).op ⋙ eqvC.functor ≅
      homTestRestriction Aᵒᵖ fCop :=
    NatIso.ofComponents
      (fun _ ↦ Iso.refl _)
      (fun {G H} α ↦ ordinaryComponent_ext (fun x ↦ by
        dsimp only [Functor.comp_map, Iso.refl_hom, eqvC, oppositeEnrichedDiagramEquiv,
          oppositeEnrichedDiagramFunctor, eqvPt, oppositeEnrichedPointEquiv,
          oppositeEnrichedPointInverse]
        rw [Category.id_comp, Category.comp_id, component_homTestRestriction_map,
          component_oppositeEnrichedDiagramMap, Functor.op_map, Quiver.Hom.unop_op,
          restriction_map_component, Quiver.Hom.unop_op,
          component_homOfOrdinaryComponents, Quiver.Hom.op_unop]))
  let adjLeftOp : (restriction A fC).op ⊣ (canonicalExtensionLeft hA_comb hA_enr fC).op :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun X Y ↦
          { toFun := fun f ↦ ((adjLeft.homEquiv Y.unop X.unop).symm f.unop).op
            invFun := fun g ↦ (adjLeft.homEquiv Y.unop X.unop g.unop).op
            left_inv := fun f ↦ by
              simp only [Quiver.Hom.unop_op, Equiv.apply_symm_apply, Quiver.Hom.op_unop]
            right_inv := fun g ↦ by
              simp only [Quiver.Hom.unop_op, Equiv.symm_apply_apply, Quiver.Hom.op_unop] }
        homEquiv_naturality_left_symm := fun f g ↦ Quiver.Hom.unop_inj (by
          dsimp only [Equiv.coe_fn_symm_mk, Functor.op_map, Quiver.Hom.unop_op]
          exact adjLeft.homEquiv_naturality_right g.unop f.unop)
        homEquiv_naturality_right := fun f g ↦ Quiver.Hom.unop_inj (by
          dsimp only [Equiv.coe_fn_mk, Functor.op_map, Quiver.Hom.unop_op]
          exact adjLeft.homEquiv_naturality_left_symm g.unop f.unop) }
  let adjAop : homTestRestriction Aᵒᵖ fCop ⊣ Rop :=
    ((eqvPt.symm.toAdjunction.comp adjLeftOp).comp eqvC.toAdjunction).ofNatIsoLeft hResIso
  have hAdjAop_comp :
      component (adjAop.homEquiv (conicalPointDiagram (op a₀.obj)) (oppositeEnrichedDiagram P')
        (oppositeConicalCocone (q ≫ θ))) PUnit.unit =
        (component δ PUnit.unit).op := by
    have hStep0 :
        adjAop.homEquiv (conicalPointDiagram (op a₀.obj)) (oppositeEnrichedDiagram P')
          (oppositeConicalCocone (q ≫ θ)) =
        eqvPt.symm.toAdjunction.homEquiv (conicalPointDiagram (op a₀.obj))
          ((canonicalExtensionLeft hA_comb hA_enr fC).op.obj
            (eqvC.inverse.obj (oppositeEnrichedDiagram P')))
          (adjLeftOp.homEquiv
            (eqvPt.symm.functor.obj (conicalPointDiagram (op a₀.obj)))
            (eqvC.inverse.obj (oppositeEnrichedDiagram P'))
            (eqvC.toAdjunction.homEquiv
              ((eqvPt.symm.functor ⋙ (restriction A fC).op).obj
                (conicalPointDiagram (op a₀.obj)))
              (oppositeEnrichedDiagram P')
              (hResIso.hom.app (conicalPointDiagram (op a₀.obj)) ≫
                oppositeConicalCocone (q ≫ θ)))) := by
      dsimp only [adjAop]
      rw [Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.comp_homEquiv,
        Adjunction.comp_homEquiv]
      rfl
    have h1 :
        eqvC.toAdjunction.homEquiv
          ((eqvPt.symm.functor ⋙ (restriction A fC).op).obj (conicalPointDiagram (op a₀.obj)))
          (oppositeEnrichedDiagram P')
          (hResIso.hom.app (conicalPointDiagram (op a₀.obj)) ≫ oppositeConicalCocone (q ≫ θ)) =
        (q ≫ θ).op := by
      rw [Adjunction.homEquiv_unit]
      erw [Category.id_comp, Category.id_comp]
      apply Quiver.Hom.unop_inj
      apply ordinaryComponent_ext
      intro x
      dsimp only [eqvC, oppositeEnrichedDiagramEquiv, oppositeEnrichedDiagramInverse]
      rw [Quiver.Hom.unop_op, component_homOfOrdinaryComponents]
      change (component (oppositeEnrichedDiagramMap (q ≫ θ)) (op x)).unop = component (q ≫ θ) x
      rw [component_oppositeEnrichedDiagramMap, Quiver.Hom.unop_op]
    rw [hStep0, h1]
    have h2 : adjLeftOp.homEquiv (op (conicalPointDiagram a₀.obj)) (op P') (q ≫ θ).op = δ.op := by
      dsimp only [adjLeftOp]
      rw [Adjunction.mkOfHomEquiv_homEquiv]
      rfl
    change component (eqvPt.symm.toAdjunction.homEquiv (conicalPointDiagram (op a₀.obj))
        ((canonicalExtensionLeft hA_comb hA_enr fC).op.obj (op P'))
        (adjLeftOp.homEquiv (op (conicalPointDiagram a₀.obj)) (op P') (q ≫ θ).op)) PUnit.unit = _
    rw [h2, Adjunction.homEquiv_unit, component_comp]
    have hCounit : component (eqvPt.symm.toAdjunction.unit.app (conicalPointDiagram (op a₀.obj)))
        PUnit.unit = 𝟙 _ := by
      change component (𝟙 _) PUnit.unit = 𝟙 _
      exact component_id _ PUnit.unit
    erw [hCounit, Category.id_comp]
    exact component_oppositeEnrichedPointFunctor_map _ PUnit.unit
  unfold IsRepresentedConicalHomotopyColimit
  have hRepIff :
      IsRepresentedHomotopyRightKan (f := fCop) (G := conicalPointDiagram (op a₀))
        (oppositeConicalCocone θ₀) ↔
      (letI := MinjVCop; letI := MinjVPt
       ∀ b₀ : (BifibrantSubcategory A)ᵒᵖ,
         IsHomotopyRightKan adjV
           (representedHomKanTransformation b₀ (oppositeConicalCocone θ₀))) := by
    let := MinjVCop; let := MinjVPt
    have hCV' := hCV
    have hDV' := hDV
    have hFibC : ∀ Q : EnrichedFunctorCategory V Cᵒᵖ V,
        Fibration (terminal.from Q) ↔ representedInjectivelyFibrant Q := by
      refine representedInjectivelyFibrant_iff_of_model_lifting hCV'.cof hCV'.weq ?_
      intro X Y p
      rw [fibration_iff, ← trivialCofibrations_rlp]
      exact ⟨fun hp I J i hiC hiW ↦
          hp i ⟨(cofibration_iff i).1 hiC, (weakEquivalence_iff i).1 hiW⟩,
        fun hp I J i hi ↦
          hp i ((cofibration_iff i).2 hi.1) ((weakEquivalence_iff i).2 hi.2)⟩
    refine (representedHomotopyRightKan_iff_injectiveRealization hCV'.weq hDV'.weq hFibC
      (oppositeConicalCocone θ₀)).trans ?_
    refine forall_congr' fun b₀ ↦ ?_
    unfold IsHomotopyRightKan
    refine exists_congr fun Q ↦ ?_
    simp only [isFibrant_iff]
    rfl
  rw [hRepIff, hLeftIff]
  obtain ⟨T⟩ := hA_enr.tensored
  obtain ⟨S⟩ := hA_enr.cotensored
  let Top := oppositeEnrichedTensors S
  let M : EnrichedModelTensors V A := hA_enr.modelTensors T
  have hPointwise (b₀ : BifibrantSubcategory A) :
      (letI := MinjVCop; letI := MinjVPt
       IsHomotopyRightKan adjV
         (representedHomKanTransformation (op b₀) (oppositeConicalCocone θ₀))) ↔
      WeakEquivalence (eHomWhiskerRight V (component δ PUnit.unit) b₀.obj) := by
    let := MinjVCop; let := MinjVPt
    have : IsFibrant b₀.obj := b₀.property.2.2
    have hEqTrans :
        representedHomKanTransformation (op b₀) (oppositeConicalCocone θ₀) =
          representedHomKanTransformation (op b₀.obj) (oppositeConicalCocone θ) := by
      apply ordinaryComponent_ext
      intro x
      obtain ⟨x₀⟩ := x
      rw [representedConicalCocone_leg, representedConicalCocone_leg,
        component_bifibrantDiagramInclusion_map]
      rfl
    have hSameKan :
        IsHomotopyRightKan adjV
          (representedHomKanTransformation (op b₀) (oppositeConicalCocone θ₀)) ↔
        IsHomotopyRightKan adjV
          (representedHomKanTransformation (op b₀.obj) (oppositeConicalCocone θ)) := by
      rw [hEqTrans]
    rw [hSameKan]
    let ib : (representedHom (op b₀.obj)).obj (oppositeEnrichedDiagram P) ⟶
        (representedHom (op b₀.obj)).obj (oppositeEnrichedDiagram P') :=
      (representedHom (op b₀.obj)).map (oppositeEnrichedDiagramMap q)
    have hFibTarget :
        IsFibrant ((representedHom (op b₀.obj)).obj (oppositeEnrichedDiagram P')) := by
      rw [isFibrant_iff]
      refine (representedInjectivelyFibrant_iff_of_model_lifting hCV.cof hCV.weq ?_ _).2
        (representedInjectivelyFibrant_opposite_of_projectiveCofibrant
          hV.allCofibrant hA_comb hA_enr P' hP'cof b₀.obj)
      intro X Y p
      rw [fibration_iff, ← trivialCofibrations_rlp]
      exact ⟨fun hp I J i hiC hiW ↦
          hp i ⟨(cofibration_iff i).1 hiC, (weakEquivalence_iff i).1 hiW⟩,
        fun hp I J i hi ↦
          hp i ((cofibration_iff i).2 hi.1) ((weakEquivalence_iff i).2 hi.2)⟩
    have hWeqIb : WeakEquivalence ib := by
      rw [weakEquivalence_iff, hCV.weq]
      intro x
      obtain ⟨x₀⟩ := x
      dsimp only [ib]
      rw [representedCocone_originalLeg]
      have : IsCofibrant (P'.toEnrichedFunctor.obj x₀) :=
        isCofibrant_component_of_projective hV.allCofibrant hA_comb hA_enr P' hP'cof x₀
      have : IsCofibrant (P.toEnrichedFunctor.obj x₀) :=
        (P₀.toEnrichedFunctor.obj x₀).property.2.1
      have hSpecC :=
        (exists_projectiveEnrichedDiagramModel_of_combinatorial (C := C)
          hV.allCofibrant hA_comb hA_enr).choose_spec
      have hqx : WeakEquivalence (component q x₀) := by
        let := MprojC
        exact (weakEquivalence_iff _).2 ((hSpecC.2.1 ▸ (weakEquivalence_iff q).1 hqWeq) x₀)
      exact (weakEquivalence_iff _).1
        (weakEquivalence_eHomWhiskerRight_of_cofibrant hA_enr b₀.obj (component q x₀))
    rw [isHomotopyRightKan_iff_of_replacement qV _ ib]
    have hCompCocone :
        representedHomKanTransformation (op b₀.obj) (oppositeConicalCocone θ) ≫ ib =
          representedHomKanTransformation (op b₀.obj) (oppositeConicalCocone (q ≫ θ)) := by
      unfold representedHomKanTransformation
      dsimp only [ib]
      rw [Category.assoc, ← Functor.map_comp]
      congr 2
      apply ordinaryComponent_ext
      intro x
      simp only [oppositeConicalCocone, component_comp, component_oppositeEnrichedDiagramMap,
        op_comp]
    rw [hCompCocone]
    unfold representedHomKanTransformation
    erw [representedHomKanIso_homEquiv Top (op b₀.obj) adjAop adjV (oppositeConicalCocone (q ≫ θ))]
    rw [weakEquivalence_postcomp_iff]
    rw [weakEquivalence_iff, hDV.weq]
    constructor
    · intro h
      have hPt := h PUnit.unit
      rw [component_representedHom_map, hAdjAop_comp, whiskerLeft_opposite] at hPt
      exact (weakEquivalence_iff _).2 hPt
    · intro h u
      cases u
      rw [component_representedHom_map, hAdjAop_comp, whiskerLeft_opposite]
      exact (weakEquivalence_iff _).1 h
  have hLanCof : IsCofibrant
      (((canonicalExtensionLeft hA_comb hA_enr fC).obj P').toEnrichedFunctor.obj PUnit.unit) := by
    have hObjCof : (letI := MprojPt;
        IsCofibrant ((canonicalExtensionLeft hA_comb hA_enr fC).obj P')) := by
      let := MprojC; let := MprojPt
      exact qLeft.isCofibrant_obj P'
    exact isCofibrant_component_of_projective (V := V) hV.allCofibrant hA_comb hA_enr _ hObjCof
      PUnit.unit
  have ha₀Cof : IsCofibrant
      ((conicalPointDiagram (W := V) a₀.obj).toEnrichedFunctor.obj (PUnit.unit : PUnit.{w + 1})) :=
    a₀.property.2.1
  have hSpecPt :=
    (exists_projectiveEnrichedDiagramModel_of_combinatorial (C := PUnit.{w + 1})
      hV.allCofibrant hA_comb hA_enr).choose_spec
  have hDeltaIff :
      (letI := MprojPt; WeakEquivalence δ) ↔ WeakEquivalence (component δ PUnit.unit) := by
    let := MprojPt
    rw [weakEquivalence_iff, hSpecPt.2.1]
    exact ⟨fun h ↦ (weakEquivalence_iff _).2 (h PUnit.unit),
      fun h u ↦ by cases u; exact (weakEquivalence_iff _).1 h⟩
  rw [hDeltaIff]
  constructor
  · intro h
    have : IsCofibrant (𝟙_ V) := hV.allCofibrant _
    apply weakEquivalence_of_bifibrant_precomp M (component δ PUnit.unit)
    intro b hbC hbF
    exact (hPointwise ⟨b, trivial, hbC, hbF⟩).1 (h (op ⟨b, trivial, hbC, hbF⟩))
  · intro h bOp
    obtain ⟨b₀⟩ := bOp
    have : IsFibrant b₀.obj := b₀.property.2.2
    exact (hPointwise b₀).2
      (weakEquivalence_eHomWhiskerRight_of_cofibrant hA_enr b₀.obj (component δ PUnit.unit))

end ConicalAgreement

/-! ### Negative Disagreement on `A` (`TrivialModelSet` and `AllWeakModelSet`) -/

section AmbientDisagreement

/-- Dedicated wrapper type for `Type 0` equipped with the trivial model structure
(`weakEquivalences = isomorphisms`, `cofibrations = ⊤`, `fibrations = ⊤`), avoiding any
global model structure instance on `Type 0`. -/
structure TrivialModelSet : Type 1 where
  /-- Wrap a small set as an object of `TrivialModelSet`. -/
  of ::
  /-- The underlying small set. -/
  carrier : Type 0

/-- Dedicated wrapper type for `Type 0` enriched over `TrivialModelSet` and equipped with the
all-weak model structure (`weakEquivalences = ⊤`, `fibrations = ⊤`, `cofibrations = isomorphisms`),
avoiding any global model structure instance on `Type 0`. -/
structure AllWeakModelSet : Type 1 where
  /-- Wrap a small set as an object of `AllWeakModelSet`. -/
  of ::
  /-- The underlying small set. -/
  carrier : Type 0

scoped instance instCategoryTrivialModelSet : Category.{0} TrivialModelSet where
  Hom X Y := X.carrier → Y.carrier
  id _ := id
  comp f g := g ∘ f

scoped instance instCategoryAllWeakModelSet : Category.{0} AllWeakModelSet where
  Hom X Y := X.carrier → Y.carrier
  id _ := id
  comp f g := g ∘ f

/-- Equivalence `Type 0 ≌ TrivialModelSet`. -/
def typeEquivTrivialModelSet : Type 0 ≌ TrivialModelSet where
  functor :=
    { obj X := ⟨X⟩
      map f := (f : _ → _)
      map_id _ := rfl
      map_comp _ _ := rfl }
  inverse :=
    { obj X := X.carrier
      map f := ↾f
      map_id _ := rfl
      map_comp _ _ := rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  functor_unitIso_comp _ := rfl

/-- Equivalence `Type 0 ≌ AllWeakModelSet`. -/
def typeEquivAllWeakModelSet : Type 0 ≌ AllWeakModelSet where
  functor :=
    { obj X := ⟨X⟩
      map f := (f : _ → _)
      map_id _ := rfl
      map_comp _ _ := rfl }
  inverse :=
    { obj X := X.carrier
      map f := ↾f
      map_id _ := rfl
      map_comp _ _ := rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  functor_unitIso_comp _ := rfl

scoped instance instHasLimitsTrivialModelSet : HasLimitsOfSize.{0, 0} TrivialModelSet :=
  ⟨fun _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence typeEquivTrivialModelSet.inverse⟩

scoped instance instHasColimitsTrivialModelSet : HasColimitsOfSize.{0, 0} TrivialModelSet :=
  ⟨fun _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence typeEquivTrivialModelSet.inverse⟩

scoped instance instHasFiniteLimitsTrivialModelSet : HasFiniteLimits TrivialModelSet :=
  hasFiniteLimits_of_hasLimitsOfSize TrivialModelSet

scoped instance instHasFiniteColimitsTrivialModelSet : HasFiniteColimits TrivialModelSet :=
  hasFiniteColimits_of_hasColimitsOfSize TrivialModelSet

scoped instance instIsLocallyPresentableTrivialModelSet :
    IsLocallyPresentable.{0} TrivialModelSet :=
  typeEquivTrivialModelSet.isLocallyPresentable

/-- Chosen terminal limit cone on `TrivialModelSet` at `⟨PUnit⟩`. -/
@[expose] def trivialModelSetTerminalCone : LimitCone (Functor.empty.{0} TrivialModelSet) where
  cone :=
    { pt := ⟨PUnit⟩
      π := { app := fun j ↦ j.as.elim } }
  isLimit :=
    { lift := fun _ _ ↦ PUnit.unit
      fac := fun _ j ↦ j.as.elim
      uniq := fun _ _ _ ↦ rfl }

/-- Chosen binary product limit cone on `TrivialModelSet` at `⟨X.carrier × Y.carrier⟩`. -/
@[expose] def trivialModelSetBinaryProductCone (X Y : TrivialModelSet) :
    LimitCone (pair X Y) where
  cone := BinaryFan.mk (P := ⟨X.carrier × Y.carrier⟩) Prod.fst Prod.snd
  isLimit := BinaryFan.IsLimit.mk _
    (fun f g z ↦ (f z, g z))
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ _ h₁ h₂ ↦ funext fun z ↦ Prod.ext (congrFun h₁ z) (congrFun h₂ z))

@[instance_reducible]
scoped instance instCartesianMonoidalCategoryTrivialModelSet :
    CartesianMonoidalCategory TrivialModelSet where
  tensorObj X Y := ⟨X.carrier × Y.carrier⟩
  tensorUnit := ⟨PUnit⟩
  __ := CartesianMonoidalCategory.ofChosenFiniteProducts
    trivialModelSetTerminalCone trivialModelSetBinaryProductCone

scoped instance instBraidedCategoryTrivialModelSet : BraidedCategory TrivialModelSet :=
  .ofCartesianMonoidalCategory

scoped instance instMonoidalClosedTrivialModelSet : MonoidalClosed TrivialModelSet :=
  cartesianClosedOfEquiv typeEquivTrivialModelSet

@[instance_reducible]
scoped instance instModelCategoryTrivialModelSet : ModelCategory TrivialModelSet :=
  trivialModelStructure TrivialModelSet

/-- `TrivialModelSet` with the Cartesian monoidal structure and the trivial model structure
is an excellent model category (HTT Example A.3.2.19). -/
theorem isExcellentModelCategory_trivialModelSet :
    IsExcellentModelCategory TrivialModelSet :=
  EnrichedModel.isExcellentModelCategory_trivial TrivialModelSet

scoped instance instHasLimitsAllWeakModelSet : HasLimitsOfSize.{0, 0} AllWeakModelSet :=
  ⟨fun _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence typeEquivAllWeakModelSet.inverse⟩

scoped instance instHasColimitsAllWeakModelSet : HasColimitsOfSize.{0, 0} AllWeakModelSet :=
  ⟨fun _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence typeEquivAllWeakModelSet.inverse⟩

scoped instance instHasFiniteLimitsAllWeakModelSet : HasFiniteLimits AllWeakModelSet :=
  hasFiniteLimits_of_hasLimitsOfSize AllWeakModelSet

scoped instance instHasFiniteColimitsAllWeakModelSet : HasFiniteColimits AllWeakModelSet :=
  hasFiniteColimits_of_hasColimitsOfSize AllWeakModelSet

scoped instance instIsLocallyPresentableAllWeakModelSet :
    IsLocallyPresentable.{0} AllWeakModelSet :=
  typeEquivAllWeakModelSet.isLocallyPresentable

scoped instance instEnrichedOrdinaryCategoryAllWeakModelSet :
    EnrichedOrdinaryCategory TrivialModelSet AllWeakModelSet where
  Hom X Y := ⟨X.carrier → Y.carrier⟩
  id _ := fun _ x ↦ x
  comp _ _ _ := fun fg ↦ fg.2 ∘ fg.1
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl
  homEquiv :=
    { toFun := fun f _ ↦ f
      invFun := fun g ↦ g PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  homEquiv_id := by intro _; rfl
  homEquiv_comp _ _ := rfl

/-- Enriched tensors on `AllWeakModelSet` over `TrivialModelSet`, given by Cartesian product. -/
def allWeakModelSetTensors : EnrichedTensors TrivialModelSet AllWeakModelSet where
  tensor X K := ⟨X.carrier × K.carrier⟩
  unit X K := (fun k x ↦ (x, k) : K.carrier → X.carrier → X.carrier × K.carrier)
  represents X Y K L := by
    refine ⟨fun f₁ f₂ h ↦ ?_, fun g ↦ ?_⟩
    · funext l
      funext (xk : X.carrier × K.carrier)
      exact congrFun (congrFun h (xk.2, l)) xk.1
    · exact ⟨(fun l xk ↦ g (xk.2, l) xk.1 : L.carrier → X.carrier × K.carrier → Y.carrier), rfl⟩

/-- Enriched cotensors on `AllWeakModelSet` over `TrivialModelSet`, given by function types. -/
def allWeakModelSetCotensors : EnrichedCotensors TrivialModelSet AllWeakModelSet where
  cotensor Y K := ⟨K.carrier → Y.carrier⟩
  counit Y K := (fun k g ↦ g k : K.carrier → (K.carrier → Y.carrier) → Y.carrier)
  represents Y X K L := by
    refine ⟨fun f₁ f₂ h ↦ ?_, fun g ↦ ?_⟩
    · funext l
      funext (x : X.carrier) (k : K.carrier)
      exact congrFun (congrFun h (l, k)) x
    · exact ⟨(fun l x k ↦ g (l, k) x : L.carrier → X.carrier → K.carrier → Y.carrier), rfl⟩

scoped instance instModelCategoryAllWeakModelSet : ModelCategory AllWeakModelSet := by
  letI : CategoryWithCofibrations AllWeakModelSet := ⟨isomorphisms AllWeakModelSet⟩
  letI : CategoryWithFibrations AllWeakModelSet := ⟨⊤⟩
  letI : CategoryWithWeakEquivalences AllWeakModelSet := ⟨⊤⟩
  have hWFS : IsWeakFactorizationSystem (isomorphisms AllWeakModelSet)
      (⊤ : MorphismProperty AllWeakModelSet) := by
    have : HasFactorization (isomorphisms AllWeakModelSet)
        (⊤ : MorphismProperty AllWeakModelSet) :=
      ⟨fun f ↦ ⟨{ Z := _, i := 𝟙 _, p := f,
                  hi := by change IsIso (𝟙 _); infer_instance,
                  hp := trivial }⟩⟩
    have : (⊤ : MorphismProperty AllWeakModelSet).IsStableUnderRetracts :=
      ⟨fun _ _ ↦ trivial⟩
    refine IsWeakFactorizationSystem.mk' (isomorphisms AllWeakModelSet) ⊤ ?_
    intro _ _ _ _ i p (hi : IsIso i) _
    infer_instance
  letI : IsWeakFactorizationSystem (cofibrations AllWeakModelSet)
      (trivialFibrations AllWeakModelSet) := by
    change IsWeakFactorizationSystem (isomorphisms AllWeakModelSet) (⊤ ⊓ ⊤)
    rw [inf_top_eq]
    exact hWFS
  letI : IsWeakFactorizationSystem (trivialCofibrations AllWeakModelSet)
      (fibrations AllWeakModelSet) := by
    change IsWeakFactorizationSystem (isomorphisms AllWeakModelSet ⊓ ⊤) ⊤
    rw [inf_top_eq]
    exact hWFS
  letI : (weakEquivalences AllWeakModelSet).HasTwoOutOfThreeProperty :=
    inferInstanceAs (⊤ : MorphismProperty AllWeakModelSet).HasTwoOutOfThreeProperty
  exact ModelCategory.mk' AllWeakModelSet

/-- `AllWeakModelSet` is a combinatorial model category, with both cofibrations and trivial
cofibrations generated under weak saturation by the empty family `⊥`. -/
theorem isCombinatorialModelCategory_allWeakModelSet :
    IsCombinatorialModelCategory.{0} AllWeakModelSet := by
  have hSmall : IsSmall.{0} (⊥ : MorphismProperty AllWeakModelSet) :=
    (isSmall_iff_eq_ofHoms.{0} _).2 ⟨PEmpty, PEmpty.elim, PEmpty.elim,
      fun i ↦ i.elim, by ext _ _ f; exact ⟨fun h ↦ h.elim, fun ⟨i⟩ ↦ i.elim⟩⟩
  have hBot : isomorphisms AllWeakModelSet =
      weakSaturation.{0} (⊥ : MorphismProperty AllWeakModelSet) := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
    ext X Y f
    refine ⟨fun (hf : IsIso f) _ _ p _ ↦ inferInstance, fun h ↦ ?_⟩
    have := h f (fun _ _ _ hi ↦ hi.elim)
    have sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by simp⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  refine
    { isLocallyPresentable := inferInstance
      exists_generatingCofibrations := ⟨⊥, hSmall, hBot⟩
      exists_generatingTrivialCofibrations := ⟨⊥, hSmall, ?_⟩ }
  change isomorphisms AllWeakModelSet ⊓ ⊤ = _
  rw [inf_top_eq]
  exact hBot

/-- `AllWeakModelSet` is a `TrivialModelSet`-enriched model category. -/
theorem isEnrichedModelCategory_allWeakModelSet :
    letI := isMonoidalModelCategory_of_isExcellent isExcellentModelCategory_trivialModelSet
    IsEnrichedModelCategory TrivialModelSet AllWeakModelSet := by
  let := isMonoidalModelCategory_of_isExcellent isExcellentModelCategory_trivialModelSet
  rw [isEnrichedModelCategory_iff_exists]
  refine ⟨⟨allWeakModelSetCotensors⟩, allWeakModelSetTensors, ?_⟩
  intro X Y K L i j P (hi : IsIso i) _
  refine ⟨?_, fun _ ↦ trivial⟩
  change IsIso P.ι
  have : IsIso ((allWeakModelSetTensors.tensorBifunctor.map i).app K) := inferInstance
  have : IsIso ((allWeakModelSetTensors.tensorBifunctor.map i).app L) := inferInstance
  have : IsIso P.inr := P.isPushout.isIso_inr_of_isIso
  have : IsIso (P.inr ≫ P.ι) := by rw [P.inr_ι]; infer_instance
  exact IsIso.of_isIso_comp_left P.inr P.ι

/-- Every mapping object of `AllWeakModelSet` is fibrant in `TrivialModelSet`, so the entire
ambient category `AllWeakModelSet` is locally fibrant over `TrivialModelSet`. -/
theorem isLocallyFibrant_allWeakModelSet :
    EnrichedModel.IsLocallyFibrant TrivialModelSet AllWeakModelSet :=
  fun _ _ ↦ (isFibrant_iff _).2 (trivialModelStructure_fibration TrivialModelSet _)

/-- The explicit cone `∅ ⟶ *` over the one-point index `PUnit.{1}` in `AllWeakModelSet`,
whose source and target diagrams are both projectively fibrant. -/
def allWeakEmptyToPointCone :
    conicalConstantDiagram (W := TrivialModelSet) (J := PUnit.{1}) (AllWeakModelSet.of PEmpty) ⟶
      (conicalPointDiagram (W := TrivialModelSet) (AllWeakModelSet.of PUnit) :
        EnrichedFunctorCategory TrivialModelSet PUnit.{1} AllWeakModelSet) :=
  homOfOrdinaryComponents
    (fun _ ↦ (PEmpty.elim : AllWeakModelSet.of PEmpty ⟶ AllWeakModelSet.of PUnit))
    (fun _ _ ↦ by
      funext (u : PUnit)
      funext (e : PEmpty)
      exact e.elim)

/-- In `AllWeakModelSet`, `allWeakEmptyToPointCone` exhibits a model-categorical homotopy right Kan
extension along `conicalIndexToPoint : PUnit.{1} ⟶ PUnit.{1}` because every morphism in
`AllWeakModelSet` is a weak equivalence. -/
theorem isHomotopyRightKan_allWeakEmptyToPointCone :
    letI := isMonoidalModelCategory_of_isExcellent isExcellentModelCategory_trivialModelSet
    letI := canonicalInjectiveDiagramModel (C := PUnit.{1})
      isExcellentModelCategory_trivialModelSet.allCofibrant
      isCombinatorialModelCategory_allWeakModelSet isEnrichedModelCategory_allWeakModelSet
    IsHomotopyRightKan
      (canonicalExtensionRightAdjunction isCombinatorialModelCategory_allWeakModelSet
        isEnrichedModelCategory_allWeakModelSet
        (conicalIndexToPoint (W := TrivialModelSet) (J := PUnit.{1})))
      allWeakEmptyToPointCone := by
  let := isMonoidalModelCategory_of_isExcellent isExcellentModelCategory_trivialModelSet
  let Minj := canonicalInjectiveDiagramModel (C := PUnit.{1})
    isExcellentModelCategory_trivialModelSet.allCofibrant
    isCombinatorialModelCategory_allWeakModelSet isEnrichedModelCategory_allWeakModelSet
  let := Minj
  have hClasses : HasInjectiveClasses (V := TrivialModelSet) (C := PUnit.{1})
      (A := AllWeakModelSet) :=
    canonicalInjectiveDiagramModel_hasInjectiveClasses
      isExcellentModelCategory_trivialModelSet.allCofibrant
      isCombinatorialModelCategory_allWeakModelSet isEnrichedModelCategory_allWeakModelSet
  let F : EnrichedFunctorCategory TrivialModelSet PUnit.{1} AllWeakModelSet :=
    conicalPointDiagram (W := TrivialModelSet) (AllWeakModelSet.of PUnit)
  let F' := FibrantObject.HoCat.resolutionObj F
  let i : F ⟶ F' := FibrantObject.HoCat.iResolutionObj F
  refine ⟨F', inferInstance, i, inferInstance, ?_⟩
  rw [weakEquivalence_iff, hClasses.weq]
  exact fun _ ↦ trivial

/-- Restricting probes to the bifibrant objects `(AllWeakModelSet)°` passes the represented
homotopy right Kan test on `allWeakEmptyToPointCone`, in agreement with Proposition A.3.3.12 and
`isRepresentedHomotopyRightKan_bifibrant_iff`. -/
theorem bifibrantProbes_pass_allWeakEmptyToPointCone
    (a₀ : BifibrantSubcategory AllWeakModelSet) :
    letI := isMonoidalModelCategory_of_isExcellent isExcellentModelCategory_trivialModelSet
    let hV_comb := isCombinatorialModelCategory_of_isExcellent
      isExcellentModelCategory_trivialModelSet
    letI := canonicalInjectiveDiagramModel (C := PUnit.{1})
      isExcellentModelCategory_trivialModelSet.allCofibrant hV_comb isEnrichedModelCategory_self
    IsHomotopyRightKan
      (canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self
        (conicalIndexToPoint (W := TrivialModelSet) (J := PUnit.{1})))
      (representedHomKanTransformation a₀.obj allWeakEmptyToPointCone) := by
  let := isMonoidalModelCategory_of_isExcellent isExcellentModelCategory_trivialModelSet
  let hV_comb := isCombinatorialModelCategory_of_isExcellent
    isExcellentModelCategory_trivialModelSet
  let := canonicalInjectiveDiagramModel (C := PUnit.{1})
    isExcellentModelCategory_trivialModelSet.allCofibrant
    isCombinatorialModelCategory_allWeakModelSet isEnrichedModelCategory_allWeakModelSet
  let := canonicalInjectiveDiagramModel (C := PUnit.{1})
    isExcellentModelCategory_trivialModelSet.allCofibrant hV_comb isEnrichedModelCategory_self
  let adjA := canonicalExtensionRightAdjunction isCombinatorialModelCategory_allWeakModelSet
    isEnrichedModelCategory_allWeakModelSet
    (conicalIndexToPoint (W := TrivialModelSet) (J := PUnit.{1}))
  let adjV := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self
    (conicalIndexToPoint (W := TrivialModelSet) (J := PUnit.{1}))
  let η := adjA.homEquiv _ _ allWeakEmptyToPointCone
  have hTFAE := isHomotopyRightKan_tfae_canonical_general hV_comb
    isExcellentModelCategory_trivialModelSet.allCofibrant
    isCombinatorialModelCategory_allWeakModelSet isEnrichedModelCategory_allWeakModelSet
    (conicalIndexToPoint (W := TrivialModelSet) (J := PUnit.{1})) η
    (fun _ ↦ ⟨trivial⟩) (fun _ ↦ ⟨trivial⟩)
  dsimp only at hTFAE
  have h1 := isHomotopyRightKan_allWeakEmptyToPointCone
  have hη : (adjA.homEquiv _ _).symm η = allWeakEmptyToPointCone := Equiv.symm_apply_apply _ _
  have h3 := (hTFAE.out 1 3).1 (by rwa [hη])
  let : IsCofibrant a₀.obj := a₀.property.2.1
  let : IsFibrant a₀.obj := a₀.property.2.2
  have ha := h3 a₀.obj
  unfold representedHomKanMap at ha
  rwa [hη, Equiv.symm_apply_apply] at ha

/-- Testing ALL probes in `AllWeakModelSet` fails on `allWeakEmptyToPointCone`: at the
non-cofibrant singleton probe `AllWeakModelSet.of PUnit`, the represented map in
`TrivialModelSet` sends the empty set `PUnit → PEmpty` to the singleton `PUnit → PUnit`, which is
not an isomorphism. -/
theorem not_isRepresentedHomotopyRightKan_allWeakEmptyToPointCone :
    letI : (homTestRestriction TrivialModelSet
        (conicalIndexToPoint (W := TrivialModelSet) (J := PUnit.{1}))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent isExcellentModelCategory_trivialModelSet
        conicalIndexToPoint
    ¬ IsRepresentedHomotopyRightKan allWeakEmptyToPointCone := by
  let fPt := conicalIndexToPoint (W := TrivialModelSet) (J := PUnit.{1})
  let : (homTestRestriction TrivialModelSet fPt).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent isExcellentModelCategory_trivialModelSet
      fPt
  intro hRep
  let probe : AllWeakModelSet := AllWeakModelSet.of PUnit
  obtain ⟨P, _, i, hi, hAdj⟩ := hRep probe
  have hiIso : IsIso (component i PUnit.unit) :=
    (trivialModelStructure_weakEquivalence_iff TrivialModelSet _).1
      ((weakEquivalence_iff _).2 (hi PUnit.unit))
  have hAdjIso : IsIso
      (component ((Adjunction.ofIsLeftAdjoint (homTestRestriction TrivialModelSet fPt)).homEquiv _ _
        (representedHomKanTransformation probe allWeakEmptyToPointCone ≫ i)) PUnit.unit) :=
    (trivialModelStructure_weakEquivalence_iff TrivialModelSet _).1
      ((weakEquivalence_iff _).2 (hAdj PUnit.unit))
  let adj₁ := Adjunction.ofIsLeftAdjoint (homTestRestriction TrivialModelSet fPt)
  let adj₂ : homTestRestriction TrivialModelSet fPt ⊣ 𝟭 _ :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun X Y ↦
          { toFun := fun β ↦ homOfOrdinaryComponents (F := X) (G := Y)
              (fun _ ↦ component β PUnit.unit)
              (fun x y ↦ by
                cases x; cases y
                exact component_naturality β PUnit.unit PUnit.unit)
            invFun := fun γ ↦ homOfOrdinaryComponents
              (F := (homTestRestriction TrivialModelSet fPt).obj X) (G := Y)
              (fun _ ↦ component γ PUnit.unit)
              (fun x y ↦ by
                cases x; cases y
                exact component_naturality γ PUnit.unit PUnit.unit)
            left_inv := fun β ↦ ordinaryComponent_ext (fun x ↦ by
              cases x
              dsimp only
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents])
            right_inv := fun γ ↦ ordinaryComponent_ext (fun x ↦ by
              cases x
              dsimp only
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]) }
        homEquiv_naturality_left_symm := fun f g ↦ ordinaryComponent_ext (fun x ↦ by
          cases x
          erw [Equiv.coe_fn_symm_mk, Equiv.coe_fn_symm_mk, component_homOfOrdinaryComponents,
            component_comp, component_comp, component_homTestRestriction_map,
            component_homOfOrdinaryComponents])
        homEquiv_naturality_right := fun f g ↦ ordinaryComponent_ext (fun x ↦ by
          cases x
          erw [Equiv.coe_fn_mk, Equiv.coe_fn_mk, Functor.id_map, component_homOfOrdinaryComponents,
            component_comp, component_comp, component_homOfOrdinaryComponents]) }
  let u := adj₁.rightAdjointUniq adj₂
  let α := representedHomKanTransformation probe allWeakEmptyToPointCone ≫ i
  have hUniq : adj₁.homEquiv _ P α ≫ u.hom.app P = adj₂.homEquiv _ P α := by
    apply (adj₂.homEquiv _ P).symm.injective
    rw [Equiv.symm_apply_apply, adj₂.homEquiv_counit, Functor.map_comp, Category.assoc]
    have hCounit : (homTestRestriction TrivialModelSet fPt).map (u.hom.app P) ≫
        adj₂.counit.app P = adj₁.counit.app P :=
      NatTrans.congr_app (Adjunction.rightAdjointUniq_hom_counit adj₁ adj₂) P
    rw [hCounit, ← adj₁.homEquiv_counit, Equiv.symm_apply_apply]
  have hCompU : IsIso (component (u.hom.app P) PUnit.unit) :=
    ((evaluation PUnit.unit).mapIso (u.app P)).isIso_hom
  have hAdj₂Iso : IsIso (component (adj₂.homEquiv _ P α) PUnit.unit) := by
    rw [← hUniq, component_comp]
    exact IsIso.comp_isIso
  have hAdj₂Eq : component (adj₂.homEquiv _ P α) PUnit.unit = component α PUnit.unit := by
    dsimp only [adj₂]
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    erw [Equiv.coe_fn_mk, component_homOfOrdinaryComponents]
  rw [hAdj₂Eq] at hAdj₂Iso
  have hWhiskIso : IsIso
      (eHomWhiskerLeft TrivialModelSet probe (component allWeakEmptyToPointCone PUnit.unit)) := by
    have hFac : component α PUnit.unit =
        eHomWhiskerLeft TrivialModelSet probe (component allWeakEmptyToPointCone PUnit.unit) ≫
          component i PUnit.unit := by
      dsimp only [α]
      rw [component_comp, representedKan_originalLeg]
    rw [hFac] at hAdj₂Iso
    exact IsIso.of_isIso_comp_right _ (component i PUnit.unit)
  let invMap : (probe ⟶[TrivialModelSet] AllWeakModelSet.of PUnit) ⟶
      (probe ⟶[TrivialModelSet] AllWeakModelSet.of PEmpty) :=
    inv (eHomWhiskerLeft TrivialModelSet probe (component allWeakEmptyToPointCone PUnit.unit))
  exact (invMap (fun u : PUnit ↦ u) PUnit.unit).elim

/-- The represented conical homotopy limit criterion also fails on `allWeakEmptyToPointCone` when
taken over the full ambient category `AllWeakModelSet`. -/
theorem not_isRepresentedConicalHomotopyLimit_allWeakEmptyToPointCone :
    letI : (homTestRestriction TrivialModelSet
        (conicalIndexToPoint (W := TrivialModelSet) (J := PUnit.{1}))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent isExcellentModelCategory_trivialModelSet
        conicalIndexToPoint
    ¬ IsRepresentedConicalHomotopyLimit allWeakEmptyToPointCone :=
  not_isRepresentedHomotopyRightKan_allWeakEmptyToPointCone

/-- **HTT Remark A.3.3.14** (negative ambient separation on `A`).
Even when `V` (`TrivialModelSet`) is a Cartesian monoidal excellent model category and `A`
(`AllWeakModelSet`) is a combinatorial `V`-enriched model category that is already locally fibrant
over `V`, with both input diagrams projectively fibrant, the model-categorical homotopy right Kan
extension predicate (`IsHomotopyRightKan`) and the represented Remark A.3.3.13 predicate tested on
all objects of `A` (`IsRepresentedHomotopyRightKan` / `IsRepresentedConicalHomotopyLimit`) do NOT
agree on `A`. -/
theorem ambient_representedHomotopyRightKan_disagreement :
    letI := isMonoidalModelCategory_of_isExcellent isExcellentModelCategory_trivialModelSet
    letI : (homTestRestriction TrivialModelSet
        (conicalIndexToPoint (W := TrivialModelSet) (J := PUnit.{1}))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent isExcellentModelCategory_trivialModelSet
        conicalIndexToPoint
    IsExcellentModelCategory TrivialModelSet ∧
    IsCombinatorialModelCategory.{0} AllWeakModelSet ∧
    IsEnrichedModelCategory TrivialModelSet AllWeakModelSet ∧
    EnrichedModel.IsLocallyFibrant TrivialModelSet AllWeakModelSet ∧
    (letI := canonicalProjectiveDiagramModel (C := PUnit.{1})
       isExcellentModelCategory_trivialModelSet.allCofibrant
       isCombinatorialModelCategory_allWeakModelSet isEnrichedModelCategory_allWeakModelSet
     IsFibrant (conicalPointDiagram (W := TrivialModelSet)
       (AllWeakModelSet.of PEmpty) :
       EnrichedFunctorCategory TrivialModelSet PUnit.{1} AllWeakModelSet) ∧
     IsFibrant (conicalPointDiagram (W := TrivialModelSet)
       (AllWeakModelSet.of PUnit) :
       EnrichedFunctorCategory TrivialModelSet PUnit.{1} AllWeakModelSet)) ∧
    (letI := canonicalInjectiveDiagramModel (C := PUnit.{1})
       isExcellentModelCategory_trivialModelSet.allCofibrant
       isCombinatorialModelCategory_allWeakModelSet isEnrichedModelCategory_allWeakModelSet
     IsHomotopyRightKan
       (canonicalExtensionRightAdjunction isCombinatorialModelCategory_allWeakModelSet
         isEnrichedModelCategory_allWeakModelSet
         (conicalIndexToPoint (W := TrivialModelSet) (J := PUnit.{1})))
       allWeakEmptyToPointCone) ∧
    ¬ IsRepresentedHomotopyRightKan allWeakEmptyToPointCone ∧
    ¬ IsRepresentedConicalHomotopyLimit allWeakEmptyToPointCone := by
  let := isMonoidalModelCategory_of_isExcellent isExcellentModelCategory_trivialModelSet
  let : (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := PUnit.{1}))).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent isExcellentModelCategory_trivialModelSet
      conicalIndexToPoint
  refine ⟨isExcellentModelCategory_trivialModelSet,
    isCombinatorialModelCategory_allWeakModelSet,
    isEnrichedModelCategory_allWeakModelSet,
    isLocallyFibrant_allWeakModelSet, ?_,
    isHomotopyRightKan_allWeakEmptyToPointCone,
    not_isRepresentedHomotopyRightKan_allWeakEmptyToPointCone,
    not_isRepresentedConicalHomotopyLimit_allWeakEmptyToPointCone⟩
  constructor
  · exact (canonicalProjectiveDiagramModel_isFibrant_iff
      isExcellentModelCategory_trivialModelSet.allCofibrant
      isCombinatorialModelCategory_allWeakModelSet isEnrichedModelCategory_allWeakModelSet _).2
      (fun _ ↦ ⟨trivial⟩)
  · exact (canonicalProjectiveDiagramModel_isFibrant_iff
      isExcellentModelCategory_trivialModelSet.allCofibrant
      isCombinatorialModelCategory_allWeakModelSet isEnrichedModelCategory_allWeakModelSet _).2
      (fun _ ↦ ⟨trivial⟩)

end AmbientDisagreement

end

end HigherToposTheory.BifibrantHomotopyKanComparison
