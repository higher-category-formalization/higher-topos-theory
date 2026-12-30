module

public import HigherToposTheory.Appendix.BifibrantHomotopyKanComparison
public import HigherToposTheory.Chapter1.EnrichedDiagramPresentable

/-!
# Complete represented homotopy Kan extensions, limits, and colimits in locally fibrant enriched categories

[HTT Remark A.3.3.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=895),
April 9, 2017, printed pp. 877–878.

Building on the intrinsic represented-Hom definitions of
`HigherToposTheory.Chapter1.LocallyFibrantRepresentedKan`, the canonical diagram model structures
and enriched right Kan adjunctions of `HigherToposTheory.Chapter1.EnrichedRightKanCanonical`
(HTT Propositions A.3.3.2, A.3.3.7, and A.3.3.12), and the excellent-base bridge of
`HigherToposTheory.Appendix.BifibrantHomotopyKanComparison` (HTT Remark A.3.3.14), this module
completes all clauses of HTT Remark A.3.3.13 for an arbitrary locally fibrant `V`-enriched
category `A` (with NO model structure, tensors, cotensors, limits, or terminal object assumed on
`A`):

1. **Local fibrancy & bare enriched categories**:
   `isLocallyFibrant_op_iff` and `isLocallyFibrant_forgetEnrichment_iff` bridge the Book's
   `EnrichedModel.IsLocallyFibrant V A` directly to opposite enriched categories `Aᵒᵖ`, bare
   `EnrichedCategory V A` via Mathlib's `ForgetEnrichment V A`, and objectwise fibrancy of both
   covariant and contravariant represented diagrams (`representedDiagram_objectwise_isFibrant`,
   `representedOppositeDiagram_objectwise_isFibrant`).
2. **Terminal enriched category and point-diagram identification `A^* ≌ A`**:
   When `V` is Cartesian monoidal, `conicalPointEnrichment` makes `PUnit` terminal among
   `V`-enriched categories (`conicalIndexToPoint_unique`), `conicalPointDiagramEquiv` identifies
   `A ≌ EnrichedFunctorCategory V PUnit A`, and `conicalConeEquiv` / `conicalCoconeEquiv` identify
   enriched cones/cocones with compatible families `{B ⟶ F(c)}` and `{F(c) ⟶ B}`.
3. **Canonical excellent-base characterizations and replacement invariance**:
   Over an excellent model category `V`, `IsRepresentedHomotopyRightKan`,
   `IsRepresentedConicalHomotopyLimit`, and `IsRepresentedConicalHomotopyColimit` coincide with
   the probe-by-probe canonical `V`-valued homotopy right Kan / homotopy limit criteria in the
   A.3.3.2 injective diagram model structures along the A.3.3.7 right adjoints, independently of
   the choice of injectively fibrant replacement, injective diagram model instance, or right
   adjoint (`isRepresentedHomotopyRightKan_iff_of_replacements`,
   `isRepresentedHomotopyRightKan_iff_of_hasInjectiveClasses`,
   `isRepresentedConicalHomotopyLimit_iff_of_replacements`,
   `isRepresentedConicalHomotopyColimit_iff_of_replacements`).
4. **All-replacements receiver reduction for isomorphism weak equivalences**:
   When `weakEquivalences V = isomorphisms V` (as in `TrivialModelSet`, HTT Example A.3.2.19),
   every `V`-diagram is injectively fibrant and `IsRepresentedHomotopyRightKan` (resp. conical
   limit / colimit) is equivalent to invertibility of the canonical (or any adjoint) represented
   comparison at every probe (`isRepresentedHomotopyRightKan_iff_isIso_of_adj`,
   `isRepresentedConicalHomotopyLimit_iff_isIso_of_adj`,
   `isRepresentedConicalHomotopyColimit_iff_isIso_of_adj`).

## Attribution

The all-replacements reduction in Section 4 (`componentwise_weakEquivalences_iff_isIso`,
`representedInjectivelyFibrant_of_weakEquivalences_eq_isomorphisms`,
`isRepresentedHomotopyRightKan_iff_isIso_canonical`) and the current-main canonical excellent-base
instantiation blueprint follow the design notes by `Yonoha` on Hub issue `#3735`
(<https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3735#issuecomment-8019848697>,
<https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3735#issuecomment-7975344016>).
-/

public section

open CategoryTheory Category Limits MorphismProperty MonoidalCategory MonoidalClosed
  BraidedCategory Opposite HomotopicalAlgebra
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedModel
  HigherToposTheory.BifibrantHomotopyKanComparison
open scoped MonoidalClosed HigherToposTheory.BifibrantHomotopyKanComparison

universe u v w a h

namespace HigherToposTheory.LocallyFibrantHomotopyKanComplete

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Local fibrancy bridges and bare `V`-enriched categories -/

section LocalFibrancyAndBare

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- Local fibrancy is preserved and reflected by passing to the opposite `V`-enriched category
(needed for the dual homotopy colimit clause of HTT Remark A.3.3.13). -/
theorem isLocallyFibrant_op_iff [BraidedCategory V] [ModelCategory V]
    {A : Type a} [EnrichedCategory V A] :
    EnrichedModel.IsLocallyFibrant V Aᵒᵖ ↔ EnrichedModel.IsLocallyFibrant V A := by
  constructor
  · intro h x y
    exact h (op y) (op x)
  · intro h x y
    exact h y.unop x.unop

/-- Passing from a bare `V`-enriched category `A` to `ForgetEnrichment V A` (which carries a
canonical `EnrichedOrdinaryCategory V` structure) preserves and reflects local fibrancy. -/
theorem isLocallyFibrant_forgetEnrichment_iff [ModelCategory V]
    {A : Type a} [EnrichedCategory V A] :
    EnrichedModel.IsLocallyFibrant V (ForgetEnrichment V A) ↔
      EnrichedModel.IsLocallyFibrant V A :=
  Iff.rfl

/-- View an enriched functor into a bare `V`-enriched category `A` as a diagram in
`EnrichedFunctorCategory V C (ForgetEnrichment V A)`, without requiring a pre-existing ordinary
category structure on `A`. -/
@[expose] def bareEnrichedDiagram {C : Type w} [EnrichedCategory V C]
    {A : Type a} [EnrichedCategory V A] (F : EnrichedFunctor V C A) :
    EnrichedFunctorCategory V C (ForgetEnrichment V A) :=
  EnrichedFunctorCategory.of
    { obj := fun x ↦ ForgetEnrichment.of V (F.obj x)
      map := fun x y ↦ F.map x y
      map_id := fun x ↦ F.map_id x
      map_comp := fun x y z ↦ F.map_comp x y z }

@[simp]
theorem bareEnrichedDiagram_obj {C : Type w} [EnrichedCategory V C]
    {A : Type a} [EnrichedCategory V A] (F : EnrichedFunctor V C A) (x : C) :
    (bareEnrichedDiagram F).toEnrichedFunctor.obj x = ForgetEnrichment.of V (F.obj x) :=
  rfl

@[simp]
theorem bareEnrichedDiagram_map {C : Type w} [EnrichedCategory V C]
    {A : Type a} [EnrichedCategory V A] (F : EnrichedFunctor V C A) (x y : C) :
    (bareEnrichedDiagram F).toEnrichedFunctor.map x y = F.map x y :=
  rfl

/-- For a locally fibrant `V`-enriched ordinary category `A` (HTT Definition A.3.2.9), every
covariant represented diagram `Map_A(a, F(-))` is objectwise fibrant in `V`. -/
theorem representedDiagram_objectwise_isFibrant [MonoidalClosed V] [ModelCategory V]
    {C : Type w} [EnrichedCategory V C]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    (hA : EnrichedModel.IsLocallyFibrant V A)
    (a : A) (F : EnrichedFunctorCategory V C A) (x : C) :
    IsFibrant (((representedHom a).obj F).toEnrichedFunctor.obj x) :=
  hA a (F.toEnrichedFunctor.obj x)

/-- For a locally fibrant `V`-enriched ordinary category `A`, every contravariant represented
diagram `Map_A(F(-), a)` over `Cᵒᵖ` is objectwise fibrant in `V`. -/
theorem representedOppositeDiagram_objectwise_isFibrant [BraidedCategory V]
    [MonoidalClosed V] [ModelCategory V]
    {C : Type w} [EnrichedCategory V C]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    (hA : EnrichedModel.IsLocallyFibrant V A)
    (a : A) (F : EnrichedFunctorCategory V C A) (x : C) :
    IsFibrant
      (((representedHom (op a)).obj (oppositeEnrichedDiagram F)).toEnrichedFunctor.obj (op x)) :=
  hA (F.toEnrichedFunctor.obj x) a

end LocalFibrancyAndBare

/-! ### Section 2: Terminal enriched category `*` and point-diagram identification `A^* ≌ A` -/

section ConicalPointIdentification

variable {W : Type u} [Category.{v} W] [CartesianMonoidalCategory W]
  {C : Type w} [EnrichedCategory W C]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory W A]

/-- Over a Cartesian monoidal base `W`, `conicalIndexToPoint` is the unique `W`-enriched functor
from `C` to the one-object point category `PUnit` (`conicalPointEnrichment`). -/
theorem conicalIndexToPoint_unique (g : EnrichedFunctor W C PUnit.{w + 1}) :
    g = conicalIndexToPoint (W := W) (J := C) := by
  cases g with
  | mk obj map map_id map_comp =>
    have hobj : obj = fun _ ↦ PUnit.unit := funext fun _ ↦ rfl
    subst hobj
    congr 1
    funext x y
    exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

/-- The map of point diagrams `conicalPointDiagram B₁ ⟶ conicalPointDiagram B₂` induced by an
ordinary morphism `f : B₁ ⟶ B₂` in `A`. -/
@[expose] def conicalPointDiagramMap {B₁ B₂ : A} (f : B₁ ⟶ B₂) :
    conicalPointDiagram (W := W) B₁ ⟶ conicalPointDiagram (W := W) B₂ :=
  homOfOrdinaryComponents (fun _ ↦ f) (fun _ _ ↦ by
    change eId W B₁ ≫ eHomWhiskerLeft W B₁ f = eId W B₂ ≫ eHomWhiskerRight W f B₂
    have hL : eId W B₁ ≫ eHomWhiskerLeft W B₁ f = eHomEquiv W f := by
      unfold eHomWhiskerLeft
      rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, tensorHom_def'_assoc,
        (Iso.inv_comp_eq _).mp (e_id_comp W B₁ B₂), Category.comp_id, leftUnitor_naturality,
        ← unitors_inv_equal, Iso.inv_hom_id_assoc]
    have hR : eId W B₂ ≫ eHomWhiskerRight W f B₂ = eHomEquiv W f := by
      unfold eHomWhiskerRight
      rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, tensorHom_def_assoc,
        (Iso.inv_comp_eq _).mp (e_comp_id W B₁ B₂), Category.comp_id, rightUnitor_naturality,
        unitors_inv_equal, Iso.inv_hom_id_assoc]
    exact hL.trans hR.symm)

@[simp]
theorem component_conicalPointDiagramMap {B₁ B₂ : A} (f : B₁ ⟶ B₂) (u : PUnit.{w + 1}) :
    component (conicalPointDiagramMap (W := W) f) u = f := by
  unfold conicalPointDiagramMap
  exact component_homOfOrdinaryComponents _ _ u

/-- The functor `A ⥤ A^*` sending an object `B ∈ A` to the point diagram `conicalPointDiagram B`. -/
@[expose] def conicalPointDiagramFunctor :
    A ⥤ EnrichedFunctorCategory W PUnit.{w + 1} A where
  obj := conicalPointDiagram (W := W)
  map f := conicalPointDiagramMap (W := W) f
  map_id B := ordinaryComponent_ext fun u ↦ by
    rw [component_conicalPointDiagramMap, component_id]
    rfl
  map_comp f g := ordinaryComponent_ext fun u ↦ by
    rw [component_conicalPointDiagramMap, component_comp,
      component_conicalPointDiagramMap, component_conicalPointDiagramMap]

/-- Identification `A ≌ A^*` between an arbitrary `W`-enriched ordinary category `A` and
`W`-enriched functors out of the terminal `W`-enriched category `PUnit` (HTT Remark A.3.3.13,
printed p. 877). -/
@[expose] def conicalPointDiagramEquiv :
    A ≌ EnrichedFunctorCategory W PUnit.{w + 1} A where
  functor := conicalPointDiagramFunctor (W := W)
  inverse := evaluation PUnit.unit
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
      conicalPointDiagramFunctor, component_conicalPointDiagramMap,
      Iso.refl_hom, Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents
    (fun G ↦
      { hom := homOfOrdinaryComponents (fun _ ↦ 𝟙 (G.toEnrichedFunctor.obj PUnit.unit))
          (fun x y ↦ by
            cases x; cases y
            change eId W _ ≫ eHomWhiskerLeft W _ (𝟙 _) =
              G.toEnrichedFunctor.map PUnit.unit PUnit.unit ≫ eHomWhiskerRight W (𝟙 _) _
            rw [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id, Category.comp_id]
            have h := G.toEnrichedFunctor.map_id PUnit.unit
            change 𝟙 (𝟙_ W) ≫ G.toEnrichedFunctor.map PUnit.unit PUnit.unit = _ at h
            rw [Category.id_comp] at h
            exact h.symm)
        inv := homOfOrdinaryComponents (fun _ ↦ 𝟙 (G.toEnrichedFunctor.obj PUnit.unit))
          (fun x y ↦ by
            cases x; cases y
            change G.toEnrichedFunctor.map PUnit.unit PUnit.unit ≫ eHomWhiskerLeft W _ (𝟙 _) =
              eId W _ ≫ eHomWhiskerRight W (𝟙 _) _
            rw [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id, Category.comp_id]
            have h := G.toEnrichedFunctor.map_id PUnit.unit
            change 𝟙 (𝟙_ W) ≫ G.toEnrichedFunctor.map PUnit.unit PUnit.unit = _ at h
            rwa [Category.id_comp] at h)
        hom_inv_id := ordinaryComponent_ext fun u ↦ by
          cases u
          rw [component_comp, component_id]
          erw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
          exact Category.comp_id _
        inv_hom_id := ordinaryComponent_ext fun u ↦ by
          cases u
          rw [component_comp, component_id]
          erw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
          exact Category.comp_id _ })
    (fun {G₁ G₂} α ↦ ordinaryComponent_ext fun u ↦ by
      cases u
      rw [component_comp, component_comp, component_homOfOrdinaryComponents,
        component_homOfOrdinaryComponents, Functor.comp_map, evaluation_map]
      change component (conicalPointDiagramMap (W := W) (component α PUnit.unit)) PUnit.unit ≫
          𝟙 _ = 𝟙 _ ≫ component α PUnit.unit
      rw [component_conicalPointDiagramMap, Category.comp_id, Category.id_comp])
  functor_unitIso_comp B := ordinaryComponent_ext fun u ↦ by
    cases u
    rw [component_comp, component_id]
    simp only [NatIso.ofComponents_hom_app, Iso.refl_hom, conicalPointDiagramFunctor,
      component_conicalPointDiagramMap, component_homOfOrdinaryComponents]
    exact Category.comp_id _

/-- The map of constant diagrams `conicalConstantDiagram B₁ ⟶ conicalConstantDiagram B₂`
induced by an ordinary morphism `f : B₁ ⟶ B₂` in `A`. -/
@[expose] def conicalConstantDiagramMap {B₁ B₂ : A} (f : B₁ ⟶ B₂) :
    conicalConstantDiagram (W := W) (J := C) B₁ ⟶
      conicalConstantDiagram (W := W) (J := C) B₂ :=
  (homTestRestriction A (conicalIndexToPoint (W := W) (J := C))).map
    (conicalPointDiagramMap (W := W) f)

@[simp]
theorem component_conicalConstantDiagramMap {B₁ B₂ : A} (f : B₁ ⟶ B₂) (c : C) :
    component (conicalConstantDiagramMap (W := W) (C := C) f) c = f := by
  unfold conicalConstantDiagramMap
  rw [component_homTestRestriction_map, component_conicalPointDiagramMap]

/-- A conical cone `θ : conicalConstantDiagram B ⟶ F` is uniquely equivalent to a compatible
family of maps `{η_c : B ⟶ F(c)}_{c ∈ C}` in `A` (HTT Remark A.3.3.13, printed p. 877). -/
@[expose] def conicalConeEquiv (B : A) (F : EnrichedFunctorCategory W C A) :
    (conicalConstantDiagram (W := W) (J := C) B ⟶ F) ≃
      { η : ∀ c : C, B ⟶ F.toEnrichedFunctor.obj c //
        ∀ x y : C,
          CartesianMonoidalCategory.isTerminalTensorUnit.from (x ⟶[W] y) ≫
            eId W B ≫ eHomWhiskerLeft W B (η y) =
          F.toEnrichedFunctor.map x y ≫
            eHomWhiskerRight W (η x) (F.toEnrichedFunctor.obj y) } where
  toFun θ := ⟨fun c ↦ component θ c, fun x y ↦ by
    have h := component_naturality θ x y
    change (CartesianMonoidalCategory.isTerminalTensorUnit.from (x ⟶[W] y) ≫ eId W B) ≫
      eHomWhiskerLeft W B (component θ y) = _ at h
    rwa [Category.assoc] at h⟩
  invFun η := homOfOrdinaryComponents η.1 (fun x y ↦ by
    change (CartesianMonoidalCategory.isTerminalTensorUnit.from (x ⟶[W] y) ≫ eId W B) ≫
      eHomWhiskerLeft W B (η.1 y) = _
    rw [Category.assoc]
    exact η.2 x y)
  left_inv θ := ordinaryComponent_ext fun c ↦ component_homOfOrdinaryComponents _ _ c
  right_inv η := Subtype.ext (funext fun c ↦ by
    dsimp only
    exact component_homOfOrdinaryComponents _ _ c)

/-- A conical cocone `θ : F ⟶ conicalConstantDiagram B` is uniquely equivalent to a compatible
family of maps `{η_c : F(c) ⟶ B}_{c ∈ C}` in `A` (HTT Remark A.3.3.13, printed p. 878). -/
@[expose] def conicalCoconeEquiv (F : EnrichedFunctorCategory W C A) (B : A) :
    (F ⟶ conicalConstantDiagram (W := W) (J := C) B) ≃
      { η : ∀ c : C, F.toEnrichedFunctor.obj c ⟶ B //
        ∀ x y : C,
          F.toEnrichedFunctor.map x y ≫
            eHomWhiskerLeft W (F.toEnrichedFunctor.obj x) (η y) =
          CartesianMonoidalCategory.isTerminalTensorUnit.from (x ⟶[W] y) ≫
            eId W B ≫ eHomWhiskerRight W (η x) B } where
  toFun θ := ⟨fun c ↦ component θ c, fun x y ↦ by
    have h := component_naturality θ x y
    change _ = (CartesianMonoidalCategory.isTerminalTensorUnit.from (x ⟶[W] y) ≫ eId W B) ≫
      eHomWhiskerRight W (component θ x) B at h
    rwa [Category.assoc] at h⟩
  invFun η := homOfOrdinaryComponents η.1 (fun x y ↦ by
    change _ = (CartesianMonoidalCategory.isTerminalTensorUnit.from (x ⟶[W] y) ≫ eId W B) ≫
      eHomWhiskerRight W (η.1 x) B
    rw [Category.assoc]
    exact η.2 x y)
  left_inv θ := ordinaryComponent_ext fun c ↦ component_homOfOrdinaryComponents _ _ c
  right_inv η := Subtype.ext (funext fun c ↦ by
    dsimp only
    exact component_homOfOrdinaryComponents _ _ c)

end ConicalPointIdentification

/-! ### Section 3: Canonical excellent-base characterizations and replacement invariance -/

section CanonicalExcellentBase

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] [ModelCategory V]
  {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]

/-- For an excellent model category `V`, the canonical restriction–right Kan adjunction
`f^* ⊣ f_*` on `V`-valued enriched diagrams is a Quillen adjunction for the canonical A.3.3.2
injective diagram model structures. -/
theorem canonicalExtensionRightAdjunction_self_isQuillen
    (hV : IsExcellentModelCategory V) (f : EnrichedFunctor V C D) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    IsQuillenAdjunction (canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self f) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  let := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  have hCV := canonicalInjectiveDiagramModel_hasInjectiveClasses (C := C) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  have hDV := canonicalInjectiveDiagramModel_hasInjectiveClasses (C := D) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  constructor
  · intro P Q i hi
    rw [hDV.cof] at hi
    rw [hCV.cof]
    intro x
    rw [restriction_map_component]
    exact hi (f.obj x)
  · intro P Q i hi
    change cofibrations (EnrichedFunctorCategory V D V) i ∧
      weakEquivalences (EnrichedFunctorCategory V D V) i at hi
    rw [hDV.cof, hDV.weq] at hi
    change cofibrations (EnrichedFunctorCategory V C V) _ ∧
      weakEquivalences (EnrichedFunctorCategory V C V) _
    rw [hCV.cof, hCV.weq]
    exact ⟨fun x ↦ by rw [restriction_map_component]; exact hi.1 (f.obj x),
      fun x ↦ by rw [restriction_map_component]; exact hi.2 (f.obj x)⟩

/-- Direct fibrant-replacement formulation of **HTT Remark A.3.3.13** (homotopy right Kan
extension clause, printed p. 877) over an excellent model category `V`, using the canonical
A.3.3.2 injective diagram model structures and A.3.3.7 right Kan extension `f_*` on `V`-valued
diagrams. No model structure, tensors, cotensors, or terminal object on `A` is assumed. -/
theorem isRepresentedHomotopyRightKan_iff_exists_replacement
    (hV : IsExcellentModelCategory V)
    (f : EnrichedFunctor V C D)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (θ : (homTestRestriction A f).obj G ⟶ F) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI : (homTestRestriction V f).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV f
    letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    let fV := canonicalExtensionRight hV_comb isEnrichedModelCategory_self f
    IsRepresentedHomotopyRightKan θ ↔
      ∀ a : A, ∃ (P : EnrichedFunctorCategory V C V) (_ : IsFibrant P)
        (i : (representedHom a).obj F ⟶ P), WeakEquivalence i ∧
          WeakEquivalence (canonicalRepresentedKanMap a θ ≫ fV.map i) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let : (homTestRestriction V f).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV f
  let := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  let := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  refine (isRepresentedHomotopyRightKan_iff_forall_isHomotopyRightKan hV f θ).trans ?_
  refine forall_congr' fun a ↦ ?_
  unfold IsHomotopyRightKan canonicalRepresentedKanMap
  refine exists_congr fun P ↦ exists_congr fun _ ↦ exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [Adjunction.homEquiv_naturality_right]
  rfl

/-- **Replacement invariance for HTT Remark A.3.3.13** (homotopy right Kan extensions):
over an excellent model category `V`, `IsRepresentedHomotopyRightKan θ` can be evaluated using
ANY chosen family of injectively fibrant replacements `i a : Map_A(a, F(-)) ⟶ P a` in `V^C`. -/
theorem isRepresentedHomotopyRightKan_iff_of_replacements
    (hV : IsExcellentModelCategory V)
    (f : EnrichedFunctor V C D)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (θ : (homTestRestriction A f).obj G ⟶ F)
    (P : A → EnrichedFunctorCategory V C V)
    (hP : letI := isMonoidalModelCategory_of_isExcellent hV
      let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
      letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
        isEnrichedModelCategory_self
      ∀ a : A, IsFibrant (P a))
    (i : ∀ a : A, (representedHom a).obj F ⟶ P a)
    (hi : letI := isMonoidalModelCategory_of_isExcellent hV
      let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
      letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
        isEnrichedModelCategory_self
      ∀ a : A, WeakEquivalence (i a)) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI : (homTestRestriction V f).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV f
    letI := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    let fV := canonicalExtensionRight hV_comb isEnrichedModelCategory_self f
    IsRepresentedHomotopyRightKan θ ↔
      ∀ a : A, WeakEquivalence (canonicalRepresentedKanMap a θ ≫ fV.map (i a)) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let : (homTestRestriction V f).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV f
  let := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  let := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  have hq := canonicalExtensionRightAdjunction_self_isQuillen hV f
  refine (isRepresentedHomotopyRightKan_iff_forall_isHomotopyRightKan hV f θ).trans ?_
  refine forall_congr' fun a ↦ ?_
  have := hP a
  have := hi a
  rw [isHomotopyRightKan_iff_of_replacement hq (representedHomKanTransformation a θ) (i a)]
  unfold canonicalRepresentedKanMap
  rw [Adjunction.homEquiv_naturality_right]
  rfl

omit [SymmetricCategory V] in
/-- Independence of the choice of injective model structure instances (satisfying
`HasInjectiveClasses`) and choice of right adjoint `adjV : f^* ⊣ S` on `V`-valued diagrams. -/
theorem isRepresentedHomotopyRightKan_iff_of_hasInjectiveClasses
    [ModelCategory (EnrichedFunctorCategory V C V)]
    [ModelCategory (EnrichedFunctorCategory V D V)]
    (hCV : HasInjectiveClasses (V := V) (C := C) (A := V))
    (hDV : HasInjectiveClasses (V := V) (C := D) (A := V))
    {f : EnrichedFunctor V C D}
    {S : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adjV : homTestRestriction V f ⊣ S)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (θ : (homTestRestriction A f).obj G ⟶ F) :
    letI : (homTestRestriction V f).IsLeftAdjoint := adjV.isLeftAdjoint
    IsRepresentedHomotopyRightKan θ ↔
      ∀ a : A, IsHomotopyRightKan adjV (representedHomKanTransformation a θ) := by
  let : (homTestRestriction V f).IsLeftAdjoint := adjV.isLeftAdjoint
  have hFibC : ∀ P : EnrichedFunctorCategory V C V,
      Fibration (terminal.from P) ↔ representedInjectivelyFibrant P := by
    refine representedInjectivelyFibrant_iff_of_model_lifting hCV.cof hCV.weq ?_
    intro X Y p
    rw [fibration_iff, ← trivialCofibrations_rlp]
    exact ⟨fun hp I J i hiC hiW ↦
        hp i ⟨(cofibration_iff i).1 hiC, (weakEquivalence_iff i).1 hiW⟩,
      fun hp I J i hi ↦
        hp i ((cofibration_iff i).2 hi.1) ((weakEquivalence_iff i).2 hi.2)⟩
  refine (representedHomotopyRightKan_iff_injectiveRealization hCV.weq hDV.weq hFibC θ).trans ?_
  refine forall_congr' fun a ↦ ?_
  have hSame := isHomotopyRightKan_iff_of_same_leftAdjoint
    (Adjunction.ofIsLeftAdjoint (homTestRestriction V f)) adjV
    (representedHomKanTransformation a θ)
  refine Iff.trans ?_ hSame
  unfold IsHomotopyRightKan
  refine exists_congr fun P ↦ ?_
  simp only [isFibrant_iff]

/-- Precomposing `θ` with the restriction of an isomorphism `e : G' ≅ G` preserves and reflects
`IsRepresentedHomotopyRightKan`. -/
theorem isRepresentedHomotopyRightKan_iff_of_iso_left
    (hV : IsExcellentModelCategory V)
    (f : EnrichedFunctor V C D)
    {F : EnrichedFunctorCategory V C A} {G G' : EnrichedFunctorCategory V D A}
    (e : G' ≅ G) (θ : (homTestRestriction A f).obj G ⟶ F) :
    letI : (homTestRestriction V f).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV f
    IsRepresentedHomotopyRightKan ((homTestRestriction A f).map e.hom ≫ θ) ↔
      IsRepresentedHomotopyRightKan θ := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let : (homTestRestriction V f).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV f
  let := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  let := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  let adjV := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self f
  refine (isRepresentedHomotopyRightKan_iff_forall_isHomotopyRightKan hV f _).trans
    (Iff.trans ?_ (isRepresentedHomotopyRightKan_iff_forall_isHomotopyRightKan hV f _).symm)
  refine forall_congr' fun a ↦ ?_
  unfold IsHomotopyRightKan
  refine exists_congr fun P ↦ exists_congr fun _ ↦ exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  have hNat :
      representedHomKanTransformation a ((homTestRestriction A f).map e.hom ≫ θ) ≫ i =
        (restriction V f).map ((representedHom a).map e.hom) ≫
          (representedHomKanTransformation a θ ≫ i) := by
    apply ordinaryComponent_ext
    intro x
    rw [component_comp, representedKan_originalLeg, component_comp, component_homTestRestriction_map,
      eHomWhiskerLeft_comp, Category.assoc]
    rw [component_comp, component_comp, restriction_map_component, component_representedHom_map,
      representedKan_originalLeg]
  rw [hNat, adjV.homEquiv_naturality_left]
  have : IsIso ((representedHom a).map e.hom) := ((representedHom a).mapIso e).isIso_hom
  exact weakEquivalence_precomp_iff ((representedHom a).map e.hom) _

/-- Postcomposing `θ` with an isomorphism `e : F ≅ F'` preserves and reflects
`IsRepresentedHomotopyRightKan`. -/
theorem isRepresentedHomotopyRightKan_iff_of_iso_right
    (hV : IsExcellentModelCategory V)
    (f : EnrichedFunctor V C D)
    {F F' : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (θ : (homTestRestriction A f).obj G ⟶ F) (e : F ≅ F') :
    letI : (homTestRestriction V f).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV f
    IsRepresentedHomotopyRightKan (θ ≫ e.hom) ↔ IsRepresentedHomotopyRightKan θ := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let : (homTestRestriction V f).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV f
  let := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  let := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  refine (isRepresentedHomotopyRightKan_iff_forall_isHomotopyRightKan hV f _).trans
    (Iff.trans ?_ (isRepresentedHomotopyRightKan_iff_forall_isHomotopyRightKan hV f _).symm)
  refine forall_congr' fun a ↦ ?_
  have hMap : representedHomKanTransformation a (θ ≫ e.hom) =
      representedHomKanTransformation a θ ≫ (representedHom a).map e.hom := by
    unfold representedHomKanTransformation
    rw [Functor.map_comp, Category.assoc]
  have hIso : IsIso ((representedHom a).map e.hom) := ((representedHom a).mapIso e).isIso_hom
  have hWeqHom : WeakEquivalence ((representedHom a).map e.hom) := inferInstance
  have hWeqInv : WeakEquivalence ((representedHom a).map e.inv) := by
    have : IsIso ((representedHom a).map e.inv) := ((representedHom a).mapIso e.symm).isIso_hom
    infer_instance
  constructor
  · rintro ⟨P, hP, i, hi, hw⟩
    refine ⟨P, hP, (representedHom a).map e.hom ≫ i, inferInstance, ?_⟩
    rwa [← Category.assoc, ← hMap]
  · rintro ⟨P, hP, i, hi, hw⟩
    refine ⟨P, hP, (representedHom a).map e.inv ≫ i, inferInstance, ?_⟩
    have hEq : representedHomKanTransformation a (θ ≫ e.hom) ≫ ((representedHom a).map e.inv ≫ i) =
        representedHomKanTransformation a θ ≫ i := by
      rw [hMap, Category.assoc, ← Category.assoc ((representedHom a).map e.hom),
        ← CategoryTheory.Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    rwa [hEq]

/-- Along the identity enriched functor `EnrichedFunctor.id V C`, any isomorphism
`θ : (homTestRestriction A (EnrichedFunctor.id V C)).obj G ⟶ F` exhibits `G` as a represented
homotopy right Kan extension of `F`. -/
theorem isRepresentedHomotopyRightKan_of_iso_id
    (hV : IsExcellentModelCategory V)
    {F G : EnrichedFunctorCategory V C A}
    (θ : (homTestRestriction A (EnrichedFunctor.id V C)).obj G ⟶ F) [IsIso θ] :
    letI : (homTestRestriction V (EnrichedFunctor.id V C)).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV (EnrichedFunctor.id V C)
    IsRepresentedHomotopyRightKan θ := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let : (homTestRestriction V (EnrichedFunctor.id V C)).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV (EnrichedFunctor.id V C)
  let := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  have hCV := canonicalInjectiveDiagramModel_hasInjectiveClasses (C := C) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  let idAdj : homTestRestriction V (EnrichedFunctor.id V C) ⊣ 𝟭 _ :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun X Y ↦
          { toFun := fun β ↦ homOfOrdinaryComponents (F := X) (G := Y)
              (fun x ↦ component β x) (fun x y ↦ by
                have h := component_naturality β x y
                change (𝟙 (x ⟶[V] y) ≫ X.toEnrichedFunctor.map x y) ≫
                  eHomWhiskerLeft V (X.toEnrichedFunctor.obj x) (component β y) = _ at h
                rwa [Category.id_comp] at h)
            invFun := fun γ ↦ homOfOrdinaryComponents
              (F := (homTestRestriction V (EnrichedFunctor.id V C)).obj X) (G := Y)
              (fun x ↦ component γ x) (fun x y ↦ by
                have h := component_naturality γ x y
                change (𝟙 (x ⟶[V] y) ≫ X.toEnrichedFunctor.map x y) ≫
                  eHomWhiskerLeft V (X.toEnrichedFunctor.obj x) (component γ y) = _
                rw [Category.id_comp]
                exact h)
            left_inv := fun β ↦ ordinaryComponent_ext fun x ↦ by
              dsimp only
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
            right_inv := fun γ ↦ ordinaryComponent_ext fun x ↦ by
              dsimp only
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents] }
        homEquiv_naturality_left_symm := fun f g ↦ ordinaryComponent_ext fun x ↦ by
          erw [Equiv.coe_fn_symm_mk, Equiv.coe_fn_symm_mk, component_homOfOrdinaryComponents,
            component_comp, component_comp, component_homTestRestriction_map,
            component_homOfOrdinaryComponents]
          rfl
        homEquiv_naturality_right := fun f g ↦ ordinaryComponent_ext fun x ↦ by
          erw [Equiv.coe_fn_mk, Equiv.coe_fn_mk, Functor.id_map, component_homOfOrdinaryComponents,
            component_comp, component_comp, component_homOfOrdinaryComponents] }
  rw [isRepresentedHomotopyRightKan_iff_of_hasInjectiveClasses hCV hCV idAdj θ]
  intro a
  let F_a := (representedHom a).obj F
  let P := FibrantObject.HoCat.resolutionObj F_a
  let i : F_a ⟶ P := FibrantObject.HoCat.iResolutionObj F_a
  refine ⟨P, inferInstance, i, inferInstance, ?_⟩
  rw [weakEquivalence_iff, hCV.weq]
  intro x
  have hComp : component (idAdj.homEquiv _ P (representedHomKanTransformation a θ ≫ i)) x =
      eHomWhiskerLeft V a (component θ x) ≫ component i x := by
    dsimp only [idAdj]
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    erw [Equiv.coe_fn_mk, component_homOfOrdinaryComponents]
    rw [component_comp, representedKan_originalLeg]
  rw [hComp]
  have hIsoComp : IsIso (component θ x) := ((evaluation x).mapIso (asIso θ)).isIso_hom
  have hWhiskIso : IsIso (eHomWhiskerLeft V a (component θ x)) :=
    ⟨eHomWhiskerLeft V a (inv (component θ x)),
      by rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id],
      by rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id]⟩
  have hWeqWhisk : WeakEquivalence (eHomWhiskerLeft V a (component θ x)) := inferInstance
  have hWeqI : WeakEquivalence (component i x) :=
    (weakEquivalence_iff _).2 ((hCV.weq ▸ (weakEquivalence_iff i).1 inferInstance) x)
  exact (weakEquivalence_iff _).1 inferInstance

end CanonicalExcellentBase

/-! ### Section 3b: Conical homotopy limits and dual conical homotopy colimits over excellent Cartesian `V` -/

section CanonicalConical

variable {V : Type u} [Category.{w} V] [CartesianMonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] [ModelCategory V]
  {C : Type w} [EnrichedCategory V C]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]

/-- Helper: in `canonicalInjectiveDiagramModel` over the terminal index `PUnit`, a morphism of
`V`-valued diagrams is a weak equivalence iff its single component at `PUnit.unit` is a weak
equivalence in `V`. -/
theorem weakEquivalence_pointDiagram_iff
    (hV : IsExcellentModelCategory V)
    {X Y : EnrichedFunctorCategory V PUnit.{w + 1} V} (α : X ⟶ Y) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI := canonicalInjectiveDiagramModel (C := PUnit.{w + 1}) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    WeakEquivalence α ↔ WeakEquivalence (component α PUnit.unit) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let := canonicalInjectiveDiagramModel (C := PUnit.{w + 1}) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  have hPt := canonicalInjectiveDiagramModel_hasInjectiveClasses (C := PUnit.{w + 1})
    hV.allCofibrant hV_comb isEnrichedModelCategory_self
  change WeakEquivalence α ↔ WeakEquivalence (component α PUnit.unit)
  rw [weakEquivalence_iff, hPt.weq]
  exact ⟨fun h ↦ (weakEquivalence_iff _).2 (h PUnit.unit),
    fun h u ↦ by cases u; exact (weakEquivalence_iff _).1 h⟩

/-- Over a Cartesian monoidal excellent model category `V`, `IsRepresentedConicalHomotopyLimit θ`
coincides with the probe-by-probe canonical `V`-valued homotopy limit (`IsHomotopyRightKan` along
`conicalIndexToPoint`). -/
theorem isRepresentedConicalHomotopyLimit_iff_forall_isHomotopyRightKan
    (hV : IsExcellentModelCategory V)
    {F : EnrichedFunctorCategory V C A} {B : A}
    (θ : conicalConstantDiagram B ⟶ F) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := C))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := PUnit.{w + 1}) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    let adjPt := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self
      (conicalIndexToPoint (W := V) (J := C))
    IsRepresentedConicalHomotopyLimit θ ↔
      ∀ a : A, IsHomotopyRightKan adjPt (representedHomKanTransformation a θ) :=
  isRepresentedHomotopyRightKan_iff_forall_isHomotopyRightKan hV conicalIndexToPoint θ

/-- Direct `V`-valued homotopy-limit formulation of **HTT Remark A.3.3.13** (conical homotopy
limit clause, printed pp. 877–878): `θ : conicalConstantDiagram B ⟶ F` exhibits `B` as a
homotopy limit of `F` iff for every `a : A`, there is an injectively fibrant replacement
`i : Map_A(a, F(-)) ⟶ P` in `V^C` such that the induced map
`Map_A(a, B) ⟶ lim {P(c)}` (the `PUnit.unit` component of `canonicalRepresentedKanMap a θ ≫ f_* i`)
is a weak equivalence in `V`. -/
theorem isRepresentedConicalHomotopyLimit_iff_exists_replacement
    (hV : IsExcellentModelCategory V)
    {F : EnrichedFunctorCategory V C A} {B : A}
    (θ : conicalConstantDiagram B ⟶ F) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := C))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    let fPt := canonicalExtensionRight hV_comb isEnrichedModelCategory_self
      (conicalIndexToPoint (W := V) (J := C))
    IsRepresentedConicalHomotopyLimit θ ↔
      ∀ a : A, ∃ (P : EnrichedFunctorCategory V C V) (_ : IsFibrant P)
        (i : (representedHom a).obj F ⟶ P), WeakEquivalence i ∧
          WeakEquivalence (component (canonicalRepresentedKanMap a θ ≫ fPt.map i) PUnit.unit) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let : (homTestRestriction V (conicalIndexToPoint (W := V) (J := C))).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
  let := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  let := canonicalInjectiveDiagramModel (C := PUnit.{w + 1}) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  refine (isRepresentedHomotopyRightKan_iff_exists_replacement hV conicalIndexToPoint θ).trans ?_
  refine forall_congr' fun a ↦ exists_congr fun P ↦ exists_congr fun _ ↦
    exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  exact weakEquivalence_pointDiagram_iff hV _

/-- **Replacement invariance for conical homotopy limits (HTT Remark A.3.3.13)**:
for ANY chosen family of injectively fibrant replacements `i a : Map_A(a, F(-)) ⟶ P a` in `V^C`,
`IsRepresentedConicalHomotopyLimit θ` holds iff each induced map `Map_A(a, B) ⟶ lim {P a}` in `V`
is a weak equivalence. -/
theorem isRepresentedConicalHomotopyLimit_iff_of_replacements
    (hV : IsExcellentModelCategory V)
    {F : EnrichedFunctorCategory V C A} {B : A}
    (θ : conicalConstantDiagram B ⟶ F)
    (P : A → EnrichedFunctorCategory V C V)
    (hP : letI := isMonoidalModelCategory_of_isExcellent hV
      let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
      letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
        isEnrichedModelCategory_self
      ∀ a : A, IsFibrant (P a))
    (i : ∀ a : A, (representedHom a).obj F ⟶ P a)
    (hi : letI := isMonoidalModelCategory_of_isExcellent hV
      let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
      letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
        isEnrichedModelCategory_self
      ∀ a : A, WeakEquivalence (i a)) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := C))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    let fPt := canonicalExtensionRight hV_comb isEnrichedModelCategory_self
      (conicalIndexToPoint (W := V) (J := C))
    IsRepresentedConicalHomotopyLimit θ ↔
      ∀ a : A, WeakEquivalence
        (component (canonicalRepresentedKanMap a θ ≫ fPt.map (i a)) PUnit.unit) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let : (homTestRestriction V (conicalIndexToPoint (W := V) (J := C))).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
  refine (isRepresentedHomotopyRightKan_iff_of_replacements hV conicalIndexToPoint θ P hP i hi).trans ?_
  refine forall_congr' fun a ↦ weakEquivalence_pointDiagram_iff hV _

/-- Invariance of `IsRepresentedConicalHomotopyLimit` under an isomorphism of the cone vertex
`e : B' ≅ B`. -/
theorem isRepresentedConicalHomotopyLimit_iff_of_iso_vertex
    (hV : IsExcellentModelCategory V)
    {F : EnrichedFunctorCategory V C A} {B' B : A}
    (e : B' ≅ B) (θ : conicalConstantDiagram B ⟶ F) :
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := C))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    IsRepresentedConicalHomotopyLimit (conicalConstantDiagramMap e.hom ≫ θ) ↔
      IsRepresentedConicalHomotopyLimit θ :=
  isRepresentedHomotopyRightKan_iff_of_iso_left hV conicalIndexToPoint
    ((conicalPointDiagramFunctor (W := V)).mapIso e) θ

/-- Duality between conical homotopy colimits in `A` and conical homotopy limits in `Aᵒᵖ`:
`IsRepresentedConicalHomotopyColimit θ` is literally `IsRepresentedConicalHomotopyLimit` of
`oppositeConicalCocone θ`. -/
theorem isRepresentedConicalHomotopyColimit_iff_opposite_limit
    (hV : IsExcellentModelCategory V)
    {F : EnrichedFunctorCategory V C A} {B : A}
    (θ : F ⟶ conicalConstantDiagram B) :
    letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := Cᵒᵖ))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    IsRepresentedConicalHomotopyColimit θ ↔
      IsRepresentedConicalHomotopyLimit (oppositeConicalCocone θ) :=
  Iff.rfl

/-- Over a Cartesian monoidal excellent model category `V`, `IsRepresentedConicalHomotopyColimit θ`
coincides with the contravariant probe-by-probe canonical `V`-valued homotopy limit test
`{Map_A(B, a) ⟶ Map_A(F(c), a)}`. -/
theorem isRepresentedConicalHomotopyColimit_iff_forall_isHomotopyRightKan
    (hV : IsExcellentModelCategory V)
    {F : EnrichedFunctorCategory V C A} {B : A}
    (θ : F ⟶ conicalConstantDiagram B) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := Cᵒᵖ))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    letI := canonicalInjectiveDiagramModel (C := Cᵒᵖ) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := PUnit.{w + 1}) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    let adjPtOp := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self
      (conicalIndexToPoint (W := V) (J := Cᵒᵖ))
    IsRepresentedConicalHomotopyColimit θ ↔
      ∀ a : A, IsHomotopyRightKan adjPtOp
        (representedHomKanTransformation (op a) (oppositeConicalCocone θ)) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
  let : (homTestRestriction V (conicalIndexToPoint (W := V) (J := Cᵒᵖ))).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
  refine (isRepresentedConicalHomotopyLimit_iff_forall_isHomotopyRightKan hV
    (oppositeConicalCocone θ)).trans ?_
  exact ⟨fun h a ↦ h (op a), fun h aOp ↦ h aOp.unop⟩

/-- Direct `V`-valued homotopy-limit formulation of **HTT Remark A.3.3.13** (dual conical homotopy
colimit clause, printed p. 878): `θ : F ⟶ conicalConstantDiagram B` exhibits `B` as a homotopy
colimit of `F` iff for every `a : A`, there is an injectively fibrant replacement
`i : Map_A(F(-), a) ⟶ P` in `V^(Cᵒᵖ)` such that the induced map `Map_A(B, a) ⟶ lim {P(c)}` in
`V` is a weak equivalence. -/
theorem isRepresentedConicalHomotopyColimit_iff_exists_replacement
    (hV : IsExcellentModelCategory V)
    {F : EnrichedFunctorCategory V C A} {B : A}
    (θ : F ⟶ conicalConstantDiagram B) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := Cᵒᵖ))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    letI := canonicalInjectiveDiagramModel (C := Cᵒᵖ) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    let fPtOp := canonicalExtensionRight hV_comb isEnrichedModelCategory_self
      (conicalIndexToPoint (W := V) (J := Cᵒᵖ))
    IsRepresentedConicalHomotopyColimit θ ↔
      ∀ a : A, ∃ (P : EnrichedFunctorCategory V Cᵒᵖ V) (_ : IsFibrant P)
        (i : (representedHom (op a)).obj (oppositeEnrichedDiagram F) ⟶ P), WeakEquivalence i ∧
          WeakEquivalence (component
            (canonicalRepresentedKanMap (op a) (oppositeConicalCocone θ) ≫ fPtOp.map i)
            PUnit.unit) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
  let : (homTestRestriction V (conicalIndexToPoint (W := V) (J := Cᵒᵖ))).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
  refine (isRepresentedConicalHomotopyLimit_iff_exists_replacement hV
    (oppositeConicalCocone θ)).trans ?_
  exact ⟨fun h a ↦ h (op a), fun h aOp ↦ h aOp.unop⟩

/-- **Replacement invariance for conical homotopy colimits (HTT Remark A.3.3.13)**:
for ANY chosen family of injectively fibrant replacements `i a : Map_A(F(-), a) ⟶ P a` in
`V^(Cᵒᵖ)`, `IsRepresentedConicalHomotopyColimit θ` holds iff each induced map
`Map_A(B, a) ⟶ lim {P a}` in `V` is a weak equivalence. -/
theorem isRepresentedConicalHomotopyColimit_iff_of_replacements
    (hV : IsExcellentModelCategory V)
    {F : EnrichedFunctorCategory V C A} {B : A}
    (θ : F ⟶ conicalConstantDiagram B)
    (P : A → letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
      EnrichedFunctorCategory V Cᵒᵖ V)
    (hP : letI := isMonoidalModelCategory_of_isExcellent hV
      let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
      letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
      letI := canonicalInjectiveDiagramModel (C := Cᵒᵖ) hV.allCofibrant hV_comb
        isEnrichedModelCategory_self
      ∀ a : A, IsFibrant (P a))
    (i : letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
      ∀ a : A, (representedHom (op a)).obj (oppositeEnrichedDiagram F) ⟶ P a)
    (hi : letI := isMonoidalModelCategory_of_isExcellent hV
      let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
      letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
      letI := canonicalInjectiveDiagramModel (C := Cᵒᵖ) hV.allCofibrant hV_comb
        isEnrichedModelCategory_self
      ∀ a : A, WeakEquivalence (i a)) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := Cᵒᵖ))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    let fPtOp := canonicalExtensionRight hV_comb isEnrichedModelCategory_self
      (conicalIndexToPoint (W := V) (J := Cᵒᵖ))
    IsRepresentedConicalHomotopyColimit θ ↔
      ∀ a : A, WeakEquivalence (component
        (canonicalRepresentedKanMap (op a) (oppositeConicalCocone θ) ≫ fPtOp.map (i a))
        PUnit.unit) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
  let : (homTestRestriction V (conicalIndexToPoint (W := V) (J := Cᵒᵖ))).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
  refine (isRepresentedConicalHomotopyLimit_iff_of_replacements hV
    (oppositeConicalCocone θ) (fun aOp ↦ P aOp.unop) (fun aOp ↦ hP aOp.unop)
    (fun aOp ↦ i aOp.unop) (fun aOp ↦ hi aOp.unop)).trans ?_
  exact ⟨fun h a ↦ h (op a), fun h aOp ↦ h aOp.unop⟩

/-- Invariance of `IsRepresentedConicalHomotopyColimit` under an isomorphism of the cocone vertex
`e : B ≅ B'`. -/
theorem isRepresentedConicalHomotopyColimit_iff_of_iso_vertex
    (hV : IsExcellentModelCategory V)
    {F : EnrichedFunctorCategory V C A} {B B' : A}
    (θ : F ⟶ conicalConstantDiagram B) (e : B ≅ B') :
    letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := Cᵒᵖ))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    IsRepresentedConicalHomotopyColimit (θ ≫ conicalConstantDiagramMap e.hom) ↔
      IsRepresentedConicalHomotopyColimit θ := by
  let : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
  let : (homTestRestriction V (conicalIndexToPoint (W := V) (J := Cᵒᵖ))).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
  have hOp : oppositeConicalCocone (θ ≫ conicalConstantDiagramMap e.hom) =
      conicalConstantDiagramMap e.hom.op ≫ oppositeConicalCocone θ := by
    apply ordinaryComponent_ext
    intro x
    rw [component_comp, component_conicalConstantDiagramMap]
    simp only [oppositeConicalCocone, component_oppositeEnrichedDiagramMap, component_comp,
      component_conicalConstantDiagramMap, op_comp]
  change IsRepresentedConicalHomotopyLimit (oppositeConicalCocone (θ ≫ conicalConstantDiagramMap e.hom)) ↔ _
  rw [hOp]
  exact isRepresentedConicalHomotopyLimit_iff_of_iso_vertex hV e.op (oppositeConicalCocone θ)

end CanonicalConical

/-! ### Section 4: All-replacements receiver reduction when `weakEquivalences V = isomorphisms V` -/

section IsomorphismWeakEquivalenceReduction

/-!
Following `Yonoha`'s all-replacements reduction on Hub issue `#3735`
(<https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3735#issuecomment-8019848697>):
when `weakEquivalences V = isomorphisms V` (as in the trivial model structure, HTT Example A.3.2.19),
every `V`-diagram is injectively fibrant and the existential-replacement quantifier in
`IsRepresentedHomotopyRightKan` (and its conical limit/colimit specializations) collapses to
invertibility of the represented comparison map at every probe.
-/

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]
  [CategoryWithCofibrations V] [CategoryWithWeakEquivalences V]
  {C : Type w} [EnrichedCategory V C]

omit [CategoryWithCofibrations V] in
/-- When weak equivalences in `V` are the isomorphisms, a morphism of `V`-valued enriched diagrams
is a componentwise weak equivalence if and only if it is an isomorphism in
`EnrichedFunctorCategory V C V`. -/
theorem componentwise_weakEquivalences_iff_isIso
    (hW : weakEquivalences V = isomorphisms V)
    {P Q : EnrichedFunctorCategory V C V} (g : P ⟶ Q) :
    componentwise (weakEquivalences V) g ↔ IsIso g := by
  constructor
  · intro hg
    have : ∀ x : C, IsIso (component g x) := fun x ↦ by
      have hx := hg x
      rw [hW] at hx
      exact hx
    exact isIso_of_components g
  · intro hg x
    rw [hW]
    exact ((evaluation x).mapIso (asIso g)).isIso_hom

/-- When weak equivalences in `V` are the isomorphisms, every `V`-valued diagram satisfies
`representedInjectivelyFibrant`: every tested trivial cofibration is already an isomorphism, so
every lifting square admits the unique lift obtained by precomposing with its inverse. -/
theorem representedInjectivelyFibrant_of_weakEquivalences_eq_isomorphisms
    [HasTerminal (EnrichedFunctorCategory V C V)]
    (hW : weakEquivalences V = isomorphisms V)
    (P : EnrichedFunctorCategory V C V) :
    representedInjectivelyFibrant P := by
  intro X Y i _ hiW
  have : IsIso i := (componentwise_weakEquivalences_iff_isIso hW i).1 hiW
  infer_instance

/-- **All-replacements reduction** (following `Yonoha`, Hub `#3735#issuecomment-8019848697`):
when `weakEquivalences V = isomorphisms V`, the intrinsic represented homotopy right Kan extension
predicate `IsRepresentedHomotopyRightKan θ` (with its existential quantifier over ALL injectively
fibrant replacements `P` and replacement maps `i`) holds if and only if
`canonicalRepresentedKanMap a θ` is an isomorphism for every probe `a : A`. -/
theorem isRepresentedHomotopyRightKan_iff_isIso_canonical
    {D : Type*} [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    {f : EnrichedFunctor V C D}
    [(homTestRestriction V f).IsLeftAdjoint]
    [HasTerminal (EnrichedFunctorCategory V C V)]
    (hW : weakEquivalences V = isomorphisms V)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (θ : (homTestRestriction A f).obj G ⟶ F) :
    IsRepresentedHomotopyRightKan θ ↔
      ∀ a : A, IsIso (canonicalRepresentedKanMap a θ) := by
  rw [representedHomotopyRightKan_iff_postcompose]
  refine forall_congr' fun a ↦ ?_
  constructor
  · rintro ⟨P, _, i, hiW, hCompW⟩
    have : IsIso i := (componentwise_weakEquivalences_iff_isIso hW i).1 hiW
    have : IsIso ((homTestRestriction V f).rightAdjoint.map i) := inferInstance
    have : IsIso (canonicalRepresentedKanMap a θ ≫
        (homTestRestriction V f).rightAdjoint.map i) :=
      (componentwise_weakEquivalences_iff_isIso hW _).1 hCompW
    exact IsIso.of_isIso_comp_right (canonicalRepresentedKanMap a θ)
      ((homTestRestriction V f).rightAdjoint.map i)
  · intro hIso
    refine ⟨(representedHom a).obj F,
      representedInjectivelyFibrant_of_weakEquivalences_eq_isomorphisms hW _,
      𝟙 _,
      (componentwise_weakEquivalences_iff_isIso hW (𝟙 _)).2 inferInstance, ?_⟩
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (componentwise_weakEquivalences_iff_isIso hW _).2 hIso

/-- Given ANY explicit right adjoint `adj : homTestRestriction V f ⊣ R` when
`weakEquivalences V = isomorphisms V`, `IsRepresentedHomotopyRightKan θ` holds if and only if
`adj.homEquiv _ _ (representedHomKanTransformation a θ)` is an isomorphism for every `a : A`. -/
theorem isRepresentedHomotopyRightKan_iff_isIso_of_adj
    {D : Type*} [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    {f : EnrichedFunctor V C D}
    {R : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adj : homTestRestriction V f ⊣ R)
    [HasTerminal (EnrichedFunctorCategory V C V)]
    (hW : weakEquivalences V = isomorphisms V)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (θ : (homTestRestriction A f).obj G ⟶ F) :
    letI : (homTestRestriction V f).IsLeftAdjoint := adj.isLeftAdjoint
    IsRepresentedHomotopyRightKan θ ↔
      ∀ a : A, IsIso (adj.homEquiv _ _ (representedHomKanTransformation a θ)) := by
  let : (homTestRestriction V f).IsLeftAdjoint := adj.isLeftAdjoint
  rw [isRepresentedHomotopyRightKan_iff_isIso_canonical hW θ]
  refine forall_congr' fun a ↦ ?_
  let adj₁ := Adjunction.ofIsLeftAdjoint (homTestRestriction V f)
  let u := adj₁.rightAdjointUniq adj
  have hUniq :
      canonicalRepresentedKanMap a θ ≫ u.hom.app ((representedHom a).obj F) =
        adj.homEquiv _ _ (representedHomKanTransformation a θ) := by
    apply (adj.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, adj.homEquiv_counit, Functor.map_comp, Category.assoc]
    have hCounit :
        (homTestRestriction V f).map (u.hom.app ((representedHom a).obj F)) ≫
          adj.counit.app ((representedHom a).obj F) =
        adj₁.counit.app ((representedHom a).obj F) :=
      NatTrans.congr_app (Adjunction.rightAdjointUniq_hom_counit adj₁ adj) _
    rw [hCounit, ← adj₁.homEquiv_counit]
    exact Equiv.symm_apply_apply _ _
  have : IsIso (u.hom.app ((representedHom a).obj F)) := (u.app _).isIso_hom
  rw [← hUniq]
  exact ⟨fun hIso ↦ @IsIso.comp_isIso _ _ _ _ _ (canonicalRepresentedKanMap a θ)
      (u.hom.app ((representedHom a).obj F)) hIso inferInstance,
    fun hComp ↦ @IsIso.of_isIso_comp_right _ _ _ _ _ (canonicalRepresentedKanMap a θ)
      (u.hom.app ((representedHom a).obj F)) inferInstance hComp⟩

/-- Specialization of `isRepresentedHomotopyRightKan_iff_isIso_of_adj` to conical homotopy limits
over a Cartesian monoidal base `W` with `weakEquivalences W = isomorphisms W`. -/
theorem isRepresentedConicalHomotopyLimit_iff_isIso_of_adj
    {W : Type u} [Category.{v} W] [CartesianMonoidalCategory W] [MonoidalClosed W]
    [CategoryWithCofibrations W] [CategoryWithWeakEquivalences W]
    {J : Type w} [EnrichedCategory W J]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory W A]
    {R : EnrichedFunctorCategory W J W ⥤ EnrichedFunctorCategory W PUnit.{w + 1} W}
    (adj : homTestRestriction W (conicalIndexToPoint (W := W) (J := J)) ⊣ R)
    [HasTerminal (EnrichedFunctorCategory W J W)]
    (hW : weakEquivalences W = isomorphisms W)
    {F : EnrichedFunctorCategory W J A} {B : A}
    (θ : conicalConstantDiagram B ⟶ F) :
    letI : (homTestRestriction W (conicalIndexToPoint (W := W) (J := J))).IsLeftAdjoint :=
      adj.isLeftAdjoint
    IsRepresentedConicalHomotopyLimit θ ↔
      ∀ a : A, IsIso (adj.homEquiv _ _ (representedHomKanTransformation a θ)) :=
  isRepresentedHomotopyRightKan_iff_isIso_of_adj adj hW θ

/-- Specialization of `isRepresentedHomotopyRightKan_iff_isIso_of_adj` to dual conical homotopy
colimits over a Cartesian monoidal base `W` with `weakEquivalences W = isomorphisms W`. -/
theorem isRepresentedConicalHomotopyColimit_iff_isIso_of_adj
    {W : Type u} [Category.{v} W] [CartesianMonoidalCategory W] [MonoidalClosed W]
    [CategoryWithCofibrations W] [CategoryWithWeakEquivalences W]
    {J : Type w} [EnrichedCategory W J]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory W A]
    (R : letI : BraidedCategory W := BraidedCategory.ofCartesianMonoidalCategory
      EnrichedFunctorCategory W Jᵒᵖ W ⥤ EnrichedFunctorCategory W PUnit.{w + 1} W)
    (adj : letI : BraidedCategory W := BraidedCategory.ofCartesianMonoidalCategory
      homTestRestriction W (conicalIndexToPoint (W := W) (J := Jᵒᵖ)) ⊣ R)
    (hT : letI : BraidedCategory W := BraidedCategory.ofCartesianMonoidalCategory
      HasTerminal (EnrichedFunctorCategory W Jᵒᵖ W))
    (hW : weakEquivalences W = isomorphisms W)
    {F : EnrichedFunctorCategory W J A} {B : A}
    (θ : F ⟶ conicalConstantDiagram B) :
    letI : BraidedCategory W := BraidedCategory.ofCartesianMonoidalCategory
    letI : HasTerminal (EnrichedFunctorCategory W Jᵒᵖ W) := hT
    letI : (homTestRestriction W (conicalIndexToPoint (W := W) (J := Jᵒᵖ))).IsLeftAdjoint :=
      adj.isLeftAdjoint
    IsRepresentedConicalHomotopyColimit θ ↔
      ∀ a : A, IsIso (adj.homEquiv _ _
        (representedHomKanTransformation (op a) (oppositeConicalCocone θ))) := by
  let : BraidedCategory W := BraidedCategory.ofCartesianMonoidalCategory
  let : HasTerminal (EnrichedFunctorCategory W Jᵒᵖ W) := hT
  let : (homTestRestriction W (conicalIndexToPoint (W := W) (J := Jᵒᵖ))).IsLeftAdjoint :=
    adj.isLeftAdjoint
  refine (isRepresentedHomotopyRightKan_iff_isIso_of_adj adj hW (oppositeConicalCocone θ)).trans ?_
  exact ⟨fun h a ↦ h (op a), fun h aOp ↦ h aOp.unop⟩

end IsomorphismWeakEquivalenceReduction

/-! ### Section 5: Packaged Remark A.3.3.13 Capstone -/

section Capstone

variable {V : Type u} [Category.{w} V] [CartesianMonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] [ModelCategory V]
  {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]

/-- **HTT Remark A.3.3.13.** (April 9, 2017, printed pp. 877–878).
Let `V` be a Cartesian monoidal excellent model category and `A` an arbitrary locally fibrant
`V`-enriched ordinary category (with no model structure, tensors, cotensors, limits, or terminal
object required on `A`). Then:
1. `Aᵒᵖ` is locally fibrant over `V`, and every covariant represented diagram `Map_A(a, F(-))`
   and contravariant represented diagram `Map_A(F(-), a)` is objectwise fibrant in `V`.
2. For any `f : C ⟶ D`, `F ∈ A^C`, `G ∈ A^D`, and `θ : f^* G ⟶ F`,
   `IsRepresentedHomotopyRightKan θ` holds iff for every `a : A`, the induced map
   `G_a ⟶ f_* F_a` exhibits `G_a` as a homotopy right Kan extension of `F_a` in `V^D` (with
   canonical A.3.3.2 injective diagram models and A.3.3.7 right adjoint `f_*`).
3. For any cone `θ_lim : conicalConstantDiagram B ⟶ F` over `C`,
   `IsRepresentedConicalHomotopyLimit θ_lim` holds iff for every `a : A`, the induced map
   `Map_A(a, B) ⟶ lim {Map_A(a, F(c))}` exhibits `Map_A(a, B)` as a homotopy limit in `V`.
4. For any cocone `θ_colim : F ⟶ conicalConstantDiagram B` over `C`,
   `IsRepresentedConicalHomotopyColimit θ_colim` holds iff for every `a : A`, the precomposition
   maps `{Map_A(B, a) ⟶ Map_A(F(c), a)}` exhibit `Map_A(B, a)` as a homotopy limit of
   `{Map_A(F(c), a)}` in `V`.

Agreement with the model-categorical homotopy Kan notions on the bifibrant full subcategory `A°`
of a combinatorial `V`-enriched model category (and its failure on all of `A`) is established
separately in `HigherToposTheory.Appendix.BifibrantHomotopyKanComparison` (HTT Remark A.3.3.14). -/
theorem remark_A_3_3_13_locallyFibrant_homotopyKan_limit_colimit
    (hV : IsExcellentModelCategory V)
    (hA : EnrichedModel.IsLocallyFibrant V A)
    (f : EnrichedFunctor V C D)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (θ : (homTestRestriction A f).obj G ⟶ F)
    {B : A}
    (θ_lim : conicalConstantDiagram B ⟶ F)
    (θ_colim : F ⟶ conicalConstantDiagram B) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
    letI : (homTestRestriction V f).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV f
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := C))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := Cᵒᵖ))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := Cᵒᵖ) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := PUnit.{w + 1}) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    let adjV := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self f
    let adjPt := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self
      (conicalIndexToPoint (W := V) (J := C))
    let adjPtOp := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self
      (conicalIndexToPoint (W := V) (J := Cᵒᵖ))
    EnrichedModel.IsLocallyFibrant V Aᵒᵖ ∧
    (∀ (a : A) (x : C), IsFibrant (((representedHom a).obj F).toEnrichedFunctor.obj x) ∧
      IsFibrant (((representedHom (op a)).obj (oppositeEnrichedDiagram F)).toEnrichedFunctor.obj
        (op x))) ∧
    (IsRepresentedHomotopyRightKan θ ↔
      ∀ a : A, IsHomotopyRightKan adjV (representedHomKanTransformation a θ)) ∧
    (IsRepresentedConicalHomotopyLimit θ_lim ↔
      ∀ a : A, IsHomotopyRightKan adjPt (representedHomKanTransformation a θ_lim)) ∧
    (IsRepresentedConicalHomotopyColimit θ_colim ↔
      ∀ a : A, IsHomotopyRightKan adjPtOp
        (representedHomKanTransformation (op a) (oppositeConicalCocone θ_colim))) := by
  let : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
  exact ⟨isLocallyFibrant_op_iff.2 hA,
    fun a x ↦ ⟨representedDiagram_objectwise_isFibrant hA a F x,
      representedOppositeDiagram_objectwise_isFibrant hA a F x⟩,
    isRepresentedHomotopyRightKan_iff_forall_isHomotopyRightKan hV f θ,
    isRepresentedConicalHomotopyLimit_iff_forall_isHomotopyRightKan hV θ_lim,
    isRepresentedConicalHomotopyColimit_iff_forall_isHomotopyRightKan hV θ_colim⟩

/-- Bare-enriched specialization of **HTT Remark A.3.3.13**: given ONLY a bare
`[EnrichedCategory V A]` (with no pre-existing `[Category A]` or `[EnrichedOrdinaryCategory V A]`)
that is locally fibrant over a Cartesian monoidal excellent model category `V`, all clauses of
`remark_A_3_3_13_locallyFibrant_homotopyKan_limit_colimit` apply via Mathlib's
`ForgetEnrichment V A`. -/
theorem remark_A_3_3_13_bare_locallyFibrant
    {V : Type u} [Category.{w} V] [CartesianMonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V] [ModelCategory V]
    (hV : IsExcellentModelCategory V)
    {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    {A : Type a} [EnrichedCategory V A]
    (hA : EnrichedModel.IsLocallyFibrant V A)
    (f : EnrichedFunctor V C D)
    {F : EnrichedFunctorCategory V C (ForgetEnrichment V A)}
    {G : EnrichedFunctorCategory V D (ForgetEnrichment V A)}
    (θ : (homTestRestriction (ForgetEnrichment V A) f).obj G ⟶ F)
    {B : ForgetEnrichment V A}
    (θ_lim : conicalConstantDiagram B ⟶ F)
    (θ_colim : F ⟶ conicalConstantDiagram B) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
    letI : (homTestRestriction V f).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV f
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := C))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := Cᵒᵖ))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := Cᵒᵖ) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := PUnit.{w + 1}) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    let adjV := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self f
    let adjPt := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self
      (conicalIndexToPoint (W := V) (J := C))
    let adjPtOp := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self
      (conicalIndexToPoint (W := V) (J := Cᵒᵖ))
    EnrichedModel.IsLocallyFibrant V (ForgetEnrichment V A)ᵒᵖ ∧
    (∀ (a : ForgetEnrichment V A) (x : C),
      IsFibrant (((representedHom a).obj F).toEnrichedFunctor.obj x) ∧
      IsFibrant (((representedHom (op a)).obj (oppositeEnrichedDiagram F)).toEnrichedFunctor.obj
        (op x))) ∧
    (IsRepresentedHomotopyRightKan θ ↔
      ∀ a : ForgetEnrichment V A, IsHomotopyRightKan adjV (representedHomKanTransformation a θ)) ∧
    (IsRepresentedConicalHomotopyLimit θ_lim ↔
      ∀ a : ForgetEnrichment V A,
        IsHomotopyRightKan adjPt (representedHomKanTransformation a θ_lim)) ∧
    (IsRepresentedConicalHomotopyColimit θ_colim ↔
      ∀ a : ForgetEnrichment V A, IsHomotopyRightKan adjPtOp
        (representedHomKanTransformation (op a) (oppositeConicalCocone θ_colim))) :=
  remark_A_3_3_13_locallyFibrant_homotopyKan_limit_colimit hV
    (isLocallyFibrant_forgetEnrichment_iff.2 hA) f θ θ_lim θ_colim

end Capstone

end

end HigherToposTheory.LocallyFibrantHomotopyKanComplete
