module

import HigherToposTheory.Appendix.LocallyFibrantHomotopyKanComplete

/-!
# Positive and negative witnesses for HTT Remark A.3.3.13 in a non-model locally fibrant category

This module tests the exported API of `HigherToposTheory.Appendix.LocallyFibrantHomotopyKanComplete`
and `HigherToposTheory.Chapter1.LocallyFibrantRepresentedKan` over the Cartesian monoidal excellent
base `TrivialModelSet` (HTT Example A.3.2.19) using the genuinely non-model locally fibrant
enriched category `EndBool` (one object with endomorphism monoid `Bool → Bool`):

1. **Non-model local fibrancy**: `EndBool` is locally fibrant over `TrivialModelSet`
   (`endBool_isLocallyFibrant`) yet has no terminal object (`endBool_noTerminal`), so it cannot
   carry any Quillen model structure.
2. **Homotopy right Kan extensions along the walking arrow `includeTarget : PUnit ↪ BoolArrow`**:
   - Moving invertible transition `t = Bool.not` (and `t = id`) satisfies
     `IsRepresentedHomotopyRightKan` (`endBool_arrow_not_isRepresentedHomotopyRightKan`,
     `endBool_arrow_id_isRepresentedHomotopyRightKan`).
   - Constant collapse transition `t = fun _ ↦ false` fails `¬ IsRepresentedHomotopyRightKan`
     across ALL possible injectively fibrant replacements
     (`endBool_arrow_collapse_not_isRepresentedHomotopyRightKan`).
3. **Conical homotopy limits and dual conical homotopy colimits on the moving `Bool.not` arrow**:
   - Cone `(id, Bool.not)` satisfies `IsRepresentedConicalHomotopyLimit`
     (`endBool_not_limit_pos`), whereas compatible constant cone `(const false, const true)` fails
     `¬ IsRepresentedConicalHomotopyLimit` (`endBool_not_limit_neg`).
   - Cocone `(Bool.not, id)` satisfies `IsRepresentedConicalHomotopyColimit`
     (`endBool_not_colimit_pos`), whereas compatible constant cocone `(const false, const false)`
     fails `¬ IsRepresentedConicalHomotopyColimit` (`endBool_not_colimit_neg`).
4. **Parallel pair `(id, Bool.not)` in `EndBool` (loss-of-uniqueness negative witness)**:
   - No enriched cone exists (`no_flipParallel_cone`).
   - Compatible cocones exist (`constFlipParallelCocone`), yet EVERY cocone fails
     `¬ IsRepresentedConicalHomotopyColimit` (`forall_flipParallel_cocone_not_colimit`) because
     precomposition maps both `id` and `fun _ ↦ component θ .one false` to the same compatible
     family.
5. **Bare locally fibrant `EnrichedCategory` via `ForgetEnrichment`**:
   `BareEndBool` carries only `[EnrichedCategory TrivialModelSet BareEndBool]` (no ordinary
   `Category` or `EnrichedOrdinaryCategory` instance) and exercises `bareEnrichedDiagram` and
   `remark_A_3_3_13_bare_locallyFibrant`.

## Attribution

The `EndBool` non-model category, the walking-arrow right Kan positive/negative test, and the
parallel-pair `(id, Bool.not)` cofork negative witness are adapted to the enriched Book API from
the finite receivers proposed by `Yonoha` on Hub issue `#3735`
(<https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3735#issuecomment-7974672254>,
<https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3735#issuecomment-8019848697>).
-/

open CategoryTheory Category Limits MonoidalCategory MonoidalClosed Opposite
  HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedModel
  HigherToposTheory.BifibrantHomotopyKanComparison
  HigherToposTheory.LocallyFibrantHomotopyKanComplete
open scoped MonoidalClosed HigherToposTheory.BifibrantHomotopyKanComparison

namespace HigherToposTheory.Examples.LocallyFibrantHomotopyKanComplete

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance (priority := 2000) :
    EnrichedOrdinaryCategory TrivialModelSet TrivialModelSet :=
  MonoidalClosed.enrichedOrdinaryCategorySelf TrivialModelSet

local instance (priority := 2000) :
    EnrichedCategory TrivialModelSet TrivialModelSet :=
  EnrichedOrdinaryCategory.toEnrichedCategory

private abbrev trivialExc : IsExcellentModelCategory TrivialModelSet :=
  isExcellentModelCategory_trivialModelSet

private theorem trivial_weq_eq_iso :
    weakEquivalences TrivialModelSet = isomorphisms TrivialModelSet :=
  rfl

private theorem isIso_trivialModelSet_iff {X Y : TrivialModelSet} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective (f : X.carrier → Y.carrier) := by
  constructor
  · intro hf
    exact ⟨fun a b h ↦ by
        have h1 := congrFun (IsIso.hom_inv_id f) a
        have h2 := congrFun (IsIso.hom_inv_id f) b
        exact h1.symm.trans ((congrArg (inv f) h).trans h2),
      fun y ↦ ⟨(inv f) y, congrFun (IsIso.inv_hom_id f) y⟩⟩
  · intro hbij
    let e := Equiv.ofBijective (f : X.carrier → Y.carrier) hbij
    exact ⟨e.symm, funext fun x ↦ e.symm_apply_apply x, funext fun y ↦ e.apply_symm_apply y⟩

private theorem eId_whisker_comm {B : Type*} [Category* B]
    [EnrichedOrdinaryCategory TrivialModelSet B] {X Y : B} (u : X ⟶ Y) :
    eId TrivialModelSet X ≫ eHomWhiskerLeft TrivialModelSet X u =
      eId TrivialModelSet Y ≫ eHomWhiskerRight TrivialModelSet u Y := by
  rw [← eHomEquiv_id, ← eHomEquiv_id,
    ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
    Category.id_comp, Category.comp_id]

private theorem comp_whisker_comm {B : Type*} [Category* B]
    [EnrichedOrdinaryCategory TrivialModelSet B] {X Y Z : B} (u : X ⟶ Y) (v : Y ⟶ Z) :
    eHomEquiv TrivialModelSet u ≫ eHomWhiskerLeft TrivialModelSet X v =
      eId TrivialModelSet Z ≫ eHomWhiskerRight TrivialModelSet (u ≫ v) Z := by
  rw [← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
    Category.comp_id]

private theorem eId_comp_whisker_comm {B : Type*} [Category* B]
    [EnrichedOrdinaryCategory TrivialModelSet B] {X Y Z : B} (u : X ⟶ Y) (v : Y ⟶ Z) :
    eId TrivialModelSet X ≫ eHomWhiskerLeft TrivialModelSet X (u ≫ v) =
      eHomEquiv TrivialModelSet v ≫ eHomWhiskerRight TrivialModelSet u Z := by
  rw [← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
    Category.id_comp]

private theorem pt_map_self {B : Type*} [Category* B]
    [EnrichedOrdinaryCategory TrivialModelSet B]
    (H : EnrichedFunctorCategory TrivialModelSet PUnit.{1} B) :
    H.toEnrichedFunctor.map PUnit.unit PUnit.unit =
      eId TrivialModelSet (H.toEnrichedFunctor.obj PUnit.unit) := by
  have h := H.toEnrichedFunctor.map_id PUnit.unit
  change 𝟙 (𝟙_ TrivialModelSet) ≫ H.toEnrichedFunctor.map PUnit.unit PUnit.unit = _ at h
  rwa [Category.id_comp] at h

/-! ### 1. The non-model locally fibrant enriched category `EndBool` -/

/-- One-object category whose endomorphism monoid is `Bool → Bool` (adapted from `Yonoha` on
Hub `#3735#issuecomment-7974672254`). -/
inductive EndBool : Type 0 where
  | vertex

local instance instCategoryEndBool : Category.{0} EndBool where
  Hom _ _ := Bool → Bool
  id _ := id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

local instance instEnrichedOrdinaryCategoryEndBool :
    EnrichedOrdinaryCategory TrivialModelSet EndBool where
  Hom _ _ := TrivialModelSet.of (Bool → Bool)
  id _ := fun _ ↦ id
  comp _ _ _ := fun fg ↦ fg.2 ∘ fg.1
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl
  homEquiv :=
    { toFun := fun f _ ↦ f
      invFun := fun g ↦ g PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

/-- `EndBool` is locally fibrant over `TrivialModelSet`. -/
theorem endBool_isLocallyFibrant :
    EnrichedModel.IsLocallyFibrant TrivialModelSet EndBool :=
  fun _ _ ↦ (isFibrant_iff _).2 (trivialModelStructure_fibration TrivialModelSet _)

/-- `EndBool` has no terminal object, so it cannot carry any Quillen model structure. -/
theorem endBool_noTerminal (a : EndBool) : ¬ Nonempty (IsTerminal a) := by
  rintro ⟨h⟩
  let f : a ⟶ a := fun _ ↦ false
  let g : a ⟶ a := fun _ ↦ true
  exact Bool.false_ne_true (congrFun (h.hom_ext f g) false)

private theorem endBool_eHomWhiskerLeft (g f : EndBool.vertex ⟶ EndBool.vertex) :
    eHomWhiskerLeft TrivialModelSet EndBool.vertex g f = f ≫ g :=
  (congrFun (eHomEquiv_comp_eHomWhiskerLeft (V := TrivialModelSet)
    (X := EndBool.vertex) (Y := EndBool.vertex) (Z := EndBool.vertex) f g) PUnit.unit).symm

private theorem endBool_eHomWhiskerRight (g f : EndBool.vertex ⟶ EndBool.vertex) :
    eHomWhiskerRight TrivialModelSet g EndBool.vertex f = g ≫ f :=
  (congrFun (eHomEquiv_comp_eHomWhiskerRight (V := TrivialModelSet)
    (X := EndBool.vertex) (Y := EndBool.vertex) (Z := EndBool.vertex) g f) PUnit.unit).symm

/-! ### 2. The enriched walking arrow `BoolArrow` and `includeTarget : PUnit ↪ BoolArrow` -/

private def boolArrowHom (x y : Bool) : TrivialModelSet :=
  match x, y with
  | true, false => TrivialModelSet.of PEmpty
  | _, _ => 𝟙_ TrivialModelSet

local instance instEnrichedCategoryBoolArrow : EnrichedCategory TrivialModelSet Bool where
  Hom := boolArrowHom
  id x := match x with
    | false => 𝟙 (𝟙_ TrivialModelSet)
    | true => 𝟙 (𝟙_ TrivialModelSet)
  comp x y z := match x, y, z with
    | false, false, false => (λ_ (𝟙_ TrivialModelSet)).hom
    | false, false, true => (λ_ (𝟙_ TrivialModelSet)).hom
    | false, true, true => (λ_ (𝟙_ TrivialModelSet)).hom
    | true, true, true => (λ_ (𝟙_ TrivialModelSet)).hom
    | false, true, false => fun p ↦ p.2.elim
    | true, false, false => fun p ↦ p.1.elim
    | true, false, true => fun p ↦ p.1.elim
    | true, true, false => fun p ↦ p.2.elim
  id_comp x y := by
    cases x <;> cases y <;> first
      | exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
      | (funext p; exact p.elim)
  comp_id x y := by
    cases x <;> cases y <;> first
      | exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
      | (funext p; exact p.elim)
  assoc w x y z := by
    cases w <;> cases x <;> cases y <;> cases z <;> first
      | exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
      | (funext p; exact p.1.elim)
      | (funext p; exact p.2.1.elim)
      | (funext p; exact p.2.2.elim)

/-- Include the target vertex `true` into the enriched walking arrow `Bool`. -/
private def includeTarget : EnrichedFunctor TrivialModelSet PUnit.{1} Bool where
  obj _ := true
  map _ _ := 𝟙 (𝟙_ TrivialModelSet)
  map_id _ := rfl
  map_comp _ _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

private theorem map_id_bool_false {B : Type*} [Category* B]
    [EnrichedOrdinaryCategory TrivialModelSet B]
    (H : EnrichedFunctorCategory TrivialModelSet Bool B) :
    H.toEnrichedFunctor.map false false =
      eId TrivialModelSet (H.toEnrichedFunctor.obj false) := by
  have h := H.toEnrichedFunctor.map_id false
  change 𝟙 (𝟙_ TrivialModelSet) ≫ H.toEnrichedFunctor.map false false = _ at h
  rwa [Category.id_comp] at h

private theorem map_id_bool_true {B : Type*} [Category* B]
    [EnrichedOrdinaryCategory TrivialModelSet B]
    (H : EnrichedFunctorCategory TrivialModelSet Bool B) :
    H.toEnrichedFunctor.map true true =
      eId TrivialModelSet (H.toEnrichedFunctor.obj true) := by
  have h := H.toEnrichedFunctor.map_id true
  change 𝟙 (𝟙_ TrivialModelSet) ≫ H.toEnrichedFunctor.map true true = _ at h
  rwa [Category.id_comp] at h

private def transitionMap (G : EnrichedFunctorCategory TrivialModelSet Bool TrivialModelSet) :
    G.toEnrichedFunctor.obj false ⟶ G.toEnrichedFunctor.obj true :=
  (eHomEquiv TrivialModelSet).symm (G.toEnrichedFunctor.map false true)

private theorem eHomEquiv_transitionMap
    (G : EnrichedFunctorCategory TrivialModelSet Bool TrivialModelSet) :
    eHomEquiv TrivialModelSet (transitionMap G) = G.toEnrichedFunctor.map false true :=
  (eHomEquiv TrivialModelSet).apply_symm_apply _

private def includeTargetRightToFun
    {G : EnrichedFunctorCategory TrivialModelSet Bool TrivialModelSet}
    {F : EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet}
    (α : (homTestRestriction TrivialModelSet includeTarget).obj G ⟶ F) :
    G ⟶ (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj F :=
  homOfOrdinaryComponents
    (fun b ↦ match b with
      | false => transitionMap G ≫ component α PUnit.unit
      | true => component α PUnit.unit)
    (fun x y ↦ by
      cases x <;> cases y
      · rw [map_id_bool_false G,
          map_id_bool_false ((homTestRestriction TrivialModelSet conicalIndexToPoint).obj F)]
        exact eId_whisker_comm _
      · have hF : ((homTestRestriction TrivialModelSet
            (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
            F).toEnrichedFunctor.map false true =
            eId TrivialModelSet
              (((homTestRestriction TrivialModelSet
                (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
                F).toEnrichedFunctor.obj true) := by
          change 𝟙 (𝟙_ TrivialModelSet) ≫ F.toEnrichedFunctor.map PUnit.unit PUnit.unit =
            eId TrivialModelSet (F.toEnrichedFunctor.obj PUnit.unit)
          rw [Category.id_comp]
          exact pt_map_self F
        rw [← eHomEquiv_transitionMap G, hF]
        exact comp_whisker_comm _ _
      · funext p; exact p.elim
      · rw [map_id_bool_true G,
          map_id_bool_true ((homTestRestriction TrivialModelSet conicalIndexToPoint).obj F)]
        exact eId_whisker_comm _)

private def includeTargetRightInvFun
    {G : EnrichedFunctorCategory TrivialModelSet Bool TrivialModelSet}
    {F : EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet}
    (β : G ⟶ (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj F) :
    (homTestRestriction TrivialModelSet includeTarget).obj G ⟶ F :=
  homOfOrdinaryComponents (fun _ ↦ component β true) (fun x y ↦ by
    cases x; cases y
    rw [pt_map_self ((homTestRestriction TrivialModelSet includeTarget).obj G), pt_map_self F]
    exact eId_whisker_comm _)

/-- Explicit right adjoint `includeTarget^* ⊣ conicalIndexToPoint^*` on `TrivialModelSet`. -/
private def includeTargetRightAdj :
    homTestRestriction TrivialModelSet includeTarget ⊣
      homTestRestriction TrivialModelSet (conicalIndexToPoint (W := TrivialModelSet) (J := Bool)) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F ↦
        { toFun := includeTargetRightToFun
          invFun := includeTargetRightInvFun
          left_inv := fun α ↦ ordinaryComponent_ext fun u ↦ by
            cases u
            dsimp only [includeTargetRightToFun, includeTargetRightInvFun]
            rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
          right_inv := fun β ↦ ordinaryComponent_ext fun b ↦ by
            cases b
            · dsimp only [includeTargetRightToFun, includeTargetRightInvFun]
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
              have hnat := component_naturality β false true
              have hF : ((homTestRestriction TrivialModelSet
                  (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
                  F).toEnrichedFunctor.map false true =
                  eId TrivialModelSet
                    (((homTestRestriction TrivialModelSet
                      (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
                      F).toEnrichedFunctor.obj true) := by
                change 𝟙 (𝟙_ TrivialModelSet) ≫ F.toEnrichedFunctor.map PUnit.unit PUnit.unit =
                  eId TrivialModelSet (F.toEnrichedFunctor.obj PUnit.unit)
                rw [Category.id_comp]
                exact pt_map_self F
              rw [← eHomEquiv_transitionMap G, hF, ← eHomEquiv_id,
                ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
                Category.comp_id] at hnat
              exact (eHomEquiv TrivialModelSet).injective hnat
            · dsimp only [includeTargetRightToFun, includeTargetRightInvFun]
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents] }
      homEquiv_naturality_left_symm := fun f g ↦ ordinaryComponent_ext fun u ↦ by
        cases u
        rw [Equiv.coe_fn_symm_mk, Equiv.coe_fn_symm_mk]
        dsimp only [includeTargetRightInvFun]
        rw [component_homOfOrdinaryComponents, component_comp, component_comp,
          component_homTestRestriction_map, component_homOfOrdinaryComponents]
        rfl
      homEquiv_naturality_right := fun f g ↦ ordinaryComponent_ext fun b ↦ by
        cases b
        · rw [Equiv.coe_fn_mk, Equiv.coe_fn_mk]
          dsimp only [includeTargetRightToFun]
          rw [component_homOfOrdinaryComponents, component_comp (homOfOrdinaryComponents _ _),
            component_homOfOrdinaryComponents, component_homTestRestriction_map, component_comp,
            Category.assoc]
        · rw [Equiv.coe_fn_mk, Equiv.coe_fn_mk]
          dsimp only [includeTargetRightToFun]
          rw [component_homOfOrdinaryComponents, component_comp (homOfOrdinaryComponents _ _),
            component_homOfOrdinaryComponents, component_homTestRestriction_map, component_comp] }

/-- Diagram over `BoolArrow` in `EndBool` with transition `t : Bool → Bool`. -/
private def endBoolArrowDiagram (t : Bool → Bool) :
    EnrichedFunctorCategory TrivialModelSet Bool EndBool :=
  EnrichedFunctorCategory.of
    { obj := fun _ ↦ EndBool.vertex
      map := fun x y ↦ match x, y with
        | false, false => fun _ ↦ id
        | false, true => fun _ ↦ t
        | true, true => fun _ ↦ id
        | true, false => fun p ↦ p.elim
      map_id := fun x ↦ by cases x <;> rfl
      map_comp := fun x y z ↦ by
        cases x <;> cases y <;> cases z <;> first | rfl | (funext p; exact p.1.elim) |
          (funext p; exact p.2.elim) }

/-- The restriction-side identity map `(homTestRestriction EndBool includeTarget).obj G ⟶ *`. -/
private def endBoolTargetId (t : Bool → Bool) :
    (homTestRestriction EndBool includeTarget).obj (endBoolArrowDiagram t) ⟶
      conicalPointDiagram (W := TrivialModelSet) EndBool.vertex :=
  homOfOrdinaryComponents (fun _ ↦ (id : Bool → Bool)) (fun x y ↦ by cases x; cases y; rfl)

private theorem transitionMap_represented_endBoolArrow (t : Bool → Bool) :
    transitionMap ((representedHom EndBool.vertex).obj (endBoolArrowDiagram t)) =
      (fun (f : Bool → Bool) ↦ t ∘ f :
        TrivialModelSet.of (Bool → Bool) ⟶ TrivialModelSet.of (Bool → Bool)) := by
  apply (eHomEquiv TrivialModelSet).injective
  rw [eHomEquiv_transitionMap]
  apply MonoidalClosed.uncurry_injective
  change MonoidalClosed.uncurry
      ((endBoolArrowDiagram t).toEnrichedFunctor.map false true ≫
        MonoidalClosed.curry (eComp TrivialModelSet EndBool.vertex EndBool.vertex EndBool.vertex)) =
    MonoidalClosed.uncurry
      (MonoidalClosed.curry ((ρ_ (TrivialModelSet.of (Bool → Bool))).hom ≫
        (fun f ↦ t ∘ f : TrivialModelSet.of (Bool → Bool) ⟶ TrivialModelSet.of (Bool → Bool))))
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  rfl

private theorem includeTargetRightAdj_endBool_false (t : Bool → Bool) :
    component (includeTargetRightAdj.homEquiv _ _
        (representedHomKanTransformation EndBool.vertex (endBoolTargetId t))) false =
      (fun (f : Bool → Bool) ↦ t ∘ f :
        TrivialModelSet.of (Bool → Bool) ⟶ TrivialModelSet.of (Bool → Bool)) := by
  dsimp only [includeTargetRightAdj]
  rw [Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
  dsimp only [includeTargetRightToFun]
  rw [component_homOfOrdinaryComponents]
  dsimp only
  rw [transitionMap_represented_endBoolArrow, representedKan_originalLeg]
  have hid : component (endBoolTargetId t) PUnit.unit = 𝟙 EndBool.vertex :=
    component_homOfOrdinaryComponents _ _ PUnit.unit
  rw [hid, eHomWhiskerLeft_id]
  exact Category.comp_id _

private theorem includeTargetRightAdj_endBool_true (t : Bool → Bool) :
    component (includeTargetRightAdj.homEquiv _ _
        (representedHomKanTransformation EndBool.vertex (endBoolTargetId t))) true =
      𝟙 (TrivialModelSet.of (Bool → Bool)) := by
  dsimp only [includeTargetRightAdj]
  rw [Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
  dsimp only [includeTargetRightToFun]
  rw [component_homOfOrdinaryComponents]
  dsimp only
  rw [representedKan_originalLeg]
  have hid : component (endBoolTargetId t) PUnit.unit = 𝟙 EndBool.vertex :=
    component_homOfOrdinaryComponents _ _ PUnit.unit
  rw [hid, eHomWhiskerLeft_id]
  rfl

/-- **Positive moving witness (HTT Remark A.3.3.13 right Kan clause)**:
In the non-model locally fibrant category `EndBool`, the moving involution transition
`t = Bool.not` over `BoolArrow` satisfies `IsRepresentedHomotopyRightKan` along
`includeTarget : PUnit ↪ BoolArrow`. -/
theorem endBool_arrow_not_isRepresentedHomotopyRightKan :
    letI : (homTestRestriction TrivialModelSet includeTarget).IsLeftAdjoint :=
      includeTargetRightAdj.isLeftAdjoint
    IsRepresentedHomotopyRightKan (endBoolTargetId Bool.not) := by
  let : (homTestRestriction TrivialModelSet includeTarget).IsLeftAdjoint :=
    includeTargetRightAdj.isLeftAdjoint
  rw [isRepresentedHomotopyRightKan_iff_isIso_of_adj includeTargetRightAdj trivial_weq_eq_iso]
  intro a
  cases a
  have : ∀ x : Bool, IsIso
      (component (includeTargetRightAdj.homEquiv _ _
        (representedHomKanTransformation EndBool.vertex (endBoolTargetId Bool.not))) x) := by
    intro x
    cases x
    · rw [includeTargetRightAdj_endBool_false, isIso_trivialModelSet_iff]
      refine ⟨fun f g h ↦ funext fun b ↦ ?_, fun g ↦ ⟨Bool.not ∘ g, funext fun b ↦
        Bool.not_not (g b)⟩⟩
      have hb := congrFun h b
      cases hfb : f b <;> cases hgb : g b <;> simp_all
    · rw [includeTargetRightAdj_endBool_true]
      infer_instance
  exact isIso_of_components _

/-- Positive identity-transition witness in `EndBool` (`t = id`). -/
theorem endBool_arrow_id_isRepresentedHomotopyRightKan :
    letI : (homTestRestriction TrivialModelSet includeTarget).IsLeftAdjoint :=
      includeTargetRightAdj.isLeftAdjoint
    IsRepresentedHomotopyRightKan (endBoolTargetId id) := by
  let : (homTestRestriction TrivialModelSet includeTarget).IsLeftAdjoint :=
    includeTargetRightAdj.isLeftAdjoint
  rw [isRepresentedHomotopyRightKan_iff_isIso_of_adj includeTargetRightAdj trivial_weq_eq_iso]
  intro a
  cases a
  have : ∀ x : Bool, IsIso
      (component (includeTargetRightAdj.homEquiv _ _
        (representedHomKanTransformation EndBool.vertex (endBoolTargetId id))) x) := by
    intro x
    cases x
    · rw [includeTargetRightAdj_endBool_false, isIso_trivialModelSet_iff]
      exact Function.bijective_id
    · rw [includeTargetRightAdj_endBool_true]
      infer_instance
  exact isIso_of_components _

/-- **Negative all-replacements witness (HTT Remark A.3.3.13 right Kan clause)**:
For the constant collapse transition `t = fun _ ↦ false` in the non-model locally fibrant category
`EndBool`, `IsRepresentedHomotopyRightKan` FAILS — ruling out ALL possible injectively fibrant
replacements `P` and replacement maps `i` (adapted from `Yonoha`, Hub `#3735#issuecomment-8019848697`). -/
theorem endBool_arrow_collapse_not_isRepresentedHomotopyRightKan :
    letI : (homTestRestriction TrivialModelSet includeTarget).IsLeftAdjoint :=
      includeTargetRightAdj.isLeftAdjoint
    ¬ IsRepresentedHomotopyRightKan (endBoolTargetId (fun _ ↦ false)) := by
  let : (homTestRestriction TrivialModelSet includeTarget).IsLeftAdjoint :=
    includeTargetRightAdj.isLeftAdjoint
  rw [isRepresentedHomotopyRightKan_iff_isIso_of_adj includeTargetRightAdj trivial_weq_eq_iso]
  intro hAll
  have hIso := hAll EndBool.vertex
  have hFalse : IsIso
      (component (includeTargetRightAdj.homEquiv _ _
        (representedHomKanTransformation EndBool.vertex (endBoolTargetId (fun _ ↦ false))))
        false) := by
    rw [← evaluation_map]
    exact (evaluation false).map_isIso _
  rw [includeTargetRightAdj_endBool_false, isIso_trivialModelSet_iff] at hFalse
  obtain ⟨f, hf⟩ := hFalse.2 id
  exact Bool.false_ne_true (congrFun hf true)

/-! ### 3. Conical homotopy limits and dual conical homotopy colimits in `EndBool` -/

/-- Explicit conical limit right adjoint for `BoolArrow` in `TrivialModelSet` (`X ↦ X(false)`). -/
private def boolArrowLimFunctor :
    EnrichedFunctorCategory TrivialModelSet Bool TrivialModelSet ⥤
      EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet :=
  evaluation false ⋙ conicalPointDiagramFunctor (W := TrivialModelSet)

private def boolArrowLimToFun
    {A : EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet}
    {X : EnrichedFunctorCategory TrivialModelSet Bool TrivialModelSet}
    (β : (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj A ⟶ X) :
    A ⟶ boolArrowLimFunctor.obj X :=
  homOfOrdinaryComponents (fun _ ↦ component β false) (fun x y ↦ by
    cases x; cases y
    rw [pt_map_self A, pt_map_self (boolArrowLimFunctor.obj X)]
    exact eId_whisker_comm _)

private def boolArrowLimInvFun
    {A : EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet}
    {X : EnrichedFunctorCategory TrivialModelSet Bool TrivialModelSet}
    (γ : A ⟶ boolArrowLimFunctor.obj X) :
    (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj A ⟶ X :=
  homOfOrdinaryComponents
    (fun x ↦ match x with
      | false => component γ PUnit.unit
      | true => component γ PUnit.unit ≫ transitionMap X)
    (fun x y ↦ by
      cases x <;> cases y
      · rw [map_id_bool_false ((homTestRestriction TrivialModelSet conicalIndexToPoint).obj A),
          map_id_bool_false X]
        exact eId_whisker_comm _
      · have hA : ((homTestRestriction TrivialModelSet
            (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
            A).toEnrichedFunctor.map false true =
            eId TrivialModelSet
              (((homTestRestriction TrivialModelSet
                (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
                A).toEnrichedFunctor.obj false) := by
          change 𝟙 (𝟙_ TrivialModelSet) ≫ A.toEnrichedFunctor.map PUnit.unit PUnit.unit =
            eId TrivialModelSet (A.toEnrichedFunctor.obj PUnit.unit)
          rw [Category.id_comp]
          exact pt_map_self A
        rw [hA, ← eHomEquiv_transitionMap X]
        exact eId_comp_whisker_comm _ _
      · funext p; exact p.elim
      · rw [map_id_bool_true ((homTestRestriction TrivialModelSet conicalIndexToPoint).obj A),
          map_id_bool_true X]
        exact eId_whisker_comm _)

private def boolArrowLimAdj :
    homTestRestriction TrivialModelSet (conicalIndexToPoint (W := TrivialModelSet) (J := Bool)) ⊣
      boolArrowLimFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A X ↦
        { toFun := boolArrowLimToFun
          invFun := boolArrowLimInvFun
          left_inv := fun β ↦ ordinaryComponent_ext fun x ↦ by
            cases x
            · dsimp only [boolArrowLimToFun, boolArrowLimInvFun]
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
            · dsimp only [boolArrowLimToFun, boolArrowLimInvFun]
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
              have hnat := component_naturality β false true
              have hA : ((homTestRestriction TrivialModelSet
                  (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
                  A).toEnrichedFunctor.map false true =
                  eId TrivialModelSet
                    (((homTestRestriction TrivialModelSet
                      (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
                      A).toEnrichedFunctor.obj false) := by
                change 𝟙 (𝟙_ TrivialModelSet) ≫ A.toEnrichedFunctor.map PUnit.unit PUnit.unit =
                  eId TrivialModelSet (A.toEnrichedFunctor.obj PUnit.unit)
                rw [Category.id_comp]
                exact pt_map_self A
              rw [hA, ← eHomEquiv_transitionMap X, ← eHomEquiv_id,
                ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
                Category.id_comp] at hnat
              exact ((eHomEquiv TrivialModelSet).injective hnat).symm
          right_inv := fun γ ↦ ordinaryComponent_ext fun u ↦ by
            cases u
            dsimp only [boolArrowLimToFun, boolArrowLimInvFun]
            rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents] }
      homEquiv_naturality_left_symm := fun f g ↦ ordinaryComponent_ext fun x ↦ by
        cases x
        · rw [Equiv.coe_fn_symm_mk, Equiv.coe_fn_symm_mk]
          dsimp only [boolArrowLimInvFun]
          rw [component_homOfOrdinaryComponents, component_comp, component_comp,
            component_homTestRestriction_map, component_homOfOrdinaryComponents]
        · rw [Equiv.coe_fn_symm_mk, Equiv.coe_fn_symm_mk]
          dsimp only [boolArrowLimInvFun]
          rw [component_homOfOrdinaryComponents, component_comp, component_comp,
            component_homTestRestriction_map, component_homOfOrdinaryComponents, Category.assoc]
      homEquiv_naturality_right := fun f g ↦ ordinaryComponent_ext fun u ↦ by
        cases u
        rw [Equiv.coe_fn_mk, Equiv.coe_fn_mk]
        dsimp only [boolArrowLimToFun]
        rw [component_homOfOrdinaryComponents, component_comp (homOfOrdinaryComponents _ _),
          component_homOfOrdinaryComponents, component_comp]
        change component f false ≫ component g false =
          component f false ≫ component (conicalPointDiagramMap (W := TrivialModelSet)
            (component g false)) PUnit.unit
        rw [component_conicalPointDiagramMap] }

/-- Explicit conical limit right adjoint for `BoolArrowᵒᵖ` in `TrivialModelSet` (`X ↦ X(op true)`). -/
private def boolArrowOpLimFunctor :
    EnrichedFunctorCategory TrivialModelSet Boolᵒᵖ TrivialModelSet ⥤
      EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet :=
  evaluation (Opposite.op true) ⋙ conicalPointDiagramFunctor (W := TrivialModelSet)

private theorem map_id_boolOp_false
    (X : EnrichedFunctorCategory TrivialModelSet Boolᵒᵖ TrivialModelSet) :
    X.toEnrichedFunctor.map (Opposite.op false) (Opposite.op false) =
      eId TrivialModelSet (X.toEnrichedFunctor.obj (Opposite.op false)) := by
  have h := X.toEnrichedFunctor.map_id (Opposite.op false)
  change 𝟙 (𝟙_ TrivialModelSet) ≫
    X.toEnrichedFunctor.map (Opposite.op false) (Opposite.op false) = _ at h
  rwa [Category.id_comp] at h

private theorem map_id_boolOp_true
    (X : EnrichedFunctorCategory TrivialModelSet Boolᵒᵖ TrivialModelSet) :
    X.toEnrichedFunctor.map (Opposite.op true) (Opposite.op true) =
      eId TrivialModelSet (X.toEnrichedFunctor.obj (Opposite.op true)) := by
  have h := X.toEnrichedFunctor.map_id (Opposite.op true)
  change 𝟙 (𝟙_ TrivialModelSet) ≫
    X.toEnrichedFunctor.map (Opposite.op true) (Opposite.op true) = _ at h
  rwa [Category.id_comp] at h

private def transitionMapOp
    (X : EnrichedFunctorCategory TrivialModelSet Boolᵒᵖ TrivialModelSet) :
    X.toEnrichedFunctor.obj (Opposite.op true) ⟶ X.toEnrichedFunctor.obj (Opposite.op false) :=
  (eHomEquiv TrivialModelSet).symm
    (X.toEnrichedFunctor.map (Opposite.op true) (Opposite.op false))

private theorem eHomEquiv_transitionMapOp
    (X : EnrichedFunctorCategory TrivialModelSet Boolᵒᵖ TrivialModelSet) :
    eHomEquiv TrivialModelSet (transitionMapOp X) =
      X.toEnrichedFunctor.map (Opposite.op true) (Opposite.op false) :=
  (eHomEquiv TrivialModelSet).apply_symm_apply _

private def boolArrowOpLimToFun
    {A : EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet}
    {X : EnrichedFunctorCategory TrivialModelSet Boolᵒᵖ TrivialModelSet}
    (β : (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Boolᵒᵖ))).obj A ⟶ X) :
    A ⟶ boolArrowOpLimFunctor.obj X :=
  homOfOrdinaryComponents (fun _ ↦ component β (Opposite.op true)) (fun x y ↦ by
    cases x; cases y
    rw [pt_map_self A, pt_map_self (boolArrowOpLimFunctor.obj X)]
    exact eId_whisker_comm _)

private def boolArrowOpLimInvFun
    {A : EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet}
    {X : EnrichedFunctorCategory TrivialModelSet Boolᵒᵖ TrivialModelSet}
    (γ : A ⟶ boolArrowOpLimFunctor.obj X) :
    (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Boolᵒᵖ))).obj A ⟶ X :=
  homOfOrdinaryComponents
    (fun x ↦ match x with
      | Opposite.op true => component γ PUnit.unit
      | Opposite.op false => component γ PUnit.unit ≫ transitionMapOp X)
    (fun x y ↦ by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      cases x <;> cases y
      · rw [map_id_boolOp_false ((homTestRestriction TrivialModelSet conicalIndexToPoint).obj A),
          map_id_boolOp_false X]
        exact eId_whisker_comm _
      · funext p; exact p.elim
      · have hA : ((homTestRestriction TrivialModelSet
            (conicalIndexToPoint (W := TrivialModelSet) (J := Boolᵒᵖ))).obj
            A).toEnrichedFunctor.map (Opposite.op true) (Opposite.op false) =
            eId TrivialModelSet
              (((homTestRestriction TrivialModelSet
                (conicalIndexToPoint (W := TrivialModelSet) (J := Boolᵒᵖ))).obj
                A).toEnrichedFunctor.obj (Opposite.op true)) := by
          change 𝟙 (𝟙_ TrivialModelSet) ≫ A.toEnrichedFunctor.map PUnit.unit PUnit.unit =
            eId TrivialModelSet (A.toEnrichedFunctor.obj PUnit.unit)
          rw [Category.id_comp]
          exact pt_map_self A
        rw [hA, ← eHomEquiv_transitionMapOp X]
        exact eId_comp_whisker_comm _ _
      · rw [map_id_boolOp_true ((homTestRestriction TrivialModelSet conicalIndexToPoint).obj A),
          map_id_boolOp_true X]
        exact eId_whisker_comm _)

private def boolArrowOpLimAdj :
    homTestRestriction TrivialModelSet (conicalIndexToPoint (W := TrivialModelSet) (J := Boolᵒᵖ)) ⊣
      boolArrowOpLimFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A X ↦
        { toFun := boolArrowOpLimToFun
          invFun := boolArrowOpLimInvFun
          left_inv := fun β ↦ ordinaryComponent_ext fun x ↦ by
            rcases x with ⟨x⟩
            cases x
            · dsimp only [boolArrowOpLimToFun, boolArrowOpLimInvFun]
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
              have hnat := component_naturality β (Opposite.op true) (Opposite.op false)
              have hA : ((homTestRestriction TrivialModelSet
                  (conicalIndexToPoint (W := TrivialModelSet) (J := Boolᵒᵖ))).obj
                  A).toEnrichedFunctor.map (Opposite.op true) (Opposite.op false) =
                  eId TrivialModelSet
                    (((homTestRestriction TrivialModelSet
                      (conicalIndexToPoint (W := TrivialModelSet) (J := Boolᵒᵖ))).obj
                      A).toEnrichedFunctor.obj (Opposite.op true)) := by
                change 𝟙 (𝟙_ TrivialModelSet) ≫ A.toEnrichedFunctor.map PUnit.unit PUnit.unit =
                  eId TrivialModelSet (A.toEnrichedFunctor.obj PUnit.unit)
                rw [Category.id_comp]
                exact pt_map_self A
              rw [hA, ← eHomEquiv_transitionMapOp X, ← eHomEquiv_id,
                ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
                Category.id_comp] at hnat
              exact ((eHomEquiv TrivialModelSet).injective hnat).symm
            · dsimp only [boolArrowOpLimToFun, boolArrowOpLimInvFun]
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
          right_inv := fun γ ↦ ordinaryComponent_ext fun u ↦ by
            cases u
            dsimp only [boolArrowOpLimToFun, boolArrowOpLimInvFun]
            rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents] }
      homEquiv_naturality_left_symm := fun f g ↦ ordinaryComponent_ext fun x ↦ by
        rcases x with ⟨x⟩
        cases x
        · rw [Equiv.coe_fn_symm_mk, Equiv.coe_fn_symm_mk]
          dsimp only [boolArrowOpLimInvFun]
          rw [component_homOfOrdinaryComponents, component_comp, component_comp,
            component_homTestRestriction_map, component_homOfOrdinaryComponents, Category.assoc]
        · rw [Equiv.coe_fn_symm_mk, Equiv.coe_fn_symm_mk]
          dsimp only [boolArrowOpLimInvFun]
          rw [component_homOfOrdinaryComponents, component_comp, component_comp,
            component_homTestRestriction_map, component_homOfOrdinaryComponents]
      homEquiv_naturality_right := fun f g ↦ ordinaryComponent_ext fun u ↦ by
        cases u
        rw [Equiv.coe_fn_mk, Equiv.coe_fn_mk]
        dsimp only [boolArrowOpLimToFun]
        rw [component_homOfOrdinaryComponents, component_comp (homOfOrdinaryComponents _ _),
          component_homOfOrdinaryComponents, component_comp]
        change component f (Opposite.op true) ≫ component g (Opposite.op true) =
          component f (Opposite.op true) ≫ component (conicalPointDiagramMap (W := TrivialModelSet)
            (component g (Opposite.op true))) PUnit.unit
        rw [component_conicalPointDiagramMap] }

/-- Positive cone `(id, Bool.not)` over the moving `Bool.not` arrow in `EndBool`. -/
private def endBoolNotConePos :
    conicalConstantDiagram (W := TrivialModelSet) (J := Bool) EndBool.vertex ⟶
      endBoolArrowDiagram Bool.not :=
  homOfOrdinaryComponents (fun x ↦ match x with | false => id | true => Bool.not)
    (fun x y ↦ by cases x <;> cases y <;> first | rfl | (funext p; exact p.elim))

/-- Compatible constant cone `(const false, const true)` over the moving `Bool.not` arrow. -/
private def endBoolNotConeNeg :
    conicalConstantDiagram (W := TrivialModelSet) (J := Bool) EndBool.vertex ⟶
      endBoolArrowDiagram Bool.not :=
  homOfOrdinaryComponents
    (fun x ↦ match x with | false => fun _ ↦ false | true => fun _ ↦ true)
    (fun x y ↦ by cases x <;> cases y <;> first | rfl | (funext p; exact p.elim))

/-- Positive cocone `(Bool.not, id)` under the moving `Bool.not` arrow in `EndBool`. -/
private def endBoolNotCoconePos :
    endBoolArrowDiagram Bool.not ⟶
      conicalConstantDiagram (W := TrivialModelSet) (J := Bool) EndBool.vertex :=
  homOfOrdinaryComponents (fun x ↦ match x with | false => Bool.not | true => id)
    (fun x y ↦ by cases x <;> cases y <;> first | rfl | (funext p; exact p.elim))

/-- Compatible constant cocone `(const false, const false)` under the moving `Bool.not` arrow. -/
private def endBoolNotCoconeNeg :
    endBoolArrowDiagram Bool.not ⟶
      conicalConstantDiagram (W := TrivialModelSet) (J := Bool) EndBool.vertex :=
  homOfOrdinaryComponents (fun _ ↦ fun _ ↦ false)
    (fun x y ↦ by cases x <;> cases y <;> rfl)

/-- **Positive conical homotopy limit witness in `EndBool`**:
Cone `(id, Bool.not)` exhibits `EndBool.vertex` as a conical homotopy limit of the moving
`Bool.not` arrow diagram. -/
theorem endBool_not_limit_pos :
    letI : (homTestRestriction TrivialModelSet
        (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).IsLeftAdjoint :=
      boolArrowLimAdj.isLeftAdjoint
    IsRepresentedConicalHomotopyLimit endBoolNotConePos := by
  let : (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).IsLeftAdjoint :=
    boolArrowLimAdj.isLeftAdjoint
  rw [isRepresentedConicalHomotopyLimit_iff_isIso_of_adj boolArrowLimAdj trivial_weq_eq_iso]
  intro a
  cases a
  have : ∀ u : PUnit.{1}, IsIso
      (component (boolArrowLimAdj.homEquiv _ _
        (representedHomKanTransformation EndBool.vertex endBoolNotConePos)) u) := by
    intro u
    cases u
    dsimp only [boolArrowLimAdj]
    rw [Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
    dsimp only [boolArrowLimToFun]
    rw [component_homOfOrdinaryComponents, representedConicalCone_leg]
    have hleg : component endBoolNotConePos false = 𝟙 EndBool.vertex :=
      component_homOfOrdinaryComponents _ _ false
    rw [hleg, eHomWhiskerLeft_id]
    infer_instance
  exact isIso_of_components _

/-- **Negative conical homotopy limit witness in `EndBool`**:
Compatible constant cone `(const false, const true)` fails `IsRepresentedConicalHomotopyLimit`
across all replacements. -/
theorem endBool_not_limit_neg :
    letI : (homTestRestriction TrivialModelSet
        (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).IsLeftAdjoint :=
      boolArrowLimAdj.isLeftAdjoint
    ¬ IsRepresentedConicalHomotopyLimit endBoolNotConeNeg := by
  let : (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).IsLeftAdjoint :=
    boolArrowLimAdj.isLeftAdjoint
  rw [isRepresentedConicalHomotopyLimit_iff_isIso_of_adj boolArrowLimAdj trivial_weq_eq_iso]
  intro hAll
  have hIso := hAll EndBool.vertex
  have hPt : IsIso
      (component (boolArrowLimAdj.homEquiv _ _
        (representedHomKanTransformation EndBool.vertex endBoolNotConeNeg)) PUnit.unit) := by
    rw [← evaluation_map]
    exact (evaluation PUnit.unit).map_isIso _
  dsimp only [boolArrowLimAdj] at hPt
  rw [Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk] at hPt
  dsimp only [boolArrowLimToFun] at hPt
  rw [component_homOfOrdinaryComponents, representedConicalCone_leg] at hPt
  have hleg : component endBoolNotConeNeg false = (fun _ ↦ false : EndBool.vertex ⟶ EndBool.vertex) :=
    component_homOfOrdinaryComponents _ _ false
  rw [hleg, isIso_trivialModelSet_iff] at hPt
  obtain ⟨f, hf⟩ := hPt.2 id
  change eHomWhiskerLeft TrivialModelSet EndBool.vertex
    (fun _ ↦ false : EndBool.vertex ⟶ EndBool.vertex) f = id at hf
  rw [endBool_eHomWhiskerLeft] at hf
  exact Bool.false_ne_true (congrFun hf true)

/-- **Positive dual conical homotopy colimit witness in `EndBool`**:
Cocone `(Bool.not, id)` exhibits `EndBool.vertex` as a conical homotopy colimit of the moving
`Bool.not` arrow diagram. -/
theorem endBool_not_colimit_pos :
    letI : (homTestRestriction TrivialModelSet
        (conicalIndexToPoint (W := TrivialModelSet) (J := Boolᵒᵖ))).IsLeftAdjoint :=
      boolArrowOpLimAdj.isLeftAdjoint
    IsRepresentedConicalHomotopyColimit endBoolNotCoconePos := by
  let : (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Boolᵒᵖ))).IsLeftAdjoint :=
    boolArrowOpLimAdj.isLeftAdjoint
  rw [isRepresentedConicalHomotopyColimit_iff_isIso_of_adj boolArrowOpLimFunctor
    boolArrowOpLimAdj inferInstance trivial_weq_eq_iso]
  intro a
  cases a
  have : ∀ u : PUnit.{1}, IsIso
      (component (boolArrowOpLimAdj.homEquiv _ _
        (representedHomKanTransformation (Opposite.op EndBool.vertex)
          (oppositeConicalCocone endBoolNotCoconePos))) u) := by
    intro u
    cases u
    dsimp only [boolArrowOpLimAdj]
    rw [Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
    dsimp only [boolArrowOpLimToFun]
    rw [component_homOfOrdinaryComponents, representedConicalCocone_leg]
    have hleg : component endBoolNotCoconePos true = 𝟙 EndBool.vertex :=
      component_homOfOrdinaryComponents _ _ true
    rw [hleg, eHomWhiskerRight_id]
    infer_instance
  exact isIso_of_components _

/-- **Negative dual conical homotopy colimit witness in `EndBool`**:
Compatible constant cocone `(const false, const false)` fails `IsRepresentedConicalHomotopyColimit`
across all replacements. -/
theorem endBool_not_colimit_neg :
    letI : (homTestRestriction TrivialModelSet
        (conicalIndexToPoint (W := TrivialModelSet) (J := Boolᵒᵖ))).IsLeftAdjoint :=
      boolArrowOpLimAdj.isLeftAdjoint
    ¬ IsRepresentedConicalHomotopyColimit endBoolNotCoconeNeg := by
  let : (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Boolᵒᵖ))).IsLeftAdjoint :=
    boolArrowOpLimAdj.isLeftAdjoint
  rw [isRepresentedConicalHomotopyColimit_iff_isIso_of_adj boolArrowOpLimFunctor
    boolArrowOpLimAdj inferInstance trivial_weq_eq_iso]
  intro hAll
  have hIso := hAll EndBool.vertex
  have hPt : IsIso
      (component (boolArrowOpLimAdj.homEquiv _ _
        (representedHomKanTransformation (Opposite.op EndBool.vertex)
          (oppositeConicalCocone endBoolNotCoconeNeg))) PUnit.unit) := by
    rw [← evaluation_map]
    exact (evaluation PUnit.unit).map_isIso _
  dsimp only [boolArrowOpLimAdj] at hPt
  rw [Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk] at hPt
  dsimp only [boolArrowOpLimToFun] at hPt
  rw [component_homOfOrdinaryComponents, representedConicalCocone_leg] at hPt
  have hleg : component endBoolNotCoconeNeg true = (fun _ ↦ false : EndBool.vertex ⟶ EndBool.vertex) :=
    component_homOfOrdinaryComponents _ _ true
  rw [hleg, isIso_trivialModelSet_iff] at hPt
  have hEq : (id : Bool → Bool) = (fun _ ↦ false) := hPt.1 (by
    change eHomWhiskerRight TrivialModelSet (fun _ ↦ false : EndBool.vertex ⟶ EndBool.vertex)
        EndBool.vertex (id : EndBool.vertex ⟶ EndBool.vertex) =
      eHomWhiskerRight TrivialModelSet (fun _ ↦ false : EndBool.vertex ⟶ EndBool.vertex)
        EndBool.vertex (fun _ ↦ false : EndBool.vertex ⟶ EndBool.vertex)
    rw [endBool_eHomWhiskerRight, endBool_eHomWhiskerRight]
    rfl)
  exact Bool.false_ne_true (congrFun hEq true).symm

/-! ### 4. Parallel pair `(id, Bool.not)` in `EndBool`: loss-of-uniqueness negative witness -/

private def parHom (x y : WalkingParallelPair) : TrivialModelSet :=
  match x, y with
  | .zero, .zero => 𝟙_ TrivialModelSet
  | .one, .one => 𝟙_ TrivialModelSet
  | .zero, .one => TrivialModelSet.of Bool
  | .one, .zero => TrivialModelSet.of PEmpty

local instance instEnrichedCategoryParallelPair :
    EnrichedCategory TrivialModelSet WalkingParallelPair where
  Hom := parHom
  id x := match x with
    | .zero => 𝟙 (𝟙_ TrivialModelSet)
    | .one => 𝟙 (𝟙_ TrivialModelSet)
  comp x y z := match x, y, z with
    | .zero, .zero, .zero => (λ_ (𝟙_ TrivialModelSet)).hom
    | .one, .one, .one => (λ_ (𝟙_ TrivialModelSet)).hom
    | .zero, .zero, .one => fun p ↦ p.2
    | .zero, .one, .one => fun p ↦ p.1
    | .zero, .one, .zero => fun p ↦ p.2.elim
    | .one, .zero, .zero => fun p ↦ p.1.elim
    | .one, .zero, .one => fun p ↦ p.1.elim
    | .one, .one, .zero => fun p ↦ p.2.elim
  id_comp x y := by
    cases x <;> cases y <;> first | rfl | (funext p; exact p.elim)
  comp_id x y := by
    cases x <;> cases y <;> first | rfl | (funext p; exact p.elim)
  assoc w x y z := by
    cases w <;> cases x <;> cases y <;> cases z <;> first
      | rfl
      | (funext p; exact p.1.elim)
      | (funext p; exact p.2.1.elim)
      | (funext p; exact p.2.2.elim)

/-- The moving parallel pair `(id, Bool.not)` in the non-model category `EndBool`. -/
private def flipParallelDiagram :
    EnrichedFunctorCategory TrivialModelSet WalkingParallelPair EndBool :=
  EnrichedFunctorCategory.of
    { obj := fun _ ↦ EndBool.vertex
      map := fun x y ↦ match x, y with
        | .zero, .zero => fun _ ↦ id
        | .one, .one => fun _ ↦ id
        | .zero, .one => fun (b : Bool) ↦ if b then Bool.not else id
        | .one, .zero => fun p ↦ p.elim
      map_id := fun x ↦ by cases x <;> rfl
      map_comp := fun x y z ↦ by
        cases x <;> cases y <;> cases z <;> first
          | rfl
          | (funext p; exact p.1.elim)
          | (funext p; exact p.2.elim) }

private def parBoolPt (b : Bool) : 𝟙_ TrivialModelSet ⟶ TrivialModelSet.of Bool :=
  fun _ ↦ b

/-- No enriched cone over `(id, Bool.not)` exists in `EndBool`, because `Bool.not` has no fixed
point (`Yonoha`, Hub `#3735#issuecomment-7974672254`). -/
theorem no_flipParallel_cone :
    IsEmpty (conicalConstantDiagram (W := TrivialModelSet) (J := WalkingParallelPair)
      EndBool.vertex ⟶ flipParallelDiagram) := by
  refine ⟨fun θ ↦ ?_⟩
  have hEdge (b : Bool) :
      component θ .one =
        component θ .zero ≫ (if b then Bool.not else id : EndBool.vertex ⟶ EndBool.vertex) := by
    apply (eHomEquiv TrivialModelSet).injective
    have hnat := congrArg (parBoolPt b ≫ ·) (component_naturality θ .zero .one)
    have hL : parBoolPt b ≫ (conicalConstantDiagram (W := TrivialModelSet)
        (J := WalkingParallelPair) EndBool.vertex).toEnrichedFunctor.map .zero .one =
        eHomEquiv TrivialModelSet (𝟙 EndBool.vertex) := rfl
    have hR : parBoolPt b ≫ flipParallelDiagram.toEnrichedFunctor.map .zero .one =
        eHomEquiv TrivialModelSet (if b then Bool.not else id : EndBool.vertex ⟶ EndBool.vertex) :=
      rfl
    rw [← Category.assoc, hL, ← Category.assoc, hR,
      ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
      Category.id_comp] at hnat
    exact hnat
  have hF := congrFun (hEdge false) false
  have hT := congrFun (hEdge true) false
  have hEq : component θ .zero false = !(component θ .zero false) := hF.symm.trans hT
  generalize component θ .zero false = b at hEq
  cases b <;> contradiction

/-- A compatible cocone under `(id, Bool.not)` DOES exist in `EndBool` (constant `false`). -/
private def constFlipParallelCocone :
    flipParallelDiagram ⟶
      conicalConstantDiagram (W := TrivialModelSet) (J := WalkingParallelPair) EndBool.vertex :=
  homOfOrdinaryComponents (fun _ ↦ fun _ ↦ false) (fun x y ↦ by
    cases x <;> cases y <;> rfl)

private theorem map_id_parOp_zero
    (X : EnrichedFunctorCategory TrivialModelSet WalkingParallelPairᵒᵖ TrivialModelSet) :
    X.toEnrichedFunctor.map (Opposite.op .zero) (Opposite.op .zero) =
      eId TrivialModelSet (X.toEnrichedFunctor.obj (Opposite.op .zero)) := by
  have h := X.toEnrichedFunctor.map_id (Opposite.op .zero)
  change 𝟙 (𝟙_ TrivialModelSet) ≫
    X.toEnrichedFunctor.map (Opposite.op .zero) (Opposite.op .zero) = _ at h
  rwa [Category.id_comp] at h

private theorem map_id_parOp_one
    (X : EnrichedFunctorCategory TrivialModelSet WalkingParallelPairᵒᵖ TrivialModelSet) :
    X.toEnrichedFunctor.map (Opposite.op .one) (Opposite.op .one) =
      eId TrivialModelSet (X.toEnrichedFunctor.obj (Opposite.op .one)) := by
  have h := X.toEnrichedFunctor.map_id (Opposite.op .one)
  change 𝟙 (𝟙_ TrivialModelSet) ≫
    X.toEnrichedFunctor.map (Opposite.op .one) (Opposite.op .one) = _ at h
  rwa [Category.id_comp] at h

private def parOpEdge
    (X : EnrichedFunctorCategory TrivialModelSet WalkingParallelPairᵒᵖ TrivialModelSet) (b : Bool) :
    X.toEnrichedFunctor.obj (Opposite.op .one) ⟶ X.toEnrichedFunctor.obj (Opposite.op .zero) :=
  (eHomEquiv TrivialModelSet).symm
    (parBoolPt b ≫ X.toEnrichedFunctor.map (Opposite.op .one) (Opposite.op .zero))

private theorem eHomEquiv_parOpEdge
    (X : EnrichedFunctorCategory TrivialModelSet WalkingParallelPairᵒᵖ TrivialModelSet) (b : Bool) :
    eHomEquiv TrivialModelSet (parOpEdge X b) =
      parBoolPt b ≫ X.toEnrichedFunctor.map (Opposite.op .one) (Opposite.op .zero) :=
  (eHomEquiv TrivialModelSet).apply_symm_apply _

private theorem bool_hom_ext {Z : TrivialModelSet} {f g : TrivialModelSet.of Bool ⟶ Z}
    (h0 : parBoolPt false ≫ f = parBoolPt false ≫ g)
    (h1 : parBoolPt true ≫ f = parBoolPt true ≫ g) : f = g := by
  funext b
  cases b
  · exact congrFun h0 PUnit.unit
  · exact congrFun h1 PUnit.unit

/-- Equalizer object for a `TrivialModelSet`-diagram over `WalkingParallelPairᵒᵖ`. -/
private def parOpEqObj
    (X : EnrichedFunctorCategory TrivialModelSet WalkingParallelPairᵒᵖ TrivialModelSet) :
    TrivialModelSet :=
  TrivialModelSet.of
    { a : (X.toEnrichedFunctor.obj (Opposite.op .one)).carrier //
      parOpEdge X false a = parOpEdge X true a }

private def parOpEqProj
    (X : EnrichedFunctorCategory TrivialModelSet WalkingParallelPairᵒᵖ TrivialModelSet) :
    parOpEqObj X ⟶ X.toEnrichedFunctor.obj (Opposite.op .one) :=
  fun a ↦ a.1

private theorem parOpEq_naturality
    {X Y : EnrichedFunctorCategory TrivialModelSet WalkingParallelPairᵒᵖ TrivialModelSet}
    (α : X ⟶ Y) (b : Bool) :
    parOpEdge X b ≫ component α (Opposite.op .zero) =
      component α (Opposite.op .one) ≫ parOpEdge Y b := by
  apply (eHomEquiv TrivialModelSet).injective
  rw [eHomEquiv_comp_eHomWhiskerLeft, eHomEquiv_comp_eHomWhiskerRight,
    eHomEquiv_parOpEdge, eHomEquiv_parOpEdge, Category.assoc, Category.assoc]
  exact congrArg (parBoolPt b ≫ ·) (component_naturality α (Opposite.op .one) (Opposite.op .zero))

/-- Explicit conical limit right adjoint for `WalkingParallelPairᵒᵖ` in `TrivialModelSet`
(computing the equalizer of the two parallel arrows). -/
private def parOpLimFunctor :
    EnrichedFunctorCategory TrivialModelSet WalkingParallelPairᵒᵖ TrivialModelSet ⥤
      EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet where
  obj X := conicalPointDiagram (W := TrivialModelSet) (parOpEqObj X)
  map {X Y} α := conicalPointDiagramMap (W := TrivialModelSet)
    (fun a ↦ (⟨component α (Opposite.op .one) a.1, by
      have h0 := congrFun (parOpEq_naturality α false) a.1
      have h1 := congrFun (parOpEq_naturality α true) a.1
      exact h0.symm.trans ((congrArg (component α (Opposite.op .zero)) a.2).trans h1)⟩ :
      (parOpEqObj Y).carrier))
  map_id X := ordinaryComponent_ext fun u ↦ by
    funext a
    apply Subtype.ext
    rw [component_conicalPointDiagramMap]
    dsimp only
    rw [component_id, component_id]
    rfl
  map_comp α β := ordinaryComponent_ext fun u ↦ by
    funext a
    apply Subtype.ext
    rw [component_conicalPointDiagramMap]
    dsimp only
    rw [component_comp (conicalPointDiagramMap _), component_conicalPointDiagramMap,
      component_conicalPointDiagramMap, component_comp]
    rfl

private theorem parOp_const_map_eq
    (A : EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet) (b : Bool) :
    parBoolPt b ≫ ((homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := WalkingParallelPairᵒᵖ))).obj
      A).toEnrichedFunctor.map (Opposite.op .one) (Opposite.op .zero) =
      eId TrivialModelSet (A.toEnrichedFunctor.obj PUnit.unit) := by
  have hFrom : parBoolPt b ≫
      CartesianMonoidalCategory.isTerminalTensorUnit.from (TrivialModelSet.of Bool) =
      𝟙 (𝟙_ TrivialModelSet) :=
    CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  calc parBoolPt b ≫
      (CartesianMonoidalCategory.isTerminalTensorUnit.from (TrivialModelSet.of Bool) ≫
        A.toEnrichedFunctor.map PUnit.unit PUnit.unit)
      = (parBoolPt b ≫
          CartesianMonoidalCategory.isTerminalTensorUnit.from (TrivialModelSet.of Bool)) ≫
          A.toEnrichedFunctor.map PUnit.unit PUnit.unit := (Category.assoc _ _ _).symm
    _ = 𝟙 (𝟙_ TrivialModelSet) ≫ A.toEnrichedFunctor.map PUnit.unit PUnit.unit := by rw [hFrom]
    _ = A.toEnrichedFunctor.map PUnit.unit PUnit.unit := Category.id_comp _
    _ = eId TrivialModelSet (A.toEnrichedFunctor.obj PUnit.unit) := pt_map_self A

private theorem parOp_cone_zero_eq
    {A : EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet}
    {X : EnrichedFunctorCategory TrivialModelSet WalkingParallelPairᵒᵖ TrivialModelSet}
    (β : (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := WalkingParallelPairᵒᵖ))).obj A ⟶ X)
    (b : Bool) :
    component β (Opposite.op .zero) = component β (Opposite.op .one) ≫ parOpEdge X b := by
  apply (eHomEquiv TrivialModelSet).injective
  have hnat := congrArg (parBoolPt b ≫ ·)
    (component_naturality β (Opposite.op .one) (Opposite.op .zero))
  rw [← Category.assoc, parOp_const_map_eq A b, ← Category.assoc,
    ← eHomEquiv_parOpEdge X b] at hnat
  change eId TrivialModelSet (A.toEnrichedFunctor.obj PUnit.unit) ≫
      eHomWhiskerLeft TrivialModelSet (A.toEnrichedFunctor.obj PUnit.unit)
        (component β (Opposite.op .zero)) =
    eHomEquiv TrivialModelSet (parOpEdge X b) ≫
      eHomWhiskerRight TrivialModelSet (component β (Opposite.op .one))
        (X.toEnrichedFunctor.obj (Opposite.op .zero)) at hnat
  rw [← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
    Category.id_comp] at hnat
  exact hnat

private def parOpLimToFun
    {A : EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet}
    {X : EnrichedFunctorCategory TrivialModelSet WalkingParallelPairᵒᵖ TrivialModelSet}
    (β : (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := WalkingParallelPairᵒᵖ))).obj A ⟶ X) :
    A ⟶ parOpLimFunctor.obj X :=
  homOfOrdinaryComponents
    (fun _ a ↦ (⟨component β (Opposite.op .one) a,
      (congrFun (parOp_cone_zero_eq β false) a).symm.trans
        (congrFun (parOp_cone_zero_eq β true) a)⟩ : (parOpEqObj X).carrier))
    (fun x y ↦ by
      cases x; cases y
      rw [pt_map_self A, pt_map_self (parOpLimFunctor.obj X)]
      exact eId_whisker_comm _)

private def parOpLimInvFun
    {A : EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet}
    {X : EnrichedFunctorCategory TrivialModelSet WalkingParallelPairᵒᵖ TrivialModelSet}
    (γ : A ⟶ parOpLimFunctor.obj X) :
    (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := WalkingParallelPairᵒᵖ))).obj A ⟶ X :=
  homOfOrdinaryComponents
    (fun x ↦ match x with
      | Opposite.op .one => component γ PUnit.unit ≫ parOpEqProj X
      | Opposite.op .zero => component γ PUnit.unit ≫ parOpEqProj X ≫ parOpEdge X false)
    (fun x y ↦ by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      cases x <;> cases y
      · rw [map_id_parOp_zero ((homTestRestriction TrivialModelSet conicalIndexToPoint).obj A),
          map_id_parOp_zero X]
        exact eId_whisker_comm _
      · funext p; exact p.elim
      · apply bool_hom_ext
        · rw [← Category.assoc, parOp_const_map_eq A false]
          change eId TrivialModelSet (A.toEnrichedFunctor.obj PUnit.unit) ≫
              eHomWhiskerLeft TrivialModelSet (A.toEnrichedFunctor.obj PUnit.unit)
                ((component γ PUnit.unit ≫ parOpEqProj X) ≫ parOpEdge X false) =
            (parBoolPt false ≫ X.toEnrichedFunctor.map (Opposite.op .one) (Opposite.op .zero)) ≫
              eHomWhiskerRight TrivialModelSet (component γ PUnit.unit ≫ parOpEqProj X)
                (X.toEnrichedFunctor.obj (Opposite.op .zero))
          rw [← eHomEquiv_parOpEdge X false]
          exact eId_comp_whisker_comm
            (component γ PUnit.unit ≫ parOpEqProj X) (parOpEdge X false)
        · rw [← Category.assoc, parOp_const_map_eq A true]
          change eId TrivialModelSet (A.toEnrichedFunctor.obj PUnit.unit) ≫
              eHomWhiskerLeft TrivialModelSet (A.toEnrichedFunctor.obj PUnit.unit)
                ((component γ PUnit.unit ≫ parOpEqProj X) ≫ parOpEdge X false) =
            (parBoolPt true ≫ X.toEnrichedFunctor.map (Opposite.op .one) (Opposite.op .zero)) ≫
              eHomWhiskerRight TrivialModelSet (component γ PUnit.unit ≫ parOpEqProj X)
                (X.toEnrichedFunctor.obj (Opposite.op .zero))
          rw [← eHomEquiv_parOpEdge X true]
          have hEq : (component γ PUnit.unit ≫ parOpEqProj X) ≫ parOpEdge X false =
              (component γ PUnit.unit ≫ parOpEqProj X) ≫ parOpEdge X true :=
            funext fun a ↦ (component γ PUnit.unit a).2
          rw [hEq]
          exact eId_comp_whisker_comm
            (component γ PUnit.unit ≫ parOpEqProj X) (parOpEdge X true)
      · rw [map_id_parOp_one ((homTestRestriction TrivialModelSet conicalIndexToPoint).obj A),
          map_id_parOp_one X]
        exact eId_whisker_comm _)

private def parOpLimAdj :
    homTestRestriction TrivialModelSet
        (conicalIndexToPoint (W := TrivialModelSet) (J := WalkingParallelPairᵒᵖ)) ⊣
      parOpLimFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A X ↦
        { toFun := parOpLimToFun
          invFun := parOpLimInvFun
          left_inv := fun β ↦ ordinaryComponent_ext fun x ↦ by
            rcases x with ⟨x⟩
            cases x
            · dsimp only [parOpLimToFun, parOpLimInvFun]
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
              exact (parOp_cone_zero_eq β false).symm
            · dsimp only [parOpLimToFun, parOpLimInvFun]
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
              rfl
          right_inv := fun γ ↦ ordinaryComponent_ext fun u ↦ by
            cases u
            dsimp only [parOpLimToFun, parOpLimInvFun]
            funext a
            apply Subtype.ext
            rw [component_homOfOrdinaryComponents]
            dsimp only
            rw [component_homOfOrdinaryComponents]
            rfl }
      homEquiv_naturality_left_symm := fun f g ↦ ordinaryComponent_ext fun x ↦ by
        rcases x with ⟨x⟩
        cases x
        · rw [Equiv.coe_fn_symm_mk, Equiv.coe_fn_symm_mk]
          dsimp only [parOpLimInvFun]
          rw [component_homOfOrdinaryComponents, component_comp, component_comp,
            component_homTestRestriction_map, component_homOfOrdinaryComponents]
          rfl
        · rw [Equiv.coe_fn_symm_mk, Equiv.coe_fn_symm_mk]
          dsimp only [parOpLimInvFun]
          rw [component_homOfOrdinaryComponents, component_comp, component_comp,
            component_homTestRestriction_map, component_homOfOrdinaryComponents]
          rfl
      homEquiv_naturality_right := fun f g ↦ ordinaryComponent_ext fun u ↦ by
        cases u
        rw [Equiv.coe_fn_mk, Equiv.coe_fn_mk]
        dsimp only [parOpLimToFun, parOpLimFunctor]
        funext a
        apply Subtype.ext
        rw [component_homOfOrdinaryComponents]
        dsimp only
        rw [component_comp (homOfOrdinaryComponents _ _), component_homOfOrdinaryComponents,
          component_conicalPointDiagramMap]
        exact congrFun (component_comp f g (Opposite.op .one)) a }

/-- **Loss-of-uniqueness negative witness (HTT Remark A.3.3.13 conical colimit clause)**:
Every cocone `θ` under the parallel pair `(id, Bool.not)` in `EndBool` has constant leg at `.one`,
so precomposition maps both `id` and `fun _ ↦ component θ .one false` to the same compatible
family; hence NO cocone exhibits a conical homotopy colimit of `(id, Bool.not)` in `EndBool`
(adapted from `Yonoha`, Hub `#3735#issuecomment-7974672254`). -/
theorem forall_flipParallel_cocone_not_colimit
    (θ : flipParallelDiagram ⟶
      conicalConstantDiagram (W := TrivialModelSet) (J := WalkingParallelPair) EndBool.vertex) :
    letI : (homTestRestriction TrivialModelSet
        (conicalIndexToPoint (W := TrivialModelSet) (J := WalkingParallelPairᵒᵖ))).IsLeftAdjoint :=
      parOpLimAdj.isLeftAdjoint
    ¬ IsRepresentedConicalHomotopyColimit θ := by
  let : (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := WalkingParallelPairᵒᵖ))).IsLeftAdjoint :=
    parOpLimAdj.isLeftAdjoint
  rw [isRepresentedConicalHomotopyColimit_iff_isIso_of_adj parOpLimFunctor parOpLimAdj
    inferInstance trivial_weq_eq_iso]
  intro hAll
  have hIso := hAll EndBool.vertex
  have hPt : IsIso
      (component (parOpLimAdj.homEquiv _ _
        (representedHomKanTransformation (Opposite.op EndBool.vertex) (oppositeConicalCocone θ)))
        PUnit.unit) := by
    rw [← evaluation_map]
    exact (evaluation PUnit.unit).map_isIso _
  have hInj := ((isIso_trivialModelSet_iff _).1 hPt).1
  have hEdge (b : Bool) :
      (if b then Bool.not else id : EndBool.vertex ⟶ EndBool.vertex) ≫ component θ .one =
        component θ .zero := by
    apply (eHomEquiv TrivialModelSet).injective
    have hnat := congrArg (parBoolPt b ≫ ·) (component_naturality θ .zero .one)
    have hL : parBoolPt b ≫ flipParallelDiagram.toEnrichedFunctor.map .zero .one =
        eHomEquiv TrivialModelSet (if b then Bool.not else id : EndBool.vertex ⟶ EndBool.vertex) :=
      rfl
    have hR : parBoolPt b ≫ (conicalConstantDiagram (W := TrivialModelSet)
        (J := WalkingParallelPair) EndBool.vertex).toEnrichedFunctor.map .zero .one =
        eHomEquiv TrivialModelSet (𝟙 EndBool.vertex) := rfl
    rw [← Category.assoc, hL, ← Category.assoc, hR,
      ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
      Category.comp_id] at hnat
    exact hnat
  have hConst : ∀ b : Bool, component θ .one b = component θ .one false := by
    have h0 := congrFun (hEdge false) false
    have h1 := congrFun (hEdge true) false
    intro b
    cases b
    · rfl
    · exact h1.trans h0.symm
  let u : Bool → Bool := id
  let v : Bool → Bool := fun _ ↦ component θ .one false
  have hVal :
      ∀ w : Bool → Bool,
        (component (parOpLimAdj.homEquiv _ _
          (representedHomKanTransformation (Opposite.op EndBool.vertex) (oppositeConicalCocone θ)))
          PUnit.unit w).1 =
        (fun b ↦ w (component θ .one b)) := by
    intro w
    dsimp only [parOpLimAdj]
    rw [Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
    dsimp only [parOpLimToFun]
    rw [component_homOfOrdinaryComponents]
    change component (representedHomKanTransformation (Opposite.op EndBool.vertex)
        (oppositeConicalCocone θ)) (Opposite.op .one) w = _
    rw [representedConicalCocone_leg]
    exact endBool_eHomWhiskerRight (component θ .one) w
  have huv : u = v := hInj (Subtype.ext (by
    rw [hVal u, hVal v]
    funext b
    exact hConst b))
  have hF : false = component θ .one false := congrFun huv false
  have hT : true = component θ .one false := congrFun huv true
  exact Bool.false_ne_true (hF.trans hT.symm)

/-- The concrete compatible cocone `constFlipParallelCocone` exists yet is NOT a conical homotopy
colimit. -/
theorem constFlipParallelCocone_not_colimit :
    letI : (homTestRestriction TrivialModelSet
        (conicalIndexToPoint (W := TrivialModelSet) (J := WalkingParallelPairᵒᵖ))).IsLeftAdjoint :=
      parOpLimAdj.isLeftAdjoint
    ¬ IsRepresentedConicalHomotopyColimit constFlipParallelCocone :=
  forall_flipParallel_cocone_not_colimit constFlipParallelCocone

/-! ### 5. Bare locally fibrant `EnrichedCategory` via `ForgetEnrichment` & Capstone check -/

/-- A bare `TrivialModelSet`-enriched category carrying NO `Category` or `EnrichedOrdinaryCategory`
instance. -/
inductive BareEndBool : Type 0 where
  | vertex

local instance instEnrichedCategoryBareEndBool : EnrichedCategory TrivialModelSet BareEndBool where
  Hom _ _ := TrivialModelSet.of (Bool → Bool)
  id _ := fun _ ↦ id
  comp _ _ _ := fun fg ↦ fg.2 ∘ fg.1
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl

theorem bareEndBool_isLocallyFibrant :
    EnrichedModel.IsLocallyFibrant TrivialModelSet BareEndBool :=
  fun _ _ ↦ (isFibrant_iff _).2 (trivialModelStructure_fibration TrivialModelSet _)

private def bareNotArrow : EnrichedFunctor TrivialModelSet Bool BareEndBool where
  obj _ := BareEndBool.vertex
  map x y := match x, y with
    | false, false => fun _ ↦ id
    | false, true => fun _ ↦ Bool.not
    | true, true => fun _ ↦ id
    | true, false => fun p ↦ p.elim
  map_id x := by cases x <;> rfl
  map_comp x y z := by
    cases x <;> cases y <;> cases z <;> first | rfl | (funext p; exact p.1.elim) |
      (funext p; exact p.2.elim)

/-- Exercising `remark_A_3_3_13_bare_locallyFibrant`, `bareEnrichedDiagram`, and
`isLocallyFibrant_forgetEnrichment_iff` on a bare `EnrichedCategory` with no ordinary category
structure supplied. -/
theorem bareEndBool_capstone_witness :
    letI := isMonoidalModelCategory_of_isExcellent trivialExc
    let hV_comb := isCombinatorialModelCategory_of_isExcellent trivialExc
    letI : (homTestRestriction TrivialModelSet includeTarget).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent trivialExc includeTarget
    letI := canonicalInjectiveDiagramModel (C := PUnit.{1}) trivialExc.allCofibrant hV_comb
      isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := Bool) trivialExc.allCofibrant hV_comb
      isEnrichedModelCategory_self
    let adjV := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self includeTarget
    let F : EnrichedFunctorCategory TrivialModelSet PUnit.{1}
        (ForgetEnrichment TrivialModelSet BareEndBool) :=
      conicalPointDiagram (W := TrivialModelSet)
        (ForgetEnrichment.of TrivialModelSet BareEndBool.vertex)
    let G : EnrichedFunctorCategory TrivialModelSet Bool
        (ForgetEnrichment TrivialModelSet BareEndBool) :=
      bareEnrichedDiagram bareNotArrow
    let θ : (homTestRestriction (ForgetEnrichment TrivialModelSet BareEndBool)
        includeTarget).obj G ⟶ F :=
      homOfOrdinaryComponents (fun _ ↦ ForgetEnrichment.homOf TrivialModelSet (fun _ ↦ id))
        (fun x y ↦ by cases x; cases y; rfl)
    EnrichedModel.IsLocallyFibrant TrivialModelSet
        (ForgetEnrichment TrivialModelSet BareEndBool)ᵒᵖ ∧
    (IsRepresentedHomotopyRightKan θ ↔
      ∀ a : ForgetEnrichment TrivialModelSet BareEndBool,
        IsHomotopyRightKan adjV (representedHomKanTransformation a θ)) := by
  let F : EnrichedFunctorCategory TrivialModelSet PUnit.{1}
      (ForgetEnrichment TrivialModelSet BareEndBool) :=
    conicalPointDiagram (W := TrivialModelSet)
      (ForgetEnrichment.of TrivialModelSet BareEndBool.vertex)
  let G : EnrichedFunctorCategory TrivialModelSet Bool
      (ForgetEnrichment TrivialModelSet BareEndBool) :=
    bareEnrichedDiagram bareNotArrow
  let θ : (homTestRestriction (ForgetEnrichment TrivialModelSet BareEndBool)
      includeTarget).obj G ⟶ F :=
    homOfOrdinaryComponents (fun _ ↦ ForgetEnrichment.homOf TrivialModelSet (fun _ ↦ id))
      (fun x y ↦ by cases x; cases y; rfl)
  let θ_id : conicalConstantDiagram (W := TrivialModelSet) (J := PUnit.{1})
      (ForgetEnrichment.of TrivialModelSet BareEndBool.vertex) ⟶ F := 𝟙 F
  have h := remark_A_3_3_13_bare_locallyFibrant trivialExc bareEndBool_isLocallyFibrant
    includeTarget θ θ_id θ_id
  exact ⟨h.1, h.2.2.1⟩

end

end HigherToposTheory.Examples.LocallyFibrantHomotopyKanComplete
