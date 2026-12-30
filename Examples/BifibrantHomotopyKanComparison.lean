module

public import HigherToposTheory.Appendix.BifibrantHomotopyKanComparison

/-!
# Concrete positive and negative witnesses for HTT Remark A.3.3.14

1. **Positive and negative moving witnesses on `A° = BifibrantSubcategory TrivialModelSet`**:
   We equip `Bool` with the `TrivialModelSet`-enriched walking arrow structure `false ⟶ true`,
   and view `TrivialModelSet` as a combinatorial `TrivialModelSet`-enriched model category via its
   closed Cartesian self-enrichment. Its bifibrant full subcategory
   `BifibrantSubcategory TrivialModelSet` is locally fibrant and contains the two-element object
   `boolBif = BifibrantSubcategory.mk (TrivialModelSet.of Bool)` (`false ≠ true`).
   On the genuinely moving diagram `swapDiagram₀` over `false ⟶ true` whose transition map is the
   involution `Bool.not : Bool → Bool`:
   * Through `isRepresentedHomotopyRightKan_bifibrant_iff`, the invertible transition cone along
     `includeTarget : PUnit ⟶ Bool` satisfies BOTH `IsRepresentedHomotopyRightKan` on `A°` and
     `IsHomotopyRightKan` on `A`, whereas the non-invertible constant transition diagram
     (`fun _ ↦ false`) fails BOTH.
   * Through `isRepresentedConicalHomotopyLimit_bifibrant_iff`, the compatible cone with legs
     `(id, Bool.not)` satisfies BOTH `IsRepresentedConicalHomotopyLimit` on `A°` and
     `IsHomotopyRightKan` on `A`, whereas the compatible constant cone `(fun _ ↦ false, fun _ ↦ true)`
     fails BOTH.
   * Through `isRepresentedConicalHomotopyColimit_bifibrant_iff`, the compatible cocone with legs
     `(Bool.not, id)` satisfies BOTH `IsRepresentedConicalHomotopyColimit` on `A°` and
     `IsEnrichedHomotopyLeftKan` on `A`, whereas the compatible constant cocone
     `(fun _ ↦ false, fun _ ↦ false)` fails BOTH.

2. **Negative ambient witness on `A = AllWeakModelSet` vs `A°`**:
   Instantiating `ambient_representedHomotopyRightKan_disagreement` and
   `bifibrantProbes_pass_allWeakEmptyToPointCone`, the cone `allWeakEmptyToPointCone` (`∅ ⟶ *`)
   between projectively fibrant diagrams in the locally fibrant `TrivialModelSet`-enriched
   combinatorial model category `AllWeakModelSet` satisfies `IsHomotopyRightKan` and passes every
   bifibrant probe in `BifibrantSubcategory AllWeakModelSet`, yet fails both
   `IsRepresentedHomotopyRightKan` and `IsRepresentedConicalHomotopyLimit` when all objects of
   `AllWeakModelSet` are allowed as probes.
-/

public section

open CategoryTheory Category Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra
  MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedModel
  HigherToposTheory.BifibrantHomotopyKanComparison
open scoped MonoidalClosed HigherToposTheory.BifibrantHomotopyKanComparison

namespace HigherToposTheory.Examples.BifibrantHomotopyKanComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance (priority := 2000) :
    EnrichedOrdinaryCategory TrivialModelSet TrivialModelSet :=
  MonoidalClosed.enrichedOrdinaryCategorySelf TrivialModelSet

local instance (priority := 2000) :
    EnrichedCategory TrivialModelSet TrivialModelSet :=
  EnrichedOrdinaryCategory.toEnrichedCategory

abbrev trivialExc : IsExcellentModelCategory TrivialModelSet :=
  isExcellentModelCategory_trivialModelSet

local instance : IsMonoidalModelCategory TrivialModelSet :=
  isMonoidalModelCategory_of_isExcellent trivialExc

abbrev trivialComb : IsCombinatorialModelCategory.{0} TrivialModelSet :=
  isCombinatorialModelCategory_of_isExcellent trivialExc

abbrev trivialEnr : IsEnrichedModelCategory TrivialModelSet TrivialModelSet :=
  isEnrichedModelCategory_self

/-- The bifibrant full subcategory of `TrivialModelSet` is locally fibrant over `TrivialModelSet`. -/
theorem bifibrantTrivial_isLocallyFibrant :
    EnrichedModel.IsLocallyFibrant TrivialModelSet (BifibrantSubcategory TrivialModelSet) :=
  isLocallyFibrant_bifibrantSubcategory_of_isExcellent trivialExc trivialEnr

local instance (X : TrivialModelSet) : IsCofibrant X :=
  trivialExc.allCofibrant X

local instance (X : TrivialModelSet) : IsFibrant X :=
  (isFibrant_iff X).2 (trivialModelStructure_fibration TrivialModelSet (terminal.from X))

private abbrev trivialHom {X Y : Type 0} (f : X → Y) :
    TrivialModelSet.of X ⟶ TrivialModelSet.of Y := f

/-- The two-element bifibrant object `Bool` in `(TrivialModelSet)°`. -/
abbrev boolBif : BifibrantSubcategory TrivialModelSet :=
  BifibrantSubcategory.mk (TrivialModelSet.of Bool)

private abbrev boolBifHom (f : Bool → Bool) : boolBif ⟶ boolBif :=
  ObjectProperty.homMk (trivialHom f)

/-- The walking arrow `false ⟶ true` enriched in `TrivialModelSet`. -/
@[expose] def boolArrowHom (x y : Bool) : TrivialModelSet :=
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
    cases x <;> cases y
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    · funext p; exact p.elim
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  comp_id x y := by
    cases x <;> cases y
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    · funext p; exact p.elim
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  assoc w x y z := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first
      | exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
      | (funext p; exact p.1.elim)
      | (funext p; exact p.2.1.elim)
      | (funext p; exact p.2.2.elim)

/-- Include the initial vertex `false` into `Bool`. -/
def includeSource : EnrichedFunctor TrivialModelSet PUnit.{1} Bool where
  obj _ := false
  map _ _ := 𝟙 (𝟙_ TrivialModelSet)
  map_id _ := rfl
  map_comp _ _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

/-- Include the terminal vertex `true` into `Bool`. -/
def includeTarget : EnrichedFunctor TrivialModelSet PUnit.{1} Bool where
  obj _ := true
  map _ _ := 𝟙 (𝟙_ TrivialModelSet)
  map_id _ := rfl
  map_comp _ _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

private theorem map_id_unit {B : Type*} [Category* B] [EnrichedOrdinaryCategory TrivialModelSet B]
    (H : EnrichedFunctorCategory TrivialModelSet PUnit.{1} B) :
    H.toEnrichedFunctor.map PUnit.unit PUnit.unit =
      eId TrivialModelSet (H.toEnrichedFunctor.obj PUnit.unit) := by
  have h := H.toEnrichedFunctor.map_id PUnit.unit
  change 𝟙 (𝟙_ TrivialModelSet) ≫ H.toEnrichedFunctor.map PUnit.unit PUnit.unit = _ at h
  rwa [Category.id_comp] at h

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

/-- Build a diagram in `(TrivialModelSet)°` over the walking arrow `false ⟶ true` from any map
`t : Bool → Bool`. -/
def arrowDiagram₀ (t : Bool → Bool) :
    EnrichedFunctorCategory TrivialModelSet Bool (BifibrantSubcategory TrivialModelSet) :=
  EnrichedFunctorCategory.of
    { obj _ := boolBif
      map x y := match x, y with
        | false, false => eId TrivialModelSet boolBif
        | false, true => eHomEquiv TrivialModelSet (boolBifHom t)
        | true, false => fun e ↦ e.elim
        | true, true => eId TrivialModelSet boolBif
      map_id x := by cases x <;> exact Category.id_comp _
      map_comp x y z := by
        let u : boolBif ⟶ boolBif := boolBifHom t
        cases x <;> cases y <;> cases z
        · change (λ_ (𝟙_ TrivialModelSet)).hom ≫ eId TrivialModelSet boolBif =
            (eId TrivialModelSet boolBif ⊗ₘ eId TrivialModelSet boolBif) ≫
              eComp TrivialModelSet boolBif boolBif boolBif
          have h := eHomEquiv_comp (V := TrivialModelSet) (𝟙 boolBif) (𝟙 boolBif)
          rw [Category.id_comp, eHomEquiv_id] at h
          nth_rw 1 [h]
          exact Iso.hom_inv_id_assoc _ _
        · change (λ_ (𝟙_ TrivialModelSet)).hom ≫ eHomEquiv TrivialModelSet u =
            (eId TrivialModelSet boolBif ⊗ₘ eHomEquiv TrivialModelSet u) ≫
              eComp TrivialModelSet boolBif boolBif boolBif
          have h := eHomEquiv_comp (V := TrivialModelSet) (𝟙 boolBif) u
          rw [Category.id_comp, eHomEquiv_id] at h
          nth_rw 1 [h]
          exact Iso.hom_inv_id_assoc _ _
        · funext p; exact p.2.elim
        · change (λ_ (𝟙_ TrivialModelSet)).hom ≫ eHomEquiv TrivialModelSet u =
            (eHomEquiv TrivialModelSet u ⊗ₘ eId TrivialModelSet boolBif) ≫
              eComp TrivialModelSet boolBif boolBif boolBif
          have h := eHomEquiv_comp (V := TrivialModelSet) u (𝟙 boolBif)
          rw [Category.comp_id, eHomEquiv_id] at h
          nth_rw 1 [h]
          exact Iso.hom_inv_id_assoc _ _
        · funext p; exact p.1.elim
        · funext p; exact p.1.elim
        · funext p; exact p.2.elim
        · change (λ_ (𝟙_ TrivialModelSet)).hom ≫ eId TrivialModelSet boolBif =
            (eId TrivialModelSet boolBif ⊗ₘ eId TrivialModelSet boolBif) ≫
              eComp TrivialModelSet boolBif boolBif boolBif
          have h := eHomEquiv_comp (V := TrivialModelSet) (𝟙 boolBif) (𝟙 boolBif)
          rw [Category.id_comp, eHomEquiv_id] at h
          nth_rw 1 [h]
          exact Iso.hom_inv_id_assoc _ _ }

/-- Moving diagram on `false ⟶ true` with non-identity involution `Bool.not`. -/
def swapDiagram₀ :
    EnrichedFunctorCategory TrivialModelSet Bool (BifibrantSubcategory TrivialModelSet) :=
  arrowDiagram₀ Bool.not

/-- Non-invertible moving diagram on `false ⟶ true` with constant transition `fun _ ↦ false`. -/
def constFalseDiagram₀ :
    EnrichedFunctorCategory TrivialModelSet Bool (BifibrantSubcategory TrivialModelSet) :=
  arrowDiagram₀ (fun _ ↦ false)

private def transitionMap (G : EnrichedFunctorCategory TrivialModelSet Bool TrivialModelSet) :
    G.toEnrichedFunctor.obj false ⟶ G.toEnrichedFunctor.obj true :=
  (eHomEquiv TrivialModelSet).symm (G.toEnrichedFunctor.map false true)

private theorem eHomEquiv_transitionMap
    (G : EnrichedFunctorCategory TrivialModelSet Bool TrivialModelSet) :
    eHomEquiv TrivialModelSet (transitionMap G) = G.toEnrichedFunctor.map false true :=
  (eHomEquiv TrivialModelSet).apply_symm_apply _

private theorem transitionMap_arrowDiagram₀ (t : Bool → Bool) :
    transitionMap (bifibrantDiagramInclusion.obj (arrowDiagram₀ t)) = trivialHom t :=
  (eHomEquiv TrivialModelSet).symm_apply_apply (trivialHom t)

private def includeTargetRightToFun
    {G : EnrichedFunctorCategory TrivialModelSet Bool TrivialModelSet}
    {F : EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet}
    (α : (restriction TrivialModelSet includeTarget).obj G ⟶ F) :
    G ⟶ (restriction TrivialModelSet (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
      F :=
  homOfOrdinaryComponents
    (fun b ↦ match b with
      | false => transitionMap G ≫ component α PUnit.unit
      | true => component α PUnit.unit)
    (fun x y ↦ by
      cases x <;> cases y
      · rw [map_id_bool_false G,
          map_id_bool_false ((restriction TrivialModelSet conicalIndexToPoint).obj F)]
        exact eId_whisker_comm _
      · have hF : ((restriction TrivialModelSet
            (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
            F).toEnrichedFunctor.map false true =
            eId TrivialModelSet
              (((restriction TrivialModelSet
                (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
                F).toEnrichedFunctor.obj true) := by
          change 𝟙 (𝟙_ TrivialModelSet) ≫ F.toEnrichedFunctor.map PUnit.unit PUnit.unit =
            eId TrivialModelSet (F.toEnrichedFunctor.obj PUnit.unit)
          rw [Category.id_comp]
          exact map_id_unit F
        rw [← eHomEquiv_transitionMap G, hF]
        exact comp_whisker_comm _ _
      · funext e; exact e.elim
      · rw [map_id_bool_true G,
          map_id_bool_true ((restriction TrivialModelSet conicalIndexToPoint).obj F)]
        exact eId_whisker_comm _)

private def includeTargetRightInvFun
    {G : EnrichedFunctorCategory TrivialModelSet Bool TrivialModelSet}
    {F : EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet}
    (β : G ⟶ (restriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj F) :
    (restriction TrivialModelSet includeTarget).obj G ⟶ F :=
  homOfOrdinaryComponents (fun _ ↦ component β true) (fun x y ↦ by
    cases x; cases y
    rw [map_id_unit ((restriction TrivialModelSet includeTarget).obj G), map_id_unit F]
    exact eId_whisker_comm _)

/-- Explicit right adjoint `includeTarget^* ⊣ conicalIndexToPoint^*` on `TrivialModelSet`. -/
def includeTargetRightAdj :
    restriction TrivialModelSet includeTarget ⊣
      restriction TrivialModelSet (conicalIndexToPoint (W := TrivialModelSet) (J := Bool)) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F ↦
        { toFun := includeTargetRightToFun
          invFun := includeTargetRightInvFun
          left_inv := fun α ↦ ordinaryComponent_ext (fun x ↦ by
            cases x
            dsimp only [includeTargetRightToFun, includeTargetRightInvFun]
            rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents])
          right_inv := fun β ↦ ordinaryComponent_ext (fun b ↦ by
            cases b
            · dsimp only [includeTargetRightToFun, includeTargetRightInvFun]
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
              have hnat := component_naturality β false true
              have hF : ((restriction TrivialModelSet
                  (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
                  F).toEnrichedFunctor.map false true =
                  eId TrivialModelSet
                    (((restriction TrivialModelSet
                      (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
                      F).toEnrichedFunctor.obj true) := by
                change 𝟙 (𝟙_ TrivialModelSet) ≫ F.toEnrichedFunctor.map PUnit.unit PUnit.unit =
                  eId TrivialModelSet (F.toEnrichedFunctor.obj PUnit.unit)
                rw [Category.id_comp]
                exact map_id_unit F
              rw [← eHomEquiv_transitionMap G, hF, ← eHomEquiv_id,
                ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
                Category.comp_id] at hnat
              exact (eHomEquiv TrivialModelSet).injective hnat
            · dsimp only [includeTargetRightToFun, includeTargetRightInvFun]
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]) }
      homEquiv_naturality_left_symm := fun f g ↦ ordinaryComponent_ext (fun x ↦ by
        cases x
        rw [Equiv.coe_fn_symm_mk, Equiv.coe_fn_symm_mk]
        dsimp only [includeTargetRightInvFun]
        rw [component_homOfOrdinaryComponents, component_comp, component_comp,
          restriction_map_component, component_homOfOrdinaryComponents]
        rfl)
      homEquiv_naturality_right := fun f g ↦ ordinaryComponent_ext (fun b ↦ by
        cases b
        · rw [Equiv.coe_fn_mk, Equiv.coe_fn_mk]
          dsimp only [includeTargetRightToFun]
          rw [component_homOfOrdinaryComponents, component_comp, component_comp,
            restriction_map_component, component_homOfOrdinaryComponents, Category.assoc]
        · rw [Equiv.coe_fn_mk, Equiv.coe_fn_mk]
          dsimp only [includeTargetRightToFun]
          rw [component_homOfOrdinaryComponents, component_comp, component_comp,
            restriction_map_component, component_homOfOrdinaryComponents]) }

private def conicalLimitInitialToFun
    {G : EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet}
    {P : EnrichedFunctorCategory TrivialModelSet Bool TrivialModelSet}
    (α : (restriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj G ⟶ P) :
    G ⟶ (restriction TrivialModelSet includeSource).obj P :=
  homOfOrdinaryComponents (fun _ ↦ component α false) (fun x y ↦ by
    cases x; cases y
    rw [map_id_unit G, map_id_unit ((restriction TrivialModelSet includeSource).obj P)]
    exact eId_whisker_comm _)

private def conicalLimitInitialInvFun
    {G : EnrichedFunctorCategory TrivialModelSet PUnit.{1} TrivialModelSet}
    {P : EnrichedFunctorCategory TrivialModelSet Bool TrivialModelSet}
    (β : G ⟶ (restriction TrivialModelSet includeSource).obj P) :
    (restriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj G ⟶ P :=
  homOfOrdinaryComponents
    (fun b ↦ match b with
      | false => component β PUnit.unit
      | true => component β PUnit.unit ≫ transitionMap P)
    (fun x y ↦ by
      cases x <;> cases y
      · rw [map_id_bool_false ((restriction TrivialModelSet conicalIndexToPoint).obj G),
          map_id_bool_false P]
        exact eId_whisker_comm _
      · have hG : ((restriction TrivialModelSet
            (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
            G).toEnrichedFunctor.map false true =
            eId TrivialModelSet
              (((restriction TrivialModelSet
                (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
                G).toEnrichedFunctor.obj false) := by
          change 𝟙 (𝟙_ TrivialModelSet) ≫ G.toEnrichedFunctor.map PUnit.unit PUnit.unit =
            eId TrivialModelSet (G.toEnrichedFunctor.obj PUnit.unit)
          rw [Category.id_comp]
          exact map_id_unit G
        rw [hG, ← eHomEquiv_transitionMap P]
        exact eId_comp_whisker_comm _ _
      · funext e; exact e.elim
      · rw [map_id_bool_true ((restriction TrivialModelSet conicalIndexToPoint).obj G),
          map_id_bool_true P]
        exact eId_whisker_comm _)

/-- Explicit right adjoint `conicalIndexToPoint^* ⊣ includeSource^*` (conical limit = value at
the initial object `false`). -/
def conicalLimitInitialAdj :
    restriction TrivialModelSet (conicalIndexToPoint (W := TrivialModelSet) (J := Bool)) ⊣
      restriction TrivialModelSet includeSource :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G P ↦
        { toFun := conicalLimitInitialToFun
          invFun := conicalLimitInitialInvFun
          left_inv := fun α ↦ ordinaryComponent_ext (fun b ↦ by
            cases b
            · dsimp only [conicalLimitInitialToFun, conicalLimitInitialInvFun]
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
            · dsimp only [conicalLimitInitialToFun, conicalLimitInitialInvFun]
              rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
              have hnat := component_naturality α false true
              have hG : ((restriction TrivialModelSet
                  (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
                  G).toEnrichedFunctor.map false true =
                  eId TrivialModelSet
                    (((restriction TrivialModelSet
                      (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).obj
                      G).toEnrichedFunctor.obj false) := by
                change 𝟙 (𝟙_ TrivialModelSet) ≫ G.toEnrichedFunctor.map PUnit.unit PUnit.unit =
                  eId TrivialModelSet (G.toEnrichedFunctor.obj PUnit.unit)
                rw [Category.id_comp]
                exact map_id_unit G
              rw [hG, ← eHomEquiv_transitionMap P, ← eHomEquiv_id,
                ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
                Category.id_comp] at hnat
              exact ((eHomEquiv TrivialModelSet).injective hnat).symm)
          right_inv := fun β ↦ ordinaryComponent_ext (fun x ↦ by
            cases x
            dsimp only [conicalLimitInitialToFun, conicalLimitInitialInvFun]
            rw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]) }
      homEquiv_naturality_left_symm := fun f g ↦ ordinaryComponent_ext (fun b ↦ by
        cases b
        · rw [Equiv.coe_fn_symm_mk, Equiv.coe_fn_symm_mk]
          dsimp only [conicalLimitInitialInvFun]
          rw [component_homOfOrdinaryComponents, component_comp, component_comp,
            restriction_map_component, component_homOfOrdinaryComponents]
        · rw [Equiv.coe_fn_symm_mk, Equiv.coe_fn_symm_mk]
          dsimp only [conicalLimitInitialInvFun]
          rw [component_homOfOrdinaryComponents, component_comp, component_comp,
            restriction_map_component, component_homOfOrdinaryComponents, Category.assoc])
      homEquiv_naturality_right := fun f g ↦ ordinaryComponent_ext (fun x ↦ by
        cases x
        rw [Equiv.coe_fn_mk, Equiv.coe_fn_mk]
        dsimp only [conicalLimitInitialToFun]
        rw [component_homOfOrdinaryComponents, component_comp, component_comp,
          restriction_map_component, component_homOfOrdinaryComponents]
        rfl) }

/-- Explicit left adjoint `includeTarget^* ⊣ conicalIndexToPoint^*` (conical colimit = value at
the terminal object `true`), which equals `includeTargetRightAdj`. -/
def conicalColimitTerminalAdj :
    restriction TrivialModelSet includeTarget ⊣
      restriction TrivialModelSet (conicalIndexToPoint (W := TrivialModelSet) (J := Bool)) :=
  includeTargetRightAdj

/-- Over `TrivialModelSet`, every diagram is already injectively fibrant in
`canonicalInjectiveDiagramModel` because injective trivial cofibrations are componentwise
isomorphisms. -/
private theorem isFibrant_injective_trivialModelSet
    {C : Type 0} [EnrichedCategory TrivialModelSet C]
    (P : EnrichedFunctorCategory TrivialModelSet C TrivialModelSet) :
    letI := canonicalInjectiveDiagramModel (C := C) trivialExc.allCofibrant trivialComb trivialEnr
    IsFibrant P := by
  let Minj := canonicalInjectiveDiagramModel (C := C) trivialExc.allCofibrant trivialComb trivialEnr
  let := Minj
  have hFib := canonicalInjectiveDiagramModel_fibrations (C := C)
    trivialExc.allCofibrant trivialComb trivialEnr
  rw [isFibrant_iff, fibration_iff, hFib]
  intro X Y i hi
  have hIsoComp : ∀ x : C, IsIso (component i x) :=
    fun x ↦ (trivialModelStructure_weakEquivalence_iff TrivialModelSet _).1
      ((weakEquivalence_iff _).2 (hi.2 x))
  have : IsIso i := isIso_of_components i
  infer_instance

/-- Over `TrivialModelSet`, every diagram is already projectively cofibrant in
`canonicalProjectiveDiagramModel` because projective trivial fibrations are componentwise
isomorphisms. -/
private theorem isCofibrant_projective_trivialModelSet
    {C : Type 0} [EnrichedCategory TrivialModelSet C]
    (P : EnrichedFunctorCategory TrivialModelSet C TrivialModelSet) :
    letI := canonicalProjectiveDiagramModel (C := C) trivialExc.allCofibrant trivialComb trivialEnr
    IsCofibrant P := by
  let Mproj := canonicalProjectiveDiagramModel (C := C) trivialExc.allCofibrant trivialComb trivialEnr
  let := Mproj
  have hSpec := (exists_projectiveEnrichedDiagramModel_of_combinatorial (C := C)
    trivialExc.allCofibrant trivialComb trivialEnr).choose_spec
  rw [isCofibrant_iff, cofibration_iff, hSpec.1]
  intro X Y p hp
  have hIsoComp : ∀ x : C, IsIso (component p x) :=
    fun x ↦ (trivialModelStructure_weakEquivalence_iff TrivialModelSet _).1
      ((weakEquivalence_iff _).2 (hp.2 x))
  have : IsIso p := isIso_of_components p
  infer_instance

private theorem not_isIso_constFalse :
    ¬ IsIso (trivialHom (fun _ : Bool ↦ false)) := by
  intro hIso
  let g : TrivialModelSet.of Bool ⟶ TrivialModelSet.of Bool :=
    inv (trivialHom (fun _ : Bool ↦ false))
  have hg : trivialHom (fun _ : Bool ↦ false) ≫ g =
      𝟙 (TrivialModelSet.of Bool) := IsIso.hom_inv_id _
  have htrue : g false = true := congrFun hg true
  have hfalse : g false = false := congrFun hg false
  exact Bool.noConfusion (hfalse.symm.trans htrue)

private theorem isIso_boolNot :
    IsIso (trivialHom Bool.not) :=
  ⟨trivialHom Bool.not, funext Bool.not_not, funext Bool.not_not⟩

/-! ### 1. Homotopy right Kan extension witness on `(TrivialModelSet)°` -/

def swapTargetRestrictionMap₀ :
    (homTestRestriction (BifibrantSubcategory TrivialModelSet) includeTarget).obj swapDiagram₀ ⟶
      (conicalPointDiagram (W := TrivialModelSet) boolBif :
        EnrichedFunctorCategory TrivialModelSet PUnit.{1}
          (BifibrantSubcategory TrivialModelSet)) :=
  homOfOrdinaryComponents (fun _ ↦ 𝟙 boolBif) (fun x y ↦ by
    cases x; cases y
    change (𝟙 (𝟙_ TrivialModelSet) ≫ eId TrivialModelSet boolBif) ≫
        eHomWhiskerLeft TrivialModelSet boolBif (𝟙 boolBif) =
      eId TrivialModelSet boolBif ≫ eHomWhiskerRight TrivialModelSet (𝟙 boolBif) boolBif
    rw [Category.id_comp]
    exact eId_whisker_comm (𝟙 boolBif))

def constTargetRestrictionMap₀ :
    (homTestRestriction (BifibrantSubcategory TrivialModelSet) includeTarget).obj
      constFalseDiagram₀ ⟶
      (conicalPointDiagram (W := TrivialModelSet) boolBif :
        EnrichedFunctorCategory TrivialModelSet PUnit.{1}
          (BifibrantSubcategory TrivialModelSet)) :=
  homOfOrdinaryComponents (fun _ ↦ 𝟙 boolBif) (fun x y ↦ by
    cases x; cases y
    change (𝟙 (𝟙_ TrivialModelSet) ≫ eId TrivialModelSet boolBif) ≫
        eHomWhiskerLeft TrivialModelSet boolBif (𝟙 boolBif) =
      eId TrivialModelSet boolBif ≫ eHomWhiskerRight TrivialModelSet (𝟙 boolBif) boolBif
    rw [Category.id_comp]
    exact eId_whisker_comm (𝟙 boolBif))

/-- Moving positive & negative right Kan witness on `(TrivialModelSet)°`:
`swapTargetRestrictionMap₀` (with non-identity involution `Bool.not`) satisfies BOTH
`IsRepresentedHomotopyRightKan` and `IsHomotopyRightKan`, whereas `constTargetRestrictionMap₀`
(with `fun _ ↦ false`) fails BOTH. -/
theorem moving_rightKan_positive_and_negative_witness :
    letI : (homTestRestriction TrivialModelSet includeTarget).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent trivialExc includeTarget
    letI := canonicalInjectiveDiagramModel (C := PUnit.{1})
      trivialExc.allCofibrant trivialComb trivialEnr
    letI := canonicalInjectiveDiagramModel (C := Bool)
      trivialExc.allCofibrant trivialComb trivialEnr
    let adj := canonicalExtensionRightAdjunction trivialComb trivialEnr includeTarget
    IsRepresentedHomotopyRightKan swapTargetRestrictionMap₀ ∧
    IsHomotopyRightKan adj (G := bifibrantDiagramInclusion.obj swapDiagram₀)
      (bifibrantDiagramInclusion.map swapTargetRestrictionMap₀) ∧
    ¬ IsRepresentedHomotopyRightKan constTargetRestrictionMap₀ ∧
    ¬ IsHomotopyRightKan adj (G := bifibrantDiagramInclusion.obj constFalseDiagram₀)
      (bifibrantDiagramInclusion.map constTargetRestrictionMap₀) := by
  let : (homTestRestriction TrivialModelSet includeTarget).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent trivialExc includeTarget
  let MinjPt := canonicalInjectiveDiagramModel (C := PUnit.{1})
    trivialExc.allCofibrant trivialComb trivialEnr
  let MinjBool := canonicalInjectiveDiagramModel (C := Bool)
    trivialExc.allCofibrant trivialComb trivialEnr
  let := MinjPt; let := MinjBool
  have hCPt := canonicalInjectiveDiagramModel_hasInjectiveClasses (C := PUnit.{1})
    trivialExc.allCofibrant trivialComb trivialEnr
  have hCBool := canonicalInjectiveDiagramModel_hasInjectiveClasses (C := Bool)
    trivialExc.allCofibrant trivialComb trivialEnr
  have hQuillen : IsQuillenAdjunction includeTargetRightAdj :=
    { map_cofibration := fun _ _ i hi ↦ by
        rw [hCBool.cof] at hi
        rw [hCPt.cof]
        intro x
        rw [restriction_map_component]
        exact hi true
      map_trivialCofibration := fun _ _ i hi ↦ by
        change cofibrations _ i ∧ weakEquivalences _ i at hi
        rw [hCBool.cof, hCBool.weq] at hi
        change cofibrations _ _ ∧ weakEquivalences _ _
        rw [hCPt.cof, hCPt.weq]
        exact ⟨fun x ↦ by rw [restriction_map_component]; exact hi.1 (includeTarget.obj x),
          fun x ↦ by rw [restriction_map_component]; exact hi.2 (includeTarget.obj x)⟩ }
  let F := bifibrantDiagramInclusion.obj
    (conicalPointDiagram (W := TrivialModelSet) boolBif :
      EnrichedFunctorCategory TrivialModelSet PUnit.{1} (BifibrantSubcategory TrivialModelSet))
  have : IsFibrant F := isFibrant_injective_trivialModelSet F
  have hModelSwap : IsHomotopyRightKan
      (canonicalExtensionRightAdjunction trivialComb trivialEnr includeTarget)
      (G := bifibrantDiagramInclusion.obj swapDiagram₀)
      (bifibrantDiagramInclusion.map swapTargetRestrictionMap₀) := by
    rw [isHomotopyRightKan_iff_of_same_leftAdjoint _ includeTargetRightAdj
      (G := bifibrantDiagramInclusion.obj swapDiagram₀)]
    rw [isHomotopyRightKan_iff_of_replacement hQuillen
        (G := bifibrantDiagramInclusion.obj swapDiagram₀)
        (bifibrantDiagramInclusion.map swapTargetRestrictionMap₀) (𝟙 F),
      Category.comp_id, weakEquivalence_iff, hCBool.weq]
    intro b
    apply (weakEquivalence_iff _).1
    dsimp only [includeTargetRightAdj]
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    change WeakEquivalence
      (component (includeTargetRightToFun (G := bifibrantDiagramInclusion.obj swapDiagram₀)
        (F := F) (bifibrantDiagramInclusion.map swapTargetRestrictionMap₀)) b)
    dsimp only [includeTargetRightToFun]
    rw [component_homOfOrdinaryComponents]
    have hUnitId :
        component (bifibrantDiagramInclusion.map swapTargetRestrictionMap₀) PUnit.unit =
          𝟙 ((bifibrantDiagramInclusion.obj swapDiagram₀).toEnrichedFunctor.obj true) := by
      rw [component_bifibrantDiagramInclusion_map]
      dsimp only [swapTargetRestrictionMap₀]
      rw [component_homOfOrdinaryComponents]
      rfl
    cases b
    · dsimp only
      rw [hUnitId, Category.comp_id]
      change WeakEquivalence
        (transitionMap (bifibrantDiagramInclusion.obj (arrowDiagram₀ Bool.not)))
      rw [transitionMap_arrowDiagram₀, trivialModelStructure_weakEquivalence_iff]
      exact isIso_boolNot
    · dsimp only
      rw [hUnitId]
      infer_instance
  have hModelConst : ¬ IsHomotopyRightKan
      (canonicalExtensionRightAdjunction trivialComb trivialEnr includeTarget)
      (G := bifibrantDiagramInclusion.obj constFalseDiagram₀)
      (bifibrantDiagramInclusion.map constTargetRestrictionMap₀) := by
    rw [isHomotopyRightKan_iff_of_same_leftAdjoint _ includeTargetRightAdj
      (G := bifibrantDiagramInclusion.obj constFalseDiagram₀)]
    rw [isHomotopyRightKan_iff_of_replacement hQuillen
        (G := bifibrantDiagramInclusion.obj constFalseDiagram₀)
        (bifibrantDiagramInclusion.map constTargetRestrictionMap₀) (𝟙 F),
      Category.comp_id, weakEquivalence_iff, hCBool.weq]
    intro h
    have hFalse : WeakEquivalence _ := (weakEquivalence_iff _).2 (h false)
    dsimp only [includeTargetRightAdj] at hFalse
    rw [Adjunction.mkOfHomEquiv_homEquiv] at hFalse
    change WeakEquivalence
      (component (includeTargetRightToFun (G := bifibrantDiagramInclusion.obj constFalseDiagram₀)
        (F := F) (bifibrantDiagramInclusion.map constTargetRestrictionMap₀)) false) at hFalse
    dsimp only [includeTargetRightToFun] at hFalse
    rw [component_homOfOrdinaryComponents] at hFalse
    have hUnitId :
        component (bifibrantDiagramInclusion.map constTargetRestrictionMap₀) PUnit.unit =
          𝟙 ((bifibrantDiagramInclusion.obj constFalseDiagram₀).toEnrichedFunctor.obj true) := by
      rw [component_bifibrantDiagramInclusion_map]
      dsimp only [constTargetRestrictionMap₀]
      rw [component_homOfOrdinaryComponents]
      rfl
    dsimp only at hFalse
    rw [hUnitId, Category.comp_id] at hFalse
    change WeakEquivalence
      (transitionMap (bifibrantDiagramInclusion.obj (arrowDiagram₀ (fun _ ↦ false)))) at hFalse
    rw [transitionMap_arrowDiagram₀] at hFalse
    exact not_isIso_constFalse
      ((trivialModelStructure_weakEquivalence_iff TrivialModelSet _).1 hFalse)
  exact ⟨(isRepresentedHomotopyRightKan_bifibrant_iff trivialExc trivialComb trivialEnr
      includeTarget swapTargetRestrictionMap₀).2 hModelSwap,
    hModelSwap,
    fun hRep ↦ hModelConst ((isRepresentedHomotopyRightKan_bifibrant_iff trivialExc trivialComb
      trivialEnr includeTarget constTargetRestrictionMap₀).1 hRep),
    hModelConst⟩

/-! ### 2. Conical homotopy limit and colimit witnesses on `(TrivialModelSet)°` -/

def goodConicalCone₀ :
    conicalConstantDiagram (W := TrivialModelSet) (J := Bool) boolBif ⟶ swapDiagram₀ :=
  homOfOrdinaryComponents
    (fun b ↦ match b with
      | false => 𝟙 boolBif
      | true => boolBifHom Bool.not)
    (fun x y ↦ by
      cases x <;> cases y
      · change (𝟙 (𝟙_ TrivialModelSet) ≫ eId TrivialModelSet boolBif) ≫
            eHomWhiskerLeft TrivialModelSet boolBif (𝟙 boolBif) =
          eId TrivialModelSet boolBif ≫ eHomWhiskerRight TrivialModelSet (𝟙 boolBif) boolBif
        rw [Category.id_comp]
        exact eId_whisker_comm (𝟙 boolBif)
      · change (𝟙 (𝟙_ TrivialModelSet) ≫ eId TrivialModelSet boolBif) ≫
            eHomWhiskerLeft TrivialModelSet boolBif (𝟙 boolBif ≫ boolBifHom Bool.not) =
          eHomEquiv TrivialModelSet (boolBifHom Bool.not) ≫
            eHomWhiskerRight TrivialModelSet (𝟙 boolBif) boolBif
        rw [Category.id_comp]
        exact eId_comp_whisker_comm (𝟙 boolBif) (boolBifHom Bool.not)
      · funext e; exact e.elim
      · change (𝟙 (𝟙_ TrivialModelSet) ≫ eId TrivialModelSet boolBif) ≫
            eHomWhiskerLeft TrivialModelSet boolBif (boolBifHom Bool.not) =
          eId TrivialModelSet boolBif ≫
            eHomWhiskerRight TrivialModelSet (boolBifHom Bool.not) boolBif
        rw [Category.id_comp]
        exact eId_whisker_comm (boolBifHom Bool.not))

def badConicalCone₀ :
    conicalConstantDiagram (W := TrivialModelSet) (J := Bool) boolBif ⟶ swapDiagram₀ :=
  homOfOrdinaryComponents
    (fun b ↦ match b with
      | false => boolBifHom (fun _ : Bool ↦ false)
      | true => boolBifHom (fun _ : Bool ↦ true))
    (fun x y ↦ by
      cases x <;> cases y
      · change (𝟙 (𝟙_ TrivialModelSet) ≫ eId TrivialModelSet boolBif) ≫
            eHomWhiskerLeft TrivialModelSet boolBif (boolBifHom (fun _ ↦ false)) =
          eId TrivialModelSet boolBif ≫
            eHomWhiskerRight TrivialModelSet (boolBifHom (fun _ ↦ false)) boolBif
        rw [Category.id_comp]
        exact eId_whisker_comm _
      · have hComp : boolBifHom (fun _ : Bool ↦ false) ≫ boolBifHom Bool.not =
            boolBifHom (fun _ : Bool ↦ true) := rfl
        change (𝟙 (𝟙_ TrivialModelSet) ≫ eId TrivialModelSet boolBif) ≫
            eHomWhiskerLeft TrivialModelSet boolBif (boolBifHom (fun _ ↦ true)) =
          eHomEquiv TrivialModelSet (boolBifHom Bool.not) ≫
            eHomWhiskerRight TrivialModelSet (boolBifHom (fun _ ↦ false)) boolBif
        rw [Category.id_comp, ← hComp]
        exact eId_comp_whisker_comm (boolBifHom (fun _ ↦ false)) (boolBifHom Bool.not)
      · funext e; exact e.elim
      · change (𝟙 (𝟙_ TrivialModelSet) ≫ eId TrivialModelSet boolBif) ≫
            eHomWhiskerLeft TrivialModelSet boolBif (boolBifHom (fun _ ↦ true)) =
          eId TrivialModelSet boolBif ≫
            eHomWhiskerRight TrivialModelSet (boolBifHom (fun _ ↦ true)) boolBif
        rw [Category.id_comp]
        exact eId_whisker_comm _)

def goodConicalCocone₀ :
    swapDiagram₀ ⟶ conicalConstantDiagram (W := TrivialModelSet) (J := Bool) boolBif :=
  homOfOrdinaryComponents
    (fun b ↦ match b with
      | false => boolBifHom Bool.not
      | true => 𝟙 boolBif)
    (fun x y ↦ by
      cases x <;> cases y
      · change eId TrivialModelSet boolBif ≫
            eHomWhiskerLeft TrivialModelSet boolBif (boolBifHom Bool.not) =
          (𝟙 (𝟙_ TrivialModelSet) ≫ eId TrivialModelSet boolBif) ≫
            eHomWhiskerRight TrivialModelSet (boolBifHom Bool.not) boolBif
        rw [Category.id_comp]
        exact eId_whisker_comm _
      · change eHomEquiv TrivialModelSet (boolBifHom Bool.not) ≫
            eHomWhiskerLeft TrivialModelSet boolBif (𝟙 boolBif) =
          (𝟙 (𝟙_ TrivialModelSet) ≫ eId TrivialModelSet boolBif) ≫
            eHomWhiskerRight TrivialModelSet (boolBifHom Bool.not ≫ 𝟙 boolBif) boolBif
        rw [Category.id_comp]
        exact comp_whisker_comm (boolBifHom Bool.not) (𝟙 boolBif)
      · funext e; exact e.elim
      · change eId TrivialModelSet boolBif ≫ eHomWhiskerLeft TrivialModelSet boolBif (𝟙 boolBif) =
          (𝟙 (𝟙_ TrivialModelSet) ≫ eId TrivialModelSet boolBif) ≫
            eHomWhiskerRight TrivialModelSet (𝟙 boolBif) boolBif
        rw [Category.id_comp]
        exact eId_whisker_comm _)

def badConicalCocone₀ :
    swapDiagram₀ ⟶ conicalConstantDiagram (W := TrivialModelSet) (J := Bool) boolBif :=
  homOfOrdinaryComponents
    (fun _ ↦ boolBifHom (fun _ : Bool ↦ false))
    (fun x y ↦ by
      cases x <;> cases y
      · change eId TrivialModelSet boolBif ≫
            eHomWhiskerLeft TrivialModelSet boolBif (boolBifHom (fun _ ↦ false)) =
          (𝟙 (𝟙_ TrivialModelSet) ≫ eId TrivialModelSet boolBif) ≫
            eHomWhiskerRight TrivialModelSet (boolBifHom (fun _ ↦ false)) boolBif
        rw [Category.id_comp]
        exact eId_whisker_comm _
      · have hComp : boolBifHom Bool.not ≫ boolBifHom (fun _ : Bool ↦ false) =
            boolBifHom (fun _ : Bool ↦ false) := rfl
        change eHomEquiv TrivialModelSet (boolBifHom Bool.not) ≫
            eHomWhiskerLeft TrivialModelSet boolBif (boolBifHom (fun _ ↦ false)) =
          (𝟙 (𝟙_ TrivialModelSet) ≫ eId TrivialModelSet boolBif) ≫
            eHomWhiskerRight TrivialModelSet (boolBifHom (fun _ ↦ false)) boolBif
        rw [Category.id_comp, ← hComp]
        exact comp_whisker_comm (boolBifHom Bool.not) (boolBifHom (fun _ ↦ false))
      · funext e; exact e.elim
      · change eId TrivialModelSet boolBif ≫
            eHomWhiskerLeft TrivialModelSet boolBif (boolBifHom (fun _ ↦ false)) =
          (𝟙 (𝟙_ TrivialModelSet) ≫ eId TrivialModelSet boolBif) ≫
            eHomWhiskerRight TrivialModelSet (boolBifHom (fun _ ↦ false)) boolBif
        rw [Category.id_comp]
        exact eId_whisker_comm _)

/-- Conical homotopy limit positive and negative witnesses on `(TrivialModelSet)°`, deduced via
`isRepresentedConicalHomotopyLimit_bifibrant_iff`. -/
theorem moving_conicalLimit_positive_and_negative_witness :
    letI : (homTestRestriction TrivialModelSet
        (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent trivialExc conicalIndexToPoint
    IsRepresentedConicalHomotopyLimit (W := TrivialModelSet) (J := Bool) goodConicalCone₀ ∧
    ¬ IsRepresentedConicalHomotopyLimit (W := TrivialModelSet) (J := Bool) badConicalCone₀ := by
  let : (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Bool))).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent trivialExc conicalIndexToPoint
  let MinjBool := canonicalInjectiveDiagramModel (C := Bool)
    trivialExc.allCofibrant trivialComb trivialEnr
  let MinjPt := canonicalInjectiveDiagramModel (C := PUnit.{1})
    trivialExc.allCofibrant trivialComb trivialEnr
  let := MinjBool; let := MinjPt
  have hCPt := canonicalInjectiveDiagramModel_hasInjectiveClasses (C := PUnit.{1})
    trivialExc.allCofibrant trivialComb trivialEnr
  have hCBool := canonicalInjectiveDiagramModel_hasInjectiveClasses (C := Bool)
    trivialExc.allCofibrant trivialComb trivialEnr
  have hQuillen : IsQuillenAdjunction conicalLimitInitialAdj :=
    { map_cofibration := fun _ _ i hi ↦ by
        rw [hCPt.cof] at hi
        rw [hCBool.cof]
        intro b
        rw [restriction_map_component]
        exact hi PUnit.unit
      map_trivialCofibration := fun _ _ i hi ↦ by
        change cofibrations _ i ∧ weakEquivalences _ i at hi
        rw [hCPt.cof, hCPt.weq] at hi
        change cofibrations _ _ ∧ weakEquivalences _ _
        rw [hCBool.cof, hCBool.weq]
        exact ⟨fun _ ↦ by simpa only [restriction_map_component] using hi.1 PUnit.unit,
          fun _ ↦ by simpa only [restriction_map_component] using hi.2 PUnit.unit⟩ }
  let P := bifibrantDiagramInclusion.obj swapDiagram₀
  have : IsFibrant P := isFibrant_injective_trivialModelSet P
  refine ⟨?_, ?_⟩
  · rw [isRepresentedConicalHomotopyLimit_bifibrant_iff trivialExc trivialComb trivialEnr
        goodConicalCone₀,
      isHomotopyRightKan_iff_of_same_leftAdjoint _ conicalLimitInitialAdj
        (G := conicalPointDiagram boolBif.obj),
      isHomotopyRightKan_iff_of_replacement hQuillen
        (G := conicalPointDiagram boolBif.obj)
        (bifibrantDiagramInclusion.map goodConicalCone₀) (𝟙 P),
      weakEquivalence_iff, hCPt.weq]
    intro x
    dsimp only [conicalLimitInitialAdj]
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    change weakEquivalences TrivialModelSet
      (component (conicalLimitInitialToFun (G := conicalPointDiagram boolBif.obj) (P := P)
        (bifibrantDiagramInclusion.map goodConicalCone₀ ≫ 𝟙 P)) x)
    dsimp only [conicalLimitInitialToFun]
    rw [component_homOfOrdinaryComponents, Category.comp_id, component_bifibrantDiagramInclusion_map]
    dsimp only [goodConicalCone₀]
    rw [component_homOfOrdinaryComponents]
    exact (weakEquivalences TrivialModelSet).id_mem _
  · rw [isRepresentedConicalHomotopyLimit_bifibrant_iff trivialExc trivialComb trivialEnr
        badConicalCone₀,
      isHomotopyRightKan_iff_of_same_leftAdjoint _ conicalLimitInitialAdj
        (G := conicalPointDiagram boolBif.obj),
      isHomotopyRightKan_iff_of_replacement hQuillen
        (G := conicalPointDiagram boolBif.obj)
        (bifibrantDiagramInclusion.map badConicalCone₀) (𝟙 P),
      weakEquivalence_iff, hCPt.weq]
    intro h
    have hPt := h PUnit.unit
    dsimp only [conicalLimitInitialAdj] at hPt
    rw [Adjunction.mkOfHomEquiv_homEquiv] at hPt
    change weakEquivalences TrivialModelSet
      (component (conicalLimitInitialToFun (G := conicalPointDiagram boolBif.obj) (P := P)
        (bifibrantDiagramInclusion.map badConicalCone₀ ≫ 𝟙 P)) PUnit.unit) at hPt
    dsimp only [conicalLimitInitialToFun] at hPt
    rw [component_homOfOrdinaryComponents, Category.comp_id,
      component_bifibrantDiagramInclusion_map] at hPt
    dsimp only [badConicalCone₀] at hPt
    rw [component_homOfOrdinaryComponents] at hPt
    exact not_isIso_constFalse ((trivialModelStructure_weakEquivalence_iff TrivialModelSet _).1
      ((weakEquivalence_iff _).2 hPt))

/-- Conical homotopy colimit positive and negative witnesses on `(TrivialModelSet)°`, deduced via
`isRepresentedConicalHomotopyColimit_bifibrant_iff`. -/
theorem moving_conicalColimit_positive_and_negative_witness :
    letI : BraidedCategory TrivialModelSet := BraidedCategory.ofCartesianMonoidalCategory
    letI : (homTestRestriction TrivialModelSet
        (conicalIndexToPoint (W := TrivialModelSet) (J := Boolᵒᵖ))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent trivialExc conicalIndexToPoint
    IsRepresentedConicalHomotopyColimit (W := TrivialModelSet) (J := Bool) goodConicalCocone₀ ∧
    ¬ IsRepresentedConicalHomotopyColimit (W := TrivialModelSet) (J := Bool) badConicalCocone₀ := by
  let : BraidedCategory TrivialModelSet := BraidedCategory.ofCartesianMonoidalCategory
  let : (homTestRestriction TrivialModelSet
      (conicalIndexToPoint (W := TrivialModelSet) (J := Boolᵒᵖ))).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent trivialExc conicalIndexToPoint
  let MprojBool := canonicalProjectiveDiagramModel (C := Bool)
    trivialExc.allCofibrant trivialComb trivialEnr
  let MprojPt := canonicalProjectiveDiagramModel (C := PUnit.{1})
    trivialExc.allCofibrant trivialComb trivialEnr
  let := MprojBool; let := MprojPt
  have hSpecBool := (exists_projectiveEnrichedDiagramModel_of_combinatorial (C := Bool)
    trivialExc.allCofibrant trivialComb trivialEnr).choose_spec
  have hSpecPt := (exists_projectiveEnrichedDiagramModel_of_combinatorial (C := PUnit.{1})
    trivialExc.allCofibrant trivialComb trivialEnr).choose_spec
  have hQuillen : IsQuillenAdjunction conicalColimitTerminalAdj :=
    { map_cofibration := fun U W i hi ↦ by
        rw [← trivialFibrations_llp] at hi ⊢
        intro X Y p hp
        apply (conicalColimitTerminalAdj.hasLiftingProperty_iff i p).2
        apply hi
        rw [trivialFibrations, hSpecPt.2.2.1, hSpecPt.2.1] at hp
        rw [trivialFibrations, hSpecBool.2.2.1, hSpecBool.2.1]
        exact ⟨fun _ ↦ by simpa only [restriction_map_component] using hp.1 PUnit.unit,
          fun _ ↦ by simpa only [restriction_map_component] using hp.2 PUnit.unit⟩
      map_trivialCofibration := fun U W i hi ↦ by
        rw [← fibrations_llp] at hi ⊢
        intro X Y p hp
        apply (conicalColimitTerminalAdj.hasLiftingProperty_iff i p).2
        apply hi
        rw [hSpecPt.2.2.1] at hp
        rw [hSpecBool.2.2.1]
        exact fun _ ↦ by simpa only [restriction_map_component] using hp PUnit.unit }
  let P := bifibrantDiagramInclusion.obj swapDiagram₀
  have : IsCofibrant P := isCofibrant_projective_trivialModelSet P
  refine ⟨?_, ?_⟩
  · rw [isRepresentedConicalHomotopyColimit_bifibrant_iff trivialExc trivialComb trivialEnr
        goodConicalCocone₀,
      isEnrichedHomotopyLeftKan_iff_of_same_rightAdjoint _ conicalColimitTerminalAdj
        (G := conicalPointDiagram boolBif.obj),
      isEnrichedHomotopyLeftKan_iff_of_replacement hQuillen
        (G := conicalPointDiagram boolBif.obj)
        (bifibrantDiagramInclusion.map goodConicalCocone₀) (𝟙 P),
      weakEquivalence_iff, hSpecPt.2.1]
    intro x
    dsimp only [conicalColimitTerminalAdj, includeTargetRightAdj]
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    change weakEquivalences TrivialModelSet
      (component (includeTargetRightInvFun (G := P) (F := conicalPointDiagram boolBif.obj)
        (𝟙 P ≫ bifibrantDiagramInclusion.map goodConicalCocone₀)) x)
    dsimp only [includeTargetRightInvFun]
    rw [component_homOfOrdinaryComponents, Category.id_comp, component_bifibrantDiagramInclusion_map]
    dsimp only [goodConicalCocone₀]
    rw [component_homOfOrdinaryComponents]
    exact (weakEquivalences TrivialModelSet).id_mem _
  · rw [isRepresentedConicalHomotopyColimit_bifibrant_iff trivialExc trivialComb trivialEnr
        badConicalCocone₀,
      isEnrichedHomotopyLeftKan_iff_of_same_rightAdjoint _ conicalColimitTerminalAdj
        (G := conicalPointDiagram boolBif.obj),
      isEnrichedHomotopyLeftKan_iff_of_replacement hQuillen
        (G := conicalPointDiagram boolBif.obj)
        (bifibrantDiagramInclusion.map badConicalCocone₀) (𝟙 P),
      weakEquivalence_iff, hSpecPt.2.1]
    intro h
    have hPt := h PUnit.unit
    dsimp only [conicalColimitTerminalAdj, includeTargetRightAdj] at hPt
    rw [Adjunction.mkOfHomEquiv_homEquiv] at hPt
    change weakEquivalences TrivialModelSet
      (component (includeTargetRightInvFun (G := P) (F := conicalPointDiagram boolBif.obj)
        (𝟙 P ≫ bifibrantDiagramInclusion.map badConicalCocone₀)) PUnit.unit) at hPt
    dsimp only [includeTargetRightInvFun] at hPt
    rw [component_homOfOrdinaryComponents, Category.id_comp,
      component_bifibrantDiagramInclusion_map] at hPt
    dsimp only [badConicalCocone₀] at hPt
    rw [component_homOfOrdinaryComponents] at hPt
    exact not_isIso_constFalse ((trivialModelStructure_weakEquivalence_iff TrivialModelSet _).1
      ((weakEquivalence_iff _).2 hPt))

/-! ### 3. Negative ambient witness (`AllWeakModelSet` vs `(AllWeakModelSet)°`) -/

/-- Instantiating the negative comparison of HTT Remark A.3.3.14: `allWeakEmptyToPointCone` in
`AllWeakModelSet` satisfies the model-categorical homotopy right Kan extension test and every
bifibrant probe test in `(AllWeakModelSet)°`, yet fails the represented right Kan and conical
homotopy limit tests when all objects of `AllWeakModelSet` are tested. -/
theorem ambient_vs_bifibrant_disagreement_witness :
    letI := isMonoidalModelCategory_of_isExcellent isExcellentModelCategory_trivialModelSet
    let hV_comb := isCombinatorialModelCategory_of_isExcellent
      isExcellentModelCategory_trivialModelSet
    letI : (homTestRestriction TrivialModelSet
        (conicalIndexToPoint (W := TrivialModelSet) (J := PUnit.{1}))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent isExcellentModelCategory_trivialModelSet
        conicalIndexToPoint
    (letI := canonicalInjectiveDiagramModel (C := PUnit.{1})
       isExcellentModelCategory_trivialModelSet.allCofibrant
       isCombinatorialModelCategory_allWeakModelSet isEnrichedModelCategory_allWeakModelSet
     IsHomotopyRightKan
       (canonicalExtensionRightAdjunction isCombinatorialModelCategory_allWeakModelSet
         isEnrichedModelCategory_allWeakModelSet
         (conicalIndexToPoint (W := TrivialModelSet) (J := PUnit.{1})))
       allWeakEmptyToPointCone) ∧
    (letI := canonicalInjectiveDiagramModel (C := PUnit.{1})
       isExcellentModelCategory_trivialModelSet.allCofibrant hV_comb isEnrichedModelCategory_self
     ∀ a₀ : BifibrantSubcategory AllWeakModelSet,
       IsHomotopyRightKan
         (canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self
           (conicalIndexToPoint (W := TrivialModelSet) (J := PUnit.{1})))
         (representedHomKanTransformation a₀.obj allWeakEmptyToPointCone)) ∧
    ¬ IsRepresentedHomotopyRightKan allWeakEmptyToPointCone ∧
    ¬ IsRepresentedConicalHomotopyLimit allWeakEmptyToPointCone :=
  ⟨ambient_representedHomotopyRightKan_disagreement.2.2.2.2.2.1,
    bifibrantProbes_pass_allWeakEmptyToPointCone,
    ambient_representedHomotopyRightKan_disagreement.2.2.2.2.2.2.1,
    ambient_representedHomotopyRightKan_disagreement.2.2.2.2.2.2.2⟩

end

end HigherToposTheory.Examples.BifibrantHomotopyKanComparison
