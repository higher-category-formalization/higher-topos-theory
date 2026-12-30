module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.EnrichedRightKanCanonical
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory

/-!
# Canonical homotopy right Kan extension test over Kan–Quillen simplicial sets

A non-trivial moving witness exercising HTT Proposition A.3.3.12
(`isHomotopyRightKan_tfae_canonical` and
`isHomotopyRightKan_tfae_canonical_exists_replacement`) with the excellent
Kan–Quillen model category `SSet.{0}`, its canonical A.3.3.2 injective and
projective diagram model structures, and its canonical A.3.3.7 right adjoint
`canonicalExtensionRight`.

The index functor `f : PUnit ⟶ Bool` includes the target vertex `true` of the
walking arrow `false ⟶ true` (enriched over `SSet.{0}`). Its canonical A.3.3.7
right adjoint `f_*` is canonically isomorphic to pullback along the collapse
`r : Bool ⟶ PUnit`, so `f_*` evaluates a diagram `F` on `PUnit` to the constant
diagram at `F(unit)` on `Bool`.

* **Positive witness**: Taking `F(unit)` to be the non-contractible two-point
  Kan complex `const Bool`, the canonical comparison `η_good : r^* F ⟶ f_* F`
  exhibits `r^* F` as a homotopy right Kan extension, so Proposition A.3.3.12
  certifies conditions (2) and (3) for every cofibrant (resp. bifibrant)
  simplicial set `a`.
* **Negative witness**: Taking the genuinely moving projectively fibrant diagram
  `G_bad` with `G_bad(false) = Δ[0]`, `G_bad(true) = const Bool`, and transition
  arrow picking `false : Bool`, the map `η_bad : G_bad ⟶ f_* F` is the identity
  at `true` but fails to be a weak equivalence at `false`. Proposition A.3.3.12
  concludes that condition (3) fails.
-/

open CategoryTheory Category Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra
  MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedModel
open scoped Simplicial MonoidalClosed

namespace HigherToposTheory.Examples.EnrichedRightKanCanonical

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  EnrichedOrdinaryCategory.toEnrichedCategory

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance : IsMonoidalModelCategory SSet.{0} := kanQuillen_isMonoidalModelCategory

private theorem kanExcellent : IsExcellentModelCategory SSet.{0} :=
  isExcellentModelCategory_kan

private theorem kanComb : IsCombinatorialModelCategory.{0} SSet.{0} :=
  isCombinatorialModelCategory_of_isExcellent kanExcellent

private theorem kanEnr : IsEnrichedModelCategory SSet.{0} SSet.{0} :=
  isEnrichedModelCategory_self

private def isInitialTensorLeft (K : SSet.{0}) : IsInitial ((⊥_ SSet.{0}) ⊗ K) :=
  letI : (tensorRight K).IsLeftAdjoint := IsMonoidalModelCategory.tensorRight_isLeftAdjoint K
  IsInitial.ofIso initialIsInitial (PreservesInitial.iso (tensorRight K)).symm

private def isInitialTensorRight (K : SSet.{0}) : IsInitial (K ⊗ (⊥_ SSet.{0})) :=
  letI : (tensorLeft K).IsLeftAdjoint := IsMonoidalModelCategory.tensorLeft_isLeftAdjoint K
  IsInitial.ofIso initialIsInitial (PreservesInitial.iso (tensorLeft K)).symm

private def isInitialRightMid (A C : SSet.{0}) : IsInitial (A ⊗ ((⊥_ SSet.{0}) ⊗ C)) :=
  letI : (tensorLeft A).IsLeftAdjoint := IsMonoidalModelCategory.tensorLeft_isLeftAdjoint A
  IsInitial.ofIso initialIsInitial
    ((PreservesInitial.iso (tensorLeft A)).symm ≪≫
      (tensorLeft A).mapIso (initialIsInitial.uniqueUpToIso (isInitialTensorLeft C)))

private def isInitialRightRight (A B : SSet.{0}) : IsInitial (A ⊗ (B ⊗ ⊥_ SSet.{0})) :=
  letI : (tensorLeft A).IsLeftAdjoint := IsMonoidalModelCategory.tensorLeft_isLeftAdjoint A
  IsInitial.ofIso initialIsInitial
    ((PreservesInitial.iso (tensorLeft A)).symm ≪≫
      (tensorLeft A).mapIso (initialIsInitial.uniqueUpToIso (isInitialTensorRight B)))

private local instance : EnrichedCategory SSet.{0} PUnit.{1} where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 (𝟙_ SSet.{0})
  comp _ _ _ := (λ_ (𝟙_ SSet.{0})).hom
  id_comp _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  comp_id _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  assoc _ _ _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

/-- The walking arrow `false ⟶ true` enriched in `SSet.{0}`. -/
private def arrowHom (x y : Bool) : SSet.{0} :=
  match x, y with
  | true, false => ⊥_ SSet.{0}
  | _, _ => 𝟙_ SSet.{0}

private local instance : EnrichedCategory SSet.{0} Bool where
  Hom := arrowHom
  id x := match x with
    | false => 𝟙 (𝟙_ SSet.{0})
    | true => 𝟙 (𝟙_ SSet.{0})
  comp x y z := match x, y, z with
    | false, false, false => (λ_ (𝟙_ SSet.{0})).hom
    | false, false, true => (λ_ (𝟙_ SSet.{0})).hom
    | false, true, true => (λ_ (𝟙_ SSet.{0})).hom
    | true, true, true => (λ_ (𝟙_ SSet.{0})).hom
    | false, true, false => (isInitialTensorRight (𝟙_ SSet.{0})).to _
    | true, false, false => (isInitialTensorLeft (𝟙_ SSet.{0})).to _
    | true, false, true => (isInitialTensorLeft (𝟙_ SSet.{0})).to _
    | true, true, false => (isInitialTensorRight (𝟙_ SSet.{0})).to _
  id_comp x y := by
    cases x <;> cases y
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    · exact initialIsInitial.hom_ext _ _
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  comp_id x y := by
    cases x <;> cases y
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    · exact initialIsInitial.hom_ext _ _
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  assoc w x y z := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      · dsimp only [arrowHom]
        first
        | exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
        | exact (isInitialTensorLeft _).hom_ext _ _
        | exact (isInitialRightMid _ _).hom_ext _ _
        | exact (isInitialRightRight _ _).hom_ext _ _

/-- Include the target vertex `true` into the walking arrow `false ⟶ true`. -/
private def includeTarget : EnrichedFunctor SSet.{0} PUnit.{1} Bool where
  obj _ := true
  map _ _ := 𝟙 (𝟙_ SSet.{0})
  map_id _ := rfl
  map_comp _ _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

/-- Collapse the walking arrow `false ⟶ true` to a point. -/
private def collapse : EnrichedFunctor SSet.{0} Bool PUnit.{1} where
  obj _ := PUnit.unit
  map x y := match x, y with
    | true, false => initial.to (𝟙_ SSet.{0})
    | false, false => 𝟙 (𝟙_ SSet.{0})
    | false, true => 𝟙 (𝟙_ SSet.{0})
    | true, true => 𝟙 (𝟙_ SSet.{0})
  map_id x := by cases x <;> rfl
  map_comp x y z := by
    cases x <;> cases y <;> cases z <;>
      exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

/-- For any diagram `G` on the walking arrow, the transition map `G(false) ⟶ G(true)`. -/
private def transitionMap (G : EnrichedFunctorCategory SSet.{0} Bool SSet.{0}) :
    G.toEnrichedFunctor.obj false ⟶ G.toEnrichedFunctor.obj true :=
  (eHomEquiv SSet.{0}).symm (G.toEnrichedFunctor.map false true)

private theorem eHomEquiv_transitionMap (G : EnrichedFunctorCategory SSet.{0} Bool SSet.{0}) :
    eHomEquiv SSet.{0} (transitionMap G) = G.toEnrichedFunctor.map false true :=
  (eHomEquiv SSet.{0}).apply_symm_apply _

private theorem map_id_punit (H : EnrichedFunctorCategory SSet.{0} PUnit.{1} SSet.{0}) :
    H.toEnrichedFunctor.map PUnit.unit PUnit.unit =
      eId SSet.{0} (H.toEnrichedFunctor.obj PUnit.unit) := by
  have h := H.toEnrichedFunctor.map_id PUnit.unit
  change 𝟙 (𝟙_ SSet.{0}) ≫ H.toEnrichedFunctor.map PUnit.unit PUnit.unit = _ at h
  rw [Category.id_comp] at h
  exact h

private theorem map_id_bool_false (H : EnrichedFunctorCategory SSet.{0} Bool SSet.{0}) :
    H.toEnrichedFunctor.map false false = eId SSet.{0} (H.toEnrichedFunctor.obj false) := by
  have h := H.toEnrichedFunctor.map_id false
  change 𝟙 (𝟙_ SSet.{0}) ≫ H.toEnrichedFunctor.map false false = _ at h
  rw [Category.id_comp] at h
  exact h

private theorem map_id_bool_true (H : EnrichedFunctorCategory SSet.{0} Bool SSet.{0}) :
    H.toEnrichedFunctor.map true true = eId SSet.{0} (H.toEnrichedFunctor.obj true) := by
  have h := H.toEnrichedFunctor.map_id true
  change 𝟙 (𝟙_ SSet.{0}) ≫ H.toEnrichedFunctor.map true true = _ at h
  rw [Category.id_comp] at h
  exact h

private theorem eId_whiskerLeft_eq_eId_whiskerRight {X Y : SSet.{0}} (u : X ⟶ Y) :
    eId SSet.{0} X ≫ eHomWhiskerLeft SSet.{0} X u =
      eId SSet.{0} Y ≫ eHomWhiskerRight SSet.{0} u Y := by
  rw [← eHomEquiv_id, ← eHomEquiv_id,
    ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
    Category.id_comp, Category.comp_id]

private theorem comp_whiskerLeft_eq_eId_whiskerRight {X Y Z : SSet.{0}} (u : X ⟶ Y) (v : Y ⟶ Z) :
    eHomEquiv SSet.{0} u ≫ eHomWhiskerLeft SSet.{0} X v =
      eId SSet.{0} Z ≫ eHomWhiskerRight SSet.{0} (u ≫ v) Z := by
  rw [← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
    Category.comp_id]

/-- Explicit adjunction `includeTarget^* ⊣ collapse^*`, identifying the canonical
A.3.3.7 right adjoint of restriction along `includeTarget`. -/
private def explicitAdj :
    restriction SSet.{0} includeTarget ⊣ restriction SSet.{0} collapse :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun G F ↦
      { toFun := fun α ↦
          homOfOrdinaryComponents
            (fun b ↦ match b with
              | false => transitionMap G ≫ component α PUnit.unit
              | true => component α PUnit.unit)
            (fun x y ↦ by
              cases x <;> cases y
              · rw [map_id_bool_false G,
                  map_id_bool_false ((restriction SSet.{0} collapse).obj F)]
                exact eId_whiskerLeft_eq_eId_whiskerRight _
              · have hF : ((restriction SSet.{0} collapse).obj F).toEnrichedFunctor.map false true =
                    eId SSet.{0} (F.toEnrichedFunctor.obj PUnit.unit) := by
                  change 𝟙 (𝟙_ SSet.{0}) ≫ F.toEnrichedFunctor.map PUnit.unit PUnit.unit = _
                  rw [Category.id_comp]
                  exact map_id_punit F
                rw [← eHomEquiv_transitionMap G, hF]
                exact comp_whiskerLeft_eq_eId_whiskerRight _ _
              · exact initialIsInitial.hom_ext _ _
              · rw [map_id_bool_true G,
                  map_id_bool_true ((restriction SSet.{0} collapse).obj F)]
                exact eId_whiskerLeft_eq_eId_whiskerRight _)
        invFun := fun β ↦
          homOfOrdinaryComponents (fun _ ↦ component β true) (fun x y ↦ by
            cases x; cases y
            rw [map_id_punit ((restriction SSet.{0} includeTarget).obj G),
              map_id_punit F]
            exact eId_whiskerLeft_eq_eId_whiskerRight _)
        left_inv := fun α ↦ ordinaryComponent_ext fun x ↦ by
          cases x
          simp only [component_homOfOrdinaryComponents]
        right_inv := fun β ↦ ordinaryComponent_ext fun b ↦ by
          cases b
          · simp only [component_homOfOrdinaryComponents]
            have hnat := component_naturality β false true
            have hF : ((restriction SSet.{0} collapse).obj F).toEnrichedFunctor.map false true =
                eId SSet.{0} (F.toEnrichedFunctor.obj PUnit.unit) := by
              change 𝟙 (𝟙_ SSet.{0}) ≫ F.toEnrichedFunctor.map PUnit.unit PUnit.unit = _
              rw [Category.id_comp]
              exact map_id_punit F
            change G.toEnrichedFunctor.map false true ≫
                eHomWhiskerLeft SSet.{0} (G.toEnrichedFunctor.obj false) (component β true) =
              ((restriction SSet.{0} collapse).obj F).toEnrichedFunctor.map false true ≫
                eHomWhiskerRight SSet.{0} (component β false) (F.toEnrichedFunctor.obj PUnit.unit)
              at hnat
            rw [← eHomEquiv_transitionMap G, hF, ← eHomEquiv_id,
              ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
              Category.comp_id] at hnat
            exact (eHomEquiv SSet.{0}).injective hnat
          · simp only [component_homOfOrdinaryComponents] }
    homEquiv_naturality_left_symm := fun {G' G F} g β ↦ ordinaryComponent_ext fun x ↦ by
      cases x
      simp only [Equiv.coe_fn_symm_mk, component_homOfOrdinaryComponents, component_comp,
        restriction_map_component]
      rfl
    homEquiv_naturality_right := fun {G F F'} α h ↦ ordinaryComponent_ext fun b ↦ by
      cases b <;>
        simp only [Equiv.coe_fn_mk, component_homOfOrdinaryComponents, component_comp,
          restriction_map_component, Category.assoc] }

/-- Canonical isomorphism between the A.3.3.7 right Kan extension and `collapse^*`. -/
private def canonicalRightIso :
    canonicalExtensionRight kanComb kanEnr includeTarget ≅ restriction SSet.{0} collapse :=
  (canonicalExtensionRightAdjunction kanComb kanEnr includeTarget).rightAdjointUniq explicitAdj

/-- The canonical A.3.3.7 right adjoint preserves all diagram weak equivalences here. -/
private theorem canonicalExtensionRight_map_weakEquivalence
    (MP : ModelCategory (EnrichedFunctorCategory SSet.{0} PUnit.{1} SSet.{0}))
    (MB : ModelCategory (EnrichedFunctorCategory SSet.{0} Bool SSet.{0}))
    (hP : letI := MP; HasInjectiveClasses (V := SSet.{0}) (C := PUnit.{1}) (A := SSet.{0}))
    (hB : letI := MB; HasInjectiveClasses (V := SSet.{0}) (C := Bool) (A := SSet.{0}))
    {F₁ F₂ : EnrichedFunctorCategory SSet.{0} PUnit.{1} SSet.{0}}
    (i : F₁ ⟶ F₂) (hi : letI := MP; WeakEquivalence i) :
    letI := MB
    WeakEquivalence ((canonicalExtensionRight kanComb kanEnr includeTarget).map i) := by
  let := MP
  let := MB
  have hi' : weakEquivalences SSet.{0} (component i PUnit.unit) :=
    (hP.weq ▸ (weakEquivalence_iff i).1 hi) PUnit.unit
  have hr : WeakEquivalence ((restriction SSet.{0} collapse).map i) := by
    rw [weakEquivalence_iff, hB.weq]
    intro b
    rw [restriction_map_component]
    exact hi'
  have hnat : (canonicalExtensionRight kanComb kanEnr includeTarget).map i ≫
      canonicalRightIso.hom.app F₂ =
      canonicalRightIso.hom.app F₁ ≫ (restriction SSet.{0} collapse).map i :=
    canonicalRightIso.hom.naturality i
  have hfac : (canonicalExtensionRight kanComb kanEnr includeTarget).map i =
      canonicalRightIso.hom.app F₁ ≫ (restriction SSet.{0} collapse).map i ≫
        canonicalRightIso.inv.app F₂ := by
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [hfac]
  infer_instance

/-- Because `f_* ≅ collapse^*` preserves all weak equivalences, a map `η : G ⟶ f_* F`
exhibits `G` as a homotopy right Kan extension iff `η` itself is a weak equivalence. -/
private theorem isHomotopyRightKan_iff_weakEquivalence
    (MP : ModelCategory (EnrichedFunctorCategory SSet.{0} PUnit.{1} SSet.{0}))
    (MB : ModelCategory (EnrichedFunctorCategory SSet.{0} Bool SSet.{0}))
    (hP : letI := MP; HasInjectiveClasses (V := SSet.{0}) (C := PUnit.{1}) (A := SSet.{0}))
    (hB : letI := MB; HasInjectiveClasses (V := SSet.{0}) (C := Bool) (A := SSet.{0}))
    {F : EnrichedFunctorCategory SSet.{0} PUnit.{1} SSet.{0}}
    {G : EnrichedFunctorCategory SSet.{0} Bool SSet.{0}}
    (η : G ⟶ (canonicalExtensionRight kanComb kanEnr includeTarget).obj F) :
    letI := MP
    letI := MB
    IsHomotopyRightKan (canonicalExtensionRightAdjunction kanComb kanEnr includeTarget)
      (((canonicalExtensionRightAdjunction kanComb kanEnr includeTarget).homEquiv G F).symm η) ↔
      WeakEquivalence η := by
  let := MP
  let := MB
  rw [isHomotopyRightKan_symm_iff]
  constructor
  · rintro ⟨F', _, i, hi, hw⟩
    have hmi := canonicalExtensionRight_map_weakEquivalence MP MB hP hB i hi
    exact weakEquivalence_of_postcomp_of_fac (fg := η ≫
      (canonicalExtensionRight kanComb kanEnr includeTarget).map i) rfl
  · intro hη
    let F' := FibrantObject.HoCat.resolutionObj F
    let i : F ⟶ F' := FibrantObject.HoCat.iResolutionObj F
    have hmi := canonicalExtensionRight_map_weakEquivalence MP MB hP hB i inferInstance
    exact ⟨F', inferInstance, i, inferInstance, inferInstance⟩

/-- The non-contractible two-point Kan complex `const Bool`. -/
private abbrev twoPoint : SSet.{0} := (discreteKan Bool).obj

private theorem isFibrant_twoPoint : IsFibrant twoPoint := by
  rw [isFibrant_iff]
  change SSet.KanComplex twoPoint
  infer_instance

private theorem isFibrant_point : IsFibrant (Δ[0] : SSet.{0}) := by
  have : IsIso (terminal.from (Δ[0] : SSet.{0})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  rw [isFibrant_iff]
  infer_instance

private theorem leftUnitor_hom_comp_eHomEquiv_comp {X Y Z : SSet.{0}} (u : X ⟶ Y) (v : Y ⟶ Z) :
    (λ_ (𝟙_ SSet.{0})).hom ≫ eHomEquiv SSet.{0} (u ≫ v) =
      (eHomEquiv SSet.{0} u ⊗ₘ eHomEquiv SSet.{0} v) ≫ eComp SSet.{0} X Y Z :=
  (Iso.eq_inv_comp (λ_ (𝟙_ SSet.{0}))).1 (eHomEquiv_comp SSet.{0} u v)

/-- Diagram on `PUnit` with value the two-point Kan complex `twoPoint`. -/
private def twoPointDiagram : EnrichedFunctorCategory SSet.{0} PUnit.{1} SSet.{0} :=
  of {
    obj _ := twoPoint
    map _ _ := eId SSet.{0} twoPoint
    map_id _ := Category.id_comp _
    map_comp _ _ _ := by
      change (λ_ (𝟙_ SSet.{0})).hom ≫ eId SSet.{0} twoPoint = _
      simpa only [eHomEquiv_id, Category.id_comp] using
        leftUnitor_hom_comp_eHomEquiv_comp (𝟙 twoPoint) (𝟙 twoPoint) }

private theorem twoPointDiagram_projectivelyFibrant :
    letI := canonicalProjectiveDiagramModel (C := PUnit.{1}) kanExcellent.allCofibrant
      kanComb kanEnr
    IsFibrant twoPointDiagram := by
  rw [canonicalProjectiveDiagramModel_isFibrant_iff]
  intro _
  exact isFibrant_twoPoint

/-- Positive witness: `G_good = collapse^* twoPointDiagram` with the canonical isomorphism
`η_good : G_good ⟶ f_* twoPointDiagram`. -/
private def goodDiagram : EnrichedFunctorCategory SSet.{0} Bool SSet.{0} :=
  (restriction SSet.{0} collapse).obj twoPointDiagram

private def goodMap :
    goodDiagram ⟶
      (canonicalExtensionRight kanComb kanEnr includeTarget).obj twoPointDiagram :=
  canonicalRightIso.inv.app twoPointDiagram

private theorem goodDiagram_projectivelyFibrant :
    letI := canonicalProjectiveDiagramModel (C := Bool) kanExcellent.allCofibrant
      kanComb kanEnr
    IsFibrant goodDiagram := by
  rw [canonicalProjectiveDiagramModel_isFibrant_iff]
  intro _
  exact isFibrant_twoPoint

/-- Positive witness for HTT Proposition A.3.3.12: `goodMap` exhibits `goodDiagram` as a
homotopy right Kan extension of `twoPointDiagram`, hence for every cofibrant (and every
bifibrant) simplicial set `a`, the induced map `(goodMap)_a` on represented Hom diagrams
exhibits a homotopy right Kan extension in `SSet^Bool`. -/
example :
    letI := canonicalInjectiveDiagramModel (C := PUnit.{1}) kanExcellent.allCofibrant
      kanComb kanEnr
    letI := canonicalInjectiveDiagramModel (C := Bool) kanExcellent.allCofibrant
      kanComb kanEnr
    let adj := canonicalExtensionRightAdjunction kanComb kanEnr includeTarget
    ∀ (a : SSet.{0}) [IsCofibrant a],
      IsHomotopyRightKan adj
        ((adj.homEquiv _ _).symm (representedHomKanMap a adj adj goodMap)) := by
  let MP := canonicalInjectiveDiagramModel (C := PUnit.{1}) kanExcellent.allCofibrant kanComb kanEnr
  let MB := canonicalInjectiveDiagramModel (C := Bool) kanExcellent.allCofibrant kanComb kanEnr
  have htfae := isHomotopyRightKan_tfae_canonical kanExcellent kanComb kanEnr includeTarget
    goodMap twoPointDiagram_projectivelyFibrant goodDiagram_projectivelyFibrant
  dsimp only
  refine (htfae.out 1 2).1 ?_
  rw [isHomotopyRightKan_iff_weakEquivalence MP MB
    (canonicalInjectiveDiagramModel_hasInjectiveClasses (C := PUnit.{1})
      kanExcellent.allCofibrant kanComb kanEnr)
    (canonicalInjectiveDiagramModel_hasInjectiveClasses (C := Bool)
      kanExcellent.allCofibrant kanComb kanEnr)]
  dsimp only [goodMap]
  infer_instance

/-- The inclusion of the `false` vertex into the two-point Kan complex `twoPoint`. -/
private def pickFalse : (Δ[0] : SSet.{0}) ⟶ twoPoint where
  app _ := ↾fun _ ↦ false
  naturality _ _ _ := rfl

/-- `pickFalse` is not a Kan–Quillen weak equivalence, because `true` is not in the image of
`mapπ₀ pickFalse`. -/
private theorem not_weakEquivalence_pickFalse : ¬ WeakEquivalence pickFalse := by
  intro hw
  have hge : simplicialGeometricWeakEquivalences.{0} pickFalse :=
    (weakEquivalence_iff pickFalse).1 hw
  have hb : Function.Bijective (mapπ₀ pickFalse) :=
    (isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components _ hge)
  obtain ⟨c, hc⟩ := hb.2 (π₀.mk (X := twoPoint) true)
  obtain ⟨v, rfl⟩ := c.mk_surjective
  rw [mapπ₀_mk] at hc
  have heq : (false : Bool) = true :=
    congrArg (π₀.lift (fun x : twoPoint _⦋0⦌ ↦ (x : Bool)) fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq) hc
  exact Bool.false_ne_true heq

/-- A genuinely moving projectively fibrant diagram on `false ⟶ true`:
`G_bad(false) = Δ[0]`, `G_bad(true) = twoPoint`, with transition arrow `pickFalse`. -/
private def badDiagram : EnrichedFunctorCategory SSet.{0} Bool SSet.{0} :=
  of {
    obj := fun b ↦ match b with
      | false => (Δ[0] : SSet.{0})
      | true => twoPoint
    map := fun x y ↦ match x, y with
      | false, false => eId SSet.{0} (Δ[0] : SSet.{0})
      | false, true => eHomEquiv SSet.{0} pickFalse
      | true, false => initial.to _
      | true, true => eId SSet.{0} twoPoint
    map_id := fun x ↦ by cases x <;> exact Category.id_comp _
    map_comp := fun x y z ↦ by
      cases x <;> cases y <;> cases z
      · change (λ_ (𝟙_ SSet.{0})).hom ≫ eId SSet.{0} (Δ[0] : SSet.{0}) = _
        simpa only [eHomEquiv_id, Category.id_comp] using
          leftUnitor_hom_comp_eHomEquiv_comp (𝟙 (Δ[0] : SSet.{0})) (𝟙 (Δ[0] : SSet.{0}))
      · change (λ_ (𝟙_ SSet.{0})).hom ≫ eHomEquiv SSet.{0} pickFalse = _
        simpa only [eHomEquiv_id, Category.id_comp] using
          leftUnitor_hom_comp_eHomEquiv_comp (𝟙 (Δ[0] : SSet.{0})) pickFalse
      · exact (isInitialTensorRight (𝟙_ SSet.{0})).hom_ext _ _
      · change (λ_ (𝟙_ SSet.{0})).hom ≫ eHomEquiv SSet.{0} pickFalse = _
        simpa only [eHomEquiv_id, Category.comp_id] using
          leftUnitor_hom_comp_eHomEquiv_comp pickFalse (𝟙 twoPoint)
      · exact (isInitialTensorLeft (𝟙_ SSet.{0})).hom_ext _ _
      · exact (isInitialTensorLeft (𝟙_ SSet.{0})).hom_ext _ _
      · exact (isInitialTensorRight (𝟙_ SSet.{0})).hom_ext _ _
      · change (λ_ (𝟙_ SSet.{0})).hom ≫ eId SSet.{0} twoPoint = _
        simpa only [eHomEquiv_id, Category.id_comp] using
          leftUnitor_hom_comp_eHomEquiv_comp (𝟙 twoPoint) (𝟙 twoPoint) }

private theorem badDiagram_projectivelyFibrant :
    letI := canonicalProjectiveDiagramModel (C := Bool) kanExcellent.allCofibrant
      kanComb kanEnr
    IsFibrant badDiagram := by
  rw [canonicalProjectiveDiagramModel_isFibrant_iff]
  intro b
  cases b
  · exact isFibrant_point
  · exact isFibrant_twoPoint

/-- The map `badDiagram ⟶ goodDiagram`: `pickFalse` at `false` and `𝟙 twoPoint` at `true`. -/
private def badToGood : badDiagram ⟶ goodDiagram :=
  homOfOrdinaryComponents
    (fun b ↦ match b with
      | false => pickFalse
      | true => 𝟙 twoPoint)
    (fun x y ↦ by
      cases x <;> cases y
      · change eId SSet.{0} (Δ[0] : SSet.{0}) ≫ eHomWhiskerLeft SSet.{0} _ pickFalse =
          (𝟙 (𝟙_ SSet.{0}) ≫ eId SSet.{0} twoPoint) ≫ eHomWhiskerRight SSet.{0} pickFalse twoPoint
        rw [Category.id_comp]
        exact eId_whiskerLeft_eq_eId_whiskerRight pickFalse
      · change eHomEquiv SSet.{0} pickFalse ≫ eHomWhiskerLeft SSet.{0} _ (𝟙 twoPoint) =
          (𝟙 (𝟙_ SSet.{0}) ≫ eId SSet.{0} twoPoint) ≫ eHomWhiskerRight SSet.{0} pickFalse twoPoint
        rw [Category.id_comp, ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerLeft,
          ← eHomEquiv_comp_eHomWhiskerRight, Category.comp_id]
      · exact initialIsInitial.hom_ext _ _
      · change eId SSet.{0} twoPoint ≫ eHomWhiskerLeft SSet.{0} _ (𝟙 twoPoint) =
          (𝟙 (𝟙_ SSet.{0}) ≫ eId SSet.{0} twoPoint) ≫ eHomWhiskerRight SSet.{0} (𝟙 twoPoint) twoPoint
        rw [Category.id_comp]
        exact eId_whiskerLeft_eq_eId_whiskerRight (𝟙 twoPoint))

/-- The non-Kan map `badMap : badDiagram ⟶ f_* twoPointDiagram`. -/
private def badMap :
    badDiagram ⟶
      (canonicalExtensionRight kanComb kanEnr includeTarget).obj twoPointDiagram :=
  badToGood ≫ goodMap

/-- Negative discriminating witness for HTT Proposition A.3.3.12: `badMap` is NOT a homotopy
right Kan extension (even though it is the identity on the image of `f` at `true`), so
condition (3) fails — there is a bifibrant simplicial set `a` for which `(badMap)_a` fails
to exhibit a homotopy right Kan extension. -/
example :
    letI := canonicalInjectiveDiagramModel (C := PUnit.{1}) kanExcellent.allCofibrant
      kanComb kanEnr
    letI := canonicalInjectiveDiagramModel (C := Bool) kanExcellent.allCofibrant
      kanComb kanEnr
    let adj := canonicalExtensionRightAdjunction kanComb kanEnr includeTarget
    ¬ (∀ (a : SSet.{0}) [IsCofibrant a] [IsFibrant a],
      IsHomotopyRightKan adj
        ((adj.homEquiv _ _).symm (representedHomKanMap a adj adj badMap))) := by
  let MP := canonicalInjectiveDiagramModel (C := PUnit.{1}) kanExcellent.allCofibrant kanComb kanEnr
  let MB := canonicalInjectiveDiagramModel (C := Bool) kanExcellent.allCofibrant kanComb kanEnr
  have htfae := isHomotopyRightKan_tfae_canonical kanExcellent kanComb kanEnr includeTarget
    badMap twoPointDiagram_projectivelyFibrant badDiagram_projectivelyFibrant
  dsimp only
  intro h3
  have h1 := (htfae.out 3 1).1 h3
  have hP := canonicalInjectiveDiagramModel_hasInjectiveClasses (C := PUnit.{1})
    kanExcellent.allCofibrant kanComb kanEnr
  have hB := canonicalInjectiveDiagramModel_hasInjectiveClasses (C := Bool)
    kanExcellent.allCofibrant kanComb kanEnr
  have hw : WeakEquivalence badMap :=
    (isHomotopyRightKan_iff_weakEquivalence MP MB hP hB badMap).1 h1
  have hgood : WeakEquivalence goodMap := by
    dsimp only [goodMap]
    infer_instance
  have hbg : WeakEquivalence badToGood :=
    weakEquivalence_of_postcomp_of_fac (g := goodMap) (fg := badMap) rfl
  have hfalse : WeakEquivalence (component badToGood false) :=
    (weakEquivalence_iff _).2 ((hB.weq ▸ (weakEquivalence_iff badToGood).1 hbg) false)
  rw [badToGood, component_homOfOrdinaryComponents] at hfalse
  exact not_weakEquivalence_pickFalse hfalse

end

end HigherToposTheory.Examples.EnrichedRightKanCanonical
