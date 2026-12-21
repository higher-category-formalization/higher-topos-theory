module

import all Examples.DerivedQuillenAdjunction
import HigherToposTheory.Chapter5.DerivedQuillenSimplicialModels

/-! The reviewed walking-arrow input with its objects in Type 1 and its
original simplicial Homs in SSet.{0}. The two original replacements remain
nonisomorphisms after raising only the object universe. -/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits MonoidalCategory
open MorphismProperty HigherToposTheory.SplitUniverseQuillen
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

set_option maxHeartbeats 900000

set_option quotPrecheck false in
local notation "V" => SSet.{0}
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment SSet.{0}

private def ObjectLift (C : Type) : Type 1 := ULift.{1} C

private instance (C : Type) [EnrichedCategory V C] : EnrichedCategory V (ObjectLift C) where
  Hom x y := x.down ⟶[V] y.down
  id x := eId V x.down
  comp a b c := eComp V a.down b.down c.down
  id_comp a b := e_id_comp V a.down b.down
  comp_id a b := e_comp_id V a.down b.down
  assoc a b c d := e_assoc V a.down b.down c.down d.down

private def lower (C : Type) [EnrichedCategory V C] : U (ObjectLift C) ≌ U C where
  functor :=
    { obj := fun a ↦ a.down
      map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun a ↦ ⟨a⟩
      map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {X Y} f ↦ by
    change f ≫ 𝟙 Y = 𝟙 X ≫ f
    rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {X Y} f ↦ by
    change f ≫ 𝟙 Y = 𝟙 X ≫ f
    rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp X := by
    let a := ForgetEnrichment.of (C := C) V ((ForgetEnrichment.to (C := ObjectLift C) V X).down)
    change 𝟙 a ≫ 𝟙 a = 𝟙 a
    exact Category.id_comp _

variable (C : Type) [EnrichedCategory V C] [ModelCategory (U C)]

private instance : CategoryWithCofibrations (U (ObjectLift C)) :=
  ⟨(cofibrations (U C)).inverseImage (lower C).functor⟩

private instance : CategoryWithFibrations (U (ObjectLift C)) :=
  ⟨(fibrations (U C)).inverseImage (lower C).functor⟩

private instance : CategoryWithWeakEquivalences (U (ObjectLift C)) :=
  ⟨(weakEquivalences (U C)).inverseImage (lower C).functor⟩

private instance : ModelCategory (U (ObjectLift C)) :=
  ModelCategory.transport (lower C) rfl rfl rfl

set_option backward.isDefEq.respectTransparency false in
private def objectLiftHomAxioms {B : SmallSimplicialCategory.{0}} [ModelCategory (U B)]
    (h : SimplicialModelHomAxiom B) : HomAxioms (ObjectLift B) where
  homTerminal a := by
    let E := (lower B).functor
    let ht := terminalIsTerminal.isTerminalObj E (⊤_ (U (ObjectLift B)))
    exact (h.homTerminal (E.obj a)).ofIso
      (((eHomFunctor V (U B)).obj (Opposite.op (E.obj a))).mapIso (terminalIsTerminal.uniqueUpToIso ht))
  initialHom b := by
    let E := (lower B).functor
    let ht := initialIsInitial.isInitialObj E (⊥_ (U (ObjectLift B)))
    exact (h.initialHom (E.obj b)).ofIso
      (((eHomFunctor V (U B)).flip.obj (E.obj b)).mapIso (initialIsInitial.uniqueUpToIso ht).op.symm)
  gap i p ci fp := by
    let E := (lower B).functor
    let : Cofibration (E.map i) := ⟨ci.1⟩
    let : Fibration (E.map p) := ⟨fp.1⟩
    have hEq : homGap (ObjectLift B) i p = simplicialModelHomGap (E.map i) (E.map p) := rfl
    rw [hEq]
    have hk := h.homGap (E.map i) (E.map p)
    exact ⟨hk.1, fun he ↦ hk.2 (he.elim (fun h ↦ .inl ⟨h.1⟩) (fun h ↦ .inr ⟨h.1⟩))⟩

private def objectLiftFunctor {B D : Type} [EnrichedCategory V B] [EnrichedCategory V D]
    (F : EnrichedFunctor V B D) : EnrichedFunctor V (ObjectLift B) (ObjectLift D) where
  obj x := ⟨F.obj x.down⟩
  map a b := F.map a.down b.down
  map_id a := F.map_id a.down
  map_comp a b c := F.map_comp a.down b.down c.down

set_option backward.isDefEq.respectTransparency false in
private def objectLiftEnrichedAdjunction {B D : SmallSimplicialCategory.{0}} {F : B ⟶ D} {G : D ⟶ B}
    (A : SimplicialEnrichedAdjunction F G) :
    EnrichedAdjunction (objectLiftFunctor F) (objectLiftFunctor G) where
  counit :=
    { app := fun y ↦ A.counit.app y.down
      naturality := fun x y ↦ A.counit.naturality x.down y.down }
  isIso_mate c d := by
    change IsIso (counitMate F G c.down d.down (A.counit.app d.down))
    rw [← simplicialCounitMate_eq_counitMate F G c.down d.down]
    exact A.isIso_mate c.down d.down

private def objectLiftAdjunction {B D : Type}
    [EnrichedCategory V B] [EnrichedCategory V D]
    {F : EnrichedFunctor V B D} {G : EnrichedFunctor V D B}
    (q : F.forget ⊣ G.forget) : (objectLiftFunctor F).forget ⊣ (objectLiftFunctor G).forget :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun a b ↦ q.homEquiv ((lower B).functor.obj a) ((lower D).functor.obj b)
      homEquiv_naturality_left_symm := fun f g ↦ q.homEquiv_naturality_left_symm f g
      homEquiv_naturality_right := fun f g ↦ q.homEquiv_naturality_right f g }

private theorem objectLiftQuillen {B D : Type} [EnrichedCategory V B] [EnrichedCategory V D]
    [ModelCategory (U B)] [ModelCategory (U D)]
    {F : EnrichedFunctor V B D} {G : EnrichedFunctor V D B}
    {a : F.forget ⊣ G.forget} (q : IsQuillenAdjunction a) : IsQuillenAdjunction (objectLiftAdjunction a) :=
  ⟨fun _ _ i hi ↦ q.map_cofibration i hi, fun _ _ i hi ↦ q.map_trivialCofibration i hi⟩

set_option backward.isDefEq.respectTransparency false in
private theorem cofibrant_iff_lower (a : U (ObjectLift C)) :
    IsCofibrant a ↔ IsCofibrant ((lower C).functor.obj a) :=
  (Iff.intro (fun h ↦ ⟨h.1⟩) (fun h ↦ ⟨h.1⟩)).trans
    (isCofibrant_iff_of_isInitial ((lower C).functor.map (initial.to a))
    (initialIsInitial.isInitialObj (lower C).functor _)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem fibrant_iff_lower (a : U (ObjectLift C)) :
    IsFibrant a ↔ IsFibrant ((lower C).functor.obj a) :=
  (Iff.intro (fun h ↦ ⟨h.1⟩) (fun h ↦ ⟨h.1⟩)).trans
    (isFibrant_iff_of_isTerminal ((lower C).functor.map (terminal.from a))
    (terminalIsTerminal.isTerminalObj (lower C).functor _)).symm

set_option backward.isDefEq.respectTransparency false in
private def objLiftBifibrant {B : SmallSimplicialCategory.{0}} [ModelCategory (U B)]
    (a : DerivedQuillenAdjunction.bifibrant B) : BifibrantCategory (ObjectLift B) :=
  ⟨⟨a.val⟩, (cofibrant_iff_lower B _).2 a.property.1, (fibrant_iff_lower B _).2 a.property.2⟩

private local instance : ModelCategory (Underlying (Fin 2)) := allFibrant _
private local instance : ModelCategory (Underlying Bool) := allCofibrant _

attribute [local instance] liftedModel

private def wideLeft := objectLiftFunctor left
private def wideRight := objectLiftFunctor right
private def wideA := objectLiftEnrichedAdjunction enrichedAdj
private theorem wideQuillen : IsQuillenAdjunction (objectLiftAdjunction ordinaryAdj) :=
  objectLiftQuillen quillen
private def wideX := objLiftBifibrant x
private def wideY := objLiftBifibrant y

example : (originalCorrespondence wideLeft).projection ≫ 𝟙 _ =
    (totalIso wideLeft).hom ≫ DerivedQuillenAdjunction.nerveProjection (liftFunctor _ wideLeft) := by
  rw [totalIso_over, Category.comp_id]
  rfl

private abbrev WC := ObjectLift (Disc (Fin 2))
private abbrev WD := ObjectLift (Disc Bool)
private abbrev wideCorrespondence := originalCorrespondence wideLeft

private theorem bot_not_fibrant : ¬ IsFibrant ((originalInverse Bool).obj false) := by
  intro h
  let E := originalEquivalence Bool
  let p := E.inverse.map (homOfLE (show false ≤ true from bot_le))
  have ht : IsTerminal (E.inverse.obj true) :=
    IsTerminal.isTerminalObj E.inverse _ (Preorder.isTerminalTop Bool)
  let hp := (isFibrant_iff_of_isTerminal p ht).1 h
  let ep := @asIso _ _ _ _ p (show IsIso p from hp.mem)
  exact (by decide : ¬ true ≤ false) (leOfHom (E.functor.map ep.inv))

private theorem top_not_cofibrant : ¬ IsCofibrant ((originalInverse (Fin 2)).obj 1) := by
  intro h
  let E := originalEquivalence (Fin 2)
  let i := E.inverse.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  have ht : IsInitial (E.inverse.obj 0) := IsInitial.isInitialObj E.inverse _ (Fin.isInitialZero 2)
  let hi := (isCofibrant_iff_of_isInitial i ht).1 h
  let ei := @asIso _ _ _ _ i (show IsIso i from hi.mem)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (E.functor.map ei.inv))

set_option backward.isDefEq.respectTransparency false in
example : ¬ IsIso (originalLeftReplacement (F := wideLeft) (bifibrantEquiv WC wideX)) := by
  intro h
  let a := bifibrantEquiv WC wideX
  let b := originalLeftObject wideQuillen a
  let : IsIso (originalLeftReplacement (F := wideLeft) a) := h
  let : IsFibrant (FibrantObject.HoCat.resolutionObj (leftValue (F := wideLeft) a)) :=
    (isFibrant_lift_iff (C := WD) b.val).1 b.property.2
  have hb := isFibrant_of_fibration (originalLeftReplacement (F := wideLeft) a)
  exact bot_not_fibrant ((fibrant_iff_lower (Disc Bool) _).1 hb)

set_option backward.isDefEq.respectTransparency false in
example : ¬ IsIso (originalRightReplacement (G := wideRight) (bifibrantEquiv WD wideY)) := by
  intro h
  let b := bifibrantEquiv WD wideY
  let a := originalRightObject wideQuillen b
  let : IsIso (originalRightReplacement (G := wideRight) b) := h
  let : IsCofibrant (CofibrantObject.HoCat.resolutionObj (rightValue (G := wideRight) b)) :=
    (isCofibrant_lift_iff (C := WC) a.val).1 a.property.1
  have ha := isCofibrant_of_cofibration (originalRightReplacement (G := wideRight) b)
  exact top_not_cofibrant ((cofibrant_iff_lower (Disc (Fin 2)) _).1 ha)

-- The two components of the transition cylinders at the original vertices
-- are the edges of these nonisomorphic replacements.
example : ∃ (f : originalNerve.{0, 1} (BifibrantCategory WC) ⟶
      originalNerve.{0, 1} (BifibrantCategory WD))
    (g : originalNerve.{0, 1} (BifibrantCategory WD) ⟶
      originalNerve.{0, 1} (BifibrantCategory WC))
    (K : wideCorrespondence.Cylinder wideCorrespondence.sourceInclusion (f ≫ wideCorrespondence.targetInclusion))
    (J : wideCorrespondence.Cylinder (g ≫ wideCorrespondence.sourceInclusion) wideCorrespondence.targetInclusion),
    IntervalCorrespondence.intervalEdge
        ((simplicialNerveVertexEquiv (U (BifibrantCategory WC))).symm wideX) ≫ K.hom =
      originalLeftEdge wideQuillen wideX ∧
    IntervalCorrespondence.intervalEdge
        ((simplicialNerveVertexEquiv (U (BifibrantCategory WD))).symm wideY) ≫ J.hom =
      originalRightEdge wideQuillen wideA wideY ∧
    originalLeftEdge wideQuillen wideX ≫ wideCorrespondence.projection = 𝟙 _ ∧
    originalRightEdge wideQuillen wideA wideY ≫ wideCorrespondence.projection = 𝟙 _ := by
  obtain ⟨f, g, K, J, hK, hJ⟩ := exists_originalCylinders wideQuillen
    (objectLiftHomAxioms sourceAxiom) (objectLiftHomAxioms targetAxiom) wideA
  refine ⟨f, g, K, J, hK wideX, hJ wideY, ?_, ?_⟩
  · refine (congrArg (· ≫ wideCorrespondence.projection) (hK wideX)).symm.trans ?_
    exact (Category.assoc _ _ _).trans (K.edge_over _)
  · refine (congrArg (· ≫ wideCorrespondence.projection) (hJ wideY)).symm.trans ?_
    exact (Category.assoc _ _ _).trans (J.edge_over _)
