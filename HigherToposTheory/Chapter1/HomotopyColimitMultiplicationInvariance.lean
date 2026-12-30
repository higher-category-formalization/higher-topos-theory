module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.ProperModelCategories
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.WeakExponentialMappingPullback
import HigherToposTheory.Chapter1.DiagramModelPostcomposition
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import HigherToposTheory.Chapter1.ProjectiveDiagramCofibrationGeneration
import HigherToposTheory.Chapter1.QuillenAdjunctionLocalization
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Homotopy products, homotopy colimits and Quillen equivalences

A corrected form of
[HTT Remark A.3.6.7, p. 899](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=917)
(April 9, 2017).

Condition (∗) of Definition A.3.6.5 starts from weak equivalences `F' a → F a × Y` to strict
products. The objects `F a` need not be fibrant, so `F' a` need not be a homotopy product, and the
condition is not invariant under Quillen equivalences
(`exists_quillenEquivalence_not_multiplicationPreservesHomotopyColimits`).
Here the hypothesis is that the maps exhibit `F' a` as a homotopy product of `F a` and `Y`.
This condition is invariant. It follows from (∗), and it is equivalent to (∗) if the
model category is right proper. So the printed remark holds for right proper model categories.
-/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomotopicalAlgebra
open MorphismProperty

namespace HigherToposTheory

universe s v v' u u' w w'

noncomputable section

/-! ### Homotopy products and weak equivalences -/

private theorem nonempty_isLimit_binaryFan {H : Type w} [Category.{w'} H] {P Z Y P' Z' Y' : H}
    {a : P ⟶ Z} {b : P ⟶ Y} {a' : P' ⟶ Z'} {b' : P' ⟶ Y'} (iP : P ≅ P') (iZ : Z ≅ Z')
    (iY : Y ≅ Y') (ha : a ≫ iZ.hom = iP.hom ≫ a') (hb : b ≫ iY.hom = iP.hom ≫ b') :
    Nonempty (IsLimit (BinaryFan.mk a b)) ↔ Nonempty (IsLimit (BinaryFan.mk a' b')) :=
  (IsLimit.equivOfNatIsoOfIso (mapPairIso iZ iY) (BinaryFan.mk a b) (BinaryFan.mk a' b')
    (Cone.ext iP (by rintro ⟨_ | _⟩ <;> simp [ha, hb]))).nonempty_congr

section Model

variable {C : Type u} [Category.{v} C] [ModelCategory C]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private theorem isIso_Q_map {A B : C} (f : A ⟶ B) [WeakEquivalence f] : IsIso ((Q[C]).map f) :=
  (weakEquivalence_iff_localization_isIso f).1 inferInstance

/-- Homotopy products are invariant under weak equivalences of spans. -/
theorem presentsHomotopyProduct_iff_of_weakEquivalence {V V' A A' B B' : C}
    {a : V ⟶ A} {b : V ⟶ B} {a' : V' ⟶ A'} {b' : V' ⟶ B'} (i : V ⟶ V') (j : A ⟶ A') (k : B ⟶ B')
    [WeakEquivalence i] [WeakEquivalence j] [WeakEquivalence k]
    (ha : a ≫ j = i ≫ a') (hb : b ≫ k = i ≫ b') :
    PresentsHomotopyProduct a b ↔ PresentsHomotopyProduct a' b' := by
  have := isIso_Q_map i
  have := isIso_Q_map j
  have := isIso_Q_map k
  exact nonempty_isLimit_binaryFan (asIso ((Q[C]).map i)) (asIso ((Q[C]).map j))
    (asIso ((Q[C]).map k)) (by simp [← Functor.map_comp, ha]) (by simp [← Functor.map_comp, hb])

/-- In a right proper model category the strict product with a fibrant object is a homotopy
product, for every first factor. -/
theorem presentsHomotopyProduct_iff_weakEquivalence_of_isRightProper [IsRightProper C]
    {V A Y : C} [IsFibrant Y] (a : V ⟶ A) (b : V ⟶ Y) :
    PresentsHomotopyProduct a b ↔ WeakEquivalence (prod.lift a b) := by
  let i := FibrantObject.HoCat.iResolutionObj A
  have hi : WeakEquivalence (prod.map i (𝟙 Y)) :=
    (isRightProper_iff C).1 inferInstance (IsPullback.of_prod_fst_with_id i Y) inferInstance
      inferInstance
  rw [presentsHomotopyProduct_iff_of_weakEquivalence (a' := a ≫ i) (b' := b) (𝟙 V) i (𝟙 Y)
    (by simp) (by simp), presentsHomotopyProduct_iff_weakEquivalence,
    ← weakEquivalence_postcomp_iff (prod.lift a b) (prod.map i (𝟙 Y))]
  simp

end Model

section Quillen

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D] {F : C ⥤ D} {G : D ⥤ C}
  {adj : F ⊣ G} (q : IsQuillenAdjunction adj)

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

/-- Let `F ⊣ G` be a Quillen equivalence, `V` and `W` cofibrant and `Y` fibrant. Then
`W ← V → G Y` presents a homotopy product if and only if the adjoint span `F W ← F V → Y`
does. -/
theorem presentsHomotopyProduct_homEquiv_symm_iff (hq : q.leftDerived.IsEquivalence)
    {V W : C} {Y : D} [IsCofibrant V] [IsCofibrant W] [IsFibrant Y] (a : V ⟶ W)
    (b : V ⟶ G.obj Y) :
    PresentsHomotopyProduct (F.map a) ((adj.homEquiv V Y).symm b) ↔
      PresentsHomotopyProduct a b := by
  have : q.rightDerived.IsEquivalence := q.left_isEquivalence_iff_right.1 hq
  let E := q.leftDerived
  have hE : PresentsHomotopyProduct a b ↔ Nonempty (IsLimit (BinaryFan.mk
      (E.map ((Q[C]).map a)) (E.map ((Q[C]).map b)))) :=
    ⟨fun ⟨h⟩ ↦ ⟨mapIsLimitOfPreservesOfIsLimit E _ _ h⟩,
      fun ⟨h⟩ ↦ ⟨isLimitOfReflectsOfMapIsLimit E _ _ h⟩⟩
  rw [hE]
  exact (nonempty_isLimit_binaryFan (asIso (q.leftComparison.app V))
    (asIso (q.leftComparison.app W))
    (asIso (E.map (q.rightComparison.app Y) ≫ q.derivedAdjunction.counit.app ((Q[D]).obj Y)))
    (q.leftComparison.naturality a) (q.leftDerived_map_comp_counit b)).symm

end Quillen

/-! ### Projective diagrams -/

section Diagrams

variable {C : Type u} [Category.{v} C] [ModelCategory C] [IsLocallyPresentable.{s} C]

/-- Multiplication by `Y` preserves homotopy colimits, in the homotopy invariant form. Let
`F'` and `F` be projectively cofibrant diagrams on a small poset, with maps `a : F' ⟶ F` and
`b : F' ⟶ Y` which exhibit each `F' j` as a homotopy product of `F j` and `Y`. Then the induced
maps exhibit `colim F'` as a homotopy product of `colim F` and `Y`.

Condition (∗) of HTT Definition A.3.6.5 asks this only if the maps `F' j ⟶ F j × Y` to the strict
products are weak equivalences, and then also if the `F' j` are not homotopy products. -/
@[expose] def HomotopyProductPreservesHomotopyColimits (Y : C) : Prop :=
  ∀ (J : Type s) [PartialOrder J] (F F' : J ⥤ C),
    ProjectivelyCofibrant F → ProjectivelyCofibrant F' →
    ∀ (a : F' ⟶ F) (b : F' ⟶ (Functor.const J).obj Y),
      (∀ j, PresentsHomotopyProduct (a.app j) (b.app j)) →
      PresentsHomotopyProduct (colimMap a) (colimitToConstant F' b)

/-- The projective model structure on diagrams, with the facts used below. -/
private structure IsProjectiveModel (J : Type s) [SmallCategory J] (C : Type u) [Category.{v} C]
    [ModelCategory C] [ModelCategory (J ⥤ C)] : Prop where
  fib : fibrations (J ⥤ C) = projectiveFibrations J C
  weak : weakEquivalences (J ⥤ C) = diagramWeakEquivalences J C
  cof : cofibrations (J ⥤ C) = projectiveCofibrations J C
  cof_le : projectiveCofibrations J C ≤ injectiveCofibrations J C

private theorem exists_projectiveModel (hC : IsCombinatorialModelCategory.{s} C) (J : Type s)
    [SmallCategory J] : ∃ M : ModelCategory (J ⥤ C), letI := M; IsProjectiveModel J C := by
  obtain ⟨I, K, _, _, -, -, hI, hK⟩ := hC.exists_generators
  let M := projectiveDiagramModelCategory J C I K hI hK
  obtain ⟨hf, hw, hc⟩ := projectiveDiagramModelCategory_classes (J := J) I K hI hK
  exact ⟨M, hf, hw, hc, (projectiveDiagramCofibrationGeneration M hc I hI).2.1⟩

namespace IsProjectiveModel

variable {J : Type s} [SmallCategory J] [ModelCategory (J ⥤ C)]

omit [IsLocallyPresentable.{s} C] in
private theorem isCofibrant_iff
    (P : IsProjectiveModel J C) (X : J ⥤ C) : ProjectivelyCofibrant X ↔ IsCofibrant X := by
  rw [HomotopicalAlgebra.isCofibrant_iff, cofibration_iff, P.cof]

omit [IsLocallyPresentable.{s} C] in
private theorem weakEquivalence_iff (P : IsProjectiveModel J C) {X Y : J ⥤ C} (f : X ⟶ Y) :
    WeakEquivalence f ↔ ∀ j, WeakEquivalence (f.app j) := by
  simp only [HomotopicalAlgebra.weakEquivalence_iff, P.weak]
  rfl

omit [IsLocallyPresentable.{s} C] in
private theorem isCofibrant_obj
    (P : IsProjectiveModel J C) (X : J ⥤ C) [IsCofibrant X] (j : J) : IsCofibrant (X.obj j) := by
  have h := P.cof_le _ ((P.isCofibrant_iff X).2 inferInstance)
  exact (isCofibrant_iff_of_isInitial (initial.to X |>.app j)
    (initialIsInitial.isInitialObj ((evaluation J C).obj j))).2 ((cofibration_iff _).2 (h j))

omit [IsLocallyPresentable.{s} C] in
private theorem isFibrant_iff
    (P : IsProjectiveModel J C) (X : J ⥤ C) : IsFibrant X ↔ ∀ j, IsFibrant (X.obj j) := by
  rw [HomotopicalAlgebra.isFibrant_iff, fibration_iff, P.fib]
  refine forall_congr' fun j ↦ ?_
  rw [isFibrant_iff_of_isTerminal (terminal.from X |>.app j)
    (terminalIsTerminal.isTerminalObj ((evaluation J C).obj j)), fibration_iff]

private theorem colim_isQuillenAdjunction (P : IsProjectiveModel J C) :
    IsQuillenAdjunction (colimConstAdj (J := J) (C := C)) := by
  constructor
  · intro X Y i hi
    rw [← trivialFibrations_llp] at hi ⊢
    intro U V p hp
    refine (colimConstAdj.hasLiftingProperty_iff i p).2 (hi _ ⟨?_, ?_⟩)
    · rw [P.fib]; exact fun _ ↦ hp.1
    · rw [P.weak]; exact fun _ ↦ hp.2
  · intro X Y i hi
    rw [← fibrations_llp] at hi ⊢
    intro U V p hp
    refine (colimConstAdj.hasLiftingProperty_iff i p).2 (hi _ ?_)
    rw [P.fib]; exact fun _ ↦ hp

private theorem isCofibrant_colimit
    (P : IsProjectiveModel J C) (X : J ⥤ C) [IsCofibrant X] : IsCofibrant (colimit X) :=
  P.colim_isQuillenAdjunction.isCofibrant_obj X

private theorem weakEquivalence_colimMap
    (P : IsProjectiveModel J C) {X Y : J ⥤ C} [IsCofibrant X] [IsCofibrant Y]
    (f : X ⟶ Y) [WeakEquivalence f] : WeakEquivalence (colimMap f) :=
  P.colim_isQuillenAdjunction.map_weakEquivalence_of_cofibrant f

/-- The homotopy product condition on colimits only depends on the diagrams up to objectwise
weak equivalence. -/
private theorem presentsHomotopyProduct_colimit_iff
    (P : IsProjectiveModel J C) {Y : C} {E E' R R' : J ⥤ C} [IsCofibrant E]
    [IsCofibrant E'] [IsCofibrant R] [IsCofibrant R'] {a : E' ⟶ E}
    {b : E' ⟶ (Functor.const J).obj Y} {a' : R' ⟶ R} {b' : R' ⟶ (Functor.const J).obj Y}
    (i' : E' ⟶ R') (i : E ⟶ R) [WeakEquivalence i'] [WeakEquivalence i] (ha : a ≫ i = i' ≫ a')
    (hb : b = i' ≫ b') :
    PresentsHomotopyProduct (colimMap a) (colimitToConstant E' b) ↔
      PresentsHomotopyProduct (colimMap a') (colimitToConstant R' b') := by
  have := P.weakEquivalence_colimMap i
  have := P.weakEquivalence_colimMap i'
  refine presentsHomotopyProduct_iff_of_weakEquivalence (colimMap i') (colimMap i) (𝟙 Y) ?_ ?_
  · exact (colim.map_comp a i).symm.trans ((congrArg colim.map ha).trans (colim.map_comp i' a'))
  · subst hb
    apply colimit.hom_ext
    intro j
    simp [colimitToConstant]

end IsProjectiveModel

/-- Pull back the second factor along a weak equivalence. -/
theorem HomotopyProductPreservesHomotopyColimits.of_weakEquivalence {Y Y' : C} (w : Y ⟶ Y')
    [WeakEquivalence w] (h : HomotopyProductPreservesHomotopyColimits.{s} Y') :
    HomotopyProductPreservesHomotopyColimits.{s} Y := by
  intro J _ F F' hF hF' a b hab
  refine (presentsHomotopyProduct_iff_of_weakEquivalence (𝟙 _) (𝟙 _) w (by simp) ?_).2
    (h J F F' hF hF' a (b ≫ (Functor.const J).map w) fun j ↦
      (presentsHomotopyProduct_iff_of_weakEquivalence (𝟙 _) (𝟙 _) w (by simp) (by simp)).1 (hab j))
  apply colimit.hom_ext
  intro j
  simp [colimitToConstant]

/-- Transport along a trivial fibration of second factors. -/
theorem HomotopyProductPreservesHomotopyColimits.of_trivialFibration {Y Y' : C} (w : Y ⟶ Y')
    [WeakEquivalence w] [Fibration w] (h : HomotopyProductPreservesHomotopyColimits.{s} Y) :
    HomotopyProductPreservesHomotopyColimits.{s} Y' := by
  intro J _ F F' hF hF' a b hab
  have : HasLiftingProperty (initial.to F') ((Functor.const J).map w) := hF' _
    ⟨fun _ ↦ (fibration_iff _).1 ‹_›, fun _ ↦ (weakEquivalence_iff _).1 ‹_›⟩
  let sq : CommSq (initial.to _) (initial.to F') ((Functor.const J).map w) b :=
    ⟨initial.hom_ext _ _⟩
  have hl (j : J) : sq.lift.app j ≫ w = b.app j := congr_app sq.fac_right j
  refine (presentsHomotopyProduct_iff_of_weakEquivalence (𝟙 _) (𝟙 _) w (by simp) ?_).1
    (h J F F' hF hF' a sq.lift fun j ↦ (presentsHomotopyProduct_iff_of_weakEquivalence (𝟙 _) (𝟙 _)
      w (by simp) (by simp [hl])).2 (hab j))
  apply colimit.hom_ext
  intro j
  simp [colimitToConstant, hl]

/-- Condition (∗) of HTT Definition A.3.6.5 implies its homotopy invariant form: replace the
diagram `F` by an objectwise fibrant one. -/
theorem MultiplicationPreservesHomotopyColimits.homotopyProduct
    (hC : IsCombinatorialModelCategory.{s} C) {Y : C} [IsFibrant Y]
    (h : MultiplicationPreservesHomotopyColimits.{s} Y) :
    HomotopyProductPreservesHomotopyColimits.{s} Y := by
  intro J _ F F' hF hF' a b hab
  obtain ⟨M, P⟩ := exists_projectiveModel hC J
  have := (P.isCofibrant_iff F).1 hF
  have := (P.isCofibrant_iff F').1 hF'
  let i := FibrantObject.HoCat.iResolutionObj F
  have := isCofibrant_of_cofibration i
  have hR := (P.isFibrant_iff (FibrantObject.HoCat.resolutionObj F)).1 inferInstance
  have hi := (P.weakEquivalence_iff i).1 inferInstance
  refine (P.presentsHomotopyProduct_colimit_iff (a' := a ≫ i) (b' := b) (𝟙 F') i (by simp)
    (by simp)).2 (h J _ F' ((P.isCofibrant_iff _).2 inferInstance) hF' (a ≫ i) b fun j ↦ ?_)
  have := hR j
  have := hi j
  have : IsFibrant (((Functor.const J).obj Y).obj j) := ‹IsFibrant Y›
  refine (presentsHomotopyProduct_iff_weakEquivalence _ _).1
    ((presentsHomotopyProduct_iff_of_weakEquivalence (𝟙 _) (i.app j) (𝟙 Y) (by simp)
      (by simp)).1 (hab j))

/-- In a right proper combinatorial model category, condition (∗) of HTT Definition A.3.6.5 is
equivalent to its homotopy invariant form. -/
theorem multiplicationPreservesHomotopyColimits_iff_homotopyProduct
    (hC : IsCombinatorialModelCategory.{s} C) [IsRightProper C] (Y : C) [IsFibrant Y] :
    MultiplicationPreservesHomotopyColimits.{s} Y ↔
      HomotopyProductPreservesHomotopyColimits.{s} Y :=
  ⟨fun h ↦ h.homotopyProduct hC, fun h J _ F F' hF hF' a b hab ↦ h J F F' hF hF' a b fun j ↦
    (presentsHomotopyProduct_iff_weakEquivalence_of_isRightProper (Y := Y) _ _).2 (hab j)⟩

end Diagrams

/-! ### Quillen equivalences -/

section Transfer

variable {A : Type u} [Category.{v} A] [ModelCategory A] [IsLocallyPresentable.{s} A]
  {B : Type u'} [Category.{v'} B] [ModelCategory B] [IsLocallyPresentable.{s} B]
  {F : A ⥤ B} {G : B ⥤ A} {adj : F ⊣ G} (q : IsQuillenAdjunction adj)

/-- The transpose `F X j ⟶ Y` of a natural map `X j ⟶ G Y`. -/
private def constTranspose (adj : F ⊣ G) {J : Type s} [SmallCategory J] {X : J ⥤ A} {Y : B}
    (b : X ⟶ (Functor.const J).obj (G.obj Y)) : X ⋙ F ⟶ (Functor.const J).obj Y where
  app j := (adj.homEquiv _ _).symm (b.app j)
  naturality j k f := by
    have h := b.naturality f
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at h ⊢
    rw [← h]
    exact (adj.homEquiv_naturality_left_symm _ _).symm

include q in
/-- The left Quillen functor `F` preserves and reflects the condition that the colimits of
projectively cofibrant diagrams form a homotopy product. -/
private theorem presentsHomotopyProduct_colimit_transpose_iff
    (hq : q.leftDerived.IsEquivalence) {J : Type s} [SmallCategory J] [ModelCategory (J ⥤ A)]
    (P : IsProjectiveModel J A) {Y : B} [IsFibrant Y] {X X' : J ⥤ A} [IsCofibrant X]
    [IsCofibrant X'] (a : X' ⟶ X) (b : X' ⟶ (Functor.const J).obj (G.obj Y)) :
    PresentsHomotopyProduct (colimMap (whiskerRight a F))
        (colimitToConstant (X' ⋙ F) (constTranspose adj b)) ↔
      PresentsHomotopyProduct (colimMap a) (colimitToConstant X' b) := by
  have := P.isCofibrant_colimit X
  have := P.isCofibrant_colimit X'
  have : PreservesColimitsOfSize.{s, s} F := adj.leftAdjoint_preservesColimits
  rw [← presentsHomotopyProduct_homEquiv_symm_iff q hq]
  refine presentsHomotopyProduct_iff_of_weakEquivalence (preservesColimitIso F X').inv
    (preservesColimitIso F X).inv (𝟙 Y) ?_ ?_
  · apply colimit.hom_ext
    intro j
    simp [← Functor.map_comp]
  · apply colimit.hom_ext
    intro j
    simp only [colimitToConstant, Category.comp_id, colimit.ι_desc, ι_preservesColimitIso_inv_assoc,
      ← adj.homEquiv_naturality_left_symm]
    rfl

/-- **HTT Remark A.3.6.7, corrected, first sentence.** Let `F ⊣ G` be a Quillen equivalence from
`A` to `B` between combinatorial model categories and let `Y` be a fibrant object of `B`. Then
homotopy products with `Y` preserve homotopy colimits in `B` if and only if homotopy products with
`G Y` preserve homotopy colimits in `A`. -/
theorem homotopyProductPreservesHomotopyColimits_iff_of_quillenEquivalence
    (hA : IsCombinatorialModelCategory.{s} A) (hB : IsCombinatorialModelCategory.{s} B)
    (hq : q.leftDerived.IsEquivalence) (Y : B) [IsFibrant Y] :
    HomotopyProductPreservesHomotopyColimits.{s} Y ↔
      HomotopyProductPreservesHomotopyColimits.{s} (G.obj Y) := by
  constructor
  · intro h J _ D D' hD hD' a b hab
    obtain ⟨MA, PA⟩ := exists_projectiveModel hA J
    obtain ⟨MB, PB⟩ := exists_projectiveModel hB J
    have qJ : IsQuillenAdjunction (adj.whiskerRight J) :=
      isQuillenAdjunction_postcomposition_projective q PA.weak PB.weak PA.fib PB.fib
    have := (PA.isCofibrant_iff D).1 hD
    have := (PA.isCofibrant_iff D').1 hD'
    refine (presentsHomotopyProduct_colimit_transpose_iff q hq PA a b).1
      (h J (D ⋙ F) (D' ⋙ F) ((PB.isCofibrant_iff _).2 (qJ.isCofibrant_obj D))
        ((PB.isCofibrant_iff _).2 (qJ.isCofibrant_obj D')) _ _ fun j ↦ ?_)
    have := PA.isCofibrant_obj D j
    have := PA.isCofibrant_obj D' j
    exact (presentsHomotopyProduct_homEquiv_symm_iff q hq (a.app j) (b.app j)).2 (hab j)
  · intro h J _ E E' hE hE' a b hab
    obtain ⟨MA, PA⟩ := exists_projectiveModel hA J
    obtain ⟨MB, PB⟩ := exists_projectiveModel hB J
    have qJ : IsQuillenAdjunction (adj.whiskerRight J) :=
      isQuillenAdjunction_postcomposition_projective q PA.weak PB.weak PA.fib PB.fib
    have := (PB.isCofibrant_iff E).1 hE
    have := (PB.isCofibrant_iff E').1 hE'
    have : IsFibrant ((Functor.const J).obj Y) := (PB.isFibrant_iff _).2 fun _ ↦ ‹_›
    -- Replace the given diagrams by bifibrant ones.
    let i := FibrantObject.HoCat.iResolutionObj E
    let R := FibrantObject.HoCat.resolutionObj E
    have : IsCofibrant R := isCofibrant_of_cofibration i
    let fac := MorphismProperty.factorizationData (trivialCofibrations (J ⥤ B))
      (fibrations (J ⥤ B)) (prod.lift (a ≫ i) b)
    let R' := fac.Z
    let i' : E' ⟶ R' := fac.i
    have : Cofibration i' := ((mem_trivialCofibrations_iff _).1 fac.hi).1
    have : WeakEquivalence i' := ((mem_trivialCofibrations_iff _).1 fac.hi).2
    have : Fibration fac.p := (fibration_iff _).2 fac.hp
    have : IsFibrant (R ⨯ (Functor.const J).obj Y) := isFibrant_of_fibration prod.fst
    have : IsFibrant R' := isFibrant_of_fibration fac.p
    have : IsCofibrant R' := isCofibrant_of_cofibration i'
    let p : R' ⟶ R := fac.p ≫ prod.fst
    let r : R' ⟶ (Functor.const J).obj Y := fac.p ≫ prod.snd
    have hp : a ≫ i = i' ≫ p := by simp [i', p]
    have hr : b = i' ≫ r := by simp [i', r]
    have hpr (j : J) : PresentsHomotopyProduct (p.app j) (r.app j) := by
      have := (PB.weakEquivalence_iff i).1 inferInstance j
      have := (PB.weakEquivalence_iff i').1 inferInstance j
      exact (presentsHomotopyProduct_iff_of_weakEquivalence (i'.app j) (i.app j) (𝟙 Y)
        (congr_app hp j) ((Category.comp_id _).trans (congr_app hr j))).1 (hab j)
    -- Cofibrant replacements of `G R` and `G R'`, and the transposed maps.
    let D := CofibrantObject.HoCat.resolutionObj (R ⋙ G)
    let D' := CofibrantObject.HoCat.resolutionObj (R' ⋙ G)
    let d : D ⟶ R ⋙ G := CofibrantObject.HoCat.pResolutionObj (R ⋙ G)
    let d' : D' ⟶ R' ⋙ G := CofibrantObject.HoCat.pResolutionObj (R' ⋙ G)
    obtain ⟨α, hα⟩ : ∃ α : D' ⟶ D, α ≫ d = d' ≫ whiskerRight p G :=
      CofibrantObject.HoCat.exists_resolution_map (whiskerRight p G)
    let β : D' ⟶ (Functor.const J).obj (G.obj Y) :=
      { app := fun j ↦ d'.app j ≫ G.map (r.app j)
        naturality := fun j k f ↦ by
          have h₁ := d'.naturality f
          have h₂ := r.naturality f
          simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
            Functor.comp_map] at h₁ h₂ ⊢
          rw [reassoc_of% h₁, ← Functor.map_comp, h₂] }
    let e : D ⋙ F ⟶ R := ((adj.whiskerRight J).homEquiv D R).symm d
    let e' : D' ⋙ F ⟶ R' := ((adj.whiskerRight J).homEquiv D' R').symm d'
    have he (j : J) : e.app j = (adj.homEquiv _ _).symm (d.app j) :=
      postcomposition_homEquiv_symm_app D R d j
    have he' (j : J) : e'.app j = (adj.homEquiv _ _).symm (d'.app j) :=
      postcomposition_homEquiv_symm_app D' R' d' j
    have hc := q.left_isEquivalence_iff_criterion.1 hq
    have hDj := PA.isCofibrant_obj D
    have hDj' := PA.isCofibrant_obj D'
    have hRj := (PB.isFibrant_iff R).1 inferInstance
    have hRj' := (PB.isFibrant_iff R').1 inferInstance
    have hej (j : J) : WeakEquivalence (e.app j) := by
      have := hDj j
      have := hRj j
      rw [he]
      exact (hc (D.obj j) (R.obj j) (d.app j)).1 ((PA.weakEquivalence_iff d).1 inferInstance j)
    have hej' (j : J) : WeakEquivalence (e'.app j) := by
      have := hDj' j
      have := hRj' j
      rw [he']
      exact (hc (D'.obj j) (R'.obj j) (d'.app j)).1
        ((PA.weakEquivalence_iff d').1 inferInstance j)
    have : WeakEquivalence e := (PB.weakEquivalence_iff e).2 hej
    have : WeakEquivalence e' := (PB.weakEquivalence_iff e').2 hej'
    have hαe : whiskerRight α F ≫ e = e' ≫ p :=
      ((adj.whiskerRight J).homEquiv_naturality_left_symm α d).symm.trans
        ((congrArg _ hα).trans ((adj.whiskerRight J).homEquiv_naturality_right_symm d' p))
    have hβe : constTranspose adj β = e' ≫ r := by
      ext j
      rw [NatTrans.comp_app, he']
      exact adj.homEquiv_naturality_right_symm (d'.app j) (r.app j)
    have : IsCofibrant (D ⋙ F) := qJ.isCofibrant_obj D
    have : IsCofibrant (D' ⋙ F) := qJ.isCofibrant_obj D'
    refine (PB.presentsHomotopyProduct_colimit_iff i' i hp hr).2
      ((PB.presentsHomotopyProduct_colimit_iff e' e hαe hβe).1
        ((presentsHomotopyProduct_colimit_transpose_iff q hq PA α β).2
          (h J D D' ((PA.isCofibrant_iff _).2 inferInstance)
            ((PA.isCofibrant_iff _).2 inferInstance) α β fun j ↦ ?_)))
    have := hDj j
    have := hDj' j
    have := hej j
    have := hej' j
    rw [← presentsHomotopyProduct_homEquiv_symm_iff q hq]
    exact (presentsHomotopyProduct_iff_of_weakEquivalence (e'.app j) (e.app j) (𝟙 Y)
      (congr_app hαe j) ((Category.comp_id _).trans (congr_app hβe j))).2 (hpr j)

/-- **HTT Remark A.3.6.7, corrected, second sentence.** For a Quillen equivalence between
combinatorial model categories, homotopy products with every fibrant object preserve homotopy
colimits in the one category if and only if they do in the other. -/
theorem forall_homotopyProductPreservesHomotopyColimits_iff_of_quillenEquivalence
    (hA : IsCombinatorialModelCategory.{s} A) (hB : IsCombinatorialModelCategory.{s} B)
    (hq : q.leftDerived.IsEquivalence) :
    (∀ Y : B, IsFibrant Y → HomotopyProductPreservesHomotopyColimits.{s} Y) ↔
      ∀ X : A, IsFibrant X → HomotopyProductPreservesHomotopyColimits.{s} X := by
  refine ⟨fun h X _ ↦ ?_, fun h Y _ ↦
    (homotopyProductPreservesHomotopyColimits_iff_of_quillenEquivalence q hA hB hq Y).2
      (h _ (q.isFibrant_obj Y))⟩
  let X' := CofibrantObject.HoCat.resolutionObj X
  let i := FibrantObject.HoCat.iResolutionObj (F.obj X')
  have hw : WeakEquivalence (adj.homEquiv X' _ i) := by
    rw [q.left_isEquivalence_iff_criterion.1 hq, Equiv.symm_apply_apply]
    infer_instance
  exact (((homotopyProductPreservesHomotopyColimits_iff_of_quillenEquivalence q hA hB hq _).1
    (h _ inferInstance)).of_weakEquivalence (adj.homEquiv X' _ i)).of_trivialFibration
      (CofibrantObject.HoCat.pResolutionObj X)

/-- HTT Remark A.3.6.7 holds as printed, with condition (∗) of Definition A.3.6.5, if both model
categories are right proper. -/
theorem multiplicationPreservesHomotopyColimits_iff_of_quillenEquivalence_of_isRightProper
    (hA : IsCombinatorialModelCategory.{s} A) (hB : IsCombinatorialModelCategory.{s} B)
    [IsRightProper A] [IsRightProper B] (hq : q.leftDerived.IsEquivalence) (Y : B)
    [IsFibrant Y] :
    MultiplicationPreservesHomotopyColimits.{s} Y ↔
      MultiplicationPreservesHomotopyColimits.{s} (G.obj Y) := by
  have := q.isFibrant_obj Y
  rw [multiplicationPreservesHomotopyColimits_iff_homotopyProduct hA,
    multiplicationPreservesHomotopyColimits_iff_homotopyProduct hB]
  exact homotopyProductPreservesHomotopyColimits_iff_of_quillenEquivalence q hA hB hq Y

end Transfer

end

end HigherToposTheory
