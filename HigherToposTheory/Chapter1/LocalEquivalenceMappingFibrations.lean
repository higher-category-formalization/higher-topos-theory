module

public import HigherToposTheory.Chapter1.ProperModelCategories
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant

import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import LeanFormalizations.Quasicategories.KanVertexFiberCriterion
import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Local equivalences on the original mapping-space fibration

[HTT Lemma A.3.7.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=924).
Derived locality detects the trivial Kan fibration condition on the
actual precomposition map for an arbitrary cofibration.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet MonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories (KanHomotopyCategory toKanHomotopyCategory)

universe u v s

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [Category.{v} C] [ModelCategory C] [EnrichedOrdinaryCategory SSet.{s} C]

set_option quotPrecheck false

local notation "Maps(" X ", " Y ")" => (EnrichedCategory.Hom X Y : SSet)
local notation "preₘ" => eHomWhiskerRight SSet
local notation "postₘ" => eHomWhiskerLeft SSet
local notation "Qₘ" => (weakEquivalences C).Q
local notation "Kₕ" => toKanHomotopyCategory

private theorem mappingComparison_fibration (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y)
    [Cofibration i] [Fibration p] :
    Fibration (SimplicialTensorCotensor.mappingComparison i p) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro K L j hj
  apply (T.hasLiftingProperty_mappingComparison i j p).1
  have hn : anodyneExtensions j := le_llp_rlp _ _ hj
  exact hasLiftingProperty_of_wfs _ _
    (hT.2 i j inferInstance (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj) (Or.inr hn))
    (mem_fibrations p)

private theorem mappingComparison_trivial (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y)
    [Cofibration i] [Fibration p] (h : WeakEquivalence i ∨ WeakEquivalence p) :
    (monomorphisms SSet.{s}).rlp (SimplicialTensorCotensor.mappingComparison i p) := by
  intro K L j hj
  apply (T.hasLiftingProperty_mappingComparison i j p).1
  rcases h with hi | hp
  · exact hasLiftingProperty_of_wfs _ _ (hT.2 i j inferInstance hj (Or.inl hi)) (mem_fibrations p)
  · exact hasLiftingProperty_of_wfs _ _
      ((cofibration_iff _).1 (hT.1 i j inferInstance hj)) ((mem_trivialFibrations_iff p).2 ⟨inferInstance, hp⟩)

private def mappingInTerminal (T : SimplicialTensorCotensor (C := C)) (A : C)
    {X : C} (hX : IsTerminal X) : IsTerminal Maps(A, X) := by
  let R := (eHomFunctor SSet.{s} C).obj (op A)
  let : R.IsRightAdjoint := (T.tensorHom.adj A).isRightAdjoint
  exact hX.isTerminalObj R

private def mappingOutInitial (T : SimplicialTensorCotensor (C := C)) {A : C}
    (hA : IsInitial A) (X : C) : IsTerminal Maps(A, X) :=
  IsTerminal.ofUniqueHom
    (fun K ↦
      let L := T.tensor.flip.obj K
      let : L.IsLeftAdjoint := (T.tensorCotensor.adj K).isLeftAdjoint
      (T.tensorHom.adj A).homEquiv K X ((hA.isInitialObj L).to X))
    (fun K f ↦ by
      let L := T.tensor.flip.obj K
      let : L.IsLeftAdjoint := (T.tensorCotensor.adj K).isLeftAdjoint
      apply ((T.tensorHom.adj A).homEquiv K X).symm.injective
      rw [Equiv.symm_apply_apply]
      exact (hA.isInitialObj L).hom_ext _ _)

private theorem pre_fibration (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) {A B X : C} (i : A ⟶ B)
    [Cofibration i] [IsFibrant X] : Fibration (preₘ i X) := by
  let P := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{s} C) i (terminal.from X)
  let : IsIso P.fst := P.isPullback.isIso_fst_of_isIso (by
    have hA := mappingInTerminal T A terminalIsTerminal
    have hB := mappingInTerminal T B terminalIsTerminal
    exact isIso_of_isTerminal hB hA _)
  let : Fibration P.π := mappingComparison_fibration T hT i (terminal.from X)
  rw [← (show P.π ≫ P.fst = preₘ i X from P.π_fst)]
  infer_instance

private theorem pre_rlp (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) {A B X : C} (i : A ⟶ B)
    [Cofibration i] [WeakEquivalence i] [IsFibrant X] :
    (monomorphisms SSet.{s}).rlp (preₘ i X) := by
  let P := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{s} C) i (terminal.from X)
  let : IsIso P.fst := P.isPullback.isIso_fst_of_isIso (by
    have hA := mappingInTerminal T A terminalIsTerminal
    have hB := mappingInTerminal T B terminalIsTerminal
    exact isIso_of_isTerminal hB hA _)
  rw [← (show P.π ≫ P.fst = preₘ i X from P.π_fst)]
  exact (monomorphisms SSet.{s}).rlp.comp_mem _ _
    (mappingComparison_trivial T hT i (terminal.from X) (Or.inl inferInstance)) (rlp_of_isIso _ _)

private theorem post_fibration (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) {A X Y : C} (p : X ⟶ Y)
    [IsCofibrant A] [Fibration p] : Fibration (postₘ A p) := by
  let P := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{s} C) (initial.to A) p
  let : IsIso P.snd := P.isPullback.isIso_snd_of_isIso (by
    have hX := mappingOutInitial T initialIsInitial X
    have hY := mappingOutInitial T initialIsInitial Y
    exact isIso_of_isTerminal hX hY _)
  let : Fibration P.π := mappingComparison_fibration T hT (initial.to A) p
  rw [← (show P.π ≫ P.snd = postₘ A p from P.π_snd)]
  infer_instance

private theorem post_rlp (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) {A X Y : C} (p : X ⟶ Y)
    [IsCofibrant A] [Fibration p] [WeakEquivalence p] :
    (monomorphisms SSet.{s}).rlp (postₘ A p) := by
  let P := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{s} C) (initial.to A) p
  let : IsIso P.snd := P.isPullback.isIso_snd_of_isIso (by
    have hX := mappingOutInitial T initialIsInitial X
    have hY := mappingOutInitial T initialIsInitial Y
    exact isIso_of_isTerminal hX hY _)
  rw [← (show P.π ≫ P.snd = postₘ A p from P.π_snd)]
  exact (monomorphisms SSet.{s}).rlp.comp_mem _ _
    (mappingComparison_trivial T hT (initial.to A) p (Or.inr inferInstance)) (rlp_of_isIso _ _)

private theorem mapping_pre_weak (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) {A B X : C} (i : A ⟶ B)
    [IsCofibrant A] [IsCofibrant B] [WeakEquivalence i] [IsFibrant X] :
    WeakEquivalence (preₘ i X) := by
  obtain ⟨d⟩ := (inferInstance : Nonempty (CofibrantBrownFactorization i))
  have w {P Q : C} (k : P ⟶ Q) [Cofibration k] [WeakEquivalence k] :
      WeakEquivalence (preₘ k X) := by
    let : Fibration (preₘ k X) := pre_fibration T hT k
    exact (weakEquivalence_iff _).2
      ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 (pre_rlp T hT k))
  let : WeakEquivalence (preₘ d.s X) := w d.s
  let : WeakEquivalence (preₘ d.i X) := w d.i
  let : WeakEquivalence (preₘ d.p X) :=
    weakEquivalence_of_postcomp_of_fac (show preₘ d.p X ≫ preₘ d.s X = 𝟙 _ by
      rw [← eHomWhiskerRight_comp, d.s_p, eHomWhiskerRight_id])
  rw [← d.fac, eHomWhiskerRight_comp]
  infer_instance

private theorem mapping_post_weak (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) {A X Y : C} (p : X ⟶ Y)
    [IsCofibrant A] [IsFibrant X] [IsFibrant Y] [WeakEquivalence p] :
    WeakEquivalence (postₘ A p) := by
  obtain ⟨d⟩ := (inferInstance : Nonempty (FibrantBrownFactorization p))
  have w {P Q : C} (k : P ⟶ Q) [Fibration k] [WeakEquivalence k] :
      WeakEquivalence (postₘ A k) := by
    let : Fibration (postₘ A k) := post_fibration T hT k
    exact (weakEquivalence_iff _).2
      ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 (post_rlp T hT k))
  let : WeakEquivalence (postₘ A d.r) := w d.r
  let : WeakEquivalence (postₘ A d.p) := w d.p
  let : WeakEquivalence (postₘ A d.i) :=
    weakEquivalence_of_postcomp_of_fac (show postₘ A d.i ≫ postₘ A d.r = 𝟙 _ by
      rw [← eHomWhiskerLeft_comp, d.i_r, eHomWhiskerLeft_id])
  rw [← d.fac, eHomWhiskerLeft_comp]
  infer_instance


private abbrev cofibrantLocalization (C : Type u) [Category.{v} C] [ModelCategory C] :=
  (CofibrantObject.ι ⋙ Qₘ).op

private abbrev cofibrantMapping (X : C) : (CofibrantObject C)ᵒᵖ ⥤ KanHomotopyCategory.{s} :=
  CofibrantObject.ι.op ⋙ (eHomFunctor SSet.{s} C).flip.obj X ⋙ Kₕ

private theorem cofibrantMapping_inverts (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) (X : C) [IsFibrant X] :
    (weakEquivalences (CofibrantObject C)).op.IsInvertedBy (cofibrantMapping X) := by
  intro A B f hf
  let : WeakEquivalence (CofibrantObject.ι.map f.unop) := (weakEquivalence_iff _).2 hf
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    ((weakEquivalence_iff _).1 (mapping_pre_weak T hT (CofibrantObject.ι.map f.unop)))

/-- Derived maps into a fibrant target, on the whole homotopy category of the
original model category. On cofibrant representatives this is the given
simplicial enrichment followed by the Kan homotopy category functor. -/
def derivedMappingInto (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) (X : C) [IsFibrant X] :
    (weakEquivalences C).Localizationᵒᵖ ⥤ KanHomotopyCategory.{s} :=
  Localization.lift (cofibrantMapping X) (cofibrantMapping_inverts T hT X)
    (cofibrantLocalization C)

/-- The comparison with the actual enriched hom is natural on cofibrant
representatives. Thus any cofibrant replacement computes the same derived
functor with its original comparison maps. -/
def derivedMappingIntoCofibrantIso (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) (X : C) [IsFibrant X] :
    (CofibrantObject.ι ⋙ Qₘ).op ⋙ derivedMappingInto T hT X ≅
      CofibrantObject.ι.op ⋙ (eHomFunctor SSet.{s} C).flip.obj X ⋙ Kₕ :=
  Localization.fac (cofibrantMapping X) (cofibrantMapping_inverts T hT X)
    (cofibrantLocalization C)

private theorem isIso_iff_of_naturalIso {C' D' : Type*} [Category* C'] [Category* D']
    {F G : C' ⥤ D'} (e : F ≅ G) {A B : C'} (f : A ⟶ B) :
    IsIso (F.map f) ↔ IsIso (G.map f) := by
  rw [← isIso_comp_right_iff (F.map f) (e.hom.app B), e.hom.naturality,
    isIso_comp_left_iff]

/-- For cofibrant source objects, the derived restriction detects the geometric
weak equivalence of the actual enriched restriction map. -/
theorem isIso_derivedMappingInto_map_iff (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) (X : C) [IsFibrant X] {A B : C}
    [IsCofibrant A] [IsCofibrant B] (f : A ⟶ B) :
    IsIso ((derivedMappingInto T hT X).map ((Qₘ).map f).op) ↔
      simplicialGeometricWeakEquivalences (preₘ f X) :=
  (isIso_iff_of_naturalIso (derivedMappingIntoCofibrantIso T hT X)
    (CofibrantObject.homMk f).op).trans
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).symm

/-- Locality of a fibrant object with respect to any class of arrows in the
homotopy category of the original model category. -/
@[expose] def IsFibrantMappingLocal (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) (S : MorphismProperty (weakEquivalences C).Localization)
    (X : C) [IsFibrant X] : Prop :=
  S.op.IsInvertedBy (derivedMappingInto T hT X)

/-- Local equivalences, defined by testing the derived mapping functors at
fibrant local representatives. Every homotopy-category object has a fibrant
representative. -/
@[expose] def IsDerivedLocalEquivalence (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) (S : MorphismProperty (weakEquivalences C).Localization)
    {A B : (weakEquivalences C).Localization} (f : A ⟶ B) : Prop :=
  ∀ (X : C) [IsFibrant X], IsFibrantMappingLocal T hT S X →
    IsIso ((derivedMappingInto T hT X).map f.op)

private def derivedMappingIntoIsoOfWeakEquivalence
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    {X Y : C} [IsFibrant X] [IsFibrant Y] (p : X ⟶ Y) [WeakEquivalence p] :
    derivedMappingInto T hT X ≅ derivedMappingInto T hT Y := by
  let α : cofibrantMapping X ⟶ cofibrantMapping Y :=
    Functor.whiskerRight (Functor.whiskerLeft CofibrantObject.ι.op
      ((eHomFunctor SSet.{s} C).flip.map p)) Kₕ
  let e : cofibrantMapping X ≅ cofibrantMapping Y :=
    NatIso.ofComponents (fun A ↦ by
      let : IsCofibrant (CofibrantObject.ι.op.obj A).unop :=
        inferInstanceAs (IsCofibrant (CofibrantObject.ι.obj A.unop))
      have : IsIso (α.app A) :=
        (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
          ((weakEquivalence_iff _).1 (mapping_post_weak T hT p))
      exact asIso (α.app A)) (fun f ↦ α.naturality f)
  change Localization.lift _ (cofibrantMapping_inverts T hT X) (cofibrantLocalization C) ≅
    Localization.lift _ (cofibrantMapping_inverts T hT Y) (cofibrantLocalization C)
  exact Localization.liftNatIso (cofibrantLocalization C)
    (weakEquivalences (CofibrantObject C)).op _ _ _ _ e

/-- Weak equivalences between fibrant targets preserve and reflect locality. -/
theorem isFibrantMappingLocal_iff_of_weakEquivalence
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    (S : MorphismProperty (weakEquivalences C).Localization)
    {X Y : C} [IsFibrant X] [IsFibrant Y] (p : X ⟶ Y) [WeakEquivalence p] :
    IsFibrantMappingLocal T hT S X ↔ IsFibrantMappingLocal T hT S Y := by
  let e := derivedMappingIntoIsoOfWeakEquivalence T hT p
  exact ⟨fun h _ _ f hf ↦ (isIso_iff_of_naturalIso e f).1 (h f hf),
    fun h _ _ f hf ↦ (isIso_iff_of_naturalIso e f).2 (h f hf)⟩


section Fibers

variable {E F G B D U V : SSet.{s}}

/-- The map of strict fibers induced by a commuting square, over a given
vertex and its specified image. -/
private def strictFiberMap {p : E ⟶ B} {q : F ⟶ D}
    {t : (Δ[0] : SSet.{s}) ⟶ B} {z : (Δ[0] : SSet.{s}) ⟶ D}
    (a : E ⟶ F) (b : B ⟶ D) (w : a ≫ q = p ≫ b) (ht : t ≫ b = z) :
    pullback p t ⟶ pullback q z :=
  pullback.lift (pullback.fst p t ≫ a) (pullback.snd p t) (by
    rw [Category.assoc, w, ← Category.assoc, pullback.condition, Category.assoc, ht])

@[reassoc (attr := simp)]
private theorem strictFiberMap_fst {p : E ⟶ B} {q : F ⟶ D}
    {t : (Δ[0] : SSet.{s}) ⟶ B} {z : (Δ[0] : SSet.{s}) ⟶ D}
    (a : E ⟶ F) (b : B ⟶ D) (w : a ≫ q = p ≫ b) (ht : t ≫ b = z) :
    strictFiberMap a b w ht ≫ pullback.fst q z = pullback.fst p t ≫ a :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem strictFiberMap_snd {p : E ⟶ B} {q : F ⟶ D}
    {t : (Δ[0] : SSet.{s}) ⟶ B} {z : (Δ[0] : SSet.{s}) ⟶ D}
    (a : E ⟶ F) (b : B ⟶ D) (w : a ≫ q = p ≫ b) (ht : t ≫ b = z) :
    strictFiberMap a b w ht ≫ pullback.snd q z = pullback.snd p t :=
  pullback.lift_snd _ _ _

private theorem isPullback_strictFiberMap_over_id {p : E ⟶ B} {q : F ⟶ B}
    (a : E ⟶ F) (h : a ≫ q = p) (t : (Δ[0] : SSet.{s}) ⟶ B) :
    IsPullback (pullback.fst p t) (strictFiberMap a (𝟙 B) (by simp [h]) (Category.comp_id t))
      a (pullback.fst q t) := by
  have sq := (IsPullback.of_hasPullback p t).flip
  rw [← h] at sq
  -- Pasting the right square gives the strict fiber of the composite.
  refine (IsPullback.of_right (h₁₁ := strictFiberMap a (𝟙 B) (by simp [h])
      (Category.comp_id t)) (h₁₂ := pullback.snd q t) (h₂₂ := q) ?_
      (strictFiberMap_fst ..) (IsPullback.of_hasPullback q t).flip).flip
  rw [strictFiberMap_snd]
  exact h ▸ sq

private theorem isIso_strictFiberMap_of_isPullback {p : E ⟶ B} {q : F ⟶ D}
    {a : E ⟶ F} {b : B ⟶ D} (h : IsPullback a p q b)
    (t : (Δ[0] : SSet.{s}) ⟶ B) :
    IsIso (strictFiberMap a b h.w (rfl : t ≫ b = t ≫ b)) := by
  let m := strictFiberMap a b h.w (rfl : t ≫ b = t ≫ b)
  let k := h.lift (pullback.fst q (t ≫ b)) (pullback.snd q (t ≫ b) ≫ t)
    (by rw [Category.assoc, pullback.condition])
  let n : pullback q (t ≫ b) ⟶ pullback p t :=
    pullback.lift k (pullback.snd q (t ≫ b)) (h.lift_snd ..)
  refine ⟨⟨n, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · simp only [n, Category.assoc, pullback.lift_fst, Category.id_comp]
      apply h.hom_ext
      · simp [k]
      · rw [Category.assoc, h.lift_snd, strictFiberMap_snd_assoc, pullback.condition]
    · simp [n]
  · apply pullback.hom_ext <;> simp [n, k, Category.assoc]

private theorem fiberFibration {p : E ⟶ B} [Fibration p] (t : (Δ[0] : SSet.{s}) ⟶ B) :
    Fibration (terminal.from (pullback p t)) := by
  let : Fibration (pullback.snd p t) := (fibration_iff _).2
    ((fibrations SSet.{s}).of_isPullback (IsPullback.of_hasPullback p t) (mem_fibrations p))
  rw [show terminal.from (pullback p t) = pullback.snd p t ≫ terminal.from _ from terminal.hom_ext _ _]
  let : IsIso (terminal.from (Δ[0] : SSet.{s})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  infer_instance

private theorem fiberRlp {p : E ⟶ B} (hp : (monomorphisms SSet.{s}).rlp p)
    (t : (Δ[0] : SSet.{s}) ⟶ B) :
    (monomorphisms SSet.{s}).rlp (terminal.from (pullback p t)) := by
  rw [show terminal.from (pullback p t) = pullback.snd p t ≫ terminal.from _ from terminal.hom_ext _ _]
  let : IsIso (terminal.from (Δ[0] : SSet.{s})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  exact (monomorphisms SSet.{s}).rlp.comp_mem _ _
    ((monomorphisms SSet.{s}).rlp.of_isPullback (IsPullback.of_hasPullback p t) hp)
    (rlp_of_isIso _ _)

private theorem weakOfRlp {p : E ⟶ B} (hp : (monomorphisms SSet.{s}).rlp p) :
    WeakEquivalence p := by
  let : Fibration p := (SSet.modelCategoryQuillen.fibration_iff p).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hp)
  exact (weakEquivalence_iff _).2
    ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration p).1 hp)

private theorem fiberRlp_iff_of_weakEquivalence {p : E ⟶ B} {q : F ⟶ D}
    [Fibration p] [Fibration q] {t : (Δ[0] : SSet.{s}) ⟶ B} {z : (Δ[0] : SSet.{s}) ⟶ D}
    (a : pullback p t ⟶ pullback q z) [WeakEquivalence a] :
    (monomorphisms SSet.{s}).rlp (terminal.from (pullback p t)) ↔
      (monomorphisms SSet.{s}).rlp (terminal.from (pullback q z)) := by
  let : Fibration (terminal.from (pullback p t)) := fiberFibration t
  let : Fibration (terminal.from (pullback q z)) := fiberFibration z
  rw [rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration,
    rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration]
  change (weakEquivalences SSet.{s}) (terminal.from (pullback p t)) ↔
    (weakEquivalences SSet.{s}) (terminal.from (pullback q z))
  rw [← weakEquivalence_iff, ← weakEquivalence_iff,
    show terminal.from (pullback p t) = a ≫ terminal.from _ from terminal.hom_ext _ _,
    weakEquivalence_precomp_iff]

end Fibers


private abbrev simplexPointIso : (Δ[0] : SSet.{s}) ≅ 𝟙_ SSet.{s} :=
  stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit

/-- Ordinary arrows give exactly the simplicial vertices of the original
enriched mapping space. -/
def mappingVertexEquiv (A X : C) : (A ⟶ X) ≃ ((Δ[0] : SSet.{s}) ⟶ Maps(A, X)) :=
  (eHomEquiv SSet.{s}).trans ((simplexPointIso.{s}).symm.homCongr (Iso.refl _))

omit [ModelCategory C] in
private theorem mappingVertexEquiv_apply {A X : C} (f : A ⟶ X) :
    mappingVertexEquiv A X f = simplexPointIso.hom ≫ eHomEquiv SSet.{s} f := by
  simp [mappingVertexEquiv, Iso.homCongr_apply]

omit [ModelCategory C] in
/-- The vertex of a composite is the restriction of the vertex of its second arrow. -/
theorem mappingVertexEquiv_pre {A B X : C} (i : A ⟶ B) (t : B ⟶ X) :
    mappingVertexEquiv A X (i ≫ t) = mappingVertexEquiv B X t ≫ preₘ i X := by
  rw [mappingVertexEquiv_apply, mappingVertexEquiv_apply, eHomEquiv_comp]
  dsimp only [eHomWhiskerRight]
  simp only [Category.assoc, tensorHom_def', ← leftUnitor_inv_naturality_assoc]

omit [ModelCategory C] in
/-- The vertex of a composite is the postcomposition of the vertex of its first arrow. -/
theorem mappingVertexEquiv_post {A X Y : C} (t : A ⟶ X) (p : X ⟶ Y) :
    mappingVertexEquiv A Y (t ≫ p) = mappingVertexEquiv A X t ≫ postₘ A p := by
  rw [mappingVertexEquiv_apply, mappingVertexEquiv_apply, eHomEquiv_comp]
  dsimp only [eHomWhiskerLeft]
  have he : (λ_ (𝟙_ SSet.{s})).inv = (ρ_ (𝟙_ SSet.{s})).inv :=
    congrArg Iso.inv (Iso.ext unitors_equal)
  simp only [Category.assoc, tensorHom_def, he, rightUnitor_inv_naturality_assoc,
    comp_whiskerRight_assoc]

omit [ModelCategory C] in
private theorem mappingPushout (T : SimplicialTensorCotensor (C := C))
    {A B D P : C} {i : A ⟶ B} {j : A ⟶ D} {k : B ⟶ P} {l : D ⟶ P}
    (h : IsPushout i j k l) (X : C) :
    IsPullback (preₘ k X) (preₘ l X) (preₘ i X) (preₘ j X) := by
  have w : preₘ k X ≫ preₘ i X = preₘ l X ≫ preₘ j X := by
    rw [← eHomWhiskerRight_comp, ← eHomWhiskerRight_comp, h.w]
  refine ⟨⟨w⟩, ⟨PullbackCone.isLimitAux' (PullbackCone.mk _ _ w) (fun c ↦ ?_)⟩⟩
  let K := c.pt
  let L := T.tensor.flip.obj K
  let : L.IsLeftAdjoint := (T.tensorCotensor.adj K).isLeftAdjoint
  let H := h.map L
  let equiv (Z : C) := (T.tensorHom.adj Z).homEquiv K X
  have nat {Y Z : C} (f : Y ⟶ Z) (g : L.obj Z ⟶ X) :
      equiv Y (L.map f ≫ g) = equiv Z g ≫ preₘ f X :=
    T.tensorHom.homEquiv_naturality_one f g
  let b := (equiv B).symm c.fst
  let d := (equiv D).symm c.snd
  have e : L.map i ≫ b = L.map j ≫ d := by
    apply (equiv A).injective
    rw [nat, nat, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact c.condition
  refine ⟨equiv P (H.desc b d e), ?_, ?_, ?_⟩
  · rw [PullbackCone.mk_fst, ← nat, H.inl_desc, Equiv.apply_symm_apply]
  · rw [PullbackCone.mk_snd, ← nat, H.inr_desc, Equiv.apply_symm_apply]
  · intro m h₁ h₂
    apply (equiv P).symm.injective
    rw [Equiv.symm_apply_apply]
    apply H.hom_ext
    · apply (equiv B).injective
      rw [nat, Equiv.apply_symm_apply, H.inl_desc, Equiv.apply_symm_apply]
      exact h₁
    · apply (equiv D).injective
      rw [nat, Equiv.apply_symm_apply, H.inr_desc, Equiv.apply_symm_apply]
      exact h₂


private def mappingFiberPre {A B D X : C} {i : A ⟶ B} {k : A ⟶ D}
    (j : B ⟶ D) (w : i ≫ j = k) (t : (Δ[0] : SSet.{s}) ⟶ Maps(A, X)) :
    pullback (preₘ k X) t ⟶ pullback (preₘ i X) t :=
  strictFiberMap (preₘ j X) (𝟙 _) (by rw [← eHomWhiskerRight_comp, w, Category.comp_id])
    (Category.comp_id t)

omit [ModelCategory C] in
private theorem mappingFiberPre_comp {A B D E X : C} {i : A ⟶ B} {j : A ⟶ D}
    {k : A ⟶ E} (f : B ⟶ D) (g : D ⟶ E) (w : i ≫ f = j) (v : j ≫ g = k)
    (t : (Δ[0] : SSet.{s}) ⟶ Maps(A, X)) :
    mappingFiberPre g v t ≫ mappingFiberPre f w t =
      mappingFiberPre (f ≫ g) (by rw [← Category.assoc, w, v]) t := by
  apply pullback.hom_ext
  · simp only [mappingFiberPre, strictFiberMap_fst, strictFiberMap_fst_assoc, eHomWhiskerRight_comp,
      Category.assoc]
  · simp only [mappingFiberPre, Category.assoc, strictFiberMap_snd]

private theorem mappingFiberPre_weak_of_trivialCofibration
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    {A B D X : C} {i : A ⟶ B} {k : A ⟶ D} (j : B ⟶ D) (w : i ≫ j = k)
    (t : (Δ[0] : SSet.{s}) ⟶ Maps(A, X))
    [Cofibration j] [WeakEquivalence j] [IsFibrant X] :
    WeakEquivalence (mappingFiberPre j w t) :=
  weakOfRlp ((monomorphisms SSet.{s}).rlp.of_isPullback
    (isPullback_strictFiberMap_over_id (preₘ j X) (by rw [← eHomWhiskerRight_comp, w]) t)
    (pre_rlp T hT j))

/-- Brown's factorization for relative cofibrant objects, applied to the
actual precomposition maps on strict fibers over the fixed vertex. -/
private theorem mappingFiberPre_weak
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    {A B D X : C} {i : A ⟶ B} {k : A ⟶ D} (j : B ⟶ D) (w : i ≫ j = k)
    (t : (Δ[0] : SSet.{s}) ⟶ Maps(A, X))
    [Cofibration i] [Cofibration k] [WeakEquivalence j] [IsFibrant X] :
    WeakEquivalence (mappingFiberPre j w t) := by
  let f := pushout.desc j (𝟙 D) (by rw [w, Category.comp_id])
  let d := factorizationData (cofibrations C) (trivialFibrations C) f
  let a := pushout.inl i k ≫ d.i
  let b := pushout.inr i k ≫ d.i
  let q := i ≫ a
  have ha : a ≫ d.p = j := by
    rw [Category.assoc, d.fac, pushout.inl_desc]
  have hb : b ≫ d.p = 𝟙 D := by
    rw [Category.assoc, d.fac, pushout.inr_desc]
  have wa : i ≫ a = q := rfl
  have wb : k ≫ b = q := by
    dsimp only [a, b, q]
    rw [← Category.assoc, ← Category.assoc, pushout.condition]
  have wp : q ≫ d.p = k := by rw [← wa, Category.assoc, ha, w]
  let : Cofibration (pushout.inl i k) := (cofibration_iff _).2
    ((cofibrations C).of_isPushout (IsPushout.of_hasPushout i k) (mem_cofibrations k))
  let : Cofibration (pushout.inr i k) := (cofibration_iff _).2
    ((cofibrations C).of_isPushout (IsPushout.of_hasPushout i k).flip (mem_cofibrations i))
  let : Cofibration a := inferInstanceAs (Cofibration (_ ≫ d.i))
  let : Cofibration b := inferInstanceAs (Cofibration (_ ≫ d.i))
  let : WeakEquivalence a := weakEquivalence_of_postcomp_of_fac ha
  let : WeakEquivalence b := weakEquivalence_of_postcomp_of_fac hb
  let : WeakEquivalence (mappingFiberPre a wa t) :=
    mappingFiberPre_weak_of_trivialCofibration T hT a wa t
  let : WeakEquivalence (mappingFiberPre b wb t) :=
    mappingFiberPre_weak_of_trivialCofibration T hT b wb t
  have sectionFiber : mappingFiberPre d.p wp t ≫ mappingFiberPre b wb t = 𝟙 _ := by
    rw [mappingFiberPre_comp]
    -- Both source and target lie over the same fixed point.
    simp only [mappingFiberPre, hb, eHomWhiskerRight_id]
    apply pullback.hom_ext <;> simp
  let : WeakEquivalence (mappingFiberPre d.p wp t) := weakEquivalence_of_postcomp_of_fac sectionFiber
  have compFiber : mappingFiberPre d.p wp t ≫ mappingFiberPre a wa t = mappingFiberPre j w t := by
    rw [mappingFiberPre_comp]
    apply pullback.hom_ext <;> simp [mappingFiberPre, ha]
  rw [← compFiber]
  infer_instance

private def mappingFiberPost {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y)
    {t : (Δ[0] : SSet.{s}) ⟶ Maps(A, X)} {z : (Δ[0] : SSet.{s}) ⟶ Maps(A, Y)}
    (hz : t ≫ postₘ A p = z) : pullback (preₘ i X) t ⟶ pullback (preₘ i Y) z :=
  strictFiberMap (postₘ B p) (postₘ A p) (eHom_whisker_exchange SSet.{s} i p) hz

omit [ModelCategory C] in
private theorem mappingFiberPost_comp {A B X Y Z : C} (i : A ⟶ B) (p : X ⟶ Y) (q : Y ⟶ Z)
    {t : (Δ[0] : SSet.{s}) ⟶ Maps(A, X)} {y : (Δ[0] : SSet.{s}) ⟶ Maps(A, Y)}
    {z : (Δ[0] : SSet.{s}) ⟶ Maps(A, Z)}
    (hy : t ≫ postₘ A p = y) (hz : y ≫ postₘ A q = z) :
    mappingFiberPost i p hy ≫ mappingFiberPost i q hz =
      mappingFiberPost i (p ≫ q) (by rw [eHomWhiskerLeft_comp, ← Category.assoc, hy, hz]) := by
  apply pullback.hom_ext
  · simp only [mappingFiberPost, strictFiberMap_fst, strictFiberMap_fst_assoc, eHomWhiskerLeft_comp,
      Category.assoc]
  · simp only [mappingFiberPost, Category.assoc, strictFiberMap_snd]

private theorem mappingFiberPost_weak_of_trivialFibration
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y)
    [Cofibration i] [Fibration p] [WeakEquivalence p]
    {t : (Δ[0] : SSet.{s}) ⟶ Maps(A, X)} {z : (Δ[0] : SSet.{s}) ⟶ Maps(A, Y)}
    (hz : t ≫ postₘ A p = z) : WeakEquivalence (mappingFiberPost i p hz) := by
  let P := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{s} C) i p
  let a : pullback (preₘ i Y) z ⟶ P.pt :=
    P.isPullback.lift (pullback.snd _ _ ≫ t) (pullback.fst _ _) (by
      change (pullback.snd _ _ ≫ t) ≫ postₘ A p = pullback.fst _ _ ≫ preₘ i Y
      rw [Category.assoc, hz, pullback.condition])
  have ha₁ : a ≫ P.fst = pullback.snd _ _ ≫ t := P.isPullback.lift_fst ..
  have ha₂ : a ≫ P.snd = pullback.fst _ _ := P.isPullback.lift_snd ..
  have hp₁ : P.π ≫ P.fst = preₘ i X := P.π_fst
  have hp₂ : P.π ≫ P.snd = postₘ B p := P.π_snd
  have w : (pullback.fst (preₘ i X) t) ≫ P.π = mappingFiberPost i p hz ≫ a := by
    apply P.hom_ext
    · simp only [Category.assoc, hp₁, ha₁, mappingFiberPost, strictFiberMap_snd_assoc,
        pullback.condition]
    · simp only [Category.assoc, hp₂, ha₂, mappingFiberPost, strictFiberMap_fst]
  have sq : IsPullback (pullback.fst (preₘ i X) t) (mappingFiberPost i p hz) P.π a := by
    refine ⟨⟨w⟩, ⟨PullbackCone.isLimitAux' (PullbackCone.mk _ _ w) (fun c ↦ ?_)⟩⟩
    have c₁ := congrArg (· ≫ P.fst) c.condition
    have c₂ := congrArg (· ≫ P.snd) c.condition
    simp only [Category.assoc, hp₁, ha₁] at c₁
    simp only [Category.assoc, hp₂, ha₂] at c₂
    let m := pullback.lift c.fst (c.snd ≫ pullback.snd _ _) (by
      rw [Category.assoc, c₁])
    refine ⟨m, pullback.lift_fst _ _ _, ?_, ?_⟩
    · apply pullback.hom_ext
      · simp only [PullbackCone.mk_snd, Category.assoc, mappingFiberPost, strictFiberMap_fst,
          m, pullback.lift_fst_assoc, c₂]
      · simp [mappingFiberPost, m]
    · intro l hl₁ hl₂
      simp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hl₁ hl₂
      apply pullback.hom_ext (f := preₘ i X) (g := t)
      · simpa [m] using hl₁
      · simpa [m, Category.assoc, mappingFiberPost] using congrArg (· ≫ pullback.snd _ _) hl₂
  exact weakOfRlp ((monomorphisms SSet.{s}).rlp.of_isPullback sq
    (mappingComparison_trivial T hT i p (Or.inr inferInstance)))

/-- A weak equivalence of fibrant targets gives a weak equivalence on the
original strict mapping fibers over the supplied vertex and its image. -/
private theorem mappingFiberPost_weak (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y)
    [Cofibration i] [IsFibrant X] [IsFibrant Y] [WeakEquivalence p]
    {t : (Δ[0] : SSet.{s}) ⟶ Maps(A, X)} {z : (Δ[0] : SSet.{s}) ⟶ Maps(A, Y)}
    (hz : t ≫ postₘ A p = z) : WeakEquivalence (mappingFiberPost i p hz) := by
  obtain ⟨d⟩ := (inferInstance : Nonempty (FibrantBrownFactorization p))
  let y := t ≫ postₘ A d.i
  have hr : y ≫ postₘ A d.r = t := by
    dsimp only [y]
    rw [Category.assoc, ← eHomWhiskerLeft_comp, d.i_r, eHomWhiskerLeft_id, Category.comp_id]
  have hp : y ≫ postₘ A d.p = z := by
    dsimp only [y]
    rw [Category.assoc, ← eHomWhiskerLeft_comp, d.fac, hz]
  let : WeakEquivalence (mappingFiberPost i d.r hr) :=
    mappingFiberPost_weak_of_trivialFibration T hT i d.r hr
  let : WeakEquivalence (mappingFiberPost i d.p hp) :=
    mappingFiberPost_weak_of_trivialFibration T hT i d.p hp
  have sectionFiber : mappingFiberPost i d.i (rfl : t ≫ postₘ A d.i = y) ≫
      mappingFiberPost i d.r hr = 𝟙 _ := by
    rw [mappingFiberPost_comp]
    apply pullback.hom_ext <;> simp [mappingFiberPost, d.i_r]
  let : WeakEquivalence (mappingFiberPost i d.i (rfl : t ≫ postₘ A d.i = y)) :=
    weakEquivalence_of_postcomp_of_fac sectionFiber
  have compFiber : mappingFiberPost i d.i (rfl : t ≫ postₘ A d.i = y) ≫
      mappingFiberPost i d.p hp = mappingFiberPost i p hz := by
    rw [mappingFiberPost_comp]
    apply pullback.hom_ext <;> simp [mappingFiberPost, d.fac]
  rw [← compFiber]
  infer_instance


private theorem isIso_derivedMappingInto_map_iff_of_replacement
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    {A B A' B' : C} (i : A ⟶ B) (i' : A' ⟶ B') (a : A' ⟶ A) (b : B' ⟶ B)
    [WeakEquivalence a] [WeakEquivalence b] (h : i' ≫ b = a ≫ i) (X : C) [IsFibrant X] :
    IsIso ((derivedMappingInto T hT X).map ((Qₘ).map i).op) ↔
    IsIso ((derivedMappingInto T hT X).map ((Qₘ).map i').op) := by
  let D := derivedMappingInto T hT X
  let Q := (Qₘ).op ⋙ D
  let : IsIso ((Qₘ).map a) := Localization.inverts _ _ a (mem_weakEquivalences a)
  let : IsIso ((Qₘ).map b) := Localization.inverts _ _ b (mem_weakEquivalences b)
  let : IsIso (Q.map a.op) := D.map_isIso ((Qₘ).map a).op
  let : IsIso (Q.map b.op) := D.map_isIso ((Qₘ).map b).op
  change IsIso (Q.map i.op) ↔ IsIso (Q.map i'.op)
  have w : Q.map i.op ≫ Q.map a.op = Q.map b.op ≫ Q.map i'.op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h]
  rw [← isIso_comp_right_iff (Q.map i.op) (Q.map a.op), w, isIso_comp_left_iff]

/-- For a cofibration between cofibrant objects, the derived restriction into `X` is an isomorphism
exactly when the restriction of simplicial mapping spaces is a trivial Kan fibration. -/
theorem isIso_derivedMappingInto_map_iff_rlp (T : SimplicialTensorCotensor (C := C))
    (hT : T.IsModelCompatible) (X : C) [IsFibrant X] {A B : C}
    [IsCofibrant A] [IsCofibrant B] (i : A ⟶ B) [Cofibration i] :
    IsIso ((derivedMappingInto T hT X).map ((Qₘ).map i).op) ↔
      (monomorphisms SSet.{s}).rlp (preₘ i X) := by
  let : Fibration (preₘ i X) := pre_fibration T hT i
  exact (isIso_derivedMappingInto_map_iff T hT X i).trans
    (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).symm

/-- **HTT Lemma A.3.7.1.** In a left proper simplicial model category, a
cofibration is an equivalence relative to a class of homotopy-category arrows
exactly when restriction along the original map is a trivial Kan fibration
into every fibrant local object. Neither endpoint need be cofibrant. -/
theorem isDerivedLocalEquivalence_iff_mapping_trivialKanFibration
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    (hL : IsLeftProper C) (S : MorphismProperty (weakEquivalences C).Localization)
    {A B : C} (i : A ⟶ B) [Cofibration i] :
    IsDerivedLocalEquivalence T hT S ((Qₘ).map i) ↔
      ∀ (X : C) [IsFibrant X], IsFibrantMappingLocal T hT S X →
        (monomorphisms SSet.{s}).rlp (preₘ i X) := by
  let f := CofibrantObject.HoCat.pResolutionObj A
  let d := factorizationData (cofibrations C) (trivialFibrations C) (f ≫ i)
  let i' := d.i
  let a := pushout.inr i' f
  let g := pushout.inl i' f
  let j := pushout.desc d.p i d.fac
  have wj : a ≫ j = i := pushout.inr_desc _ _ _
  let : IsCofibrant d.Z := isCofibrant_of_cofibration i'
  let : Cofibration a := (cofibration_iff _).2
    ((cofibrations C).of_isPushout (IsPushout.of_hasPushout i' f).flip (mem_cofibrations i'))
  let : WeakEquivalence g := ((isLeftProper_iff C).1 hL) (IsPushout.of_hasPushout i' f)
    inferInstance inferInstance
  let : WeakEquivalence j := weakEquivalence_of_precomp_of_fac (pushout.inl_desc d.p i d.fac)
  have localCriterion (X : C) [IsFibrant X] :
      IsIso ((derivedMappingInto T hT X).map ((Qₘ).map i).op) ↔
        (monomorphisms SSet.{s}).rlp (preₘ i' X) :=
    (isIso_derivedMappingInto_map_iff_of_replacement T hT i i' f d.p d.fac X).trans
      (isIso_derivedMappingInto_map_iff_rlp T hT X i')
  -- The two vertex fibers are compared using the original weak equivalence
  -- under A and the mapping-space pullback square of the actual pushout.
  have compareFibers (X : C) [IsFibrant X] (t : A ⟶ X) :
      (monomorphisms SSet.{s}).rlp (terminal.from (pullback (preₘ i X) (mappingVertexEquiv A X t))) ↔
      (monomorphisms SSet.{s}).rlp
        (terminal.from (pullback (preₘ i' X) (mappingVertexEquiv _ X (f ≫ t)))) := by
    let v := mappingVertexEquiv A X t
    let : Fibration (preₘ i X) := pre_fibration T hT i
    let : Fibration (preₘ a X) := pre_fibration T hT a
    let : Fibration (preₘ i' X) := pre_fibration T hT i'
    let : WeakEquivalence (mappingFiberPre j wj v) := mappingFiberPre_weak T hT j wj v
    have sq := mappingPushout T (IsPushout.of_hasPushout i' f) X
    let : IsIso (strictFiberMap (preₘ g X) (preₘ f X) sq.w (rfl : v ≫ preₘ f X = _)) :=
      isIso_strictFiberMap_of_isPullback sq v
    rw [mappingVertexEquiv_pre]
    exact (fiberRlp_iff_of_weakEquivalence (mappingFiberPre j wj v)).trans
      (fiberRlp_iff_of_weakEquivalence (strictFiberMap (preₘ g X) (preₘ f X) sq.w rfl))
  constructor
  · intro h X _ hX
    let : Fibration (preₘ i X) := pre_fibration T hT i
    apply LeanFormalizations.Quasicategories.rlp_monomorphisms_of_fibration_of_trivial_vertexFibers
    intro v
    obtain ⟨t, rfl⟩ := (mappingVertexEquiv A X).surjective v
    exact (compareFibers X t).2 (fiberRlp ((localCriterion X).1 (h X hX)) _)
  · intro h X _ hX
    apply (localCriterion X).2
    let : Fibration (preₘ i' X) := pre_fibration T hT i'
    apply LeanFormalizations.Quasicategories.rlp_monomorphisms_of_fibration_of_trivial_vertexFibers
    intro v
    obtain ⟨t, rfl⟩ := (mappingVertexEquiv _ X).surjective v
    -- First factor the chosen vertex through a trivial fibration. The second
    -- pushout makes its image factor through f, while preserving the fiber.
    let e := factorizationData (cofibrations C) (trivialFibrations C) t
    let Y := e.Z
    let : IsFibrant Y := isFibrant_of_fibration e.p
    have hY : IsFibrantMappingLocal T hT S Y :=
      (isFibrantMappingLocal_iff_of_weakEquivalence T hT S e.p).2 hX
    let m := factorizationData (trivialCofibrations C) (fibrations C)
      (terminal.from (pushout e.i f))
    let Z := m.Z
    let : IsFibrant Z := (isFibrant_iff _).2 (by
      rw [show terminal.from Z = m.p from terminal.hom_ext _ _]
      infer_instance)
    let k := pushout.inl e.i f ≫ m.i
    let u := pushout.inr e.i f ≫ m.i
    let : WeakEquivalence (pushout.inl e.i f) :=
      ((isLeftProper_iff C).1 hL) (IsPushout.of_hasPushout e.i f) inferInstance inferInstance
    let : WeakEquivalence k := inferInstanceAs (WeakEquivalence (_ ≫ m.i))
    have hZ := (isFibrantMappingLocal_iff_of_weakEquivalence T hT S k).1 hY
    have hu : e.i ≫ k = f ≫ u := by
      dsimp only [k, u]
      rw [← Category.assoc, ← Category.assoc, pushout.condition]
    have hp : mappingVertexEquiv _ Y e.i ≫ postₘ _ e.p = mappingVertexEquiv _ X t := by
      rw [← mappingVertexEquiv_post, e.fac]
    have hk : mappingVertexEquiv _ Y e.i ≫ postₘ _ k = mappingVertexEquiv _ Z (f ≫ u) := by
      rw [← mappingVertexEquiv_post, hu]
    let : Fibration (preₘ i' Y) := pre_fibration T hT i'
    let : Fibration (preₘ i' Z) := pre_fibration T hT i'
    let : WeakEquivalence (mappingFiberPost i' e.p hp) := mappingFiberPost_weak T hT i' e.p hp
    let : WeakEquivalence (mappingFiberPost i' k hk) := mappingFiberPost_weak T hT i' k hk
    exact (fiberRlp_iff_of_weakEquivalence (mappingFiberPost i' e.p hp)).1
      ((fiberRlp_iff_of_weakEquivalence (mappingFiberPost i' k hk)).2
        ((compareFibers Z u).1 (fiberRlp (h Z hZ) _)))

end

end HigherToposTheory
