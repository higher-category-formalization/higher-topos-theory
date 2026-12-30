/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

The proof of `isPullback_discreteFiber` follows the proof of
`SSet.Subcomplex.isPullback_fromPreimage` in
LeanFormalizations/Quasicategories/SimplicialSubcomplexPullbacks.lean in lean-formalizations at
revision add9228c0df77a23adcc9653d123929c556bdde1.
See LICENSES/lean-formalizations-Apache-2.0.txt.
The other declarations of this module are not adapted from lean-formalizations.
-/
module

public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import HigherToposTheory.Chapter4.StrictKanPullbacks
public import HigherToposTheory.Chapter5.SpacesEdges
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.ClassifyingObjects
public import LeanFormalizations.Quasicategories.ComponentSubcomplex

import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.ClassifyingObjects
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter4.SpacesLimitExistence
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

/-!
# Toward the subobject classifier of spaces

[HTT Example 6.1.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=584), April 9, 2017,
printed p. 566, says that the two-point discrete space `{0, 1}` is a subobject classifier for
the ∞-category of spaces. This file proves the two inputs about Kan complexes that the example
rests on.

* A map `χ : Y ⟶ {0, 1}` to a discrete space cuts out a union of path components
  `discreteFiber χ a` of `Y`. Its inclusion is the strict pullback of the point `a`, and this
  strict square is a pullback square in `spaces` (`isPullbackSquare_discreteFiber`, through
  the strict Kan pullback theorem `isPullbackSquare_strictKanSquareNerve`).
* A map of Kan complexes is a monomorphism of `spaces` (a `(-1)`-truncated map, Remark 5.5.6.9)
  exactly when it is, up to a simplicial homotopy equivalence of its source, the inclusion of
  such a union of components (`isMonomorphism_spacesEdge_iff_exists_discreteFiber`). Every arrow
  of `spaces` comes from a unique map of Kan complexes (`spacesEdge_bijective`), so this
  describes all monomorphisms of `spaces` (`isMonomorphism_spaces_iff_exists_discreteFiber`).

The inclusion of the point `true` into `{0, 1}` is a monomorphism, so it is an object of the
subcategory `O^(mono)` of Definition 6.1.6.1. The example follows from the finality of that
object (`isSubobjectClassifier_of_isHFinal`). Toward that finality:

* a map of homotopy discrete Kan complexes is a simplicial homotopy equivalence exactly when it
  is bijective on path components (`hasSimplicialHomotopyInverse_iff_bijective_mapπ₀`);
* mapping spaces of `spaces` into a discrete space are discrete
  (`isDiscreteObject_spaces_discreteKan`);
* so the finality is equivalent to two conditions over each object of `spaces`: the fiber of
  `O^(mono) → spaces` there is homotopy discrete, and a strict fiber map into it is bijective
  on components (`isHFinal_spacesTrueVertex_iff`).

The strict square cutting out a union of components has the inclusion of `true` as its right
edge (`discreteFiberSquare_rightEdge`), and that inclusion is the image of a function of sets
(`spacesTrueArrow_eq_discreteSpaces`). The homotopy discreteness of the fibers and the bijection
on components are proved in `Chapter6/SpacesSubobjectClassifierFinality`, which concludes the
example (`isSubobjectClassifier_spaces`).
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Unions of path components cut out by a discrete label -/

section DiscreteFiber

variable {Y : SSet.{u}} {A : Type u}

private theorem map_const_zero_zero {Y : SSet.{u}} (y : Y _⦋0⦌) :
    Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y := by
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  simp

/-- A map to a discrete space takes the same value on a simplex and on each of its faces. -/
private theorem discreteLabel_map (χ : Y ⟶ (discreteKan A).obj) {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (σ : Y.obj n) : χ.app m (Y.map f σ) = χ.app n σ :=
  ConcreteCategory.congr_hom (χ.naturality f) σ

/-- The simplices of `Y` that a map to the discrete space on `A` sends to `a`. All vertices of a
simplex have the same label, so this is a union of path components of `Y`. -/
def discreteFiber (χ : Y ⟶ (discreteKan A).obj) (a : A) : Y.Subcomplex where
  obj n := {σ | χ.app n σ = a}
  map {n m} f σ hσ := by
    change χ.app m (Y.map f σ) = a
    rw [← hσ]
    exact discreteLabel_map χ f σ

theorem mem_discreteFiber_iff (χ : Y ⟶ (discreteKan A).obj) (a : A) {n : SimplexCategoryᵒᵖ}
    (σ : Y.obj n) : σ ∈ (discreteFiber χ a).obj n ↔ χ.app n σ = a :=
  Iff.rfl

/-- The label is constant along edges, so `discreteFiber χ a` is a union of path components:
the two ends of an edge lie in it together. -/
theorem mem_discreteFiber_iff_of_edge (χ : Y ⟶ (discreteKan A).obj) (a : A) {y₀ y₁ : Y _⦋0⦌}
    (e : Y.Edge y₀ y₁) :
    y₀ ∈ (discreteFiber χ a).obj _ ↔ y₁ ∈ (discreteFiber χ a).obj _ := by
  have h₀ : χ.app _ y₀ = χ.app _ e.edge :=
    (congrArg (χ.app _) e.src_eq).symm.trans (discreteLabel_map χ _ e.edge)
  have h₁ : χ.app _ y₁ = χ.app _ e.edge :=
    (congrArg (χ.app _) e.tgt_eq).symm.trans (discreteLabel_map χ _ e.edge)
  rw [mem_discreteFiber_iff, mem_discreteFiber_iff, h₀, h₁]

/-- A simplex lies in `discreteFiber χ a` exactly when its first vertex does. -/
theorem mem_discreteFiber_iff_vertex (χ : Y ⟶ (discreteKan A).obj) (a : A) {n : ℕ}
    (σ : Y _⦋n⦌) :
    σ ∈ (discreteFiber χ a).obj _ ↔
      Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ ∈ (discreteFiber χ a).obj _ := by
  rw [mem_discreteFiber_iff, mem_discreteFiber_iff, discreteLabel_map]

/-- The components of `Y` labelled `a`. -/
def discreteLabelComponents (χ : Y ⟶ (discreteKan A).obj) (a : A) : π₀ Y → Prop :=
  π₀.lift (fun y ↦ χ.app _ y = a) (fun _ _ e ↦ propext (mem_discreteFiber_iff_of_edge χ a e))

/-- `discreteFiber χ a` is the union of components of lean-formalizations' `componentSubcomplex`
for the components labelled `a`. -/
theorem discreteFiber_eq_componentSubcomplex (χ : Y ⟶ (discreteKan A).obj) (a : A) :
    discreteFiber χ a =
      LeanFormalizations.Quasicategories.componentSubcomplex (discreteLabelComponents χ a) := by
  ext ⟨n⟩ σ
  rw [LeanFormalizations.Quasicategories.mem_componentSubcomplex_iff _ σ
    (SimplexCategory.const ⦋0⦌ n 0), mem_discreteFiber_iff]
  change _ ↔ χ.app _ (Y.map _ σ) = a
  rw [discreteLabel_map]

/-- The point `a` of the discrete space on `A`. -/
def discreteKanPoint (a : A) : onePointSpace.{u}.obj ⟶ (discreteKan A).obj :=
  (SimplicialObject.const (Type u)).map (↾fun _ ↦ a)

/-- The map from a union of components to the point. -/
def discreteFiberToPoint (χ : Y ⟶ (discreteKan A).obj) (a : A) :
    (discreteFiber χ a : SSet.{u}) ⟶ onePointSpace.{u}.obj :=
  (Functor.isTerminalConst _ Types.isTerminalPUnit).from _

/-- The union of components labelled `a` is the strict pullback of the point `a` along the
label. -/
theorem isPullback_discreteFiber (χ : Y ⟶ (discreteKan A).obj) (a : A) :
    IsPullback (discreteFiberToPoint χ a) (discreteFiber χ a).ι (discreteKanPoint a) χ := by
  have hT : IsTerminal onePointSpace.{u}.obj := Functor.isTerminalConst _ Types.isTerminalPUnit
  have w : discreteFiberToPoint χ a ≫ discreteKanPoint a = (discreteFiber χ a).ι ≫ χ := by
    ext n σ
    exact σ.2.symm
  refine IsPullback.of_isLimit' ⟨w⟩ ?_
  have hr (s : PullbackCone (discreteKanPoint a) χ) :
      Subcomplex.range s.snd ≤ discreteFiber χ a := by
    rintro d _ ⟨x, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition d) x).symm
  refine PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift s.snd (hr s)) (fun s ↦ hT.hom_ext _ _)
    (fun s ↦ Subcomplex.lift_ι _ _) (fun s m _ hm ↦ ?_)
  apply (cancel_mono (discreteFiber χ a).ι).1
  rw [hm, Subcomplex.lift_ι]

instance fibration_discreteKanPoint (a : A) : Fibration (discreteKanPoint a) :=
  SSet.fibration_of_const _

instance fibration_discreteFiber_ι (χ : Y ⟶ (discreteKan A).obj) (a : A) :
    Fibration (discreteFiber χ a).ι :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.rlp.of_isPullback (isPullback_discreteFiber χ a)
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))

instance kanComplex_discreteFiber [Y.KanComplex] (χ : Y ⟶ (discreteKan A).obj) (a : A) :
    (discreteFiber χ a : SSet.{u}).KanComplex :=
  isFibrant_of_fibration (discreteFiber χ a).ι

/-- **Pulling back the point of a discrete space.** For a Kan complex `Y` and a map `χ` to the
discrete space on `A`, the strict pullback square cutting out the components labelled `a` is a
pullback square in `spaces`. For `A = {0, 1}` and `a = 1` this is the pullback of the
inclusion `{1} → {0, 1}` along `χ`, namely `χ⁻¹(1)`. -/
theorem isPullbackSquare_discreteFiber [Y.KanComplex] (χ : Y ⟶ (discreteKan A).obj) (a : A) :
    IsPullbackSquare (strictKanSquareNerve (discreteFiberToPoint χ a) (discreteFiber χ a).ι
      (discreteKanPoint a) χ (isPullback_discreteFiber χ a).w) :=
  isPullbackSquare_strictKanSquareNerve _ _ _ _ (isPullback_discreteFiber χ a)

/-- The fiber of a monomorphism over a vertex in its image is a point. -/
private theorem isIso_pullback_snd_of_factor {Z W : SSet.{u}} (i : Z ⟶ W) [Mono i] (z : Z _⦋0⦌)
    (w : W _⦋0⦌) (hw : i.app _ z = w) :
    IsIso (pullback.snd i (SSet.const w : (Δ[0] : SSet.{u}) ⟶ W)) := by
  subst hw
  let s : (Δ[0] : SSet.{u}) ⟶ pullback i (SSet.const (i.app _ z)) :=
    pullback.lift (SSet.const z) (𝟙 _) (by rw [SSet.const_comp, Category.id_comp])
  have hs : s ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  refine ⟨s, ?_, hs⟩
  apply (cancel_mono (pullback.snd i (SSet.const (i.app _ z)))).1
  rw [Category.assoc, hs, Category.comp_id, Category.id_comp]

/-- **Unions of components are monomorphisms of Kan complexes.** The inclusion of the
components labelled `a` has empty or contractible homotopy fibers. -/
theorem isTruncatedKanMap_discreteFiber_ι [Y.KanComplex] (χ : Y ⟶ (discreteKan A).obj) (a : A) :
    IsTruncatedKanMap (-1) (discreteFiber χ a).ι := by
  rw [isTruncatedKanMap_iff_of_fibration]
  intro y
  have : (pullback (discreteFiber χ a).ι (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex :=
    kanComplex_vertexFiber _ y
  by_cases hy : χ.app _ y = a
  · let z : (discreteFiber χ a : SSet.{u}) _⦋0⦌ := ⟨y, hy⟩
    have := isIso_pullback_snd_of_factor (discreteFiber χ a).ι z y rfl
    exact isHomotopyTruncated_of_isTerminal
      (stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd (discreteFiber χ a).ι _)).symm) _
  · have : IsEmpty ((pullback (discreteFiber χ a).ι
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) _⦋0⦌) := by
      refine ⟨fun v ↦ hy ?_⟩
      let w := (pullback.fst (discreteFiber χ a).ι (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)).app _ v
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := (discreteFiber χ a).ι)
            (g := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))) (op ⦋0⦌)) v
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.const_app] at h
      rw [← h.trans (map_const_zero_zero y)]
      exact w.2
    exact isHomotopyTruncated_of_isEmpty le_rfl

end DiscreteFiber

/-! ### Monomorphisms of Kan complexes -/

/-- If a map followed by a monomorphism is a Kan fibration, the map itself is one. -/
private theorem fibration_of_comp_mono {X Z W : SSet.{u}} (p : X ⟶ Z) (i : Z ⟶ W) [Mono i]
    [h : Fibration (p ≫ i)] : Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff] at h ⊢
  intro _ _ j hj
  have := h j hj
  constructor
  intro t b sq
  have sq' : CommSq t j (p ≫ i) (b ≫ i) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  exact ⟨⟨⟨sq'.lift, sq'.fac_left,
    (cancel_mono i).1 (by rw [Category.assoc, sq'.fac_right])⟩⟩⟩

/-- Postcomposing both maps to the corner of a pullback square with a monomorphism keeps it a
pullback square. -/
private theorem isPullback_comp_mono {P X Y Z W : SSet.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (i : Z ⟶ W) [Mono i] :
    IsPullback fst snd (f ≫ i) (g ≫ i) := by
  refine IsPullback.of_isLimit' ⟨by rw [← Category.assoc, h.w, Category.assoc]⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ h.lift s.fst s.snd ((cancel_mono i).1 (by simpa using s.condition)))
    (fun s ↦ h.lift_fst _ _ _) (fun s ↦ h.lift_snd _ _ _) (fun s m h₁ h₂ ↦ ?_)
  exact h.hom_ext (by rw [h₁, h.lift_fst]) (by rw [h₂, h.lift_snd])

/-- Whether a Kan fibration over `Y` has contractible fibers over a component of `Y`. Fibers over
the ends of an edge are equivalent, so this is defined on components. -/
private def contractibleFiberLabelFun {E Y : SSet.{u}} [Y.KanComplex] (p : E ⟶ Y) [Fibration p] :
    π₀ Y → ULift.{u} Bool :=
  haveI := Classical.propDecidable
  π₀.lift (fun y ↦ ULift.up (decide
      (IsHomotopyTruncated (-2) (pullback p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)))))
    (fun _ _ e ↦ by simp [isHomotopyTruncated_vertexFiber_of_edge p e (-2)])

private theorem contractibleFiberLabelFun_mk {E Y : SSet.{u}} [Y.KanComplex] (p : E ⟶ Y)
    [Fibration p] (y : Y _⦋0⦌) :
    contractibleFiberLabelFun p (π₀.mk y) = ⟨true⟩ ↔
      IsHomotopyTruncated (-2) (pullback p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) := by
  classical
  simp [contractibleFiberLabelFun]

/-- The map to `{0, 1}` labelling the components over which a Kan fibration has contractible
fibers. -/
private def contractibleFiberLabel {E Y : SSet.{u}} [Y.KanComplex] (p : E ⟶ Y) [Fibration p] :
    Y ⟶ (discreteKan (ULift.{u} Bool)).obj :=
  componentLabel Y ≫ (SimplicialObject.const (Type u)).map (↾(contractibleFiberLabelFun p))

private theorem contractibleFiberLabel_app {E Y : SSet.{u}} [Y.KanComplex] (p : E ⟶ Y)
    [Fibration p] (d : SimplexCategoryᵒᵖ) (σ : Y.obj d) :
    (contractibleFiberLabel p).app d σ =
      contractibleFiberLabelFun p (π₀.mk (Y.map (SimplexCategory.const ⦋0⦌ d.unop 0).op σ)) :=
  rfl

/-- **Monomorphisms of Kan complexes are unions of components.** A map of Kan complexes is
`(-1)`-truncated exactly when it factors through the inclusion of a union of path components
of its target by a simplicial homotopy equivalence. The union is cut out by a map to the
discrete space `{0, 1}`. -/
theorem isTruncatedKanMap_neg_one_iff_exists_discreteFiber {X Y : SSet.{u}} [X.KanComplex]
    [Y.KanComplex] (f : X ⟶ Y) :
    IsTruncatedKanMap (-1) f ↔
      ∃ (χ : Y ⟶ (discreteKan (ULift.{u} Bool)).obj) (g : X ⟶ discreteFiber χ ⟨true⟩),
        g ≫ (discreteFiber χ ⟨true⟩).ι = f ∧ HasSimplicialHomotopyInverse g := by
  constructor
  · intro hf
    obtain ⟨R⟩ := KanFibrationReplacement.nonempty f
    have : R.obj.KanComplex := R.kanComplex_obj
    let χ := contractibleFiberLabel R.p
    have hrange : Subcomplex.range R.p ≤ discreteFiber χ ⟨true⟩ := by
      rintro d _ ⟨σ, rfl⟩
      let v := R.obj.map (SimplexCategory.const ⦋0⦌ d.unop 0).op σ
      have hv : Y.map (SimplexCategory.const ⦋0⦌ d.unop 0).op (R.p.app d σ) =
          R.p.app _ v := (ConcreteCategory.congr_hom (R.p.naturality _) σ).symm
      change (contractibleFiberLabel R.p).app d (R.p.app d σ) = _
      rw [contractibleFiberLabel_app, hv, contractibleFiberLabelFun_mk]
      have hfib : (pullback R.p (SSet.const (R.p.app _ v) :
          (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex := kanComplex_vertexFiber R.p _
      refine isHomotopyTruncated_neg_two_of_neg_one_of_nonempty (hf R _) ?_
      refine ⟨(pullback.lift (SSet.const v) (𝟙 _) ?_).app _ (stdSimplex.obj₀Equiv.symm 0)⟩
      rw [SSet.const_comp, Category.id_comp]
    let p' : R.obj ⟶ discreteFiber χ ⟨true⟩ := Subcomplex.lift R.p hrange
    have hp' : p' ≫ (discreteFiber χ ⟨true⟩).ι = R.p := Subcomplex.lift_ι _ _
    have : Fibration (p' ≫ (discreteFiber χ ⟨true⟩).ι) := by rw [hp']; infer_instance
    have : Fibration p' := fibration_of_comp_mono p' (discreteFiber χ ⟨true⟩).ι
    have hp'triv : IsTruncatedKanMap (-2) p' := by
      rw [isTruncatedKanMap_iff_of_fibration]
      intro y
      have hpb := isPullback_comp_mono (IsPullback.of_hasPullback p'
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ _)) (discreteFiber χ ⟨true⟩).ι
      rw [hp', SSet.const_comp] at hpb
      have : (pullback p' (SSet.const y : (Δ[0] : SSet.{u}) ⟶ _)).KanComplex :=
        kanComplex_vertexFiber p' y
      have : (pullback R.p (SSet.const ((discreteFiber χ ⟨true⟩).ι.app _ y) :
          (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex := kanComplex_vertexFiber R.p _
      refine (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
        (hasSimplicialHomotopyInverse_of_isIso hpb.isoPullback.hom) (-2)).2 ?_
      have hy : (contractibleFiberLabel R.p).app _ y.1 = ⟨true⟩ := y.2
      rw [contractibleFiberLabel_app, map_const_zero_zero] at hy
      exact (contractibleFiberLabelFun_mk R.p _).1 hy
    refine ⟨χ, R.i ≫ p', by rw [Category.assoc, hp', R.fac], ?_⟩
    exact hasSimplicialHomotopyInverse_comp_of_kan R.hasSimplicialHomotopyInverse
      ((isTruncatedKanMap_neg_two_iff p').1 hp'triv)
  · rintro ⟨χ, g, rfl, hg⟩
    refine (isTruncatedKanMap_iff_of_homotopySquare hg
      (hasSimplicialHomotopyInverse_of_isIso (𝟙 Y)) ⟨?_⟩ (-1)).2
      (isTruncatedKanMap_discreteFiber_ι χ ⟨true⟩)
    rw [Category.comp_id]
    exact homotopyRefl _

/-- **Monomorphisms of spaces (through Remark 5.5.6.9).** A map of Kan complexes is a monomorphism
of `spaces` exactly when it is, up to a simplicial homotopy equivalence of its source, the
inclusion of a union of path components of its target. -/
theorem isMonomorphism_spacesEdge_iff_exists_discreteFiber {X Y : SSet.{u}} [X.KanComplex]
    [Y.KanComplex] (f : X ⟶ Y) :
    IsMonomorphism (spacesEdge f) ↔
      ∃ (χ : Y ⟶ (discreteKan (ULift.{u} Bool)).obj) (g : X ⟶ discreteFiber χ ⟨true⟩),
        g ≫ (discreteFiber χ ⟨true⟩).ι = f ∧ HasSimplicialHomotopyInverse g :=
  (isTruncatedMorphism_spacesEdge_iff (-1) f).trans
    (isTruncatedKanMap_neg_one_iff_exists_discreteFiber f)

/-- The inclusion of a union of components is a monomorphism of `spaces`. -/
theorem isMonomorphism_spacesEdge_discreteFiber_ι {Y : SSet.{u}} [Y.KanComplex] {A : Type u}
    (χ : Y ⟶ (discreteKan A).obj) (a : A) :
    IsMonomorphism (spacesEdge (discreteFiber χ a).ι) :=
  (isTruncatedMorphism_spacesEdge_iff (-1) _).2 (isTruncatedKanMap_discreteFiber_ι χ a)

/-- The inclusion of a point into a discrete space is a monomorphism of `spaces`. -/
theorem isMonomorphism_spacesEdge_discreteKanPoint {A : Type u} (a : A) :
    IsMonomorphism (spacesEdge (discreteKanPoint a)) := by
  refine (isTruncatedMorphism_spacesEdge_iff (-1) _).2 ?_
  let χ : (discreteKan A).obj ⟶ (discreteKan A).obj := 𝟙 _
  let g : onePointSpace.{u}.obj ⟶ discreteFiber χ a :=
    Subcomplex.lift (discreteKanPoint a) (by rintro d _ ⟨x, rfl⟩; rfl)
  have hg : g ≫ (discreteFiber χ a).ι = discreteKanPoint a := Subcomplex.lift_ι _ _
  have : IsIso g := by
    refine ⟨discreteFiberToPoint χ a, (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _,
      ?_⟩
    ext d σ
    exact Subtype.ext σ.2.symm
  rw [← hg]
  refine (isTruncatedKanMap_iff_of_homotopySquare (hasSimplicialHomotopyInverse_of_isIso g)
    (hasSimplicialHomotopyInverse_of_isIso (𝟙 _)) ⟨?_⟩ (-1)).2
    (isTruncatedKanMap_discreteFiber_ι χ a)
  rw [Category.comp_id]
  exact homotopyRefl _

/-! ### Homotopy discrete Kan complexes -/

/-- The label of each simplex by the component of its first vertex is natural. -/
private theorem componentLabel_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ componentLabel Y =
      componentLabel X ≫ (Functor.const SimplexCategoryᵒᵖ).map (↾(mapπ₀ f)) := by
  ext d σ
  change π₀.mk (Y.map (SimplexCategory.const ⦋0⦌ d.unop 0).op (f.app d σ)) =
    mapπ₀ f (π₀.mk (X.map (SimplexCategory.const ⦋0⦌ d.unop 0).op σ))
  rw [mapπ₀_mk]
  exact congrArg π₀.mk (ConcreteCategory.congr_hom (f.naturality _) σ).symm

/-- **Whitehead's theorem for homotopy discrete Kan complexes.** A map of `0`-truncated Kan
complexes is a simplicial homotopy equivalence exactly when it is bijective on path
components. -/
theorem hasSimplicialHomotopyInverse_iff_bijective_mapπ₀ {X Y : SSet.{u}} [X.KanComplex]
    [Y.KanComplex] (hX : IsHomotopyTruncated 0 X) (hY : IsHomotopyTruncated 0 Y) (f : X ⟶ Y) :
    HasSimplicialHomotopyInverse f ↔ Function.Bijective (mapπ₀ f) := by
  let K := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}
  constructor
  · exact fun hf ↦ bijective_mapπ₀_of_localized_isIso K f
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf)
  · intro hf
    have : SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj (π₀ X)) := kanComplex_const _
    have : SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj (π₀ Y)) := kanComplex_const _
    have hcX : IsIso (K.map (componentLabel X)) :=
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        (isHomotopyTruncated_zero_iff_componentLabel.1 hX)
    have hcY : IsIso (K.map (componentLabel Y)) :=
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        (isHomotopyTruncated_zero_iff_componentLabel.1 hY)
    have : IsIso (↾(mapπ₀ f) : π₀ X ⟶ π₀ Y) := (isIso_iff_bijective _).2 hf
    have hg : IsIso (K.map ((Functor.const SimplexCategoryᵒᵖ).map (↾(mapπ₀ f)))) :=
      inferInstance
    have hcomp : IsIso (K.map f ≫ K.map (componentLabel Y)) := by
      rw [← Functor.map_comp, componentLabel_naturality, Functor.map_comp]
      infer_instance
    have : IsIso (K.map f) := IsIso.of_isIso_comp_right (K.map f) (K.map (componentLabel Y))
    exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan f).1 this

/-- **Mapping spaces into a discrete space are discrete.** Every right mapping space of `spaces`
into a discrete space is `0`-truncated (HTT Remark 5.5.6.4 for `k = 0`). -/
theorem isDiscreteObject_spaces_discreteKan (A : Type u) :
    IsDiscreteObject (spaces.ofKan (discreteKan A)) :=
  (isTruncatedObject_spaces_iff 0 _).2 (isHomotopyTruncated_zero_const A)

/-! ### The candidate classifying arrow -/

/-- The inclusion of the point `true` into the discrete space `{0, 1}`, as an arrow of
`spaces`. -/
def spacesTrueArrow : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  SSet.yonedaEquiv.symm (spacesEdge (discreteKanPoint (ULift.up.{u} true))).edge

theorem spacesTrueArrow_mem_monomorphismArrows :
    spacesTrueArrow.{u} ∈ monomorphismArrows spaces.{u} := by
  change IsMonomorphism (Edge.mk' (SSet.yonedaEquiv
    (SSet.yonedaEquiv.symm (spacesEdge (discreteKanPoint (ULift.up.{u} true))).edge)))
  rw [Equiv.apply_symm_apply]
  exact (isMonomorphism_congr_edge (Edge.mk' (spacesEdge _).edge)
    (spacesEdge (discreteKanPoint (ULift.up.{u} true))) rfl).2
    (isMonomorphism_spacesEdge_discreteKanPoint _)

/-- The object of `O^(mono)` given by the inclusion of `true` into `{0, 1}`. -/
def spacesTrueVertex : (arrowClassPullbackSubcategory (monomorphismArrows spaces.{u}) :
    SSet.{u + 1}) _⦋0⦌ :=
  arrowClassPullbackVertex spacesTrueArrow_mem_monomorphismArrows

/-- The target of the inclusion of `true` is the discrete space `{0, 1}`. -/
theorem spacesTrueArrow_target :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ spacesTrueArrow.{u}) =
      spaces.ofKan (discreteKan (ULift.{u} Bool)) := by
  change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
    SSet.yonedaEquiv.symm (spacesEdge (discreteKanPoint (ULift.up.{u} true))).edge) = _
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact (spacesEdge _).tgt_eq

/-- The inclusion of `true` is the image of the function from the point to `{0, 1}` with value
`true` under the functor from sets to spaces (`discreteSpaces`). -/
theorem spacesTrueArrow_eq_discreteSpaces :
    spacesTrueArrow.{u} = SSet.yonedaEquiv.symm (discreteSpaces.{u}.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (↾fun _ : PUnit.{u + 1} ↦ (⟨true⟩ : ULift.{u} Bool)))) := by
  rw [spacesTrueArrow, spacesEdge_edge_eq]
  congr 1
  refine Eq.trans ?_ (discreteSpaces_app _ _).symm
  congr 1
  exact ComposableArrows.ext₁ rfl rfl rfl

/-- **Monomorphisms of spaces, for every arrow.** Every arrow of `spaces` between Kan complexes
is `spacesEdge` of a unique map (`spacesEdge_bijective`). It is a monomorphism exactly when
that map is, up to a simplicial homotopy equivalence of its source, the inclusion of a union of
path components of its target. -/
theorem isMonomorphism_spaces_iff_exists_discreteFiber {X Y : SSet.{u}} [X.KanComplex]
    [Y.KanComplex] (e : SSet.Edge (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y))) :
    IsMonomorphism e ↔
      ∃ (f : X ⟶ Y) (χ : Y ⟶ (discreteKan (ULift.{u} Bool)).obj)
        (g : X ⟶ discreteFiber χ ⟨true⟩), spacesEdge f = e ∧
          g ≫ (discreteFiber χ ⟨true⟩).ι = f ∧ HasSimplicialHomotopyInverse g := by
  obtain ⟨f, rfl⟩ := (spacesEdge_bijective X Y).2 e
  rw [isMonomorphism_spacesEdge_iff_exists_discreteFiber]
  constructor
  · rintro ⟨χ, g, hg, hinv⟩
    exact ⟨f, χ, g, rfl, hg, hinv⟩
  · rintro ⟨f', χ, g, hf', hg, hinv⟩
    obtain rfl := (spacesEdge_bijective X Y).1 hf'
    exact ⟨χ, g, hg, hinv⟩

/-- The right edge of the pullback square of `isPullbackSquare_discreteFiber` for the label
`true` is the inclusion of `true` into `{0, 1}`. -/
theorem discreteFiberSquare_rightEdge {Y : SSet.{u}} [Y.KanComplex]
    (χ : Y ⟶ (discreteKan (ULift.{u} Bool)).obj) :
    SSet.yonedaEquiv.symm ((strictKanSquareNerve (discreteFiberToPoint χ ⟨true⟩)
        (discreteFiber χ ⟨true⟩).ι (discreteKanPoint ⟨true⟩) χ
        (isPullback_discreteFiber χ ⟨true⟩).w).app (op ⦋1⦌)
          (squareTensorEdge 1 0 1 1 (by decide) (by decide))) = spacesTrueArrow.{u} := by
  rw [strictKanSquareNerve_edge₃_eq_spacesEdge]
  rfl

/-- The left edge of that square is the inclusion of the union of components labelled `true`. -/
theorem discreteFiberSquare_leftEdge {Y : SSet.{u}} [Y.KanComplex]
    (χ : Y ⟶ (discreteKan (ULift.{u} Bool)).obj) :
    (strictKanSquareNerve (discreteFiberToPoint χ ⟨true⟩)
        (discreteFiber χ ⟨true⟩).ι (discreteKanPoint ⟨true⟩) χ
        (isPullback_discreteFiber χ ⟨true⟩).w).app (op ⦋1⦌)
          (squareTensorEdge 0 0 0 1 (by decide) (by decide)) =
      (spacesEdge (discreteFiber χ ⟨true⟩).ι).edge :=
  strictKanSquareNerve_edge₂_eq_spacesEdge _ _ _ _ _

/-- **Reduction of HTT Example 6.1.6.2.** The discrete space `{0, 1}` is a subobject classifier
of `spaces` as soon as the inclusion of `true` is a final object of `O^(mono)`. -/
theorem isSubobjectClassifier_of_isHFinal (h : SimplicialMap.IsHFinal spacesTrueVertex.{u}) :
    IsSubobjectClassifier (spaces.ofKan (discreteKan (ULift.{u} Bool))) :=
  ⟨spacesTrueArrow, spacesTrueArrow_target, (classifiesArrowClass_iff _).2 h⟩

/-! ### Reducing the finality to the fibers of `O^(mono)` -/

/-- Every small diagram in `spaces` has a limit, in the sense of an object of the overcategory
(HTT Definition 1.2.13.4), through the limit cone of `exists_limitDiagram_spaces`. -/
theorem exists_isInfinityLimit_spaces {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ spaces.{u}) : ∃ c, IsInfinityLimit p c := by
  obtain ⟨q, hq, _, hL⟩ := exists_limitDiagram_spaces p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  apply (isInfinityLimit_iff_isLimitDiagram _ _).2
  simpa only [Equiv.apply_symm_apply] using hL

/-- Pullbacks exist in `spaces`. -/
theorem exists_isInfinityLimit_spaces_horn22 (p : (Λ[2, 2] : SSet.{u + 1}) ⟶ spaces.{u}) :
    ∃ c, IsInfinityLimit p c :=
  haveI : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := fun _ ↦ inferInstance
  exists_isInfinityLimit_spaces p

/-- The target projection of `O^(mono)` for `spaces` is a right fibration. -/
theorem rightFibrations_spacesMonoTarget :
    LeanFormalizations.Quasicategories.rightFibrations
      (arrowClassPullbackTarget (monomorphismArrows spaces.{u})) :=
  (isRightFibration_iff_rightFibrations _).1 (isRightFibration_arrowClassPullbackTarget
    (isPullbackStableArrowClass_monomorphismArrows _) exists_isInfinityLimit_spaces_horn22)

/-- The object `spacesTrueVertex` of `O^(mono)` lies over the discrete space `{0, 1}`. -/
theorem spacesTrueVertex_target :
    (arrowClassPullbackTarget (monomorphismArrows spaces.{u})).app _ spacesTrueVertex =
      spaces.ofKan (discreteKan (ULift.{u} Bool)) := by
  rw [arrowClassPullbackTarget_app_zero, spacesTrueVertex,
    arrowVertexEquiv_arrowClassPullbackVertex]
  exact spacesTrueArrow_target

/-- The strict fiber over `d` of the overcategory of a `k`-truncated object `y` is `k`-truncated:
it is the right mapping space from `d` to `y`. -/
private theorem isHomotopyTruncated_overcategoryFiber {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {y : C _⦋0⦌} (hy : IsTruncatedObject k y) (g : (Δ[0] : SSet.{u}) ⟶ C)
    (hg : g = SSet.const y) (d : C _⦋0⦌) :
    IsHomotopyTruncated k (pullback (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
      g) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) := by
  subst hg
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex d y
  have := rightMappingSpace_kanComplex d y
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
    (hasSimplicialHomotopyInverse_of_isIso (rightMappingSpaceIso d y).hom) k).1 (hy d)

/-- **The finality in Example 6.1.6.2, reduced to components.** The inclusion of `true` is a final
object of `O^(mono)` exactly when two conditions hold over every vertex `d` of `spaces`. The
strict fiber of `O^(mono) → spaces` over `d` is homotopy discrete. The map to it from the fiber
over `d` of the overcategory of that object is bijective on path components. The overcategory
fiber, the source of that map, is equivalent to the mapping space from `d` to `{0, 1}`, which
is discrete (`isDiscreteObject_spaces_discreteKan`). The first condition is therefore necessary
as well: finality makes the fiber map a simplicial homotopy equivalence from a homotopy
discrete source. -/
theorem isHFinal_spacesTrueVertex_iff :
    SimplicialMap.IsHFinal spacesTrueVertex.{u} ↔
      (∀ d : spaces.{u} _⦋0⦌, IsHomotopyTruncated 0
        (pullback (arrowClassPullbackTarget (monomorphismArrows spaces.{u}))
          (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))) ∧
      ∀ d : spaces.{u} _⦋0⦌, Function.Bijective (mapπ₀ (rightFibrationSliceFiberMap
        (arrowClassPullbackTarget (monomorphismArrows spaces.{u})) spacesTrueVertex d)) := by
  have : (Δ[0] : SSet.{u + 1}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let p := arrowClassPullbackTarget (monomorphismArrows spaces.{u})
  have hp : LeanFormalizations.Quasicategories.rightFibrations p :=
    rightFibrations_spacesMonoTarget
  let : SSet.InnerFibration p := (SSet.innerFibration_iff _).2
    (LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations _ hp)
  let : (arrowClassPullbackSubcategory (monomorphismArrows spaces.{u}) :
    SSet.{u + 1}).Quasicategory := SSet.quasicategory_of_innerFibration p
  rw [SimplicialMap.isHFinal_iff_isFinal, isFinal_iff_rlp_rightFibrationSliceFiberMap p,
    ← forall_and]
  refine forall_congr' fun d ↦ ?_
  let v := spacesTrueVertex.{u}
  let q := LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
    (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _)
  have hq : LeanFormalizations.Quasicategories.rightFibrations (q ≫ p) :=
    LeanFormalizations.Quasicategories.rightFibrations.comp_mem _ _
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _) hp
  have : (pullback (q ≫ p) (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations _ hq _
  have : (pullback p (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations _ hp _
  have : (pullback (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
      ((SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ p))
      (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations _
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _) _
  have hl := LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    _ (rlp_rightFibrationSlicePostcompFiberMap p hp v d)
  have hsrc : IsHomotopyTruncated 0 (pullback (q ≫ p)
      (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) :=
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hl 0).2
      (isHomotopyTruncated_overcategoryFiber (isDiscreteObject_spaces_discreteKan _) _
        (by rw [SSet.const_comp, spacesTrueVertex_target]) d)
  have hr : LeanFormalizations.Quasicategories.rightFibrations
      (rightFibrationSliceFiberMap p v d) :=
    LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (isPullback_vertexFiberMap _ _ _ rfl (SSet.const d))
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _)
  constructor
  · intro h
    have hr' :=
      LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ h
    have hfib := (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hr' 0).1 hsrc
    exact ⟨hfib, (hasSimplicialHomotopyInverse_iff_bijective_mapπ₀ hsrc hfib _).1 hr'⟩
  · rintro ⟨hfib, hb⟩
    exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _ hr
      ((hasSimplicialHomotopyInverse_iff_bijective_mapπ₀ hsrc hfib _).2 hb)

end

end HigherToposTheory
