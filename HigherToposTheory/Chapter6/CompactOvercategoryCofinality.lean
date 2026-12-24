module

public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter5.KappaCofinalUndercategories
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.SmallFilteredPosets
public import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.CompactDiagramUndercategories
import HigherToposTheory.Chapter5.CompactLeftFibrationStages
import HigherToposTheory.Chapter5.DiagramCorepresentingCones
import HigherToposTheory.Chapter5.KappaCofinalImpliesCofinal
import LeanFormalizations.Quasicategories.JoinExtensions
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness

/-!
# Cofinality of functors on compact objects over an object

[HTT Lemma 5.4.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=461)
(April 2017, printed p. 443). Let `f : C ⟶ D` be a `τ`-continuous functor between `τ`-accessible
∞-categories that preserves `τ`-compact objects. For an object `x` of `C`, let `C^τ_{/x}` be the
full subcategory of `C_{/x}` on the arrows with `τ`-compact source (`compactOvercategory`). Then
the functor `C^τ_{/x} ⟶ D^τ_{/f(x)}` induced by `f` (`compactOvercategoryMap`) is `κ`-cofinal for
`κ ≪ τ`. This is `isKappaCofinal_compactOvercategoryMap_of_accessible`. It also states that both
∞-categories are `τ`-filtered. HTT Definition 5.4.5.8 only requires them to be filtered.

## Hypotheses

The general form `isKappaCofinal_compactOvercategoryMap` assumes less.

* The relation `κ ≪ τ` is only used through `κ ≤ τ`. The extension property holds for all
  `τ`-small test diagrams, weakly contractible or not
  (`isWeaklyCofinal_undercategoryPostcomp_compactOvercategoryMap`).
* Accessibility of `C` is only used to write `x` as a small `τ`-filtered colimit of `τ`-compact
  objects (`IsFilteredColimitOfCompactObjects`).
* Of the accessibility of `D`, only the existence of small `τ`-filtered colimits is used.

`τ`-accessible ∞-categories are taken in the form of HTT Proposition 5.4.2.2(3)
(`IsKappaAccessibleQuasicategory`). The lemma with Definition 5.4.2.1 is
`IsIndKappaAccessible.isKappaCofinal_compactOvercategoryMap` in `Chapter6/LiteralAccessibility`.

## Proof

The source replaces `C` by an undercategory `C_{p/}` through HTT Proposition 5.4.5.15, which
reduces the claim to weak cofinality. Here the undercategory enters directly. A `τ`-small diagram
`t` in `C^τ_{/x}` with a cone in `D^τ_{/f(x)}` on its image consists of a diagram `p : T ⟶ C`, a
cone `y : T ⋆ Δ⁰ ⟶ D` on `p ≫ f`, and an object over `x` of the left fibration
`C_{p/} ×_{D_{(p ≫ f)/}} D_{y/} ⟶ C`. This left fibration is `τ`-compact by HTT Corollary 5.3.4.14
(`isKappaCompactLeftFibration_simplicialUndercategoryProjection`), so the object receives an edge
from an object over a `τ`-compact stage of a filtered diagram with colimit `x`
(`IsKappaCompactLeftFibration.exists_edge_from_stage`).
Reassociating joins turns the edge into the required extension of `t` and the edge of
`D^τ_{/f(x)}` under the image of `t`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (leftFibrations)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

local notation:80 f " ⋆ₘ " g => simplicialJoinBifunctor.map (f ×ₘ g)

/-! ### Joins with the point -/

private theorem joinMap_comp {X X' X'' Y Y' Y'' : SSet.{u}} (f : X ⟶ X') (f' : X' ⟶ X'')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') : (f ⋆ₘ g) ≫ (f' ⋆ₘ g') = (f ≫ f') ⋆ₘ (g ≫ g') := by
  rw [← Functor.map_comp, prod_comp]

private theorem joinMap_id (X Y : SSet.{u}) : ((𝟙 X) ⋆ₘ (𝟙 Y)) = 𝟙 (simplicialJoin X Y) :=
  simplicialJoinBifunctor.map_id (X, Y)

private def assoc (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator X Y Z

private theorem inl_assoc (X Y Z : SSet.{u}) :
    simplicialJoinInl (simplicialJoin X Y) Z ≫ (assoc X Y Z).hom =
      (𝟙 X) ⋆ₘ (simplicialJoinInl Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator X Y Z

private theorem mapInl_assoc (X Y Z : SSet.{u}) :
    ((simplicialJoinInl X Y) ⋆ₘ (𝟙 Z)) ≫ (assoc X Y Z).hom = (𝟙 X) ⋆ₘ (simplicialJoinInr Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator X Y Z

private theorem inr_assoc (X Y Z : SSet.{u}) :
    simplicialJoinInr (simplicialJoin X Y) Z ≫ (assoc X Y Z).hom =
      simplicialJoinInr Y Z ≫ simplicialJoinInr X (simplicialJoin Y Z) := by
  have h : ((simplicialJoinInr X Y) ⋆ₘ (𝟙 Z)) ≫ (assoc X Y Z).hom =
      simplicialJoinInr X (simplicialJoin Y Z) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator X Y Z
  rw [← h, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

private theorem assoc_naturality_left {X X' : SSet.{u}} (f : X ⟶ X') (Y Z : SSet.{u}) :
    ((f ⋆ₘ (𝟙 Y)) ⋆ₘ (𝟙 Z)) ≫ (assoc X' Y Z).hom =
      (assoc X Y Z).hom ≫ (f ⋆ₘ (𝟙 (simplicialJoin Y Z))) := by
  have h := LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality f (𝟙 Y) (𝟙 Z)
  rw [show (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Y ×ₘ 𝟙 Z)) =
    𝟙 (simplicialJoin Y Z) from joinMap_id Y Z] at h
  exact h

/-- An edge is a map out of the join of two points. -/
private theorem exists_joinMap_of_edge {X : SSet.{u}} {a b : X _⦋0⦌} (e : SSet.Edge a b) :
    ∃ g : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ X,
      simplicialJoinInl _ _ ≫ g = SSet.yonedaEquiv.symm a ∧
        simplicialJoinInr _ _ ≫ g = SSet.yonedaEquiv.symm b := by
  refine ⟨(LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
    SSet.yonedaEquiv.symm e.edge, ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl).trans ?_)
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr).trans ?_)
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]

private theorem nonempty_edge_of_joinMap {X : SSet.{u}}
    (g : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ X) :
    Nonempty (SSet.Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ g))
      (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ g))) := by
  let s := (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫ g
  have hl : stdSimplex.δ (1 : Fin 2) ≫ s = simplicialJoinInl _ _ ≫ g := by
    rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl]
    simp only [s, Category.assoc]
    exact congrArg (simplicialJoinInl _ _ ≫ ·) (Iso.hom_inv_id_assoc _ g)
  have hr : stdSimplex.δ (0 : Fin 2) ≫ s = simplicialJoinInr _ _ ≫ g := by
    rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr]
    simp only [s, Category.assoc]
    exact congrArg (simplicialJoinInr _ _ ≫ ·) (Iso.hom_inv_id_assoc _ g)
  exact ⟨.mk (SSet.yonedaEquiv s) (by rw [← stdSimplex.yonedaEquiv_δ_comp, hl])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hr])⟩

/-! ### The overcategory on compact objects -/

variable {K C D : SSet.{u}}

/-- `C^κ_{/p}`, the full subcategory of the overcategory `C_{/p}` spanned by the objects whose
projection to `C` is `κ`-compact. For `p : Δ⁰ ⟶ C` at a vertex `x` these are the arrows
`x' ⟶ x` with `x'` a `κ`-compact object. -/
@[expose] def compactOvercategory (κ : Cardinal.{v}) (p : K ⟶ C) :
    (simplicialOvercategory p).Subcomplex :=
  (kappaCompactObjects.{u, v, w} C κ).preimage (simplicialOvercategoryProjection p)

/-- The vertices of `C^κ_{/p}`. -/
theorem mem_compactOvercategory_obj_zero {κ : Cardinal.{v}} {p : K ⟶ C}
    (y : (simplicialOvercategory p) _⦋0⦌) :
    y ∈ (compactOvercategory.{u, v, w} κ p).obj (op ⦋0⦌) ↔
      IsKappaCompactObject.{u, v, w} κ ((simplicialOvercategoryProjection p).app (op ⦋0⦌) y) :=
  mem_kappaCompactObjects_obj_zero _

/-- A map to `C_{/p}` lands in `C^κ_{/p}` as soon as its vertices do. -/
theorem range_le_compactOvercategory {κ : Cardinal.{v}} {p : K ⟶ C} {Y : SSet.{u}}
    (g : Y ⟶ simplicialOvercategory p)
    (hg : ∀ y : Y _⦋0⦌, IsKappaCompactObject.{u, v, w} κ
      ((g ≫ simplicialOvercategoryProjection p).app (op ⦋0⦌) y)) :
    Subcomplex.range g ≤ compactOvercategory.{u, v, w} κ p := by
  rintro d _ ⟨y, rfl⟩
  refine (mem_kappaCompactObjects_obj _).2 fun a ↦ ?_
  have h := ConcreteCategory.congr_hom ((g ≫ simplicialOvercategoryProjection p).naturality a.op) y
  exact h ▸ hg (Y.map a.op y)

/-- The functor `C^κ_{/p} ⟶ D^κ_{/q}` induced by a functor `f` preserving `κ`-compact objects,
where `q = p ≫ f`. -/
def compactOvercategoryMap {κ : Cardinal.{v}} (f : C ⟶ D)
    (hf : ∀ c : C _⦋0⦌, IsKappaCompactObject.{u, v, w} κ c →
      IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) c)) (p : K ⟶ C) {q : K ⟶ D}
    (h : p ≫ f = q) :
    (compactOvercategory.{u, v, w} κ p : SSet.{u}) ⟶ compactOvercategory.{u, v, w} κ q :=
  Subcomplex.lift ((compactOvercategory.{u, v, w} κ p).ι ≫
      simplicialOvercategoryChange p (𝟙 K) f ((Category.id_comp _).trans h))
    (range_le_compactOvercategory _ fun y ↦ by
      rw [Category.assoc, simplicialOvercategoryChange_projection]
      exact hf _ ((mem_compactOvercategory_obj_zero _).1 y.2))

/-- The induced functor is the restriction of the functor on overcategories. -/
@[reassoc]
theorem compactOvercategoryMap_ι {κ : Cardinal.{v}} (f : C ⟶ D)
    (hf : ∀ c : C _⦋0⦌, IsKappaCompactObject.{u, v, w} κ c →
      IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) c)) (p : K ⟶ C) {q : K ⟶ D}
    (h : p ≫ f = q) :
    compactOvercategoryMap.{u, v, w} f hf p h ≫ (compactOvercategory.{u, v, w} κ q).ι =
      (compactOvercategory.{u, v, w} κ p).ι ≫
        simplicialOvercategoryChange p (𝟙 K) f ((Category.id_comp _).trans h) :=
  Subcomplex.lift_ι _ _

/-! ### Relative undercategories -/

section Relative

variable {T T' : SSet.{u}} (i : T ⟶ T') (p : T ⟶ C) (f : C ⟶ D) (y : T' ⟶ D)
  (h : i ≫ y = p ≫ f)

/-- Pairs of a cocone on `p : T ⟶ C` and a cocone on `y : T' ⟶ D` whose restriction to `T` is the
image of the first cocone. This is a left fibration over `C`. -/
private def relativeCocones : SSet.{u} :=
  pullback (simplicialUndercategoryPostcomp p f)
    (simplicialUndercategoryChange y i (𝟙 D) ((congrArg (i ≫ ·) (Category.comp_id y)).trans h))

private def relativeCoconesFst : relativeCocones i p f y h ⟶ simplicialUndercategory p :=
  pullback.fst _ _

private def relativeCoconesSnd : relativeCocones i p f y h ⟶ simplicialUndercategory y :=
  pullback.snd _ _

private theorem isPullback_relativeCocones :
    IsPullback (relativeCoconesFst i p f y h) (relativeCoconesSnd i p f y h)
      (simplicialUndercategoryPostcomp p f) (simplicialUndercategoryChange y i (𝟙 D)
        ((congrArg (i ≫ ·) (Category.comp_id y)).trans h)) :=
  IsPullback.of_hasPullback _ _

private def relativeCoconesProjection : relativeCocones i p f y h ⟶ C :=
  relativeCoconesFst i p f y h ≫ simplicialUndercategoryProjection p

variable {i p f y h}

/-- Build a family of relative cocones. -/
private theorem exists_hom_relativeCocones {Y : SSet.{u}} (a : simplicialJoin T Y ⟶ C)
    (b : simplicialJoin T' Y ⟶ D) (ha : simplicialJoinInl T Y ≫ a = p)
    (hb : simplicialJoinInl T' Y ≫ b = y) (hab : (i ⋆ₘ (𝟙 Y)) ≫ b = a ≫ f) :
    ∃ g : Y ⟶ relativeCocones i p f y h,
      (simplicialUndercategoryHomEquiv p Y (g ≫ relativeCoconesFst i p f y h)).val = a ∧
        (simplicialUndercategoryHomEquiv y Y (g ≫ relativeCoconesSnd i p f y h)).val = b := by
  have w : (simplicialUndercategoryHomEquiv p Y).symm ⟨a, ha⟩ ≫
      simplicialUndercategoryPostcomp p f = (simplicialUndercategoryHomEquiv y Y).symm ⟨b, hb⟩ ≫
        simplicialUndercategoryChange y i (𝟙 D)
          ((congrArg (i ≫ ·) (Category.comp_id y)).trans h) := by
    apply (simplicialUndercategoryHomEquiv _ Y).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp, simplicialUndercategoryHomEquiv_change,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.comp_id, hab]
  refine ⟨(isPullback_relativeCocones i p f y h).lift _ _ w, ?_, ?_⟩
  · rw [IsPullback.lift_fst, Equiv.apply_symm_apply]
  · rw [IsPullback.lift_snd, Equiv.apply_symm_apply]

private theorem relativeCocones_condition {Y : SSet.{u}} (g : Y ⟶ relativeCocones i p f y h) :
    (i ⋆ₘ (𝟙 Y)) ≫
        (simplicialUndercategoryHomEquiv y Y (g ≫ relativeCoconesSnd i p f y h)).val =
      (simplicialUndercategoryHomEquiv p Y (g ≫ relativeCoconesFst i p f y h)).val ≫ f := by
  have w := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv _ Y (g ≫ k)).val)
    (isPullback_relativeCocones i p f y h).w
  rw [← Category.assoc, ← Category.assoc, simplicialUndercategoryHomEquiv_postcomp,
    simplicialUndercategoryHomEquiv_change, Category.comp_id] at w
  exact w.symm

private theorem hom_relativeCocones_projection {Y : SSet.{u}}
    (g : Y ⟶ relativeCocones i p f y h) : g ≫ relativeCoconesProjection i p f y h =
      simplicialJoinInr T Y ≫
        (simplicialUndercategoryHomEquiv p Y (g ≫ relativeCoconesFst i p f y h)).val := by
  rw [relativeCoconesProjection, ← Category.assoc, simplicialUndercategoryProjection_homEquiv]

/-- Relative cocones on `κ`-small diagrams of `κ`-compact objects form a `κ`-compact left
fibration. -/
private theorem isKappaCompactLeftFibration_relativeCocones [Mono i] {κ : Cardinal.{v}}
    (hf : IsSmallKappaContinuous.{u, v, w} f κ) (hD : HasSmallKappaFilteredColimits.{u, v, w} D κ)
    (hT : HasCardinalLT T.N κ) (hT' : HasCardinalLT T'.N κ)
    (hp : ∀ t : T _⦋0⦌, IsKappaCompactObject.{u, v, w} κ (p.app (op ⦋0⦌) t))
    (hy : ∀ t : T' _⦋0⦌, IsKappaCompactObject.{u, v, w} κ (y.app (op ⦋0⦌) t)) :
    IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (relativeCoconesProjection i p f y h)) := by
  let : D.Quasicategory := hD.quasicategory
  have hpf (t : T _⦋0⦌) : IsKappaCompactObject.{u, v, w} κ ((p ≫ f).app (op ⦋0⦌) t) := by
    rw [← h]
    exact hy _
  let r := simplicialUndercategoryChange y i (𝟙 D)
    ((congrArg (i ≫ ·) (Category.comp_id y)).trans h)
  have hr : r ≫ simplicialUndercategoryProjection (p ≫ f) =
      simplicialUndercategoryProjection y :=
    (simplicialUndercategoryChange_projection _ _ _ _).trans (Category.comp_id _)
  have hrl : leftFibrations r := by
    have h₀ := isLeftFibration_simplicialUndercategoryRestrict i y
    generalize_proofs h₁ at h₀
    revert h₁
    rw [h]
    exact fun h₁ h₀ ↦ (isLeftFibration_iff_leftFibrations _).1 h₀
  have hq : simplicialUndercategoryPostcomp p f ≫ simplicialUndercategoryProjection (p ≫ f) =
      simplicialUndercategoryProjection p ≫ f :=
    simplicialUndercategoryChange_projection _ _ _ _
  have big := isPullback_relativeCocones i p f y h
  have w : relativeCoconesSnd i p f y h ≫ simplicialUndercategoryProjection y =
      relativeCoconesProjection i p f y h ≫ f := by
    rw [relativeCoconesProjection, Category.assoc, ← hq, ← hr, ← Category.assoc,
      ← Category.assoc, big.w]
  let A : Over C := Over.mk (simplicialUndercategoryProjection p)
  let B : Over C := (Over.pullback f).obj (Over.mk (simplicialUndercategoryProjection y))
  let Z : Over C := (Over.pullback f).obj (Over.mk (simplicialUndercategoryProjection (p ≫ f)))
  let P : Over C := Over.mk (relativeCoconesProjection i p f y h)
  let r' : B ⟶ Z := (Over.pullback f).map (Over.homMk r hr)
  let q : A ⟶ Z := Over.homMk (pullback.lift (simplicialUndercategoryPostcomp p f)
    (simplicialUndercategoryProjection p) hq) (pullback.lift_snd _ _ _)
  let b : P ⟶ B := Over.homMk (pullback.lift (relativeCoconesSnd i p f y h) _ w)
    (pullback.lift_snd _ _ _)
  let a : P ⟶ A := Over.homMk (relativeCoconesFst i p f y h) rfl
  let βB : B.left ⟶ simplicialUndercategory y :=
    pullback.fst (simplicialUndercategoryProjection y) f
  let βZ : Z.left ⟶ simplicialUndercategory (p ≫ f) :=
    pullback.fst (simplicialUndercategoryProjection (p ≫ f)) f
  have hB : IsPullback βB B.hom (simplicialUndercategoryProjection y) f :=
    IsPullback.of_hasPullback _ _
  have hZ : IsPullback βZ Z.hom (simplicialUndercategoryProjection (p ≫ f)) f :=
    IsPullback.of_hasPullback _ _
  have sq : βB ≫ r = r'.left ≫ βZ := (pullback.lift_fst _ _ _).symm
  have right : IsPullback βB r'.left r βZ := by
    refine IsPullback.of_bot ?_ sq hZ
    rw [Over.w r', hr]
    exact hB
  have hb₁ : b.left ≫ βB = relativeCoconesSnd i p f y h := pullback.lift_fst _ _ _
  have hq₁ : q.left ≫ βZ = simplicialUndercategoryPostcomp p f := pullback.lift_fst _ _ _
  have hpb : IsPullback b a r' q := by
    have hw : b ≫ r' = a ≫ q := by
      apply Over.OverMorphism.ext
      apply hZ.hom_ext
      · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, ← sq, hq₁,
          ← Category.assoc, hb₁]
        exact big.w.symm
      · rw [Over.w, Over.w]
    refine IsPullback.of_map (Over.forget C) hw
      (IsPullback.of_right (h₁₂ := βB) (h₂₂ := βZ) ?_ (congrArg Over.Hom.left hw) right)
    change IsPullback (b.left ≫ βB) a.left r (q.left ≫ βZ)
    rw [hb₁, hq₁]
    exact big.flip
  refine .of_isPullback hpb (leftFibrations.of_isPullback right hrl) ?_ ?_ ?_
  · exact (isKappaCompactLeftFibration_simplicialUndercategoryProjection hD hT' y hy).baseChange hf
  · exact isKappaCompactLeftFibration_simplicialUndercategoryProjection hf.domain hT p hp
  · exact (isKappaCompactLeftFibration_simplicialUndercategoryProjection hD hT _ hpf).baseChange hf

/-- A relative cocone over the colimit `x` of a small `κ`-filtered diagram admits an edge from a
relative cocone over a vertex of the diagram. The edge is recorded by maps out of
`T ⋆ (Δ⁰ ⋆ Δ⁰)` and `T' ⋆ (Δ⁰ ⋆ Δ⁰)`. -/
private theorem exists_stage_relativeCocones [Mono i] {κ : Cardinal.{v}}
    (hf : IsSmallKappaContinuous.{u, v, w} f κ) (hD : HasSmallKappaFilteredColimits.{u, v, w} D κ)
    (hT : HasCardinalLT T.N κ) (hT' : HasCardinalLT T'.N κ)
    (hp : ∀ t : T _⦋0⦌, IsKappaCompactObject.{u, v, w} κ (p.app (op ⦋0⦌) t))
    (hy : ∀ t : T' _⦋0⦌, IsKappaCompactObject.{u, v, w} κ (y.app (op ⦋0⦌) t))
    (h : i ≫ y = p ≫ f) (α : simplicialJoin T Δ[0] ⟶ C) (β : simplicialJoin T' Δ[0] ⟶ D)
    (hα : simplicialJoinInl _ _ ≫ α = p) (hβ : simplicialJoinInl _ _ ≫ β = y)
    (hαβ : (i ⋆ₘ (𝟙 Δ[0])) ≫ β = α ≫ f)
    {I : SSet.{u}} [FunctorToTypes.Small.{w} I] (hI : HigherToposTheory.IsKappaFiltered I κ)
    (c : simplicialRightCone I ⟶ C) (hc : IsColimitDiagram c)
    (e : SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex I)) ≅
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ α))) :
    ∃ (a : simplicialJoin T (simplicialJoin Δ[0] Δ[0]) ⟶ C)
      (b : simplicialJoin T' (simplicialJoin Δ[0] Δ[0]) ⟶ D) (k : I _⦋0⦌),
      (i ⋆ₘ (𝟙 _)) ≫ b = a ≫ f ∧ ((𝟙 _) ⋆ₘ (simplicialJoinInr _ _)) ≫ a = α ∧
        ((𝟙 _) ⋆ₘ (simplicialJoinInr _ _)) ≫ b = β ∧
          SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ ((𝟙 _) ⋆ₘ (simplicialJoinInl _ _)) ≫ a) =
            c.app (op ⦋0⦌) ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) k) := by
  obtain ⟨g, hg₁, hg₂⟩ := exists_hom_relativeCocones (h := h) α β hα hβ hαβ
  have hP := isKappaCompactLeftFibration_relativeCocones (h := h) hf hD hT hT' hp hy
  have hz : (relativeCoconesProjection i p f y h).app (op ⦋0⦌) (SSet.yonedaEquiv g) =
      SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ α) := by
    rw [← SSet.yonedaEquiv_comp, hom_relativeCocones_projection, hg₁]
  obtain ⟨k, z', hz', ⟨E⟩⟩ := hP.exists_edge_from_stage hI c hc (SSet.yonedaEquiv g)
    (e ≪≫ eqToIso (congrArg SSet.HomotopyCategory.mk hz.symm))
  obtain ⟨G, hG₀, hG₁⟩ := exists_joinMap_of_edge E
  rw [Equiv.symm_apply_apply] at hG₁
  refine ⟨(simplicialUndercategoryHomEquiv p _ (G ≫ relativeCoconesFst i p f y h)).val,
    (simplicialUndercategoryHomEquiv y _ (G ≫ relativeCoconesSnd i p f y h)).val, k,
    relativeCocones_condition G, ?_, ?_, ?_⟩
  · rw [← simplicialUndercategoryHomEquiv_naturality, ← Category.assoc, hG₁, hg₁]
  · rw [← simplicialUndercategoryHomEquiv_naturality, ← Category.assoc, hG₁, hg₂]
  · rw [← simplicialUndercategoryHomEquiv_naturality, ← Category.assoc, hG₀,
      ← hom_relativeCocones_projection, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hz'

end Relative

/-! ### Lifting cones to the overcategory on compact objects -/

/-- A cone over a diagram `t` in `C^κ_{/p}`, obtained by reassociating a map
`a : T ⋆ (Δ⁰ ⋆ Δ⁰) ⟶ C` whose middle vertex is compact. -/
private theorem exists_extension_compactOvercategory {κ : Cardinal.{v}} {T : SSet.{u}}
    {p : (Δ[0] : SSet.{u}) ⟶ C} (t : T ⟶ compactOvercategory.{u, v, w} κ p)
    (a : simplicialJoin T (simplicialJoin Δ[0] Δ[0]) ⟶ C)
    (ha : ((𝟙 _) ⋆ₘ (simplicialJoinInr _ _)) ≫ a =
      (simplicialOvercategoryHomEquiv p T (t ≫ (compactOvercategory κ p).ι)).val)
    (hk : IsKappaCompactObject.{u, v, w} κ (SSet.yonedaEquiv
      (simplicialJoinInr _ _ ≫ ((𝟙 T) ⋆ₘ (simplicialJoinInl Δ[0] Δ[0])) ≫ a))) :
    ∃ s : simplicialJoin T Δ[0] ⟶ compactOvercategory.{u, v, w} κ p,
      simplicialJoinInl _ _ ≫ s = t ∧ (simplicialOvercategoryHomEquiv p _
        (s ≫ (compactOvercategory κ p).ι)).val = (assoc T Δ[0] Δ[0]).hom ≫ a := by
  have hp : simplicialJoinInr _ _ ≫ (assoc T Δ[0] Δ[0]).hom ≫ a = p := by
    rw [← Category.assoc, inr_assoc, Category.assoc,
      ← (simplicialOvercategoryHomEquiv p T (t ≫ (compactOvercategory κ p).ι)).property, ← ha,
      ← Category.assoc (simplicialJoinInr T _), simplicialJoinInr_naturality, Category.assoc]
  let X := (simplicialOvercategoryHomEquiv p _).symm ⟨_, hp⟩
  have hX : (simplicialOvercategoryHomEquiv p _ X).val = (assoc T Δ[0] Δ[0]).hom ≫ a := by
    rw [Equiv.apply_symm_apply]
  have hXt : simplicialJoinInl _ _ ≫ X = t ≫ (compactOvercategory κ p).ι := by
    apply (simplicialOvercategoryHomEquiv p T).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hX, ← Category.assoc, mapInl_assoc, ha]
  have hXp : X ≫ simplicialOvercategoryProjection p =
      ((𝟙 T) ⋆ₘ (simplicialJoinInl Δ[0] Δ[0])) ≫ a := by
    rw [simplicialOvercategoryProjection_homEquiv, hX, ← Category.assoc, inl_assoc]
  have hX' : Subcomplex.range X ≤ compactOvercategory.{u, v, w} κ p := by
    refine range_le_compactOvercategory X fun v ↦ ?_
    rcases simplicialJoin_vertex_mem_range T Δ[0] v with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · have := (mem_compactOvercategory_obj_zero _).1 (t.app (op ⦋0⦌) v).2
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (· ≫ simplicialOvercategoryProjection p) hXt) (op ⦋0⦌)) v
      exact e ▸ this
    · rw [hXp]
      have hv : v = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
        stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
      rw [hv]
      rw [← Category.id_comp (simplicialJoinInr T (Δ[0] : SSet.{u}) ≫ _), SSet.yonedaEquiv_comp]
        at hk
      exact hk
  refine ⟨Subcomplex.lift X hX', ?_, ?_⟩
  · rw [← cancel_mono (compactOvercategory κ p).ι, Category.assoc, Subcomplex.lift_ι, hXt]
  · rw [Subcomplex.lift_ι, hX]

/-- An object is a small `κ`-filtered colimit of `κ`-compact objects when some small `κ`-filtered
diagram with `κ`-compact vertices has a colimit cone whose apex is equivalent to the object. -/
@[expose] def IsFilteredColimitOfCompactObjects (κ : Cardinal.{v}) (x : C _⦋0⦌) : Prop :=
  ∃ (I : SSet.{u}) (_ : FunctorToTypes.Small.{w} I) (c : simplicialRightCone I ⟶ C),
    IsKappaFiltered I κ ∧ IsColimitDiagram c ∧
      (∀ k : I _⦋0⦌, IsKappaCompactObject.{u, v, w} κ
        (c.app (op ⦋0⦌) ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) k))) ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex I)) ≅
        SSet.HomotopyCategory.mk x)

/-- Every object of a `κ`-accessible ∞-category is a small `κ`-filtered colimit of `κ`-compact
objects. -/
theorem IsKappaAccessibleQuasicategory.isFilteredColimitOfCompactObjects {κ : Cardinal.{v}}
    (hC : IsKappaAccessibleQuasicategory.{u, v, w} C κ) (x : C _⦋0⦌) :
    IsFilteredColimitOfCompactObjects.{u, v, w} κ x := by
  obtain ⟨-, B, -, -, g, -, hg, hx⟩ := hC
  obtain ⟨I, hIw, hI, d, c, hcd, hc, he⟩ := hx x
  refine ⟨I, hIw, c, hI, hc, fun k ↦ ?_, he⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hcd (op ⦋0⦌)) k) ▸ hg _

private theorem hasCardinalLT_joinPoint {κ : Cardinal.{v}} (hκ : κ.IsRegular) {T : SSet.{u}}
    (hT : HasCardinalLT T.N κ) : HasCardinalLT (simplicialJoin T (Δ[0] : SSet.{u})).N κ :=
  LeanFormalizations.Quasicategories.IsKappaSmall.join hκ.aleph0_le hT
    (hasCardinalLT_of_finite _ κ hκ.aleph0_le)

private theorem mono_inl_joinPoint (T : SSet.{u}) : Mono (simplicialJoinInl T (Δ[0] : SSet.{u})) :=
  MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u})
    (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInl_color T Δ[0]).flip
    (inferInstanceAs (Mono (stdSimplex.δ (1 : Fin 2))))

private theorem compact_projection {κ : Cardinal.{v}} {p : K ⟶ C} {Y : SSet.{u}}
    (g : Y ⟶ compactOvercategory.{u, v, w} κ p) (y : Y _⦋0⦌) :
    IsKappaCompactObject.{u, v, w} κ (((g ≫ (compactOvercategory κ p).ι) ≫
      simplicialOvercategoryProjection p).app (op ⦋0⦌) y) :=
  (mem_compactOvercategory_obj_zero _).1 (g.app (op ⦋0⦌) y).2

/-- Restricting a family of objects of `C^κ_{/p}` restricts the family of cones it represents. -/
private theorem overcategoryHomEquiv_restrict {κ : Cardinal.{v}} {p : K ⟶ C} {Y Z : SSet.{u}}
    (j : Y ⟶ Z) (g : Z ⟶ compactOvercategory.{u, v, w} κ p) :
    (simplicialOvercategoryHomEquiv p Y ((j ≫ g) ≫ (compactOvercategory κ p).ι)).val =
      (j ⋆ₘ (𝟙 K)) ≫
        (simplicialOvercategoryHomEquiv p Z (g ≫ (compactOvercategory κ p).ι)).val := by
  rw [Category.assoc, simplicialOvercategoryHomEquiv_naturality]

/-! ### The compact overcategory is filtered -/

/-- Full subcategories of the quasicategory `C_{/p}` are quasicategories. -/
theorem quasicategory_compactOvercategory [C.Quasicategory] (κ : Cardinal.{v}) (p : K ⟶ C) :
    (compactOvercategory.{u, v, w} κ p : SSet.{u}).Quasicategory := by
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have h : compactOvercategory.{u, v, w} κ p = fullSubcategory (simplicialOvercategory p) fun X ↦
      IsKappaCompactObject.{u, v, w} κ ((simplicialOvercategoryProjection p).app (op ⦋0⦌)
        (SSet.HomotopyCategory.objEquiv X)) := by
    ext ⟨d⟩ y
    refine (mem_kappaCompactObjects_obj _).trans (forall_congr' fun a ↦ ?_)
    exact iff_of_eq (congrArg _ (ConcreteCategory.congr_hom
      ((simplicialOvercategoryProjection p).naturality a.op) y).symm)
  rw [h]
  infer_instance

/-- Let `x` be a small `κ`-filtered colimit of `κ`-compact objects. Then the ∞-category
`C^κ_{/x}` of `κ`-compact objects over `x` is `κ`-filtered. -/
theorem isKappaFiltered_compactOvercategory {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (p : (Δ[0] : SSet.{u}) ⟶ C)
    (hx : IsFilteredColimitOfCompactObjects.{u, v, w} κ (SSet.yonedaEquiv p)) :
    IsKappaFiltered (compactOvercategory.{u, v, w} κ p : SSet.{u}) κ := by
  let : C.Quasicategory := hC.quasicategory
  refine ⟨quasicategory_compactOvercategory κ p, hC.isRegular, fun T hT t ↦ ?_⟩
  obtain ⟨I, _, c, hI, hc, hcI, ⟨e⟩⟩ := hx
  let α := simplicialOvercategoryHomEquiv p T (t ≫ (compactOvercategory κ p).ι)
  have hid : IsSmallKappaContinuous.{u, v, w} (𝟙 C) κ :=
    ⟨hC, inferInstance, fun _ c hc ↦ (Category.comp_id c).symm ▸ hc⟩
  have hp := compact_projection t
  rw [simplicialOvercategoryProjection_homEquiv] at hp
  obtain ⟨a, -, k, -, ha, -, hk⟩ := exists_stage_relativeCocones (i := 𝟙 T) hid hC hT hT hp hp
    (by rw [Category.id_comp, Category.comp_id]) α.val α.val rfl rfl
    (by rw [joinMap_id, Category.id_comp, Category.comp_id]) hI c hc
    (e ≪≫ eqToIso (by rw [α.property]))
  obtain ⟨s, hs, -⟩ := exists_extension_compactOvercategory t a ha (hk ▸ hcI k)
  exact ⟨s, hs⟩

/-! ### Cofinality -/

/-- The functor `C^κ_{/x} ⟶ D^κ_{/f(x)}` satisfies the second condition of HTT Definition 5.4.5.8
for all `κ`-small diagrams. -/
theorem isWeaklyCofinal_undercategoryPostcomp_compactOvercategoryMap {κ : Cardinal.{v}}
    {f : C ⟶ D} (hf : IsSmallKappaContinuous.{u, v, w} f κ)
    (hfc : ∀ c : C _⦋0⦌, IsKappaCompactObject.{u, v, w} κ c →
      IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) c))
    (hD : HasSmallKappaFilteredColimits.{u, v, w} D κ)
    (p : (Δ[0] : SSet.{u}) ⟶ C) {q : (Δ[0] : SSet.{u}) ⟶ D} (h : p ≫ f = q)
    (hx : IsFilteredColimitOfCompactObjects.{u, v, w} κ (SSet.yonedaEquiv p))
    {T : SSet.{u}} (hT : HasCardinalLT T.N κ) (t : T ⟶ compactOvercategory.{u, v, w} κ p) :
    IsWeaklyCofinal
      (simplicialUndercategoryPostcomp t (compactOvercategoryMap.{u, v, w} f hfc p h)) := by
  intro y
  obtain ⟨I, _, c, hI, hc, hcI, ⟨e⟩⟩ := hx
  let F := compactOvercategoryMap.{u, v, w} f hfc p h
  have hF {Y : SSet.{u}} (g : Y ⟶ compactOvercategory.{u, v, w} κ p) :
      (simplicialOvercategoryHomEquiv q Y ((g ≫ F) ≫ (compactOvercategory κ q).ι)).val =
        (simplicialOvercategoryHomEquiv p Y (g ≫ (compactOvercategory κ p).ι)).val ≫ f := by
    rw [Category.assoc, compactOvercategoryMap_ι, ← Category.assoc,
      simplicialOvercategoryHomEquiv_change, joinMap_id, Category.id_comp]
  let Y := simplicialUndercategoryHomEquiv (t ≫ F) Δ[0] (SSet.yonedaEquiv.symm y)
  let α := simplicialOvercategoryHomEquiv p T (t ≫ (compactOvercategory κ p).ι)
  let β := simplicialOvercategoryHomEquiv q _ (Y.val ≫ (compactOvercategory κ q).ι)
  have hαβ : ((simplicialJoinInl T Δ[0]) ⋆ₘ (𝟙 Δ[0])) ≫ β.val = α.val ≫ f := by
    rw [← overcategoryHomEquiv_restrict, Y.property, hF]
  have hp := compact_projection t
  have hy := compact_projection Y.val
  rw [simplicialOvercategoryProjection_homEquiv] at hp hy
  let : Mono (simplicialJoinInl T (Δ[0] : SSet.{u})) := mono_inl_joinPoint T
  obtain ⟨a, b, k, hab, ha, hb, hk⟩ := exists_stage_relativeCocones
    (i := simplicialJoinInl T Δ[0]) hf hD hT (hasCardinalLT_joinPoint hD.isRegular hT) hp hy
    (by rw [← Category.assoc, ← simplicialJoinInl_naturality, Category.assoc, hαβ, Category.assoc])
    α.val β.val rfl rfl hαβ hI c hc (e ≪≫ eqToIso (by rw [α.property]))
  obtain ⟨s, hs, hsa⟩ := exists_extension_compactOvercategory t a ha (hk ▸ hcI k)
  -- The edge of relative cocones gives a map `T ⋆ (Δ⁰ ⋆ Δ⁰) ⟶ D_{/q}`.
  let E := ((assoc T Δ[0] Δ[0]).inv ⋆ₘ (𝟙 (Δ[0] : SSet.{u}))) ≫
    (assoc (simplicialJoin T Δ[0]) Δ[0] Δ[0]).hom ≫ b
  have hE : simplicialJoinInr _ _ ≫ E = q := by
    simp only [E]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, ← Category.assoc,
      inr_assoc, Category.assoc, ← β.property, ← hb,
      ← Category.assoc (simplicialJoinInr (simplicialJoin T _) _), simplicialJoinInr_naturality,
      Category.assoc]
  have hE₀ : (((𝟙 T) ⋆ₘ (simplicialJoinInl Δ[0] Δ[0])) ⋆ₘ (𝟙 (Δ[0] : SSet.{u}))) ≫ E = β.val := by
    simp only [E]
    rw [← Category.assoc, joinMap_comp, ← inl_assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.comp_id, ← Category.assoc, mapInl_assoc, hb]
  have hE₁ : (((𝟙 T) ⋆ₘ (simplicialJoinInr Δ[0] Δ[0])) ⋆ₘ (𝟙 (Δ[0] : SSet.{u}))) ≫ E =
      ((assoc T Δ[0] Δ[0]).hom ≫ a) ≫ f := by
    simp only [E]
    rw [← Category.assoc, joinMap_comp, ← mapInl_assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.comp_id, ← Category.assoc, assoc_naturality_left, Category.assoc,
      hab, Category.assoc]
  let Z := (simplicialOvercategoryHomEquiv q _).symm ⟨E, hE⟩
  have hZ₀ : ((𝟙 T) ⋆ₘ (simplicialJoinInl Δ[0] Δ[0])) ≫ Z =
      Y.val ≫ (compactOvercategory κ q).ι := by
    apply (simplicialOvercategoryHomEquiv q _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, hE₀]
  have hZ₁ : ((𝟙 T) ⋆ₘ (simplicialJoinInr Δ[0] Δ[0])) ≫ Z =
      (s ≫ F) ≫ (compactOvercategory κ q).ι := by
    apply (simplicialOvercategoryHomEquiv q _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, hE₁, hF, hsa]
  have hZ : Subcomplex.range Z ≤ compactOvercategory.{u, v, w} κ q := by
    refine range_le_compactOvercategory Z fun v ↦ ?_
    have h₀ (v') : IsKappaCompactObject.{u, v, w} κ ((Z ≫ simplicialOvercategoryProjection q).app
        (op ⦋0⦌) (((𝟙 T) ⋆ₘ (simplicialJoinInl Δ[0] Δ[0])).app (op ⦋0⦌) v')) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (· ≫ simplicialOvercategoryProjection q) hZ₀) (op ⦋0⦌)) v' ▸
          compact_projection Y.val v'
    have h₁ (v') : IsKappaCompactObject.{u, v, w} κ ((Z ≫ simplicialOvercategoryProjection q).app
        (op ⦋0⦌) (((𝟙 T) ⋆ₘ (simplicialJoinInr Δ[0] Δ[0])).app (op ⦋0⦌) v')) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (· ≫ simplicialOvercategoryProjection q) hZ₁) (op ⦋0⦌)) v' ▸
          compact_projection (s ≫ F) v'
    have nat {A B : SSet.{u}} (j : A ⟶ B) (w : A _⦋0⦌) :
        ((𝟙 T) ⋆ₘ j).app (op ⦋0⦌) ((simplicialJoinInr T A).app (op ⦋0⦌) w) =
          (simplicialJoinInr T B).app (op ⦋0⦌) (j.app (op ⦋0⦌) w) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (simplicialJoinInr_naturality (𝟙 T) j) (op ⦋0⦌)) w
    rcases simplicialJoin_vertex_mem_range T _ v with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · have hv : ((𝟙 T) ⋆ₘ (simplicialJoinInl Δ[0] Δ[0])).app (op ⦋0⦌)
          ((simplicialJoinInl T Δ[0]).app (op ⦋0⦌) v) = (simplicialJoinInl T _).app (op ⦋0⦌) v :=
        ConcreteCategory.congr_hom (NatTrans.congr_app ((simplicialJoinInl_naturality (𝟙 T)
          (simplicialJoinInl Δ[0] Δ[0])).trans (Category.id_comp _)) (op ⦋0⦌)) v
      exact hv ▸ h₀ _
    · rcases simplicialJoin_vertex_mem_range Δ[0] Δ[0] v with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · exact nat (simplicialJoinInl Δ[0] Δ[0]) v ▸ h₀ _
      · exact nat (simplicialJoinInr Δ[0] Δ[0]) v ▸ h₁ _
  let Z' := Subcomplex.lift Z hZ
  have hZ'₀ : ((𝟙 T) ⋆ₘ (simplicialJoinInl Δ[0] Δ[0])) ≫ Z' = Y.val := by
    rw [← cancel_mono (compactOvercategory κ q).ι, Category.assoc, Subcomplex.lift_ι, hZ₀]
  have hZ'₁ : ((𝟙 T) ⋆ₘ (simplicialJoinInr Δ[0] Δ[0])) ≫ Z' = s ≫ F := by
    rw [← cancel_mono (compactOvercategory κ q).ι, Category.assoc, Subcomplex.lift_ι, hZ₁]
  have hZ' : simplicialJoinInl T _ ≫ Z' = t ≫ F := by
    rw [← Y.property, ← hZ'₀, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  -- Transposing gives the required edge in the undercategory.
  let G := (simplicialUndercategoryHomEquiv (t ≫ F) _).symm ⟨Z', hZ'⟩
  let x := (simplicialUndercategoryHomEquiv t Δ[0]).symm ⟨s, hs⟩
  have hG₀ : simplicialJoinInl _ _ ≫ G = SSet.yonedaEquiv.symm y := by
    apply (simplicialUndercategoryHomEquiv (t ≫ F) _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, hZ'₀]
  have hG₁ : simplicialJoinInr _ _ ≫ G = x ≫ simplicialUndercategoryPostcomp t F := by
    apply (simplicialUndercategoryHomEquiv (t ≫ F) _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, hZ'₁,
      simplicialUndercategoryHomEquiv_postcomp, Equiv.apply_symm_apply]
  obtain ⟨e'⟩ := nonempty_edge_of_joinMap G
  exact ⟨SSet.yonedaEquiv x, ⟨e'.ofEq (by rw [hG₀, Equiv.apply_symm_apply])
    (by rw [hG₁, SSet.yonedaEquiv_comp])⟩⟩

/-- A `τ`-continuous functor preserving `τ`-compact objects induces a `κ`-cofinal functor on
the ∞-categories of `τ`-compact objects over an object `x` and over its image, for every `κ ≤ τ`,
as soon as `x` is a small `τ`-filtered colimit of `τ`-compact objects. No accessibility of either
∞-category is needed, and neither is the relation `κ ≪ τ` of HTT Definition A.2.6.3. -/
theorem isKappaCofinal_compactOvercategoryMap {κ τ : Cardinal.{v}} (hκτ : κ ≤ τ)
    {f : C ⟶ D} (hf : IsSmallKappaContinuous.{u, v, w} f τ)
    (hfc : ∀ c : C _⦋0⦌, IsKappaCompactObject.{u, v, w} τ c →
      IsKappaCompactObject.{u, v, w} τ (f.app (op ⦋0⦌) c))
    (hD : HasSmallKappaFilteredColimits.{u, v, w} D τ)
    (p : (Δ[0] : SSet.{u}) ⟶ C) {q : (Δ[0] : SSet.{u}) ⟶ D} (h : p ≫ f = q)
    (hx : IsFilteredColimitOfCompactObjects.{u, v, w} τ (SSet.yonedaEquiv p)) :
    IsKappaCofinal (compactOvercategoryMap.{u, v, w} f hfc p h) κ :=
  fun _ hT _ t ↦ isWeaklyCofinal_undercategoryPostcomp_compactOvercategoryMap hf hfc hD p h hx
    (hT.of_le hκτ) t

/-- A `κ`-continuous functor preserving `κ`-compact objects preserves small `κ`-filtered colimits
of `κ`-compact objects. -/
theorem IsFilteredColimitOfCompactObjects.map {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : IsSmallKappaContinuous.{u, v, w} f κ)
    (hfc : ∀ c : C _⦋0⦌, IsKappaCompactObject.{u, v, w} κ c →
      IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) c)) {x : C _⦋0⦌}
    (hx : IsFilteredColimitOfCompactObjects.{u, v, w} κ x) :
    IsFilteredColimitOfCompactObjects.{u, v, w} κ (f.app (op ⦋0⦌) x) := by
  obtain ⟨I, hIw, c, hI, hc, hcI, ⟨e⟩⟩ := hx
  exact ⟨I, hIw, c ≫ f, hI, hf.preserves_colimit hI c hc, fun k ↦ hfc _ (hcI k),
    ⟨(SSet.mapHomotopyCategory f).mapIso e⟩⟩

/-- Under the hypotheses of `isKappaCofinal_compactOvercategoryMap`, the induced functor is
cofinal: colimits indexed by the `κ`-compact objects over `f(x)` may be computed on the
`κ`-compact objects over `x`. -/
theorem isCofinal_compactOvercategoryMap {κ : Cardinal.{v}}
    {f : C ⟶ D} (hf : IsSmallKappaContinuous.{u, v, w} f κ)
    (hfc : ∀ c : C _⦋0⦌, IsKappaCompactObject.{u, v, w} κ c →
      IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) c))
    (hD : HasSmallKappaFilteredColimits.{u, v, w} D κ)
    (p : (Δ[0] : SSet.{u}) ⟶ C) {q : (Δ[0] : SSet.{u}) ⟶ D} (h : p ≫ f = q)
    (hx : IsFilteredColimitOfCompactObjects.{u, v, w} κ (SSet.yonedaEquiv p)) :
    IsCofinal (compactOvercategoryMap.{u, v, w} f hfc p h) := by
  have hκ := hD.isRegular
  have filtered {X : SSet.{u}} (hX : IsKappaFiltered X κ) : IsFiltered X := by
    have h₀ := hX.of_le Cardinal.isRegular_aleph0 hκ.aleph0_le
    have h₁ := isKappaFiltered_lift_iff.{u, 0, v} X Cardinal.aleph0
    have h₂ := isKappaFiltered_lift_iff.{u, 0, u} X Cardinal.aleph0
    rw [Cardinal.lift_aleph0] at h₁ h₂
    exact h₂.2 (h₁.1 h₀)
  have hy : IsFilteredColimitOfCompactObjects.{u, v, w} κ (SSet.yonedaEquiv q) := by
    rw [← h, SSet.yonedaEquiv_comp]
    exact hx.map hf hfc
  exact (isKappaCofinal_compactOvercategoryMap le_rfl hf hfc hD p h hx).isCofinal hκ
    (filtered (isKappaFiltered_compactOvercategory hf.domain p hx))
    (filtered (isKappaFiltered_compactOvercategory hD q hy))

/-- **HTT Lemma 5.4.6.1.** Let `τ ≫ κ` be regular cardinals and let `f : C ⟶ D` be a
`τ`-continuous functor between `τ`-accessible ∞-categories which carries `τ`-compact objects to
`τ`-compact objects. For every object `x` of `C`, the ∞-categories `C^τ_{/x}` and `D^τ_{/f(x)}`
are `τ`-filtered and the functor between them induced by `f` is `κ`-cofinal. -/
theorem isKappaCofinal_compactOvercategoryMap_of_accessible {κ τ : Cardinal.{v}}
    (hκτ : HasSharpCardinalBound κ τ) (hC : IsKappaAccessibleQuasicategory.{u, v, w} C τ)
    (hD : IsKappaAccessibleQuasicategory.{u, v, w} D τ) {f : C ⟶ D}
    (hf : IsSmallKappaContinuous.{u, v, w} f τ)
    (hfc : ∀ c : C _⦋0⦌, IsKappaCompactObject.{u, v, w} τ c →
      IsKappaCompactObject.{u, v, w} τ (f.app (op ⦋0⦌) c)) (x : C _⦋0⦌) :
    IsKappaFiltered (compactOvercategory.{u, v, w} τ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
        : SSet.{u}) τ ∧
      IsKappaFiltered (compactOvercategory.{u, v, w} τ
        (SSet.const (f.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D) : SSet.{u}) τ ∧
      IsKappaCofinal (compactOvercategoryMap.{u, v, w} f hfc
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) (SSet.const_comp x f)) κ :=
  have : Fact τ.IsRegular := ⟨hC.1.isRegular⟩
  ⟨isKappaFiltered_compactOvercategory hC.1 _ (hC.isFilteredColimitOfCompactObjects _),
    isKappaFiltered_compactOvercategory hD.1 _ (hD.isFilteredColimitOfCompactObjects _),
    isKappaCofinal_compactOvercategoryMap hκτ.le hf hfc hD.1 _ _
      (hC.isFilteredColimitOfCompactObjects _)⟩

end

end HigherToposTheory
