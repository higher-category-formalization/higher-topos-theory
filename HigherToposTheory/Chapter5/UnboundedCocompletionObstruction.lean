module

public import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter5.FreeCocompletionProperty

import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter3.CatInfinityMappingSpaces
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.InitialObjects
import LeanFormalizations.Quasicategories.NerveJoin

/-!
# Unbounded shape classes and obstruction to HTT Corollary 5.3.6.10

[HTT Corollary 5.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=434) (April 9, 2017,
printed p. 416) asserts that for classes `𝒦 ⊆ 𝒦'` of simplicial sets, the inclusion
`Ĉat_∞^{𝒦'} ⊆ Ĉat_∞^{𝒦}` of not necessarily small ∞-categories admits a left adjoint given by
`C ↦ P_𝒦^{𝒦'}(C)`.

`HigherToposTheory.Chapter5.LargeCocompletionInclusionAdjoint` proves this whenever `𝒦'` has a
cardinal bound in the universe `SSet.{u + 1}` of `Ĉat_∞` (in particular, for every class of
`u`-small simplicial sets and every `(u + 1)`-small set of shapes).

This file shows that a size bound on `𝒦'` is mathematically necessary when `𝒦'` is allowed to be
an arbitrary class of simplicial sets in the universe `SSet.{v}` of the objects of `Cat_∞` (in
particular `v = u + 1` for `Ĉat_∞ = largeCatInfinity.{u}`):

1. **Counterexample for unbounded filtered classes** (`not_exists_isFreeCocompletion_finInj`,
   `not_exists_leftAdjoint_catInfinityColimitInclusion_of_filtered`):
   Let `𝒦 = ⊥` and let `𝒦' : ObjectProperty SSet.{v}` be any class of filtered ∞-categories
   (`∀ K, 𝒦' K → IsFiltered K`) containing the nerve of `Finset α` for every `α : Type v` (for
   instance `𝒦' = IsFiltered`, the class of all `v`-small filtered ∞-categories, or the class of
   nerves of `v`-small directed posets). Let `FinInj.{v}` be the countable category of finite sets
   and injections.
   - For every cardinal `κ : Cardinal.{v}`, the `v`-small category `BoundedInj κ` of subsets of
     `κ.out` of cardinality `< κ` and injective maps, together with a terminal object `top`,
     admits all `v`-small filtered colimits (`BoundedInj.admitsColimitsIndexedBy_filtered`).
   - For every `α : Type v` with `#α < κ`, the directed diagram `Finset α ⥤ FinInj ⥤ BoundedInj κ`
     has a colimit in `BoundedInj κ` of cardinality `#α`.
   - Any free `𝒦'`-cocompletion `P : SSet.{v}` of `nerve FinInj.{v}` — or any left adjoint
     `L : catInfinityColimit ⊥ ⟶ catInfinityColimit 𝒦'` evaluated at `nerve FinInj.{v}` — would
     therefore need at least `Order.succ (max ℵ₀ #(P _⦋0⦌))` distinct vertices, a contradiction.
   Thus neither `P_⊥^{𝒦'}(nerve FinInj.{v})` in `SSet.{v}` nor a left adjoint to
   `catInfinityColimitInclusion (bot_le : ⊥ ≤ 𝒦')` exists.

2. **Freyd's theorem for quasicategories** (`subsingleton_hom_of_admitsAllCoproducts`,
   `subsingleton_hom_of_admitsAllColimits`):
   By contrast, when `𝒦'` contains all `v`-small discrete simplicial sets (for instance `𝒦' = ⊤`),
   every quasicategory `D : SSet.{v}` admitting `𝒦'`-indexed colimits has a thin homotopy category
   (`Subsingleton (x ⟶ y)` for all `x, y : D.HomotopyCategory`), so no non-preorder quasicategory
   in `SSet.{v}` lies in `catInfinityColimit ⊤`.

## Main results

* `UnboundedCocompletionObstruction.FinInj`: countable category of finite sets and injections.
* `UnboundedCocompletionObstruction.BoundedInj`: `v`-small category of sets of cardinality `< κ`
  and injections, plus a terminal object `top`.
* `UnboundedCocompletionObstruction.BoundedInj.admitsColimitsIndexedBy_filtered`:
  `nerve (BoundedInj κ)` admits colimits indexed by every `v`-small filtered simplicial set.
* `UnboundedCocompletionObstruction.not_exists_isFreeCocompletion_finInj`: `nerve FinInj.{v}` has
  no free `𝒦'`-cocompletion in `SSet.{v}` for any unbounded filtered class `𝒦'` containing
  `nerve (Finset α)`.
* `UnboundedCocompletionObstruction.not_exists_leftAdjoint_catInfinityColimitInclusion_of_filtered`:
  the inclusion `catInfinityColimit 𝒦' ⟶ catInfinityColimit ⊥` admits no quasicategory left
  adjoint for any such `𝒦'` (including `𝒦' = IsFiltered`).
* `UnboundedCocompletionObstruction.subsingleton_hom_of_admitsAllCoproducts`: Freyd's theorem for
  quasicategories admitting all same-universe coproducts.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod CategoryTheory.Join

universe v

namespace HigherToposTheory.UnboundedCocompletionObstruction

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Part 1: The countable category `FinInj` of finite sets and injections -/

/-- Objects of the category of finite sets and injections, living in universe `v`. -/
structure FinInj : Type v where
  /-- The cardinality of the finite set `Fin n`. -/
  card : ULift.{v} ℕ

instance : SmallCategory.{v} FinInj.{v} where
  Hom a b := ULift.{v} (Fin a.card.down ↪ Fin b.card.down)
  id a := ULift.up (Function.Embedding.refl (Fin a.card.down))
  comp f g := ULift.up (f.down.trans g.down)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-! ### Part 2: The `v`-small category `BoundedInj κ` with all `v`-small filtered colimits -/

/-- The `v`-small category of subsets of `κ.out` of cardinality `< κ` and injective maps,
adjoined with a terminal object `top`. -/
inductive BoundedInj (κ : Cardinal.{v}) : Type v where
  | ofSet (S : Set κ.out) (hS : HasCardinalLT S κ)
  | top

/-- Morphisms in `BoundedInj κ`: injections between sets of size `< κ`, a unique morphism into
`top`, and no morphisms from `top` to any `ofSet`. -/
@[expose]
def BoundedInj.Hom {κ : Cardinal.{v}} : BoundedInj κ → BoundedInj κ → Type v
  | .ofSet S _, .ofSet T _ => S ↪ T
  | _, .top => PUnit.{v + 1}
  | .top, .ofSet _ _ => PEmpty.{v + 1}

/-- Composition in `BoundedInj κ`. -/
@[expose]
def BoundedInj.comp {κ : Cardinal.{v}} :
    {X Y Z : BoundedInj κ} → BoundedInj.Hom X Y → BoundedInj.Hom Y Z → BoundedInj.Hom X Z
  | .ofSet _ _, .ofSet _ _, .ofSet _ _, f, g => f.trans g
  | .ofSet _ _, .ofSet _ _, .top, _, _ => PUnit.unit
  | .ofSet _ _, .top, .top, _, _ => PUnit.unit
  | .top, .top, .top, _, _ => PUnit.unit
  | .ofSet _ _, .top, .ofSet _ _, _, g => PEmpty.elim g
  | .top, .ofSet _ _, _, f, _ => PEmpty.elim f
  | .top, .top, .ofSet _ _, _, g => PEmpty.elim g

/-- Identity morphism in `BoundedInj κ`. -/
@[expose]
def BoundedInj.id {κ : Cardinal.{v}} : (X : BoundedInj κ) → BoundedInj.Hom X X
  | .ofSet S _ => Function.Embedding.refl S
  | .top => PUnit.unit

instance (κ : Cardinal.{v}) : SmallCategory.{v} (BoundedInj κ) where
  Hom := BoundedInj.Hom
  id := BoundedInj.id
  comp := BoundedInj.comp
  id_comp := by
    intro X Y f
    cases X <;> cases Y
    · rfl
    · rfl
    · exact PEmpty.elim f
    · rfl
  comp_id := by
    intro X Y f
    cases X <;> cases Y
    · rfl
    · rfl
    · exact PEmpty.elim f
    · rfl
  assoc := by
    intro W X Y Z f g h
    cases W <;> cases X <;> cases Y <;> cases Z
    · rfl
    · rfl
    · exact PEmpty.elim h
    · rfl
    · exact PEmpty.elim g
    · exact PEmpty.elim g
    · exact PEmpty.elim h
    · rfl
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact PEmpty.elim g
    · exact PEmpty.elim h
    · rfl

namespace BoundedInj

/-- View a morphism between `ofSet` objects as a `Function.Embedding`. -/
@[expose]
def ofSetHom {κ : Cardinal.{v}} {S T : Set κ.out} {hS : HasCardinalLT S κ}
    {hT : HasCardinalLT T κ} (f : ofSet S hS ⟶ ofSet T hT) : S ↪ T := f

/-- Extensionality for morphisms between `ofSet` objects. -/
theorem ofSetHom_ext {κ : Cardinal.{v}} {S T : Set κ.out} {hS : HasCardinalLT S κ}
    {hT : HasCardinalLT T κ} {f g : ofSet S hS ⟶ ofSet T hT}
    (h : ∀ x : S, ofSetHom f x = ofSetHom g x) : f = g :=
  Function.Embedding.ext h

/-- Unique morphism to `top`. -/
@[expose]
def toTop {κ : Cardinal.{v}} : (X : BoundedInj κ) → (X ⟶ .top)
  | .ofSet _ _ => PUnit.unit
  | .top => PUnit.unit

private theorem toTop_unique {κ : Cardinal.{v}} {X : BoundedInj κ} (f g : X ⟶ .top) : f = g := by
  cases X <;> rfl

private theorem eq_top_of_hom_from_top {κ : Cardinal.{v}} {X : BoundedInj κ}
    (f : (BoundedInj.top : BoundedInj κ) ⟶ X) : X = .top := by
  cases X with
  | ofSet _ _ => exact PEmpty.elim f
  | top => rfl

/-- Isomorphic set objects of `BoundedInj κ` have equal cardinality. -/
theorem card_eq_of_iso {κ : Cardinal.{v}} {S T : Set κ.out} {hS : HasCardinalLT S κ}
    {hT : HasCardinalLT T κ} (e : ofSet S hS ≅ ofSet T hT) :
    Cardinal.mk S = Cardinal.mk T := by
  have h1 : ∀ x : S, ofSetHom e.inv (ofSetHom e.hom x) = x := fun x ↦
    congrFun (congrArg (fun m ↦ (ofSetHom m : S → S)) e.hom_inv_id) x
  have h2 : ∀ y : T, ofSetHom e.hom (ofSetHom e.inv y) = y := fun y ↦
    congrFun (congrArg (fun m ↦ (ofSetHom m : T → T)) e.inv_hom_id) y
  exact Cardinal.mk_congr ⟨ofSetHom e.hom, ofSetHom e.inv, h1, h2⟩

/-- Every `v`-small filtered diagram in `BoundedInj κ` has a colimit. -/
theorem hasColimit_of_isFiltered {κ : Cardinal.{v}} {J : Type v} [SmallCategory J]
    [CategoryTheory.IsFiltered J] (F : J ⥤ BoundedInj κ) : HasColimit F := by
  by_cases htop : ∃ j, F.obj j = .top
  · obtain ⟨j₀, hj₀⟩ := htop
    let c : Cocone F :=
      { pt := .top
        ι :=
          { app := fun j ↦ toTop (F.obj j)
            naturality := fun _ _ _ ↦ toTop_unique _ _ } }
    refine HasColimit.mk ⟨c,
      { desc := fun s ↦ eqToHom (eq_top_of_hom_from_top (eqToHom hj₀.symm ≫ s.ι.app j₀)).symm
        fac := fun s j ↦ by
          have hs := eq_top_of_hom_from_top (eqToHom hj₀.symm ≫ s.ι.app j₀)
          cases s with
          | mk pt ι =>
            dsimp only at hs ⊢
            subst hs
            exact toTop_unique _ _
        uniq := fun s m _ ↦ by
          have hs := eq_top_of_hom_from_top (eqToHom hj₀.symm ≫ s.ι.app j₀)
          cases s with
          | mk pt ι =>
            dsimp only at hs ⊢
            subst hs
            exact toTop_unique _ _ }⟩
  · push Not at htop
    have hSet : ∀ j : J, ∃ (S : Set κ.out) (hS : HasCardinalLT S κ), F.obj j = .ofSet S hS := by
      intro j
      cases h : F.obj j with
      | ofSet S hS => exact ⟨S, hS, rfl⟩
      | top => exact absurd h (htop j)
    let objS (j : J) : Set κ.out := (hSet j).choose
    let objH (j : J) : HasCardinalLT (objS j) κ := (hSet j).choose_spec.choose
    have objEq (j : J) : F.obj j = .ofSet (objS j) (objH j) :=
      (hSet j).choose_spec.choose_spec
    let mapEmb {j k : J} (u : j ⟶ k) : objS j ↪ objS k :=
      ofSetHom (eqToHom (objEq j).symm ≫ F.map u ≫ eqToHom (objEq k))
    have mapEmb_id (j : J) (x : objS j) : mapEmb (𝟙 j) x = x := by
      have h : (eqToHom (objEq j).symm ≫ F.map (𝟙 j) ≫ eqToHom (objEq j) :
          BoundedInj.ofSet (objS j) (objH j) ⟶ BoundedInj.ofSet (objS j) (objH j)) = 𝟙 _ := by
        simp
      exact congrFun (congrArg (fun m ↦ (ofSetHom m : objS j → objS j)) h) x
    have mapEmb_comp {j k l : J} (u : j ⟶ k) (v : k ⟶ l) (x : objS j) :
        mapEmb (u ≫ v) x = mapEmb v (mapEmb u x) := by
      have h : (eqToHom (objEq j).symm ≫ F.map (u ≫ v) ≫ eqToHom (objEq l) :
          BoundedInj.ofSet (objS j) (objH j) ⟶ BoundedInj.ofSet (objS l) (objH l)) =
          (eqToHom (objEq j).symm ≫ F.map u ≫ eqToHom (objEq k)) ≫
            (eqToHom (objEq k).symm ≫ F.map v ≫ eqToHom (objEq l)) := by
        simp
      exact congrFun (congrArg (fun m ↦ (ofSetHom m : objS j → objS l)) h) x
    let rel (a b : Σ j : J, objS j) : Prop :=
      ∃ (l : J) (u : a.1 ⟶ l) (v : b.1 ⟶ l), mapEmb u a.2 = mapEmb v b.2
    let S : Setoid (Σ j : J, objS j) :=
      { r := rel
        iseqv :=
          { refl := fun a ↦ ⟨a.1, 𝟙 a.1, 𝟙 a.1, rfl⟩
            symm := fun ⟨l, u, v, h⟩ ↦ ⟨l, v, u, h.symm⟩
            trans := fun {a b c} ⟨l₁, u₁, v₁, h₁⟩ ⟨l₂, u₂, v₂, h₂⟩ ↦ by
              let m := CategoryTheory.IsFiltered.max l₁ l₂
              let p₁ : l₁ ⟶ m := CategoryTheory.IsFiltered.leftToMax l₁ l₂
              let p₂ : l₂ ⟶ m := CategoryTheory.IsFiltered.rightToMax l₁ l₂
              let q := CategoryTheory.IsFiltered.coeqHom (v₁ ≫ p₁) (u₂ ≫ p₂)
              have hq : (v₁ ≫ p₁) ≫ q = (u₂ ≫ p₂) ≫ q :=
                CategoryTheory.IsFiltered.coeq_condition (v₁ ≫ p₁) (u₂ ≫ p₂)
              refine ⟨_, u₁ ≫ p₁ ≫ q, v₂ ≫ p₂ ≫ q, ?_⟩
              rw [mapEmb_comp u₁ (p₁ ≫ q), h₁, ← mapEmb_comp v₁ (p₁ ≫ q), ← Category.assoc,
                hq, Category.assoc, mapEmb_comp u₂ (p₂ ≫ q), h₂, ← mapEmb_comp v₂ (p₂ ≫ q)] } }
    let L : Type v := Quotient S
    let ιEmb (j : J) : objS j ↪ L :=
      ⟨fun x ↦ Quotient.mk S ⟨j, x⟩, fun x y hxy ↦ by
        obtain ⟨l, u, v, huv⟩ := Quotient.exact hxy
        let w := CategoryTheory.IsFiltered.coeqHom u v
        have hw : u ≫ w = v ≫ w := CategoryTheory.IsFiltered.coeq_condition u v
        have h1 : mapEmb (u ≫ w) x = mapEmb (u ≫ w) y := by
          rw [mapEmb_comp, huv, ← mapEmb_comp, ← hw]
        exact (mapEmb (u ≫ w)).injective h1⟩
    have ιEmb_comm {j k : J} (u : j ⟶ k) (x : objS j) : ιEmb k (mapEmb u x) = ιEmb j x :=
      Quotient.sound ⟨k, 𝟙 k, u, mapEmb_id k _⟩
    have cocone_desc : ∀ {W : Set κ.out} {hW : HasCardinalLT W κ} (s : Cocone F)
        (hs : s.pt = .ofSet W hW),
        ∃ g : L ↪ W, ∀ (j : J) (x : objS j),
          g (ιEmb j x) = ofSetHom (eqToHom (objEq j).symm ≫ s.ι.app j ≫ eqToHom hs :
            BoundedInj.ofSet (objS j) (objH j) ⟶ BoundedInj.ofSet W hW) x := by
      intro W hW s hs
      let sLeg (j : J) : objS j ↪ W :=
        ofSetHom (eqToHom (objEq j).symm ≫ s.ι.app j ≫ eqToHom hs)
      have sLeg_w : ∀ {j k : J} (u : j ⟶ k) (x : objS j), sLeg k (mapEmb u x) = sLeg j x := by
        intro j k u x
        have h : (eqToHom (objEq j).symm ≫ F.map u ≫ eqToHom (objEq k) :
            BoundedInj.ofSet (objS j) (objH j) ⟶ BoundedInj.ofSet (objS k) (objH k)) ≫
            (eqToHom (objEq k).symm ≫ s.ι.app k ≫ eqToHom hs :
              BoundedInj.ofSet (objS k) (objH k) ⟶ BoundedInj.ofSet W hW) =
            (eqToHom (objEq j).symm ≫ s.ι.app j ≫ eqToHom hs :
              BoundedInj.ofSet (objS j) (objH j) ⟶ BoundedInj.ofSet W hW) := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            s.w_assoc]
        exact congrFun (congrArg (fun m ↦ (ofSetHom m : objS j → W)) h) x
      let gFun : L → W := Quotient.lift (fun a ↦ sLeg a.1 a.2) fun a b ⟨l, u, v, huv⟩ ↦ by
        rw [← sLeg_w u a.2, huv, sLeg_w v b.2]
      have gInj : Function.Injective gFun := by
        intro a b hab
        induction a using Quotient.inductionOn with | h a =>
        induction b using Quotient.inductionOn with | h b =>
        change sLeg a.1 a.2 = sLeg b.1 b.2 at hab
        let l := CategoryTheory.IsFiltered.max a.1 b.1
        let u : a.1 ⟶ l := CategoryTheory.IsFiltered.leftToMax a.1 b.1
        let v : b.1 ⟶ l := CategoryTheory.IsFiltered.rightToMax a.1 b.1
        have h1 : sLeg l (mapEmb u a.2) = sLeg l (mapEmb v b.2) := by
          rw [sLeg_w u a.2, sLeg_w v b.2, hab]
        exact Quotient.sound ⟨l, u, v, (sLeg l).injective h1⟩
      exact ⟨⟨gFun, gInj⟩, fun _ _ ↦ rfl⟩
    by_cases hL : HasCardinalLT L κ
    · have hEmb : Nonempty (L ↪ κ.out) := by
        rw [← Cardinal.le_def, Cardinal.mk_out]
        have h := hL
        simp only [HasCardinalLT, Cardinal.lift_id] at h
        exact h.le
      let e : L ↪ κ.out := hEmb.some
      let T : Set κ.out := Set.range e
      let eqv : L ≃ T := Equiv.ofInjective e e.injective
      have hT : HasCardinalLT T κ := (hasCardinalLT_iff_of_equiv eqv.symm κ).2 hL
      let c : Cocone F :=
        { pt := .ofSet T hT
          ι :=
            { app := fun j ↦ eqToHom (objEq j) ≫ ((ιEmb j).trans eqv.toEmbedding)
              naturality := fun {j k} u ↦ by
                dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
                rw [Category.comp_id]
                have hcomp : F.map u ≫ eqToHom (objEq k) =
                    eqToHom (objEq j) ≫ (mapEmb u : BoundedInj.ofSet (objS j) (objH j) ⟶
                      BoundedInj.ofSet (objS k) (objH k)) := by
                  simp [mapEmb, ofSetHom]
                rw [← Category.assoc, hcomp, Category.assoc]
                congr 1
                apply ofSetHom_ext
                intro x
                exact congrArg eqv (ιEmb_comm u x) } }
      let descFun : (s : Cocone F) → (c.pt ⟶ s.pt) := fun s ↦
        match s with
        | ⟨.top, _⟩ => toTop _
        | ⟨.ofSet W hW, ι⟩ => eqv.symm.toEmbedding.trans (cocone_desc ⟨.ofSet W hW, ι⟩ rfl).choose
      refine HasColimit.mk ⟨c,
        { desc := descFun
          fac := fun s j ↦ by
            rcases s with ⟨pt, ι⟩
            cases pt with
            | top => exact toTop_unique _ _
            | ofSet W hW =>
              dsimp only [descFun, c]
              let g : L ↪ W := (cocone_desc ⟨.ofSet W hW, ι⟩ rfl).choose
              have hspec : ∀ (j : J) (x : objS j),
                  g (ιEmb j x) = ofSetHom (eqToHom (objEq j).symm ≫ ι.app j :
                    BoundedInj.ofSet (objS j) (objH j) ⟶ BoundedInj.ofSet W hW) x := fun j x ↦ by
                have h := (cocone_desc ⟨.ofSet W hW, ι⟩ rfl).choose_spec j x
                change g (ιEmb j x) = ofSetHom (eqToHom (objEq j).symm ≫ ι.app j ≫ eqToHom rfl) x at h
                simpa only [eqToHom_refl, Category.comp_id] using h
              let m : BoundedInj.ofSet T hT ⟶ BoundedInj.ofSet W hW :=
                eqv.symm.toEmbedding.trans g
              let fEmb : BoundedInj.ofSet (objS j) (objH j) ⟶ BoundedInj.ofSet T hT :=
                (ιEmb j).trans eqv.toEmbedding
              have heq : fEmb ≫ m = eqToHom (objEq j).symm ≫ ι.app j := by
                apply ofSetHom_ext
                intro x
                change g (eqv.symm (eqv (ιEmb j x))) =
                  ofSetHom (eqToHom (objEq j).symm ≫ ι.app j) x
                rw [Equiv.symm_apply_apply]
                exact hspec j x
              change (eqToHom (objEq j) ≫ fEmb) ≫ m = ι.app j
              rw [Category.assoc, heq]
              simp
          uniq := fun s m hm ↦ by
            rcases s with ⟨pt, ι⟩
            cases pt with
            | top => exact toTop_unique _ _
            | ofSet W hW =>
              dsimp only [descFun]
              let g : L ↪ W := (cocone_desc ⟨.ofSet W hW, ι⟩ rfl).choose
              have hspec : ∀ (j : J) (x : objS j),
                  g (ιEmb j x) = ofSetHom (eqToHom (objEq j).symm ≫ ι.app j :
                    BoundedInj.ofSet (objS j) (objH j) ⟶ BoundedInj.ofSet W hW) x := fun j x ↦ by
                have h := (cocone_desc ⟨.ofSet W hW, ι⟩ rfl).choose_spec j x
                change g (ιEmb j x) = ofSetHom (eqToHom (objEq j).symm ≫ ι.app j ≫ eqToHom rfl) x at h
                simpa only [eqToHom_refl, Category.comp_id] using h
              apply ofSetHom_ext
              intro t
              obtain ⟨a, rfl⟩ := eqv.surjective t
              induction a using Quotient.inductionOn with | h a =>
              have hmj := hm a.1
              have hpt := congrFun (congrArg (fun f ↦ (ofSetHom f : objS a.1 → W))
                (show (eqToHom (objEq a.1).symm ≫ c.ι.app a.1 :
                    BoundedInj.ofSet (objS a.1) (objH a.1) ⟶ BoundedInj.ofSet T hT) ≫ m =
                    (eqToHom (objEq a.1).symm ≫ ι.app a.1 :
                      BoundedInj.ofSet (objS a.1) (objH a.1) ⟶ BoundedInj.ofSet W hW) by
                  rw [Category.assoc, hmj])) a.2
              have hc_eq : (eqToHom (objEq a.1).symm ≫ c.ι.app a.1 :
                  BoundedInj.ofSet (objS a.1) (objH a.1) ⟶ BoundedInj.ofSet T hT) =
                  (ιEmb a.1).trans eqv.toEmbedding := by
                dsimp only [c]
                simp
              rw [hc_eq] at hpt
              change ofSetHom m (eqv (ιEmb a.1 a.2)) = g (eqv.symm (eqv (ιEmb a.1 a.2)))
              rw [Equiv.symm_apply_apply]
              exact hpt.trans (hspec a.1 a.2).symm }⟩
    · have hpt_top : ∀ s : Cocone F, s.pt = .top := by
        intro s
        cases hs : s.pt with
        | top => rfl
        | ofSet W hW =>
          obtain ⟨g, _⟩ := cocone_desc s hs
          have hle : Cardinal.mk L ≤ Cardinal.mk W := Cardinal.mk_le_of_injective g.injective
          have hW' := hW
          simp only [HasCardinalLT, Cardinal.lift_id] at hW'
          exact absurd (show HasCardinalLT L κ by
            simp only [HasCardinalLT, Cardinal.lift_id]; exact lt_of_le_of_lt hle hW') hL
      let cTop : Cocone F :=
        { pt := .top
          ι :=
            { app := fun j ↦ toTop (F.obj j)
              naturality := fun _ _ _ ↦ toTop_unique _ _ } }
      refine HasColimit.mk ⟨cTop,
        { desc := fun s ↦ eqToHom (hpt_top s).symm
          fac := fun s j ↦ by
            have hs := hpt_top s
            cases s with
            | mk pt ι =>
              dsimp only at hs ⊢
              subst hs
              exact toTop_unique _ _
          uniq := fun s m _ ↦ by
            have hs := hpt_top s
            cases s with
            | mk pt ι =>
              dsimp only at hs ⊢
              subst hs
              exact toTop_unique _ _ }⟩

/-- A diagram has a colimit if its restriction along a cofinal map has one. -/
private theorem exists_colimit_of_isCofinal {K L D : SSet.{v}} [D.Quasicategory] {i : L ⟶ K}
    (hi : IsCofinal i) (g : K ⟶ D) (h : ∃ s : simplicialRightCone L ⟶ D,
      simplicialRightConeDiagram.app L ≫ s = i ≫ g ∧ IsColimitDiagram s) :
    ∃ q : simplicialRightCone K ⟶ D, simplicialRightConeDiagram.app K ≫ q = g ∧
      IsColimitDiagram q := by
  obtain ⟨s, hs, hc⟩ := h
  let : (⊤_ SSet.{v}).Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩
  obtain ⟨q, hq, _, hqc⟩ := exists_relativeColimit_of_isCofinal_of_isCocartesianFibration
    (terminal.from D) ((isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _ terminalIsTerminal))
    hi g (terminal.from _) (terminalIsTerminal.hom_ext _ _)
    ⟨s, hs, terminalIsTerminal.hom_ext _ _, (isRelativeColimitDiagram_terminal_iff s).2 hc⟩
  exact ⟨q, hq, (isRelativeColimitDiagram_terminal_iff q).1 hqc⟩

/-- A partial order whose nerve is filtered is a filtered category in Mathlib's sense. -/
private theorem isFiltered_of_isFiltered_nerve {A : Type v} [PartialOrder A]
    (hA : IsFiltered (nerve A)) : CategoryTheory.IsFiltered A := by
  have hB := (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).1 hA
  have hne : Nonempty A := by
    obtain ⟨b, _⟩ := hB (∅ : Set A) (by
      simp only [HasCardinalLT, Cardinal.lift_id]
      exact Cardinal.lt_aleph0_iff_set_finite.2 Set.finite_empty)
    exact ⟨b⟩
  refine { cocone_objs := fun a b ↦ ?_, cocone_maps := fun a b f g ↦ ?_, nonempty := hne }
  · obtain ⟨c, hc⟩ := hB ({a, b} : Set A) (by
      simp only [HasCardinalLT, Cardinal.lift_id]
      exact Cardinal.lt_aleph0_iff_set_finite.2 (Set.toFinite _))
    exact ⟨c, homOfLE (hc a (by simp)), homOfLE (hc b (by simp)), trivial⟩
  · exact ⟨b, 𝟙 b, Subsingleton.elim _ _⟩

/-- `nerve (BoundedInj κ)` admits colimits indexed by every `v`-small filtered ∞-category. -/
theorem admitsColimitsIndexedBy_filtered (κ : Cardinal.{v}) :
    AdmitsColimitsIndexedBy (fun K : SSet.{v} ↦ IsFiltered K) (nerve (BoundedInj κ)) := by
  intro K hK p
  have hD : Cardinal.aleph0.{v} ≤ Cardinal.mk (ULift.{v} ℕ) := by simp
  obtain ⟨A, _, j, hA, hj⟩ := exists_cofinal_filteredPoset_of_cardinal_le hK hD
  let : CategoryTheory.IsFiltered A := isFiltered_of_isFiltered_nerve hA
  let D : A ⥤ BoundedInj κ :=
    (nerveFunctor.preimage (X := Cat.of A) (Y := Cat.of (BoundedInj κ)) (j ≫ p)).toFunctor
  have hD_eq : nerveMap D = j ≫ p :=
    nerveFunctor.map_preimage (X := Cat.of A) (Y := Cat.of (BoundedInj κ)) (j ≫ p)
  have : HasColimit D := hasColimit_of_isFiltered D
  exact exists_colimit_of_isCofinal hj p ⟨nerveCoconeDiagram (colimit.cocone D),
    (nerveCoconeDiagram_inl _).trans hD_eq,
    (isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨colimit.isColimit D⟩⟩

end BoundedInj

/-! ### Part 3: Embedding `FinInj` into `BoundedInj κ` and realizing every cardinal `< κ` -/

private def natEmbOut (κ : Cardinal.{v}) (hκ : Cardinal.aleph0 ≤ κ) : ℕ ↪ κ.out :=
  (⟨ULift.up, ULift.up_injective⟩ : ℕ ↪ ULift.{v} ℕ).trans
    ((Cardinal.le_def (ULift.{v} ℕ) κ.out).1 (by simpa using hκ)).some

private def setOfNat (κ : Cardinal.{v}) (hκ : Cardinal.aleph0 ≤ κ) (n : ℕ) : Set κ.out :=
  natEmbOut κ hκ '' Set.Iio n

private def finEquivSetOfNat (κ : Cardinal.{v}) (hκ : Cardinal.aleph0 ≤ κ) (n : ℕ) :
    Fin n ≃ setOfNat κ hκ n where
  toFun i := ⟨natEmbOut κ hκ i.val, i.val, i.isLt, rfl⟩
  invFun x := ⟨x.2.choose, x.2.choose_spec.1⟩
  left_inv i := Fin.ext ((natEmbOut κ hκ).injective
    (show natEmbOut κ hκ (⟨natEmbOut κ hκ i.val, i.val, i.isLt, rfl⟩ : setOfNat κ hκ n).2.choose =
        natEmbOut κ hκ i.val from
      (⟨natEmbOut κ hκ i.val, i.val, i.isLt, rfl⟩ : setOfNat κ hκ n).2.choose_spec.2))
  right_inv x := Subtype.ext x.2.choose_spec.2

private theorem hasCardinalLT_setOfNat (κ : Cardinal.{v}) (hκ : Cardinal.aleph0 ≤ κ) (n : ℕ) :
    HasCardinalLT (setOfNat κ hκ n) κ := by
  simp only [HasCardinalLT, Cardinal.lift_id]
  have : Finite (setOfNat κ hκ n) := Finite.of_equiv (Fin n) (finEquivSetOfNat κ hκ n)
  exact lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite (setOfNat κ hκ n)) hκ

/-- For `ℵ₀ ≤ κ`, embed `FinInj` into `BoundedInj κ` via a chosen injection `ℕ ↪ κ.out`. -/
def finInjToBoundedInj (κ : Cardinal.{v}) (hκ : Cardinal.aleph0 ≤ κ) :
    FinInj.{v} ⥤ BoundedInj κ where
  obj a := .ofSet (setOfNat κ hκ a.card.down) (hasCardinalLT_setOfNat κ hκ a.card.down)
  map {a b} f :=
    ((finEquivSetOfNat κ hκ a.card.down).symm.toEmbedding.trans f.down).trans
      (finEquivSetOfNat κ hκ b.card.down).toEmbedding
  map_id a := BoundedInj.ofSetHom_ext fun x ↦ by
    change finEquivSetOfNat κ hκ a.card.down ((finEquivSetOfNat κ hκ a.card.down).symm x) = x
    exact Equiv.apply_symm_apply _ _
  map_comp {a b c} f g := BoundedInj.ofSetHom_ext fun x ↦ by
    change finEquivSetOfNat κ hκ c.card.down (g.down (f.down ((finEquivSetOfNat κ hκ a.card.down).symm x))) =
      finEquivSetOfNat κ hκ c.card.down (g.down ((finEquivSetOfNat κ hκ b.card.down).symm
        (finEquivSetOfNat κ hκ b.card.down (f.down ((finEquivSetOfNat κ hκ a.card.down).symm x)))))
    rw [Equiv.symm_apply_apply]

/-- For any type `α : Type v`, the directed diagram `Finset α ⥤ FinInj.{v}` sending each finite
subset `s` to its cardinality and each inclusion `s ⊆ t` to the induced injection. -/
def finsetDiagram (α : Type v) : Finset α ⥤ FinInj.{v} where
  obj s := ⟨ULift.up s.card⟩
  map {s t} h :=
    ULift.up <|
      (s.equivFin.symm.toEmbedding.trans
        (⟨fun x : {a // a ∈ s} ↦ (⟨x.1, leOfHom h x.2⟩ : {a // a ∈ t}),
          fun _ _ hxy ↦ Subtype.ext (congrArg (Subtype.val : {a // a ∈ t} → α) hxy)⟩ :
          {a // a ∈ s} ↪ {a // a ∈ t})).trans
        t.equivFin.toEmbedding
  map_id s := by
    apply ULift.ext
    ext i
    change (s.equivFin (s.equivFin.symm i)).val = i.val
    rw [Equiv.apply_symm_apply]
  map_comp {s t u} f g := by
    apply ULift.ext
    ext i
    change (u.equivFin ⟨(s.equivFin.symm i).1, leOfHom (f ≫ g) (s.equivFin.symm i).2⟩).val =
      (u.equivFin ⟨(t.equivFin.symm (t.equivFin ⟨(s.equivFin.symm i).1,
        leOfHom f (s.equivFin.symm i).2⟩)).1, _⟩).val
    simp only [Equiv.symm_apply_apply]

/-- The nerve of `Finset α` is filtered for every `α : Type v`. -/
theorem isFiltered_nerve_finset (α : Type v) : IsFiltered (nerve (Finset α)) := by
  classical
  refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS ↦ ?_
  have hFin : S.Finite := by
    rw [← Cardinal.lt_aleph0_iff_set_finite]
    simpa only [HasCardinalLT, Cardinal.lift_id] using hS
  refine ⟨hFin.toFinset.biUnion id, fun s hs ↦ ?_⟩
  exact Finset.subset_biUnion_of_mem id (hFin.mem_toFinset.2 hs)

/-- For every `α : Type v` with `#α < κ` (and `ℵ₀ ≤ κ`), the composite diagram
`finsetDiagram α ⋙ finInjToBoundedInj κ hκ` has a colimit in `BoundedInj κ` whose underlying set
has cardinality `#α`. -/
theorem exists_colimit_finsetDiagram {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ)
    (α : Type v) (hα : HasCardinalLT α κ) :
    ∃ (T : Set κ.out) (hT : HasCardinalLT T κ)
      (c : Cocone (finsetDiagram α ⋙ finInjToBoundedInj κ hκ)),
      c.pt = BoundedInj.ofSet T hT ∧ Cardinal.mk T = Cardinal.mk α ∧ Nonempty (IsColimit c) := by
  classical
  have hEmb : Nonempty (α ↪ κ.out) := by
    rw [← Cardinal.le_def, Cardinal.mk_out]
    have h := hα
    simp only [HasCardinalLT, Cardinal.lift_id] at h
    exact h.le
  let e : α ↪ κ.out := hEmb.some
  let T : Set κ.out := Set.range e
  let eqv : α ≃ T := Equiv.ofInjective e e.injective
  have hT : HasCardinalLT T κ := (hasCardinalLT_iff_of_equiv eqv.symm κ).2 hα
  let leg (s : Finset α) : setOfNat κ hκ s.card ↪ T :=
    (((finEquivSetOfNat κ hκ s.card).symm.toEmbedding.trans s.equivFin.symm.toEmbedding).trans
      ⟨Subtype.val, Subtype.val_injective⟩).trans eqv.toEmbedding
  let c : Cocone (finsetDiagram α ⋙ finInjToBoundedInj κ hκ) :=
    { pt := .ofSet T hT
      ι :=
        { app := fun s ↦ leg s
          naturality := fun {s t} h ↦ by
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
            rw [Category.comp_id]
            apply BoundedInj.ofSetHom_ext
            intro x
            change (leg t) (((finEquivSetOfNat κ hκ t.card)
              (((finsetDiagram α).map h).down ((finEquivSetOfNat κ hκ s.card).symm x)))) =
              leg s x
            dsimp only [leg, finsetDiagram]
            simp only [Function.Embedding.trans_apply,
              Equiv.symm_apply_apply, Function.Embedding.coeFn_mk] } }
  have descBuild : ∀ {W : Set κ.out} {hW : HasCardinalLT W κ}
      (ι : (finsetDiagram α ⋙ finInjToBoundedInj κ hκ) ⟶
        (Functor.const (Finset α)).obj (.ofSet W hW)),
      ∃ d : BoundedInj.ofSet T hT ⟶ BoundedInj.ofSet W hW,
        ∀ u : Finset α, leg u ≫ d = ι.app u := fun {W hW} ι ↦ by
    let s : Cocone (finsetDiagram α ⋙ finInjToBoundedInj κ hκ) := ⟨.ofSet W hW, ι⟩
    let sLeg (u : Finset α) : setOfNat κ hκ u.card ↪ W := BoundedInj.ofSetHom (ι.app u)
    have hSing (x : α) : ({x} : Finset α).card = 1 := Finset.card_singleton x
    let ptOf (x : α) : setOfNat κ hκ ({x} : Finset α).card :=
      finEquivSetOfNat κ hκ ({x} : Finset α).card ⟨0, by rw [hSing]; exact Nat.zero_lt_one⟩
    let fFun : α → W := fun x ↦ sLeg {x} (ptOf x)
    have hApp : ∀ (u : Finset α) (x : u),
        sLeg u (finEquivSetOfNat κ hκ u.card (u.equivFin x)) = fFun x.1 := by
      intro u x
      have hsub : ({x.1} : Finset α) ≤ u := Finset.singleton_subset_iff.2 x.2
      have hw : ((finsetDiagram α ⋙ finInjToBoundedInj κ hκ).map (homOfLE hsub)) ≫
          ι.app u = ι.app {x.1} := s.w (homOfLE hsub)
      have hpt := congrFun
        (congrArg (fun m ↦ (BoundedInj.ofSetHom m : setOfNat κ hκ ({x.1} : Finset α).card → W)) hw)
        (ptOf x.1)
      let y0 := ({x.1} : Finset α).equivFin.symm
        ((finEquivSetOfNat κ hκ ({x.1} : Finset α).card).symm (ptOf x.1))
      have hval : y0.1 = x.1 := Finset.mem_singleton.1 y0.2
      have hsubEq : (⟨y0.1, hsub y0.2⟩ : u) = x := Subtype.ext hval
      change sLeg u (finEquivSetOfNat κ hκ u.card
        ((((finsetDiagram α).map (homOfLE hsub)).down
          ((finEquivSetOfNat κ hκ ({x.1} : Finset α).card).symm (ptOf x.1))))) =
        sLeg {x.1} (ptOf x.1) at hpt
      dsimp only [finsetDiagram] at hpt
      simp only [Function.Embedding.trans_apply,
        Function.Embedding.coeFn_mk] at hpt
      change sLeg u (finEquivSetOfNat κ hκ u.card (u.equivFin ⟨y0.1, hsub y0.2⟩)) =
        sLeg {x.1} (ptOf x.1) at hpt
      rw [hsubEq] at hpt
      exact hpt
    have fInj : Function.Injective fFun := by
      intro x y hxy
      let u : Finset α := {x, y}
      have hx : x ∈ u := by simp [u]
      have hy : y ∈ u := by simp [u]
      have h1 : sLeg u (finEquivSetOfNat κ hκ u.card (u.equivFin ⟨x, hx⟩)) =
          sLeg u (finEquivSetOfNat κ hκ u.card (u.equivFin ⟨y, hy⟩)) := by
        rw [hApp u ⟨x, hx⟩, hApp u ⟨y, hy⟩, hxy]
      have h2 := u.equivFin.injective
        ((finEquivSetOfNat κ hκ u.card).injective ((sLeg u).injective h1))
      exact congrArg Subtype.val h2
    refine ⟨eqv.symm.toEmbedding.trans ⟨fFun, fInj⟩, fun u ↦ BoundedInj.ofSetHom_ext fun y ↦ ?_⟩
    let x : u := u.equivFin.symm ((finEquivSetOfNat κ hκ u.card).symm y)
    have hy : finEquivSetOfNat κ hκ u.card (u.equivFin x) = y := by
      dsimp only [x]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h1 := hApp u x
    rw [hy] at h1
    change fFun (eqv.symm (leg u y)) = sLeg u y
    dsimp only [leg]
    simp only [Function.Embedding.trans_apply, Equiv.symm_apply_apply,
      Function.Embedding.coeFn_mk]
    exact h1.symm
  let descFun : (s : Cocone (finsetDiagram α ⋙ finInjToBoundedInj κ hκ)) → (c.pt ⟶ s.pt) :=
    fun s ↦ match s with
    | ⟨.top, _⟩ => BoundedInj.toTop _
    | ⟨.ofSet W hW, ι⟩ => (descBuild ι).choose
  have hc : IsColimit c :=
    { desc := descFun
      fac := fun s u ↦ by
        rcases s with ⟨pt, ι⟩
        cases pt with
        | top => exact BoundedInj.toTop_unique _ _
        | ofSet W hW => exact (descBuild ι).choose_spec u
      uniq := fun s m hm ↦ by
        rcases s with ⟨pt, ι⟩
        cases pt with
        | top => exact BoundedInj.toTop_unique _ _
        | ofSet W hW =>
          apply BoundedInj.ofSetHom_ext
          intro t
          obtain ⟨x, rfl⟩ := eqv.surjective t
          have hSing : ({x} : Finset α).card = 1 := Finset.card_singleton x
          let pt0 : setOfNat κ hκ ({x} : Finset α).card :=
            finEquivSetOfNat κ hκ ({x} : Finset α).card ⟨0, by rw [hSing]; exact Nat.zero_lt_one⟩
          have hm' : (leg {x} : BoundedInj.ofSet (setOfNat κ hκ ({x} : Finset α).card) _ ⟶
              BoundedInj.ofSet T hT) ≫ m = ι.app {x} := hm {x}
          have hd' : (leg {x} : BoundedInj.ofSet (setOfNat κ hκ ({x} : Finset α).card) _ ⟶
              BoundedInj.ofSet T hT) ≫ descFun ⟨.ofSet W hW, ι⟩ = ι.app {x} :=
            (descBuild ι).choose_spec {x}
          have heq := hm'.trans hd'.symm
          have hpt := congrFun
            (congrArg (fun f ↦ (BoundedInj.ofSetHom f : setOfNat κ hκ ({x} : Finset α).card → W)) heq)
            pt0
          let y0 := ({x} : Finset α).equivFin.symm
            ((finEquivSetOfNat κ hκ ({x} : Finset α).card).symm pt0)
          have hval : y0.1 = x := Finset.mem_singleton.1 y0.2
          change BoundedInj.ofSetHom m (leg {x} pt0) =
            BoundedInj.ofSetHom (descFun ⟨.ofSet W hW, ι⟩) (leg {x} pt0) at hpt
          have hleg : leg {x} pt0 = eqv x := by
            dsimp only [leg]
            simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
            exact congrArg eqv hval
          simpa only [hleg] using hpt }
  exact ⟨T, hT, c, rfl, Cardinal.mk_congr eqv.symm, ⟨hc⟩⟩

/-- Helper for `Part 5`: test whether an object of `A ⋆ B` lies in the left summand. -/
private def joinIsLeft {A B : Type v} [Category A] [Category B] : A ⋆ B → Bool
  | Join.left _ => true
  | Join.right _ => false

/-! ### Part 4: Impossibility of free cocompletion and left adjoint for unbounded filtered classes -/

section Obstruction

open scoped Simplicial

/-- The functor from the homotopy category of `nerve C` to `C`. -/
private def nerveHoFunctor (C : Type v) [SmallCategory C] : (nerve C).HomotopyCategory ⥤ C :=
  SSet.Truncated.HomotopyCategory.lift (fun x ↦ nerveEquiv x)
    (fun e ↦ nerve.homEquiv (SSet.Edge.ofTruncated e))
    (fun x ↦ by simpa using! nerve.homEquiv_id x)
    (fun h ↦ nerve.homEquiv_comp h)

/-- **Core cardinality obstruction.** No `v`-small quasicategory `P` admitting `𝒦'`-indexed
colimits can extend every functor out of `nerve FinInj.{v}` into a `𝒦'`-cocomplete `v`-small
quasicategory up to homotopy, whenever `𝒦'` consists of filtered simplicial sets and contains
`nerve (Finset α)` for all `α : Type v`. -/
theorem not_exists_extension_of_finInj
    {𝒦' : ObjectProperty SSet.{v}} (hFilt : ∀ K, 𝒦' K → IsFiltered K)
    (hFinset : ∀ α : Type v, 𝒦' (nerve (Finset α)))
    (P : SSet.{v}) [P.Quasicategory] (hP : AdmitsColimitsIndexedBy 𝒦' P)
    (j : nerve FinInj.{v} ⟶ P)
    (hExt : ∀ (D : SSet.{v}) [D.Quasicategory], AdmitsColimitsIndexedBy 𝒦' D →
      ∀ f : nerve FinInj.{v} ⟶ D, ∃ g : P ⟶ D,
        PreservesColimitsIndexedBy 𝒦' g ∧ AreHomotopic (j ≫ g) f) : False := by
  let μ : Cardinal.{v} := max Cardinal.aleph0 (Cardinal.mk (P _⦋0⦌))
  let β : Ordinal.{v} := (Order.succ μ).ord
  let I : Type v := β.ToType
  let ordOf : I → Ordinal.{v} := Ordinal.typein (α := β.ToType) (· < ·)
  have hBdd : BddAbove (Set.range fun i : I ↦ Cardinal.aleph (ordOf i)) :=
    Cardinal.bddAbove_of_small
  let bd : Cardinal.{v} := Order.succ (⨆ i : I, Cardinal.aleph (ordOf i))
  have hI_card : Cardinal.mk I = Order.succ μ := by
    have h1 : Cardinal.mk I = β.card := by
      rw [← Ordinal.type_toType β, Ordinal.card_type]
    exact h1.trans (Cardinal.card_ord (Order.succ μ))
  have hI_ne : Nonempty I := by
    rw [← Cardinal.mk_ne_zero_iff, hI_card]
    exact (lt_of_lt_of_le Cardinal.aleph0_pos ((le_max_left _ _).trans (Order.le_succ _))).ne'
  have hbd_ge : Cardinal.aleph0 ≤ bd := by
    obtain ⟨i₀⟩ := hI_ne
    have h1 : Cardinal.aleph0 ≤ Cardinal.aleph (ordOf i₀) := by
      rw [← Cardinal.aleph_zero]
      exact Cardinal.aleph_le_aleph.2 zero_le
    exact h1.trans ((le_ciSup hBdd i₀).trans (Order.le_succ _))
  have hD_adm : AdmitsColimitsIndexedBy 𝒦' (nerve (BoundedInj bd)) :=
    fun K hK d ↦ BoundedInj.admitsColimitsIndexedBy_filtered bd (hFilt K hK) d
  obtain ⟨g, hgPres, hgHom⟩ := hExt (nerve (BoundedInj bd)) hD_adm
    (nerveMap (finInjToBoundedInj bd hbd_ge))
  have hApex : ∀ i : I, ∃ p : P _⦋0⦌,
      ∃ (T : Set bd.out) (hT : HasCardinalLT T bd),
        Cardinal.mk T = Cardinal.aleph (ordOf i) ∧
          Nonempty (nerveEquiv (g.app (op ⦋0⦌) p) ≅ BoundedInj.ofSet T hT) := by
    intro i
    let κ : Cardinal.{v} := Cardinal.aleph (ordOf i)
    have hκ_lt : κ < bd := Order.lt_succ_of_le (le_ciSup hBdd i)
    have hα_lt : HasCardinalLT κ.out bd := by
      simpa only [HasCardinalLT, Cardinal.lift_id, Cardinal.mk_out] using hκ_lt
    obtain ⟨T, hT, c, hc_pt, hc_card, ⟨hc_col⟩⟩ :=
      exists_colimit_finsetDiagram hbd_ge κ.out hα_lt
    obtain ⟨q, hq_base, hq_col⟩ := hP (hFinset κ.out) (nerveMap (finsetDiagram κ.out) ≫ j)
    have hqg_col : IsColimitDiagram (q ≫ g) := hgPres (hFinset κ.out) q hq_col
    have hc_col' : IsColimitDiagram (nerveCoconeDiagram c) :=
      (isColimitDiagram_nerveCoconeDiagram_iff c).2 ⟨hc_col⟩
    have hbase_hom : AreHomotopic
        (simplicialRightConeDiagram.app (nerve (Finset κ.out)) ≫ (q ≫ g))
        (simplicialRightConeDiagram.app (nerve (Finset κ.out)) ≫ nerveCoconeDiagram c) := by
      rw [← Category.assoc, hq_base, Category.assoc]
      have hinl : simplicialRightConeDiagram.app (nerve (Finset κ.out)) ≫ nerveCoconeDiagram c =
          nerveMap (finsetDiagram κ.out ⋙ finInjToBoundedInj bd hbd_ge) :=
        nerveCoconeDiagram_inl c
      rw [hinl]
      have hcomp : nerveMap (finsetDiagram κ.out ⋙ finInjToBoundedInj bd hbd_ge) =
          nerveMap (finsetDiagram κ.out) ≫ nerveMap (finInjToBoundedInj bd hbd_ge) := by
        simpa using (nerveFunctor.map_comp (X := Cat.of (Finset κ.out))
          (Y := Cat.of FinInj.{v}) (Z := Cat.of (BoundedInj bd))
          (finsetDiagram κ.out).toCatHom (finInjToBoundedInj bd hbd_ge).toCatHom)
      rw [hcomp]
      exact hgHom.comp_left (nerveMap (finsetDiagram κ.out))
    obtain ⟨isoHo⟩ := hqg_col.nonempty_apex_iso hc_col' hbase_hom
    have hIso : Nonempty (nerveEquiv (colimitConeApex (q ≫ g)) ≅
        nerveEquiv (colimitConeApex (nerveCoconeDiagram c))) :=
      ⟨(nerveHoFunctor (BoundedInj bd)).mapIso isoHo⟩
    have hApex1 : colimitConeApex (q ≫ g) = g.app (op ⦋0⦌) (colimitConeApex q) := rfl
    have hApex2 : nerveEquiv (colimitConeApex (nerveCoconeDiagram c)) = BoundedInj.ofSet T hT := by
      have h1 : colimitConeApex (nerveCoconeDiagram c) = nerveVertex c.pt := by
        change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ nerveCoconeDiagram c) = _
        rw [nerveCoconeDiagram_inr, Equiv.apply_symm_apply]
        rfl
      rw [h1, hc_pt]
      exact Equiv.apply_symm_apply _ _
    rw [hApex1, hApex2] at hIso
    exact ⟨colimitConeApex q, T, hT, hc_card.trans (Cardinal.mk_out κ), hIso⟩
  choose p T hT hTcard hIso using hApex
  have hp_inj : Function.Injective p := by
    intro i₁ i₂ heq
    have h1 : Nonempty (BoundedInj.ofSet (T i₁) (hT i₁) ≅ BoundedInj.ofSet (T i₂) (hT i₂)) := by
      obtain ⟨e₁⟩ := hIso i₁
      obtain ⟨e₂⟩ := hIso i₂
      rw [heq] at e₁
      exact ⟨e₁.symm ≪≫ e₂⟩
    have hcard : Cardinal.aleph (ordOf i₁) = Cardinal.aleph (ordOf i₂) :=
      (hTcard i₁).symm.trans ((BoundedInj.card_eq_of_iso h1.some).trans (hTcard i₂))
    have hord : ordOf i₁ = ordOf i₂ :=
      le_antisymm (Cardinal.aleph_le_aleph.1 hcard.le) (Cardinal.aleph_le_aleph.1 hcard.ge)
    exact (Ordinal.typein_inj ((· < ·) : β.ToType → β.ToType → Prop)).1 hord
  have hle : Order.succ μ ≤ μ := by
    rw [← hI_card]
    exact (Cardinal.mk_le_of_injective hp_inj).trans (le_max_right _ _)
  exact not_lt_of_ge hle (Order.lt_succ μ)

/-- **Unbounded failure of same-universe free cocompletion.** For any class
`𝒦' : ObjectProperty SSet.{v}` of filtered ∞-categories containing `nerve (Finset α)` for every
`α : Type v` (in particular `𝒦' = IsFiltered`), the countable quasicategory `nerve FinInj.{v}` has
no free `𝒦'`-cocompletion in `SSet.{v}`. -/
theorem not_exists_isFreeCocompletion_finInj
    {𝒦' : ObjectProperty SSet.{v}} (hFilt : ∀ K, 𝒦' K → IsFiltered K)
    (hFinset : ∀ α : Type v, 𝒦' (nerve (Finset α))) :
    ¬ ∃ (P : SSet.{v}) (j : nerve FinInj.{v} ⟶ P),
      IsFreeCocompletion 𝒦' (∅ : DiagramCollection (nerve FinInj.{v})) j := by
  rintro ⟨P, j, hj⟩
  let : P.Quasicategory := hj.quasicategory
  exact not_exists_extension_of_finInj hFilt hFinset P hj.admits j fun D _ hD f ↦
    hj.exists_extension hD (fun _ _ h ↦ False.elim h)

/-- Two vertices of a Hom Kan complex of `catInfinitySimplicial` connected by an edge represent
homotopic functors. -/
private theorem areHomotopic_of_catInfinityHom_edge {C D : SmallQuasicategory.{v}}
    {x y : (C ⟶[SSet.{v + 1}] D) _⦋0⦌} (e : Edge x y) :
    AreHomotopic (catInfinity.homVertexEquiv C D x) (catInfinity.homVertexEquiv C D y) := by
  let : D.1.Quasicategory := D.2
  let : ((ihom C.1).obj D.1).Quasicategory := quasicategory_ihom _ _
  let φ := (catInfinity.homIsoULiftEquivalenceCore C D).hom
  have hv : ∀ t : (C ⟶[SSet.{v + 1}] D) _⦋0⦌,
      (ULift.down (φ.app (op ⦋0⦌) t)).val =
        functionSpaceVertexEquiv C.1 D.1 (catInfinity.homVertexEquiv C D t) := by
    intro t
    have hComp := ConcreteCategory.congr_hom (CC := fun T : Type (v + 1) ↦ T)
      (NatTrans.congr_app (catInfinity.homIsoULiftEquivalenceCore_hom_comp C D) (op ⦋0⦌)) t
    have hInc := catInfinity.homInclusion_app_vertex t
    have hEq := hComp.trans hInc
    have hExp : (simplicialULiftExpComparison.{v, v + 1} C.1 D.1).app (op ⦋0⦌)
        (ULift.up (functionSpaceVertexEquiv C.1 D.1 (catInfinity.homVertexEquiv C D t))) =
        SSet.unitHomEquiv _ (curry' ((SSet.uliftFunctor.{v + 1, v}).map
          (catInfinity.homVertexEquiv C D t))) := by
      rw [simplicialULiftExpComparison_vertex]
      rfl
    have : IsIso (simplicialULiftExpComparison.{v, v + 1} C.1 D.1) :=
      isIso_simplicialULiftExpComparison.{v, v + 1} C.1 D.1
    have hMono : Function.Injective ((simplicialULiftExpComparison.{v, v + 1} C.1 D.1).app (op ⦋0⦌)) :=
      ((CategoryTheory.isIso_iff_bijective _).1 inferInstance).1
    exact ULift.up_injective (hMono (hEq.trans hExp.symm))
  let e' : Edge (φ.app (op ⦋0⦌) x) (φ.app (op ⦋0⦌) y) := e.map φ
  let eDown : Edge (ULift.down (φ.app (op ⦋0⦌) x)).val (ULift.down (φ.app (op ⦋0⦌) y)).val :=
    Edge.mk (ULift.down e'.edge).val
      (congrArg (fun z ↦ (ULift.down z).val) e'.src_eq)
      (congrArg (fun z ↦ (ULift.down z).val) e'.tgt_eq)
  have hIso : IsIso (HomotopyCategory.homMk eDown) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk eDown).1 (ULift.down e'.edge).property
  rw [areHomotopic_iff_nonempty_iso, ← hv x, ← hv y]
  exact ⟨@asIso _ _ _ _ (HomotopyCategory.homMk eDown) hIso⟩

private theorem areHomotopic_of_pi0_eq {C D : SmallQuasicategory.{v}}
    {x y : (C ⟶[SSet.{v + 1}] D) _⦋0⦌} (h : π₀.mk x = π₀.mk y) :
    AreHomotopic (catInfinity.homVertexEquiv C D x) (catInfinity.homVertexEquiv C D y) := by
  let : D.1.Quasicategory := D.2
  let S : Setoid (C.1 ⟶ D.1) :=
    { r := AreHomotopic
      iseqv := ⟨AreHomotopic.refl, AreHomotopic.symm, AreHomotopic.trans⟩ }
  let φ : π₀ (C ⟶[SSet.{v + 1}] D) → Quotient S :=
    π₀.lift (fun v ↦ Quotient.mk S (catInfinity.homVertexEquiv C D v))
      (fun _ _ e ↦ Quotient.sound (areHomotopic_of_catInfinityHom_edge e))
  exact Quotient.exact (congrArg φ h)

/-- **Unbounded counterexample to HTT Corollary 5.3.6.10.** For any class
`𝒦' : ObjectProperty SSet.{v}` of filtered ∞-categories containing `nerve (Finset α)` for every
`α : Type v` (in particular `𝒦' = IsFiltered`), the inclusion
`catInfinityColimitInclusion (bot_le : ⊥ ≤ 𝒦') : catInfinityColimit 𝒦' ⟶ catInfinityColimit ⊥`
admits no quasicategory left adjoint.

Taking `v = u + 1` applies directly to `Ĉat_∞ = largeCatInfinity.{u}` and shows that the cardinal
bound on `𝒦'` in `exists_leftAdjoint_catInfinityColimitInclusion_of_bounded` cannot be dropped. -/
theorem not_exists_leftAdjoint_catInfinityColimitInclusion_of_filtered
    {𝒦' : ObjectProperty SSet.{v}} (hFilt : ∀ K, 𝒦' K → IsFiltered K)
    (hFinset : ∀ α : Type v, 𝒦' (nerve (Finset α))) :
    ¬ ∃ L : CocompletionInclusionAdjoint.catInfinityColimit (⊥ : ObjectProperty SSet.{v}) ⟶
        CocompletionInclusionAdjoint.catInfinityColimit 𝒦',
      IsQuasicategoryLeftAdjoint L
        (CocompletionInclusionAdjoint.catInfinityColimitInclusion (bot_le : ⊥ ≤ 𝒦')) := by
  open CocompletionInclusionAdjoint in
  rintro ⟨L, hL⟩
  let SBot := catInfinityColimitSimplicial (⊥ : ObjectProperty SSet.{v})
  let SK := catInfinityColimitSimplicial 𝒦'
  let ιSimp : SK ⟶ SBot := catInfinityColimitSimplicialInclusion (bot_le : ⊥ ≤ 𝒦')
  let FBot := ForgetEnrichment SSet.{v + 1} SBot
  let FK := ForgetEnrichment SSet.{v + 1} SK
  let : (catInfinityColimit (⊥ : ObjectProperty SSet.{v})).Quasicategory :=
    quasicategory_catInfinityColimit ⊥
  let : (catInfinityColimit 𝒦').Quasicategory := quasicategory_catInfinityColimit 𝒦'
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  let C₀ : SBot :=
    ⟨⟨nerve FinInj.{v}, inferInstance⟩, fun _ h _ ↦ False.elim h⟩
  let xC : (catInfinityColimit (⊥ : ObjectProperty SSet.{v})) _⦋0⦌ :=
    (coherentNerveVertexEquiv SBot).symm C₀
  let P₀ : SK :=
    coherentNerveVertexEquiv SK (L.app (op ⦋0⦌) xC)
  have hLP_vtx : L.app (op ⦋0⦌) xC = (coherentNerveVertexEquiv SK).symm P₀ :=
    (Equiv.symm_apply_apply _ _).symm
  have hVtxEq : ∀ (C : SmallSimplicialCategory.{v + 1}) (c : C),
      (coherentNerveVertexEquiv C).symm c =
        simplicialNerveVertex (ForgetEnrichment.of SSet.{v + 1} c) := by
    intro C c
    apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{v + 1} C)).injective
    rw [simplicialNerveVertex, Equiv.apply_symm_apply]
    change ForgetEnrichment.of SSet.{v + 1}
        (((coherentNerveVertexEquiv C).symm c).obj (SimplicialThickening.mk (ULift.up 0))) =
      ForgetEnrichment.of SSet.{v + 1} c
    rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]
  have hInclObj : ∀ (X : ColimitQuasicategory 𝒦'),
      (SSet.mapHomotopyCategory (catInfinityColimitInclusion (bot_le : ⊥ ≤ 𝒦'))).obj
          (HomotopyCategory.mk ((coherentNerveVertexEquiv SK).symm X)) =
        HomotopyCategory.mk ((coherentNerveVertexEquiv SBot).symm (ιSimp.obj X)) := fun X ↦
    congrArg HomotopyCategory.mk (nerveMap_vertex_of_object ιSimp X)
  let hUnitEq : (SSet.mapHomotopyCategory L).obj (HomotopyCategory.mk xC) =
      HomotopyCategory.mk ((coherentNerveVertexEquiv SK).symm P₀) :=
    congrArg HomotopyCategory.mk hLP_vtx
  let η : HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{v + 1} C₀)) ⟶
      HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{v + 1} (ιSimp.obj P₀))) :=
    eqToHom (congrArg HomotopyCategory.mk (hVtxEq SBot C₀).symm) ≫
      adj.unit.app (HomotopyCategory.mk xC) ≫
      eqToHom ((congrArg (SSet.mapHomotopyCategory _).obj hUnitEq).trans
        ((hInclObj P₀).trans (congrArg HomotopyCategory.mk (hVtxEq SBot (ιSimp.obj P₀)))))
  obtain ⟨uJ, huJ⟩ := homMk_simplicialNerveEdge_surjective
    (ForgetEnrichment.of SSet.{v + 1} C₀) (ForgetEnrichment.of SSet.{v + 1} (ιSimp.obj P₀)) η
  let vJ : (colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 P₀.1 : SSet.{v + 1}) _⦋0⦌ :=
    SSet.unitHomEquiv _ (ForgetEnrichment.homTo SSet.{v + 1} uJ)
  let j : C₀.1.1 ⟶ P₀.1.1 := catInfinity.homVertexEquiv C₀.1 P₀.1 vJ.val
  let : P₀.1.1.Quasicategory := P₀.1.2
  refine not_exists_extension_of_finInj hFilt hFinset P₀.1.1 P₀.2 j fun D _ hD f ↦ ?_
  let D₀ : SK := ⟨⟨D, inferInstance⟩, hD⟩
  let ptF : 𝟙_ SSet.{v + 1} ⟶ (colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 D₀.1 : SSet.{v + 1}) :=
    colimitPreservingPoint f (fun _ h _ ↦ False.elim h)
  let uF : ForgetEnrichment.of SSet.{v + 1} C₀ ⟶ ForgetEnrichment.of SSet.{v + 1} (ιSimp.obj D₀) :=
    ForgetEnrichment.homOf SSet.{v + 1} ptF
  let α : HomotopyCategory.mk xC ⟶
      (SSet.mapHomotopyCategory (catInfinityColimitInclusion (bot_le : ⊥ ≤ 𝒦'))).obj
        (HomotopyCategory.mk ((coherentNerveVertexEquiv SK).symm D₀)) :=
    eqToHom (congrArg HomotopyCategory.mk (hVtxEq SBot C₀)) ≫
      HomotopyCategory.homMk (simplicialNerveEdge uF) ≫
      eqToHom ((hInclObj D₀).trans (congrArg HomotopyCategory.mk (hVtxEq SBot (ιSimp.obj D₀)))).symm
  let β : HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{v + 1} P₀)) ⟶
      HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{v + 1} D₀)) :=
    eqToHom (congrArg HomotopyCategory.mk (hVtxEq SK P₀).symm) ≫
      eqToHom hUnitEq.symm ≫
      (adj.homEquiv (HomotopyCategory.mk xC)
        (HomotopyCategory.mk ((coherentNerveVertexEquiv SK).symm D₀))).symm α ≫
      eqToHom (congrArg HomotopyCategory.mk (hVtxEq SK D₀))
  obtain ⟨uG, huG⟩ := homMk_simplicialNerveEdge_surjective
    (ForgetEnrichment.of SSet.{v + 1} P₀) (ForgetEnrichment.of SSet.{v + 1} D₀) β
  let vG : (colimitPreservingHom 𝒦' P₀.1 D₀.1 : SSet.{v + 1}) _⦋0⦌ :=
    SSet.unitHomEquiv _ (ForgetEnrichment.homTo SSet.{v + 1} uG)
  let g : P₀.1.1 ⟶ D₀.1.1 := catInfinity.homVertexEquiv P₀.1 D₀.1 vG.val
  have hgPres : PreservesColimitsIndexedBy 𝒦' g :=
    (mem_colimitPreservingHom_zero 𝒦' P₀.1 D₀.1 vG.val).1 vG.property
  refine ⟨g, hgPres, ?_⟩
  let uG' : ForgetEnrichment.of SSet.{v + 1} (ιSimp.obj P₀) ⟶
      ForgetEnrichment.of SSet.{v + 1} (ιSimp.obj D₀) :=
    ForgetEnrichment.homOf SSet.{v + 1}
      (ForgetEnrichment.homTo SSet.{v + 1} uG ≫ ιSimp.map P₀ D₀)
  have hInclMap : (SSet.mapHomotopyCategory (catInfinityColimitInclusion (bot_le : ⊥ ≤ 𝒦'))).map
        (eqToHom (congrArg HomotopyCategory.mk (hVtxEq SK P₀)) ≫
          HomotopyCategory.homMk (simplicialNerveEdge uG) ≫
          eqToHom (congrArg HomotopyCategory.mk (hVtxEq SK D₀)).symm) =
      eqToHom ((hInclObj P₀).trans (congrArg HomotopyCategory.mk (hVtxEq SBot (ιSimp.obj P₀)))) ≫
        HomotopyCategory.homMk (simplicialNerveEdge uG') ≫
        eqToHom ((hInclObj D₀).trans (congrArg HomotopyCategory.mk (hVtxEq SBot (ιSimp.obj D₀)))).symm := by
    have hEdgeEq : ((simplicialNerveEdge uG).map ((simplicialNerveFunctor).map ιSimp)).edge =
        (simplicialNerveEdge uG').edge := by
      change (((ordinaryToSimplicialNerve FK).app (op ⦋1⦌) (ComposableArrows.mk₁ uG)).comp
          SSet.{v + 1} ιSimp) =
        (ordinaryToSimplicialNerve FBot).app (op ⦋1⦌) (ComposableArrows.mk₁ uG')
      rw [ordinaryToSimplicialNerve_app, ordinaryToSimplicialNerve_app]
      have ho : ∀ i : SimplicialThickening (ULift.{v + 1} (Fin 2)),
          (((ordinaryChainSimplex (ComposableArrows.mk₁ uG)).comp SSet.{v + 1} ιSimp).obj i : SBot) =
            ((ordinaryChainSimplex (ComposableArrows.mk₁ uG')).obj i : SBot) := by
        rintro ⟨⟨i⟩⟩
        change ιSimp.obj ((ordinaryChainSimplex (ComposableArrows.mk₁ uG)).obj ⟨⟨i⟩⟩) =
          (ordinaryChainSimplex (ComposableArrows.mk₁ uG')).obj ⟨⟨i⟩⟩
        rw [ordinaryChainSimplex_obj, ordinaryChainSimplex_obj]
        fin_cases i <;> rfl
      refine EnrichedFunctor.ext SSet.{v + 1} ho fun i j ↦ ?_
      rcases i with ⟨⟨i⟩⟩
      rcases j with ⟨⟨j⟩⟩
      fin_cases i <;> fin_cases j
      · have h0 : (ordinaryChainSimplex (ComposableArrows.mk₁ uG)).map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ ≫
            ιSimp.map ((ordinaryChainSimplex (ComposableArrows.mk₁ uG)).obj ⟨⟨0⟩⟩)
              ((ordinaryChainSimplex (ComposableArrows.mk₁ uG)).obj ⟨⟨0⟩⟩) =
          (ordinaryChainSimplex (ComposableArrows.mk₁ uG')).map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ := by
          rw [ordinaryChainSimplex_map _ _ _ (by decide), ordinaryChainSimplex_map _ _ _ (by decide)]
          have hId1 : (ComposableArrows.mk₁ uG).map (homOfLE (le_refl (0 : Fin 2))) = 𝟙 _ :=
            ComposableArrows.map'_self _ 0
          have hId2 : (ComposableArrows.mk₁ uG').map (homOfLE (le_refl (0 : Fin 2))) = 𝟙 _ :=
            ComposableArrows.map'_self _ 0
          rw [hId1, hId2, Category.assoc]
          exact congrArg (_ ≫ ·) (ιSimp.map_id P₀)
        exact (Category.comp_id _).trans (h0.trans (Category.id_comp _).symm)
      · have h01 : (ordinaryChainSimplex (ComposableArrows.mk₁ uG)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
            ιSimp.map ((ordinaryChainSimplex (ComposableArrows.mk₁ uG)).obj ⟨⟨0⟩⟩)
              ((ordinaryChainSimplex (ComposableArrows.mk₁ uG)).obj ⟨⟨1⟩⟩) =
          (ordinaryChainSimplex (ComposableArrows.mk₁ uG')).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ := by
          rw [ordinaryChainSimplex_map _ _ _ (by decide), ordinaryChainSimplex_map _ _ _ (by decide)]
          have hM1 : (ComposableArrows.mk₁ uG).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = uG := by
            simp [ComposableArrows.mk₁]
          have hM2 : (ComposableArrows.mk₁ uG').map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = uG' := by
            simp [ComposableArrows.mk₁]
          rw [hM1, hM2, Category.assoc]
          rfl
        exact (Category.comp_id _).trans (h01.trans (Category.id_comp _).symm)
      · exact (simplicialThickening_isInitial_of_lt _ _
          (show ULift.up (0 : Fin 2) < ULift.up 1 by decide)).hom_ext _ _
      · have h1 : (ordinaryChainSimplex (ComposableArrows.mk₁ uG)).map ⟨⟨1⟩⟩ ⟨⟨1⟩⟩ ≫
            ιSimp.map ((ordinaryChainSimplex (ComposableArrows.mk₁ uG)).obj ⟨⟨1⟩⟩)
              ((ordinaryChainSimplex (ComposableArrows.mk₁ uG)).obj ⟨⟨1⟩⟩) =
          (ordinaryChainSimplex (ComposableArrows.mk₁ uG')).map ⟨⟨1⟩⟩ ⟨⟨1⟩⟩ := by
          rw [ordinaryChainSimplex_map _ _ _ (by decide), ordinaryChainSimplex_map _ _ _ (by decide)]
          have hId1 : (ComposableArrows.mk₁ uG).map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 _ :=
            ComposableArrows.map'_self _ 1
          have hId2 : (ComposableArrows.mk₁ uG').map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 _ :=
            ComposableArrows.map'_self _ 1
          rw [hId1, hId2, Category.assoc]
          exact congrArg (_ ≫ ·) (ιSimp.map_id D₀)
        exact (Category.comp_id _).trans (h1.trans (Category.id_comp _).symm)
    have hV1 : ((simplicialNerveFunctor).map ιSimp).app (op ⦋0⦌)
        (simplicialNerveVertex (ForgetEnrichment.of SSet.{v + 1} P₀)) =
        simplicialNerveVertex (ForgetEnrichment.of SSet.{v + 1} (ιSimp.obj P₀)) := by
      rw [← hVtxEq SK P₀, ← hVtxEq SBot (ιSimp.obj P₀)]
      exact nerveMap_vertex_of_object ιSimp P₀
    have hV2 : ((simplicialNerveFunctor).map ιSimp).app (op ⦋0⦌)
        (simplicialNerveVertex (ForgetEnrichment.of SSet.{v + 1} D₀)) =
        simplicialNerveVertex (ForgetEnrichment.of SSet.{v + 1} (ιSimp.obj D₀)) := by
      rw [← hVtxEq SK D₀, ← hVtxEq SBot (ιSimp.obj D₀)]
      exact nerveMap_vertex_of_object ιSimp D₀
    have hHomEq : ∀ {a₁ a₂ b₁ b₂ : (catInfinityColimit (⊥ : ObjectProperty SSet.{v})) _⦋0⦌}
        (e₁ : Edge a₁ a₂) (e₂ : Edge b₁ b₂) (ha : a₁ = b₁) (hb : a₂ = b₂) (he : e₁.edge = e₂.edge),
        HomotopyCategory.homMk e₁ =
          eqToHom (congrArg HomotopyCategory.mk ha) ≫ HomotopyCategory.homMk e₂ ≫
            eqToHom (congrArg HomotopyCategory.mk hb).symm := by
      rintro _ _ _ _ e₁ e₂ rfl rfl he
      rw [Edge.ext he]
      simp
    have hMapEq : ∀ {X Y : (catInfinityColimit 𝒦').HomotopyCategory} (h : X = Y),
        (SSet.mapHomotopyCategory (catInfinityColimitInclusion (bot_le : ⊥ ≤ 𝒦'))).map
            (eqToHom h) =
          eqToHom (congrArg
            (SSet.mapHomotopyCategory (catInfinityColimitInclusion (bot_le : ⊥ ≤ 𝒦'))).obj h) := by
      rintro _ _ rfl; simp
    simp only [Functor.map_comp, hMapEq, SSet.mapHomotopyCategory_map_homMk]
    change eqToHom _ ≫ HomotopyCategory.homMk ((simplicialNerveEdge uG).map ((simplicialNerveFunctor).map ιSimp)) ≫
      eqToHom _ = _
    rw [hHomEq ((simplicialNerveEdge uG).map ((simplicialNerveFunctor).map ιSimp))
      (simplicialNerveEdge uG') hV1 hV2 hEdgeEq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hAdjEq : HomotopyCategory.homMk (simplicialNerveEdge uJ) ≫
      HomotopyCategory.homMk (simplicialNerveEdge uG') =
      HomotopyCategory.homMk (simplicialNerveEdge uF) := by
    have hMapEq : ∀ {X Y : (catInfinityColimit 𝒦').HomotopyCategory} (h : X = Y),
        (SSet.mapHomotopyCategory (catInfinityColimitInclusion (bot_le : ⊥ ≤ 𝒦'))).map
            (eqToHom h) =
          eqToHom (congrArg
            (SSet.mapHomotopyCategory (catInfinityColimitInclusion (bot_le : ⊥ ≤ 𝒦'))).obj h) := by
      rintro _ _ rfl; simp
    have hTri : adj.unit.app (HomotopyCategory.mk xC) ≫
        (SSet.mapHomotopyCategory (catInfinityColimitInclusion (bot_le : ⊥ ≤ 𝒦'))).map
          ((adj.homEquiv (HomotopyCategory.mk xC)
            (HomotopyCategory.mk ((coherentNerveVertexEquiv SK).symm D₀))).symm α) = α := by
      exact (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv _ _).apply_symm_apply α)
    have hBeta : (adj.homEquiv (HomotopyCategory.mk xC)
          (HomotopyCategory.mk ((coherentNerveVertexEquiv SK).symm D₀))).symm α =
        eqToHom hUnitEq ≫
          (eqToHom (congrArg HomotopyCategory.mk (hVtxEq SK P₀)) ≫
            HomotopyCategory.homMk (simplicialNerveEdge uG) ≫
            eqToHom (congrArg HomotopyCategory.mk (hVtxEq SK D₀)).symm) := by
      dsimp only at huG
      rw [huG]
      dsimp only [β]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    rw [hBeta, Functor.map_comp, hMapEq, hInclMap] at hTri
    have h1 := congrArg (fun k ↦
      eqToHom (congrArg HomotopyCategory.mk (hVtxEq SBot C₀).symm) ≫ k ≫
        eqToHom ((hInclObj D₀).trans (congrArg HomotopyCategory.mk (hVtxEq SBot (ιSimp.obj D₀))))) hTri
    dsimp only at huJ
    rw [huJ]
    dsimp only [η, α] at h1 ⊢
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h1
  rw [homMk_simplicialNerveEdge_comp] at hAdjEq
  have hCompEq := (homMk_simplicialNerveEdge_eq_iff (uJ ≫ uG') uF).1 hAdjEq
  have hPi0_sub : π₀.mk ((eHomEquiv SSet.{v + 1} (uJ ≫ uG')).app (op ⦋0⦌) PUnit.unit) =
      π₀.mk ((eHomEquiv SSet.{v + 1} uF).app (op ⦋0⦌) PUnit.unit) := hCompEq
  have hPi0_amb : π₀.mk (((colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 D₀.1).ι).app (op ⦋0⦌)
        ((eHomEquiv SSet.{v + 1} (uJ ≫ uG')).app (op ⦋0⦌) PUnit.unit)) =
      π₀.mk (((colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 D₀.1).ι).app (op ⦋0⦌)
        ((eHomEquiv SSet.{v + 1} uF).app (op ⦋0⦌) PUnit.unit)) :=
    congrArg (SSet.π₀Functor.map (colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 D₀.1).ι) hPi0_sub
  have hCompVtx : catInfinity.homVertexEquiv C₀.1 D₀.1
      (((colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 D₀.1).ι).app (op ⦋0⦌)
        ((eHomEquiv SSet.{v + 1} (uJ ≫ uG')).app (op ⦋0⦌) PUnit.unit)) = j ≫ g := by
    have hPt : ForgetEnrichment.homTo SSet.{v + 1} (uJ ≫ uG') ≫
        (colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 D₀.1).ι =
        catInfinity.homPointEquiv C₀.1 D₀.1 (j ≫ g) := by
      have hJpt : ForgetEnrichment.homTo SSet.{v + 1} uJ ≫
          (colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 P₀.1).ι =
          catInfinity.homPointEquiv C₀.1 P₀.1 j := by
        apply (SSet.unitHomEquiv _).injective
        change vJ.val = (catInfinity.homVertexEquiv C₀.1 P₀.1).symm j
        exact (Equiv.symm_apply_apply _ _).symm
      have hGpt : ForgetEnrichment.homTo SSet.{v + 1} uG' ≫
          (colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) P₀.1 D₀.1).ι =
          catInfinity.homPointEquiv P₀.1 D₀.1 g := by
        apply (SSet.unitHomEquiv _).injective
        have hι : ιSimp.map P₀ D₀ ≫ (colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) P₀.1 D₀.1).ι =
            (colimitPreservingHom 𝒦' P₀.1 D₀.1).ι := by
          dsimp only [ιSimp, catInfinityColimitSimplicialInclusion]
          exact Subcomplex.lift_ι _ _
        change (((ForgetEnrichment.homTo SSet.{v + 1} uG ≫ ιSimp.map P₀ D₀) ≫
            (colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) P₀.1 D₀.1).ι).app (op ⦋0⦌) PUnit.unit) =
          (catInfinity.homVertexEquiv P₀.1 D₀.1).symm g
        rw [Category.assoc, hι]
        change vG.val = (catInfinity.homVertexEquiv P₀.1 D₀.1).symm g
        exact (Equiv.symm_apply_apply _ _).symm
      rw [catInfinity.homPointEquiv_comp, ← hJpt, ← hGpt]
      change ((λ_ _).inv ≫ (ForgetEnrichment.homTo SSet.{v + 1} uJ ⊗ₘ
          ForgetEnrichment.homTo SSet.{v + 1} uG') ≫
          eComp SSet.{v + 1} C₀ (ιSimp.obj P₀) (ιSimp.obj D₀)) ≫
          (colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 D₀.1).ι = _
      rw [Category.assoc, Category.assoc]
      have hCompI : eComp SSet.{v + 1} C₀ (ιSimp.obj P₀) (ιSimp.obj D₀) ≫
          (colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 D₀.1).ι =
          ((colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 P₀.1).ι ⊗ₘ
            (colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) P₀.1 D₀.1).ι) ≫
          eComp SSet.{v + 1} C₀.1 P₀.1 D₀.1 := by
        dsimp only [eComp, SBot, catInfinityColimitSimplicial, colimitQuasicategoryEnrichedCategory]
        exact Subcomplex.lift_ι _ _
      rw [hCompI, tensorHom_comp_tensorHom_assoc]
    have hV : ((colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 D₀.1).ι).app (op ⦋0⦌)
        ((eHomEquiv SSet.{v + 1} (uJ ≫ uG')).app (op ⦋0⦌) PUnit.unit) =
        (catInfinity.homVertexEquiv C₀.1 D₀.1).symm (j ≫ g) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hPt (op ⦋0⦌)) PUnit.unit
    rw [hV, Equiv.apply_symm_apply]
  have hFVtx : catInfinity.homVertexEquiv C₀.1 D₀.1
      (((colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 D₀.1).ι).app (op ⦋0⦌)
        ((eHomEquiv SSet.{v + 1} uF).app (op ⦋0⦌) PUnit.unit)) = f := by
    have hPt : ptF ≫ (colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 D₀.1).ι =
        catInfinity.homPointEquiv C₀.1 D₀.1 f :=
      colimitPreservingPoint_ι (𝒦 := (⊥ : ObjectProperty SSet.{v})) (C := C₀.1) (D := D₀.1)
        f (fun _ h _ ↦ False.elim h)
    have hV : ((colimitPreservingHom (⊥ : ObjectProperty SSet.{v}) C₀.1 D₀.1).ι).app (op ⦋0⦌)
        ((eHomEquiv SSet.{v + 1} uF).app (op ⦋0⦌) PUnit.unit) =
        (catInfinity.homVertexEquiv C₀.1 D₀.1).symm f :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hPt (op ⦋0⦌)) PUnit.unit
    rw [hV, Equiv.apply_symm_apply]
  rw [← hCompVtx, ← hFVtx]
  exact areHomotopic_of_pi0_eq hPi0_amb

/-- Specialization of `not_exists_leftAdjoint_catInfinityColimitInclusion_of_filtered` to
`𝒦' = IsFiltered` (all `v`-small filtered ∞-categories). -/
theorem not_exists_leftAdjoint_catInfinityColimitInclusion_filtered :
    ¬ ∃ L : CocompletionInclusionAdjoint.catInfinityColimit (⊥ : ObjectProperty SSet.{v}) ⟶
        CocompletionInclusionAdjoint.catInfinityColimit (fun K : SSet.{v} ↦ IsFiltered K),
      IsQuasicategoryLeftAdjoint L
        (CocompletionInclusionAdjoint.catInfinityColimitInclusion (bot_le : ⊥ ≤ _)) :=
  not_exists_leftAdjoint_catInfinityColimitInclusion_of_filtered
    (fun _ h ↦ h) isFiltered_nerve_finset

/-! ### Part 5: Freyd's theorem for quasicategories admitting all same-universe coproducts -/

private abbrev PtCat := ULift.{v} (Fin 1)

private def ptCatNerveIso : nerve PtCat.{v} ≅ (Δ[0] : SSet.{v}) :=
  (SSet.stdSimplex.isoNerve.{v} 0).symm

private theorem join_not_isLeft_of_le {α : Type v} {n : ℕ}
    (σ : (nerve (Discrete α ⋆ PtCat.{v})) _⦋n⦌) {i j : Fin (n + 1)} (hij : i ≤ j)
    (hi : joinIsLeft (σ.obj i) = false) : joinIsLeft (σ.obj j) = false := by
  cases h1 : σ.obj i with
  | left _ => simp [h1, joinIsLeft] at hi
  | right b =>
    cases h2 : σ.obj j with
    | left c =>
      have hhom : Join.right b ⟶ Join.left c :=
        eqToHom h1.symm ≫ σ.map (homOfLE hij) ≫ eqToHom h2
      exact False.elim (Join.false_of_right_to_left hhom)
    | right _ => rfl

private theorem join_isLeft_zero {α : Type v} {n : ℕ}
    (σ : (nerve (Discrete α ⋆ PtCat.{v})) _⦋n⦌)
    (hR : ¬ ∀ i : Fin (n + 1), joinIsLeft (σ.obj i) = false) :
    joinIsLeft (σ.obj 0) = true := by
  cases h0 : joinIsLeft (σ.obj 0) with
  | true => rfl
  | false => exact False.elim (hR fun i ↦ join_not_isLeft_of_le σ (Fin.zero_le i) h0)

private def joinLeftVal {α : Type v} (u : Discrete α ⋆ PtCat.{v})
    (hu : joinIsLeft u = true) : α :=
  match u with
  | Join.left a => a.as
  | Join.right _ => False.elim (by simp [joinIsLeft] at hu)

private theorem joinLeftVal_eq_of_hom {α : Type v} {u w : Discrete α ⋆ PtCat.{v}}
    (hu : joinIsLeft u = true) (hw : joinIsLeft w = true) (m : u ⟶ w) :
    joinLeftVal u hu = joinLeftVal w hw := by
  cases u with
  | right _ => exact False.elim (by simp [joinIsLeft] at hu)
  | left a₀ =>
    cases w with
    | right _ => exact False.elim (by simp [joinIsLeft] at hw)
    | left a₁ => exact Discrete.eq_of_hom m.down

private def joinFirstLeft {α : Type v} {n : ℕ}
    (σ : (nerve (Discrete α ⋆ PtCat.{v})) _⦋n⦌)
    (h0 : joinIsLeft (σ.obj 0) = true) : α :=
  joinLeftVal (σ.obj 0) h0

private def joinSwitchMap {α : Type v} {n : ℕ}
    (σ : (nerve (Discrete α ⋆ PtCat.{v})) _⦋n⦌) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i ↦ if joinIsLeft (σ.obj i) = true then 0 else 1
      monotone' := fun i j hij ↦ by
        cases hi : joinIsLeft (σ.obj i) with
        | true => simp [hi]
        | false =>
          have hj := join_not_isLeft_of_le σ hij hi
          simp [hi, hj] }

private def discreteJoinMapApp {D : SSet.{v}} {α : Type v} (x y : D _⦋0⦌)
    (e : α → Edge x y) (n : ℕ) (σ : (nerve (Discrete α ⋆ PtCat.{v})) _⦋n⦌) : D _⦋n⦌ := by
  classical
  exact if ∀ i : Fin (n + 1), joinIsLeft (σ.obj i) = true then
    D.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x
  else if hR : ∀ i : Fin (n + 1), joinIsLeft (σ.obj i) = false then
    D.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op y
  else
    D.map (joinSwitchMap σ).op (e (joinFirstLeft σ (join_isLeft_zero σ hR))).edge

/-- Build a cocone `nerve (Discrete α ⋆ PtCat) ⟶ D` on the constant diagram at `x` with
apex `y` and prescribed leg edges `e : α → Edge x y`. -/
private def discreteJoinMap {D : SSet.{v}} {α : Type v} (x y : D _⦋0⦌)
    (e : α → Edge x y) : nerve (Discrete α ⋆ PtCat.{v}) ⟶ D where
  app d := ↾fun σ ↦ discreteJoinMapApp x y e d.unop.len σ
  naturality d₁ d₂ f := by
    apply ConcreteCategory.hom_ext
    intro σ
    classical
    let n₁ := d₁.unop.len
    let n₂ := d₂.unop.len
    let σ' : (nerve (Discrete α ⋆ PtCat.{v})) _⦋n₂⦌ :=
      (nerve (Discrete α ⋆ PtCat.{v})).map f σ
    have hmapComp : ∀ {a b c : SimplexCategoryᵒᵖ} (g₁ : a ⟶ b) (g₂ : b ⟶ c) (z : D.obj a),
        D.map g₂ (D.map g₁ z) = D.map (g₁ ≫ g₂) z := fun g₁ g₂ z ↦
      (ConcreteCategory.congr_hom (D.map_comp g₁ g₂) z).symm
    have hconst : ∀ (z : D _⦋0⦌),
        D.map f (D.map (SimplexCategory.const ⦋n₁⦌ ⦋0⦌ 0).op z) =
          D.map (SimplexCategory.const ⦋n₂⦌ ⦋0⦌ 0).op z := fun z ↦ by
      rw [hmapComp, ← Quiver.Hom.op_unop f, ← op_comp]
      congr 2
    have hLeft_const : ∀ {a : α} {θ : ⦋n₂⦌ ⟶ ⦋1⦌},
        (∀ i, θ.toOrderHom i = 0) → D.map θ.op (e a).edge =
          D.map (SimplexCategory.const ⦋n₂⦌ ⦋0⦌ 0).op x := by
      intro a θ hθ
      have hfac : θ = SimplexCategory.const ⦋n₂⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext i; simp [hθ i, SimplexCategory.δ]
      rw [hfac, op_comp, ← hmapComp]
      exact congrArg (D.map _) (e a).src_eq
    have hRight_const : ∀ {a : α} {ψ : ⦋n₂⦌ ⟶ ⦋1⦌},
        (∀ i, ψ.toOrderHom i = 1) → D.map ψ.op (e a).edge =
          D.map (SimplexCategory.const ⦋n₂⦌ ⦋0⦌ 0).op y := by
      intro a ψ hψ
      have hfac : ψ = SimplexCategory.const ⦋n₂⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext i; simp [hψ i, SimplexCategory.δ]
      rw [hfac, op_comp, ← hmapComp]
      exact congrArg (D.map _) (e a).tgt_eq
    change discreteJoinMapApp x y e n₂ σ' = D.map f (discreteJoinMapApp x y e n₁ σ)
    symm
    unfold discreteJoinMapApp
    by_cases hL : ∀ i : Fin (n₁ + 1), joinIsLeft (σ.obj i) = true
    · have hL' : ∀ i : Fin (n₂ + 1), joinIsLeft (σ'.obj i) = true := fun i ↦ hL _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hL), ite_eq_left_of_eq_true _ _ (eq_true hL')]
      exact hconst x
    · by_cases hR : ∀ i : Fin (n₁ + 1), joinIsLeft (σ.obj i) = false
      · have hR' : ∀ i : Fin (n₂ + 1), joinIsLeft (σ'.obj i) = false := fun i ↦ hR _
        have hL' : ¬ ∀ i : Fin (n₂ + 1), joinIsLeft (σ'.obj i) = true := by
          intro h
          have h0 := h 0
          rw [hR' 0] at h0
          exact Bool.false_ne_true h0
        rw [ite_eq_right_of_eq_false _ _ (eq_false hL), dite_eq_left_of_eq_true (eq_true hR),
          ite_eq_right_of_eq_false _ _ (eq_false hL'), dite_eq_left_of_eq_true (eq_true hR')]
        exact hconst y
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
        rw [hmapComp, ← Quiver.Hom.op_unop f, ← op_comp]
        by_cases hL' : ∀ i : Fin (n₂ + 1), joinIsLeft (σ'.obj i) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hL')]
          exact hLeft_const fun i ↦ by
            show (if joinIsLeft (σ'.obj i) = true then (0 : Fin 2) else 1) = 0
            rw [ite_eq_left_of_eq_true _ _ (eq_true (hL' i))]
        · by_cases hR' : ∀ i : Fin (n₂ + 1), joinIsLeft (σ'.obj i) = false
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hL'), dite_eq_left_of_eq_true (eq_true hR')]
            exact hRight_const fun i ↦ by
              show (if joinIsLeft (σ'.obj i) = true then (0 : Fin 2) else 1) = 1
              rw [hR' i]; rfl
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hL'),
              dite_eq_right_of_eq_false (eq_false hR')]
            have hSameA : joinFirstLeft σ (join_isLeft_zero σ hR) =
                joinFirstLeft σ' (join_isLeft_zero σ' hR') :=
              joinLeftVal_eq_of_hom (join_isLeft_zero σ hR) (join_isLeft_zero σ' hR')
                (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))
            rw [hSameA]
            congr 2

/-- Convert `discreteJoinMap` into a map `simplicialRightCone (nerve (Discrete α)) ⟶ D`. -/
private def discreteRightCone {D : SSet.{v}} {α : Type v} (x y : D _⦋0⦌)
    (e : α → Edge x y) : simplicialRightCone (nerve (Discrete α)) ⟶ D :=
  simplicialJoinBifunctor.map (𝟙 (nerve (Discrete α)) ×ₘ (ptCatNerveIso.{v}).inv) ≫
    (nerveJoinIso (Discrete α) PtCat.{v}).inv ≫
    discreteJoinMap x y e

private theorem discreteRightCone_base {D : SSet.{v}} {α : Type v} (x y : D _⦋0⦌)
    (e : α → Edge x y) :
    simplicialRightConeDiagram.app (nerve (Discrete α)) ≫ discreteRightCone x y e =
      SSet.const x := by
  have hInl : simplicialJoinInl (nerve (Discrete α)) (Δ[0] : SSet.{v}) ≫
      simplicialJoinBifunctor.map (𝟙 (nerve (Discrete α)) ×ₘ (ptCatNerveIso.{v}).inv) ≫
      (nerveJoinIso (Discrete α) PtCat.{v}).inv =
      nerveMap (Join.inclLeft (Discrete α) PtCat.{v}) := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    exact nerveJoinIso_inl (Discrete α) PtCat.{v}
  change (simplicialJoinInl (nerve (Discrete α)) (Δ[0] : SSet.{v}) ≫
      simplicialJoinBifunctor.map (𝟙 (nerve (Discrete α)) ×ₘ (ptCatNerveIso.{v}).inv) ≫
      (nerveJoinIso (Discrete α) PtCat.{v}).inv) ≫ discreteJoinMap x y e = SSet.const x
  rw [hInl]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro σ
  change discreteJoinMapApp x y e d.unop.len
      ((nerveMap (Join.inclLeft (Discrete α) PtCat.{v})).app d σ) =
    D.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x
  have hAllL : ∀ i : Fin (d.unop.len + 1),
      joinIsLeft (((nerveMap (Join.inclLeft (Discrete α) PtCat.{v})).app d σ).obj i) = true :=
    fun _ ↦ rfl
  rw [discreteJoinMapApp, ite_eq_left_of_eq_true _ _ (eq_true hAllL)]

private theorem discreteRightCone_leg {D : SSet.{v}} {α : Type v} (x y : D _⦋0⦌)
    (e : α → Edge x y) (a : α) :
    (colimitConeLeg (discreteRightCone x y e) (nerveVertex (Discrete.mk a))).edge = (e a).edge := by
  rw [colimitConeLeg_edge]
  let cA : (Δ[0] : SSet.{v}) ⟶ nerve (Discrete α) := SSet.const (nerveVertex (Discrete.mk a))
  have hEdge : (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (cA ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
      simplicialJoinBifunctor.map (𝟙 (nerve (Discrete α)) ×ₘ (ptCatNerveIso.{v}).inv) ≫
      (nerveJoinIso (Discrete α) PtCat.{v}).inv =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (Join.edge (Discrete.mk a) (ULift.up 0))) := by
    have h1 : simplicialJoinBifunctor.map (cA ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
        simplicialJoinBifunctor.map (𝟙 (nerve (Discrete α)) ×ₘ (ptCatNerveIso.{v}).inv) =
        simplicialJoinBifunctor.map (cA ×ₘ (ptCatNerveIso.{v}).inv) := by
      rw [← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), h1]
    have h2 : cA = (ptCatNerveIso.{v}).inv ≫
        nerveMap ((Functor.const PtCat.{v}).obj (Discrete.mk a)) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ
      exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    rw [h2]
    have h3 : simplicialJoinBifunctor.map
          (((ptCatNerveIso.{v}).inv ≫ nerveMap ((Functor.const PtCat.{v}).obj (Discrete.mk a))) ×ₘ
            (ptCatNerveIso.{v}).inv) =
        simplicialJoinBifunctor.map ((ptCatNerveIso.{v}).inv ×ₘ (ptCatNerveIso.{v}).inv) ≫
          simplicialJoinBifunctor.map
            (nerveMap ((Functor.const PtCat.{v}).obj (Discrete.mk a)) ×ₘ 𝟙 (nerve PtCat.{v})) := by
      rw [← Functor.map_comp, prod_comp, Category.comp_id]
    rw [h3, Category.assoc]
    have hnat : simplicialJoinBifunctor.map
          (nerveMap ((Functor.const PtCat.{v}).obj (Discrete.mk a)) ×ₘ 𝟙 (nerve PtCat.{v})) ≫
          (nerveJoinIso (Discrete α) PtCat.{v}).inv =
        (nerveJoinIso PtCat.{v} PtCat.{v}).inv ≫
          nerveMap (Join.mapPair ((Functor.const PtCat.{v}).obj (Discrete.mk a)) (𝟭 PtCat.{v})) := by
      have hid : (𝟙 (nerve PtCat.{v})) = nerveMap (𝟭 PtCat.{v}) :=
        (nerveFunctor.map_id (Cat.of PtCat.{v})).symm
      rw [hid, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (nerveJoinIso_naturality ((Functor.const PtCat.{v}).obj (Discrete.mk a)) (𝟭 PtCat.{v})).symm
    rw [hnat]
    have hThin : ∀ (X Y : PtCat.{v} ⋆ PtCat.{v}), Subsingleton (X ⟶ Y) := by
      intro X Y
      cases X <;> cases Y
      · exact ⟨fun f g ↦ ULift.ext (Subsingleton.elim _ _)⟩
      · infer_instance
      · exact ⟨fun f ↦ False.elim (Join.false_of_right_to_left f)⟩
      · exact ⟨fun f g ↦ ULift.ext (Subsingleton.elim _ _)⟩
    have hPtEdge : (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map ((ptCatNerveIso.{v}).inv ×ₘ (ptCatNerveIso.{v}).inv) ≫
        (nerveJoinIso PtCat.{v} PtCat.{v}).inv =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (Join.edge (ULift.up (0 : Fin 1)) (ULift.up (0 : Fin 1)))) := by
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}) := by
        apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
        congr 1; ext j; fin_cases j; rfl
      have h1' : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}) := by
        apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = _
        congr 1; ext j; fin_cases j; rfl
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      let lhs := SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map ((ptCatNerveIso.{v}).inv ×ₘ (ptCatNerveIso.{v}).inv) ≫
        (nerveJoinIso PtCat.{v} PtCat.{v}).inv)
      have hlhs0 : lhs.obj 0 = Join.left (ULift.up (0 : Fin 1)) := by
        have hv : ((nerve (PtCat.{v} ⋆ PtCat.{v})).δ 1 lhs).obj 0 = lhs.obj 0 := rfl
        rw [← hv]
        dsimp only [lhs]
        have hcomp : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map ((ptCatNerveIso.{v}).inv ×ₘ (ptCatNerveIso.{v}).inv) ≫
            (nerveJoinIso PtCat.{v} PtCat.{v}).inv =
            (ptCatNerveIso.{v}).inv ≫ nerveMap (Join.inclLeft PtCat.{v} PtCat.{v}) := by
          rw [← Category.assoc, h0, ← Category.assoc, simplicialJoinInl_naturality,
            Category.assoc]
          exact congrArg (_ ≫ ·) (nerveJoinIso_inl PtCat.{v} PtCat.{v})
        rw [← stdSimplex.yonedaEquiv_δ_comp, hcomp]
        rfl
      have hlhs1 : lhs.obj 1 = Join.right (ULift.up (0 : Fin 1)) := by
        have hv : ((nerve (PtCat.{v} ⋆ PtCat.{v})).δ 0 lhs).obj 0 = lhs.obj 1 := rfl
        rw [← hv]
        dsimp only [lhs]
        have hcomp : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map ((ptCatNerveIso.{v}).inv ×ₘ (ptCatNerveIso.{v}).inv) ≫
            (nerveJoinIso PtCat.{v} PtCat.{v}).inv =
            (ptCatNerveIso.{v}).inv ≫ nerveMap (Join.inclRight PtCat.{v} PtCat.{v}) := by
          rw [← Category.assoc, h1', ← Category.assoc, simplicialJoinInr_naturality,
            Category.assoc]
          exact congrArg (_ ≫ ·) (nerveJoinIso_inr PtCat.{v} PtCat.{v})
        rw [← stdSimplex.yonedaEquiv_δ_comp, hcomp]
        rfl
      refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
      · fin_cases i
        · exact hlhs0
        · exact hlhs1
      · have := hThin (lhs.obj ⟨i, by omega⟩) (lhs.obj ⟨i + 1, by omega⟩)
        exact Subsingleton.elim _ _
    rw [← Category.assoc, ← Category.assoc, show ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map ((ptCatNerveIso.{v}).inv ×ₘ (ptCatNerveIso.{v}).inv)) ≫
      (nerveJoinIso PtCat.{v} PtCat.{v}).inv =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (Join.edge (ULift.up (0 : Fin 1)) (ULift.up (0 : Fin 1)))) from by
        simpa [Category.assoc] using hPtEdge]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
    · fin_cases i <;> rfl
    · have hi' : i < 1 := hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact Subsingleton.elim (α := Join.left (Discrete.mk a) ⟶ Join.right (ULift.up (0 : Fin 1))) _ _
  change SSet.yonedaEquiv (((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (cA ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
      simplicialJoinBifunctor.map (𝟙 (nerve (Discrete α)) ×ₘ (ptCatNerveIso.{v}).inv) ≫
      (nerveJoinIso (Discrete α) PtCat.{v}).inv) ≫ discreteJoinMap x y e) = (e a).edge
  rw [hEdge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let τ : (nerve (Discrete α ⋆ PtCat.{v})) _⦋1⦌ :=
    ComposableArrows.mk₁ (Join.edge (Discrete.mk a) (ULift.up 0))
  have hnotL : ¬ ∀ i : Fin 2, joinIsLeft (τ.obj i) = true := by
    intro h; have h1 := h 1; simp [τ, joinIsLeft] at h1
  have hnotR : ¬ ∀ i : Fin 2, joinIsLeft (τ.obj i) = false := by
    intro h; have h0 := h 0; simp [τ, joinIsLeft] at h0
  change discreteJoinMapApp x y e 1 τ = (e a).edge
  unfold discreteJoinMapApp
  simp only [hnotL, hnotR, ↓reduceIte, ↓reduceDIte]
  have hid : joinSwitchMap τ = 𝟙 ⦋1⦌ := by
    ext i; fin_cases i <;> rfl
  have ha : joinFirstLeft τ (join_isLeft_zero τ hnotR) = a := rfl
  rw [hid, ha]
  simp

/-- From a 1-simplex in `simplicialUndercategory p` between cones `q` and `r`, extract the apex
morphism `u` factoring `colimitConeLeg q k ≫ u = colimitConeLeg r k` in `D.HomotopyCategory`. -/
private theorem exists_apexEdge_of_undercategoryEdge {K D : SSet.{v}} [D.Quasicategory]
    {p : K ⟶ D} {q r : simplicialRightCone K ⟶ D}
    (hq : simplicialRightConeDiagram.app K ≫ q = p)
    (hr : simplicialRightConeDiagram.app K ≫ r = p)
    (e : Edge ((simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩)
      ((simplicialUndercategoryVertexEquiv p).symm ⟨r, hr⟩)) :
    ∃ u : Edge (colimitConeApex q) (colimitConeApex r),
      ∀ k : K _⦋0⦌,
        HomotopyCategory.homMk ((colimitConeLeg q k).ofEq
          (congrArg (fun m : K ⟶ D ↦ m.app (op ⦋0⦌) k) hq) rfl) ≫
          HomotopyCategory.homMk u =
        HomotopyCategory.homMk ((colimitConeLeg r k).ofEq
          (congrArg (fun m : K ⟶ D ↦ m.app (op ⦋0⦌) k) hr) rfl) := by
  let H : simplicialJoin K (Δ[1] : SSet.{v}) ⟶ D :=
    (simplicialUndercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm e.edge)).val
  have hFace (i : Fin 2) (s : simplicialRightCone K ⟶ D) (hs : simplicialRightConeDiagram.app K ≫ s = p)
      (hface : (simplicialUndercategory p).δ i e.edge =
        (simplicialUndercategoryVertexEquiv p).symm ⟨s, hs⟩) :
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ H = s := by
    have h1 : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv p).symm ⟨s, hs⟩) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hface]
    have h2 : (simplicialUndercategoryHomEquiv p Δ[0] (stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge)).val = s := by
      rw [h1, simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply]
      exact congrArg Subtype.val ((simplicialUndercategoryHomEquiv p Δ[0]).apply_symm_apply ⟨s, hs⟩)
    exact (simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ i)
      (SSet.yonedaEquiv.symm e.edge)).symm.trans h2
  have hH1 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ H = q :=
    hFace 1 q hq e.src_eq
  have hH0 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ H = r :=
    hFace 0 r hr e.tgt_eq
  let uEdge : (Δ[1] : SSet.{v}) ⟶ D := simplicialJoinInr K (Δ[1] : SSet.{v}) ≫ H
  have hu1 : D.δ 1 (SSet.yonedaEquiv uEdge) = colimitConeApex q := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      ← simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (1 : Fin 2)), Category.assoc, hH1]
    rfl
  have hu0 : D.δ 0 (SSet.yonedaEquiv uEdge) = colimitConeApex r := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      ← simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (0 : Fin 2)), Category.assoc, hH0]
    rfl
  let u : Edge (colimitConeApex q) (colimitConeApex r) := Edge.mk (SSet.yonedaEquiv uEdge) hu1 hu0
  refine ⟨u, fun k ↦ ?_⟩
  let σMap : (Δ[2] : SSet.{v}) ⟶ D :=
    (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ H
  let σ : D _⦋2⦌ := SSet.yonedaEquiv σMap
  have hStdMap : ∀ (i : Fin 2),
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ stdSimplex.δ i) ≫
        (simplicialJoinStdIso 0 1).hom =
      (simplicialJoinStdIso 0 0).hom ≫
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i)) := fun i ↦ by
    have hid : (𝟙 (Δ[0] : SSet.{v})) = stdSimplex.map (𝟙 ⦋0⦌) := (stdSimplex.map_id ⦋0⦌).symm
    rw [hid]
    exact simplicialJoinStdIso_naturality (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  have hd2 : D.δ 2 σ = (colimitConeLeg q k).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, colimitConeLeg_edge]
    congr 1
    have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hStdMap 1,
        Iso.inv_hom_id_assoc]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = _
      congr 1
      ext j
      fin_cases j <;> rfl
    rw [← Category.assoc, hδ2, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
    have hfac : ((SSet.const k : (Δ[0] : SSet.{v}) ⟶ K) ×ₘ stdSimplex.δ (1 : Fin 2)) =
        (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      rw [prod_comp, Category.comp_id, Category.id_comp]
    rw [hfac, Functor.map_comp, Category.assoc, hH1]
  have hd1 : D.δ 1 σ = (colimitConeLeg r k).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, colimitConeLeg_edge]
    congr 1
    have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hStdMap 0,
        Iso.inv_hom_id_assoc]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) = _
      congr 1
      ext j
      fin_cases j <;> rfl
    rw [← Category.assoc, hδ1, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
    have hfac : ((SSet.const k : (Δ[0] : SSet.{v}) ⟶ K) ×ₘ stdSimplex.δ (0 : Fin 2)) =
        (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      rw [prod_comp, Category.comp_id, Category.id_comp]
    rw [hfac, Functor.map_comp, Category.assoc, hH0]
  have hd0 : D.δ 0 σ = u.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    congr 1
    have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{v}) (Δ[1] : SSet.{v}) := by
      apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) = _
      congr 1
      ext j
      fin_cases j <;> rfl
    rw [← Category.assoc, hδ0, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk σ hd2 hd0 hd1)

/-- **Freyd's theorem for quasicategories.** If a quasicategory `D : SSet.{v}` admits coproducts
indexed by all `v`-small discrete sets, then its homotopy category `D.HomotopyCategory` is thin
(every Hom-set has at most one element). -/
theorem subsingleton_hom_of_admitsAllCoproducts {D : SSet.{v}} [D.Quasicategory]
    (hD : ∀ α : Type v, ∀ d : nerve (Discrete α) ⟶ D,
      ∃ q : simplicialRightCone (nerve (Discrete α)) ⟶ D,
        simplicialRightConeDiagram.app (nerve (Discrete α)) ≫ q = d ∧ IsColimitDiagram q)
    (X Y : D.HomotopyCategory) : Subsingleton (X ⟶ Y) := by
  induction X using HomotopyCategory.rec with | mk x =>
  induction Y using HomotopyCategory.rec with | mk y =>
  refine ⟨fun f g ↦ ?_⟩
  by_contra hne
  let α : Type v := D _⦋1⦌
  obtain ⟨q, hq_base, hq_col⟩ := hD α (SSet.const x)
  let s : D _⦋0⦌ := colimitConeApex q
  have hInit : IsInitial (simplicialUndercategory (SSet.const x : nerve (Discrete α) ⟶ D))
      ((simplicialUndercategoryVertexEquiv (SSet.const x)).symm ⟨q, hq_base⟩) :=
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa [Equiv.apply_symm_apply] using hq_col)
  have hChooseEdge : ∀ m : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y,
      ∃ e : Edge x y, HomotopyCategory.homMk e = m := fun m ↦
    exists_edge_of_homotopyCategory_hom m
  have hconst0 : ∀ k : (nerve (Discrete α)) _⦋0⦌,
      (SSet.const x : nerve (Discrete α) ⟶ D).app (op ⦋0⦌) k = x := fun k ↦ by
    have h1 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
      ext i
      fin_cases i
      rfl
    change D.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
    rw [h1, op_id]
    exact ConcreteCategory.congr_hom (D.map_id (op ⦋0⦌)) x
  have hOfEq : ∀ {a b c : D _⦋0⦌} (e₁ : Edge a b) (e₂ : Edge b c) (e₃ : Edge a c)
      {a' c' : D _⦋0⦌} (ha : a = a') (hc : c = c'),
      HomotopyCategory.homMk e₁ ≫ HomotopyCategory.homMk e₂ = HomotopyCategory.homMk e₃ →
      HomotopyCategory.homMk (e₁.ofEq ha rfl) ≫ HomotopyCategory.homMk (e₂.ofEq rfl hc) =
        HomotopyCategory.homMk (e₃.ofEq ha hc) := by
    rintro _ _ _ _ _ _ _ _ rfl rfl h; exact h
  have hLift : ∀ φ : α → (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y),
      ∃ u : HomotopyCategory.mk s ⟶ HomotopyCategory.mk y,
        ∀ a : α,
          HomotopyCategory.homMk ((colimitConeLeg q (nerveVertex (Discrete.mk a))).ofEq
            ((congrArg (fun m : nerve (Discrete α) ⟶ D ↦ m.app (op ⦋0⦌) (nerveVertex (Discrete.mk a))) hq_base).trans
              (hconst0 _)) rfl) ≫ u = φ a := by
    intro φ
    let eφ : α → Edge x y := fun a ↦ (hChooseEdge (φ a)).choose
    have heφ : ∀ a, HomotopyCategory.homMk (eφ a) = φ a := fun a ↦ (hChooseEdge (φ a)).choose_spec
    let r := discreteRightCone x y eφ
    have hr_base : simplicialRightConeDiagram.app (nerve (Discrete α)) ≫ r = SSet.const x :=
      discreteRightCone_base x y eφ
    obtain ⟨ed, h1, h0⟩ := hInit.exists_hom
      ((simplicialUndercategoryVertexEquiv (SSet.const x)).symm ⟨r, hr_base⟩)
    obtain ⟨u, hu⟩ := exists_apexEdge_of_undercategoryEdge hq_base hr_base (Edge.mk ed h1 h0)
    have hrApex : colimitConeApex r = y := by
      have hInr : simplicialJoinInr (nerve (Discrete α)) (Δ[0] : SSet.{v}) ≫
          simplicialJoinBifunctor.map (𝟙 (nerve (Discrete α)) ×ₘ (ptCatNerveIso.{v}).inv) ≫
          (nerveJoinIso (Discrete α) PtCat.{v}).inv =
          (ptCatNerveIso.{v}).inv ≫ nerveMap (Join.inclRight (Discrete α) PtCat.{v}) := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
        exact congrArg (_ ≫ ·) (nerveJoinIso_inr (Discrete α) PtCat.{v})
      have h_inr : simplicialJoinInr (nerve (Discrete α)) (Δ[0] : SSet.{v}) ≫ r =
          SSet.const y := by
        change (simplicialJoinInr (nerve (Discrete α)) (Δ[0] : SSet.{v}) ≫
            simplicialJoinBifunctor.map (𝟙 (nerve (Discrete α)) ×ₘ (ptCatNerveIso.{v}).inv) ≫
            (nerveJoinIso (Discrete α) PtCat.{v}).inv) ≫ discreteJoinMap x y eφ = SSet.const y
        rw [hInr]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ
        have hAllR : ∀ i : Fin (d.unop.len + 1),
            joinIsLeft ((((ptCatNerveIso.{v}).inv ≫
              nerveMap (Join.inclRight (Discrete α) PtCat.{v})).app d σ).obj i) = false :=
          fun _ ↦ rfl
        have hNotL : ¬ ∀ i : Fin (d.unop.len + 1),
            joinIsLeft ((((ptCatNerveIso.{v}).inv ≫
              nerveMap (Join.inclRight (Discrete α) PtCat.{v})).app d σ).obj i) = true := by
          intro h; have h0 := h 0; rw [hAllR 0] at h0; exact Bool.false_ne_true h0
        change discreteJoinMapApp x y eφ d.unop.len
            (((ptCatNerveIso.{v}).inv ≫
              nerveMap (Join.inclRight (Discrete α) PtCat.{v})).app d σ) =
          D.map (SimplexCategory.const d.unop ⦋0⦌ 0).op y
        rw [discreteJoinMapApp, ite_eq_right_of_eq_false _ _ (eq_false hNotL),
          dite_eq_left_of_eq_true (eq_true hAllR)]
      change SSet.yonedaEquiv (simplicialJoinInr (nerve (Discrete α)) (Δ[0] : SSet.{v}) ≫ r) = y
      rw [h_inr, SSet.yonedaEquiv_const]
    refine ⟨HomotopyCategory.homMk (u.ofEq rfl hrApex), fun a ↦ ?_⟩
    have hLegEq : HomotopyCategory.homMk
        ((colimitConeLeg r (nerveVertex (Discrete.mk a))).ofEq
          ((congrArg (fun m : nerve (Discrete α) ⟶ D ↦ m.app (op ⦋0⦌) (nerveVertex (Discrete.mk a))) hr_base).trans
            (hconst0 _)) hrApex) = φ a := by
      rw [← heφ a]
      congr 1
      apply Edge.ext
      exact discreteRightCone_leg x y eφ a
    exact (hOfEq _ u _ (hconst0 (nerveVertex (Discrete.mk a))) hrApex
      (hu (nerveVertex (Discrete.mk a)))).trans hLegEq
  choose u hu using hLift
  have hu_inj : Function.Injective u := by
    intro φ₁ φ₂ h12
    funext a
    rw [← hu φ₁ a, ← hu φ₂ a, h12]
  have h1 : (2 : Cardinal.{v}) ^ Cardinal.mk α ≤
      Cardinal.mk (α → (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)) := by
    let emb : (α → Bool) → (α → (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)) :=
      fun b a ↦ if b a then f else g
    have hemb : Function.Injective emb := by
      intro b₁ b₂ hb
      funext a
      have ha := congrFun hb a
      cases h1 : b₁ a <;> cases h2 : b₂ a
      · rfl
      · exact absurd (by simpa [emb, h1, h2] using ha) (Ne.symm hne)
      · exact absurd (by simpa [emb, h1, h2] using ha) hne
      · rfl
    simpa [Cardinal.mk_pi, Cardinal.prod_const] using Cardinal.mk_le_of_injective hemb
  have h2 : Cardinal.mk (HomotopyCategory.mk s ⟶ HomotopyCategory.mk y) ≤ Cardinal.mk α := by
    let rep : (HomotopyCategory.mk s ⟶ HomotopyCategory.mk y) → α :=
      fun m ↦ (exists_edge_of_homotopyCategory_hom m).choose.edge
    have hrep : Function.Injective rep := by
      intro m₁ m₂ hm
      have h1 := (exists_edge_of_homotopyCategory_hom m₁).choose_spec
      have h2 := (exists_edge_of_homotopyCategory_hom m₂).choose_spec
      rw [← h1, ← h2]
      congr 1
      exact Edge.ext hm
    exact Cardinal.mk_le_of_injective hrep
  have h3 : (2 : Cardinal.{v}) ^ Cardinal.mk α ≤ Cardinal.mk α :=
    h1.trans ((Cardinal.mk_le_of_injective hu_inj).trans h2)
  exact not_lt_of_ge h3 (Cardinal.cantor (Cardinal.mk α))

/-- Specialization of `subsingleton_hom_of_admitsAllCoproducts` to `AdmitsColimitsIndexedBy ⊤ D`. -/
theorem subsingleton_hom_of_admitsAllColimits {D : SSet.{v}} [D.Quasicategory]
    (hD : AdmitsColimitsIndexedBy (⊤ : ObjectProperty SSet.{v}) D)
    (X Y : D.HomotopyCategory) : Subsingleton (X ⟶ Y) :=
  subsingleton_hom_of_admitsAllCoproducts
    (fun _α d ↦ hD (show (⊤ : ObjectProperty SSet.{v}) _ from trivial) d) X Y

end Obstruction

end

end HigherToposTheory.UnboundedCocompletionObstruction
