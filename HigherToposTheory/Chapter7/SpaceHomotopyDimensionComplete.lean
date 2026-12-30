module

public import HigherToposTheory.Chapter1.RealizedCWComplexes
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter6.RealizationSmallFibers
public import HigherToposTheory.Chapter7.SliceHomotopyDimensionCW
public import LeanFormalizations.Quasicategories.ComponentSubcomplex

import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter7.SpacesConnectivity
import Mathlib.Topology.Category.TopCat.Limits.Products

/-!
# Homotopy dimension of slices of spaces: condition (3), components, and low dimensions

Continuation of `HigherToposTheory.Chapter7.SliceHomotopyDimensionCW` toward
[HTT Example 7.2.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=736) (April 9, 2017,
printed p. 718).

## Main results

* `IsHomotopyEquivToCWComplex`: condition (3) of HTT Example 7.2.1.4, that `Z` is homotopy
  equivalent to a Mathlib `TopCat.CWComplex` whose cells all have dimension at most `n`, together
  with `(3) ⇒ (2)` (`IsHomotopyEquivToCWComplex.isHomotopyRetractOfCWComplex`) and `(3) ⇒ (1)`
  (`hasHomotopyDimensionLE_slice_spaces_of_isHomotopyEquivToCWComplex`).
* **Connected-component decomposition and reduction for all `n : WithBot ℕ`**:
  - `componentSubcomplexCoproductIso`: every simplicial set `X` is the coproduct of its
    connected-component subcomplexes `componentSubcomplex (· = c)`.
  - `realizationComponentCoproductIso` and `pathConnectedSpace_toTop_componentSubcomplex`:
    `|X| ≅ ∐_{c : π₀ X} |X_c|` with each component realization path-connected.
  - `cwComplexCoproduct`: an arbitrary coproduct of `TopCat.CWComplex` spaces is a
    `TopCat.CWComplex` with the same dimension bound.
  - `isHomotopyRetractOfCWComplex_toTop_iff_forall_component`,
    `isHomotopyEquivToCWComplex_toTop_of_forall_component`, and
    `hasHomotopyDimensionLE_slice_spaces_iff_forall_component`: conditions (1) and (2) hold for
    `X` if and only if they hold on every connected component, and condition (3) glues over
    connected components.
* **Complete `(1) ⇔ (2) ⇔ (3)` for `n = -1` and `n = 0`** (for arbitrary, possibly disconnected,
  Kan complexes):
  - `isHomotopyRetractOfCWComplex_bot_iff_isHomotopyEquivToCWComplex` and
    `hasHomotopyDimensionLE_slice_spaces_bot_iff_isHomotopyEquivToCWComplex` (`n = -1`).
  - `isHomotopyRetractOfCWComplex_zero_iff_forall_contractible`,
    `isHomotopyRetractOfCWComplex_zero_iff_isHomotopyEquivToCWComplex`,
    `hasHomotopyDimensionLE_slice_spaces_zero_iff_isHomotopyEquivToCWComplex`, and
    `hasHomotopyDimensionLE_slice_spaces_zero_iff_homotopyEquiv_discrete` (`n = 0`).
* **Public skeleton-retraction receiver for all `n : ℕ`**:
  - `exists_skeleton_retraction_of_hasHomotopyDimensionLE` and
    `exists_skeleton_retraction_of_isHomotopyRetractOfCWComplex`: extract the canonical homotopy
    retraction `|X| ⟶ |X.skeleton (n + 1)| ⟶ |X|` for use in the remaining `n = 1` and
    Wall `n ≥ 3` steps.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories (componentSubcomplex mem_componentSubcomplex_obj_zero
  mem_componentSubcomplex_iff componentSubcomplexComponentsEquiv
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Condition (3): homotopy equivalence to a CW complex of bounded dimension -/

/-- Condition (3) of HTT Example 7.2.1.4: `Z` is homotopy equivalent to a Mathlib CW complex all
of whose cells have dimension at most `n`. -/
@[expose] def IsHomotopyEquivToCWComplex (Z : TopCat.{u}) (n : WithBot ℕ) : Prop :=
  ∃ (K : TopCat.{u}) (c : TopCat.CWComplex K),
    (∀ e : c.Cells, ((e.j : ℕ) : WithBot ℕ) ≤ n) ∧
      Nonempty (ContinuousMap.HomotopyEquiv Z K)

/-- Condition (3) implies condition (2) for every `n ≥ -1`. -/
theorem IsHomotopyEquivToCWComplex.isHomotopyRetractOfCWComplex {Z : TopCat.{u}} {n : WithBot ℕ}
    (h : IsHomotopyEquivToCWComplex Z n) : IsHomotopyRetractOfCWComplex Z n := by
  obtain ⟨K, c, hc, ⟨e⟩⟩ := h
  exact .of_homotopyEquiv c hc e

/-- Condition (3) is invariant under homotopy equivalence. -/
theorem IsHomotopyEquivToCWComplex.congr {Z Z' : TopCat.{u}} {n : WithBot ℕ}
    (h : IsHomotopyEquivToCWComplex Z n) (e : ContinuousMap.HomotopyEquiv Z Z') :
    IsHomotopyEquivToCWComplex Z' n := by
  obtain ⟨K, c, hc, ⟨e'⟩⟩ := h
  exact ⟨K, c, hc, ⟨e.symm.trans e'⟩⟩

/-- Condition (3) implies condition (1) of HTT Example 7.2.1.4 for every `n ≥ -1`. -/
theorem hasHomotopyDimensionLE_slice_spaces_of_isHomotopyEquivToCWComplex (X : KanCat.{u})
    {n : WithBot ℕ} (h : IsHomotopyEquivToCWComplex (toTop.obj X.obj) n) :
    HasHomotopyDimensionLE
        (simplicialOvercategory (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        (overcategoryVertex (Edge.id (spaces.ofKan X))) n :=
  (hasHomotopyDimensionLE_slice_spaces_iff X n).2 h.isHomotopyRetractOfCWComplex

/-! ### Simplicial and topological connected-component decompositions -/

/-- The cofan presenting a simplicial set as the coproduct of its connected-component
subcomplexes. -/
@[expose] def componentSubcomplexCofan (X : SSet.{u}) :
    Cofan (fun c : π₀ X ↦ (componentSubcomplex (· = c) : SSet.{u})) :=
  Cofan.mk X (fun c ↦ (componentSubcomplex (· = c)).ι)

/-- Every simplicial set is the coproduct of its connected-component subcomplexes. -/
def isColimit_componentSubcomplexCofan (X : SSet.{u}) :
    IsColimit (componentSubcomplexCofan X) where
  desc s :=
    { app := fun d ↦ TypeCat.ofHom fun σ ↦
        let c : π₀ X := π₀.mk (X.map (⦋0⦌.const d.unop 0).op σ)
        have hσ : σ ∈ (componentSubcomplex (· = c)).obj d :=
          (mem_componentSubcomplex_iff (· = c) σ (⦋0⦌.const d.unop 0)).2 rfl
        (s.ι.app ⟨c⟩).app d ⟨σ, hσ⟩
      naturality := fun {d e} f ↦ by
        ext σ
        let c₁ : π₀ X := π₀.mk (X.map (⦋0⦌.const d.unop 0).op σ)
        let c₂ : π₀ X := π₀.mk (X.map (⦋0⦌.const e.unop 0).op (X.map f σ))
        have hσ₁ : σ ∈ (componentSubcomplex (· = c₁)).obj d :=
          (mem_componentSubcomplex_iff (· = c₁) σ (⦋0⦌.const d.unop 0)).2 rfl
        have hσ₁f : X.map f σ ∈ (componentSubcomplex (· = c₁)).obj e :=
          (componentSubcomplex (· = c₁)).map f hσ₁
        have hc : c₂ = c₁ :=
          (mem_componentSubcomplex_iff (· = c₁) (X.map f σ) (⦋0⦌.const e.unop 0)).1 hσ₁f
        have hnat := ConcreteCategory.congr_hom ((s.ι.app ⟨c₁⟩).naturality f) ⟨σ, hσ₁⟩
        change (s.ι.app ⟨c₁⟩).app e ⟨X.map f σ, hσ₁f⟩ =
          s.pt.map f ((s.ι.app ⟨c₁⟩).app d ⟨σ, hσ₁⟩) at hnat
        have hcast : ∀ {c' : π₀ X} (hσ' : X.map f σ ∈ (componentSubcomplex (· = c')).obj e),
            c' = c₁ → (s.ι.app ⟨c'⟩).app e ⟨X.map f σ, hσ'⟩ =
              (s.ι.app ⟨c₁⟩).app e ⟨X.map f σ, hσ₁f⟩ := by
          intro c' hσ' hcc
          subst hcc
          rfl
        exact (hcast _ hc).trans hnat }
  fac s := by
    rintro ⟨c⟩
    ext d ⟨σ, hσ⟩
    have hc : π₀.mk (X.map (⦋0⦌.const d.unop 0).op σ) = c :=
      (mem_componentSubcomplex_iff (· = c) σ (⦋0⦌.const d.unop 0)).1 hσ
    change (s.ι.app ⟨π₀.mk (X.map (⦋0⦌.const d.unop 0).op σ)⟩).app d ⟨σ, _⟩ =
      (s.ι.app ⟨c⟩).app d ⟨σ, hσ⟩
    cases hc
    rfl
  uniq s m hm := by
    ext d σ
    let c : π₀ X := π₀.mk (X.map (⦋0⦌.const d.unop 0).op σ)
    have hσ : σ ∈ (componentSubcomplex (· = c)).obj d :=
      (mem_componentSubcomplex_iff (· = c) σ (⦋0⦌.const d.unop 0)).2 rfl
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hm ⟨c⟩) d) ⟨σ, hσ⟩
    exact h

/-- Canonical isomorphism `∐_{c : π₀ X} X_c ≅ X` for any simplicial set `X`. -/
def componentSubcomplexCoproductIso (X : SSet.{u}) :
    (∐ fun c : π₀ X ↦ (componentSubcomplex (· = c) : SSet.{u})) ≅ X :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (isColimit_componentSubcomplexCofan X)

@[simp]
theorem sigma_ι_componentSubcomplexCoproductIso_hom (X : SSet.{u}) (c : π₀ X) :
    Limits.Sigma.ι (fun c : π₀ X ↦ (componentSubcomplex (· = c) : SSet.{u})) c ≫
      (componentSubcomplexCoproductIso X).hom = (componentSubcomplex (· = c)).ι :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (isColimit_componentSubcomplexCofan X) ⟨c⟩

/-- Canonical homeomorphism `∐_{c : π₀ X} |X_c| ≅ |X|` for any simplicial set `X`. -/
def realizationComponentCoproductIso (X : SSet.{u}) :
    (∐ fun c : π₀ X ↦ toTop.obj (componentSubcomplex (· = c) : SSet.{u})) ≅ toTop.obj X :=
  (PreservesCoproduct.iso toTop _).symm ≪≫ toTop.mapIso (componentSubcomplexCoproductIso X)

@[simp]
theorem sigma_ι_realizationComponentCoproductIso_hom (X : SSet.{u}) (c : π₀ X) :
    Limits.Sigma.ι (fun c : π₀ X ↦ toTop.obj (componentSubcomplex (· = c) : SSet.{u})) c ≫
      (realizationComponentCoproductIso X).hom =
      toTop.map (componentSubcomplex (· = c)).ι := by
  rw [realizationComponentCoproductIso, Iso.trans_hom, ← Category.assoc]
  have h : Limits.Sigma.ι (fun c : π₀ X ↦ toTop.obj (componentSubcomplex (· = c) : SSet.{u})) c ≫
      (PreservesCoproduct.iso toTop
        (fun c : π₀ X ↦ (componentSubcomplex (· = c) : SSet.{u}))).inv =
      toTop.map (Limits.Sigma.ι (fun c : π₀ X ↦ (componentSubcomplex (· = c) : SSet.{u})) c) :=
    Limits.ι_comp_sigmaComparison toTop
      (fun c : π₀ X ↦ (componentSubcomplex (· = c) : SSet.{u})) c
  change (Limits.Sigma.ι _ c ≫ (PreservesCoproduct.iso toTop _).inv) ≫
    toTop.map (componentSubcomplexCoproductIso X).hom = _
  rw [h, ← Functor.map_comp, sigma_ι_componentSubcomplexCoproductIso_hom]

/-- The geometric realization of every single connected-component subcomplex is path-connected. -/
theorem pathConnectedSpace_toTop_componentSubcomplex (X : SSet.{u}) (c : π₀ X) :
    PathConnectedSpace (toTop.obj (componentSubcomplex (· = c) : SSet.{u})) := by
  let Y : SSet.{u} := componentSubcomplex (· = c)
  have hSubPi0 : Subsingleton (π₀ Y) :=
    (componentSubcomplexComponentsEquiv (X := X) (· = c)).injective.subsingleton
  have hSub : Subsingleton (ZerothHomotopy |Y|) :=
    (realizationComponentEquiv Y).symm.injective.subsingleton
  obtain ⟨v, hv⟩ := π₀.mk_surjective c
  have hvY : v ∈ (componentSubcomplex (· = c)).obj (op ⦋0⦌) :=
    (mem_componentSubcomplex_obj_zero (· = c) v).2 hv
  let x₀ : toTop.obj Y := realizedVertex (X := Y) ⟨v, hvY⟩
  refine ⟨⟨x₀⟩, fun x y ↦ ?_⟩
  exact Quotient.exact (Subsingleton.elim (ZerothHomotopy.mk x) (ZerothHomotopy.mk y))

/-! ### Coproducts of homotopies and CW complexes -/

/-- The canonical homeomorphism between the categorical coproduct in `TopCat` and the sigma type. -/
private def topCatCoproductHomeo {α : Type u} (X : α → TopCat.{u}) :
    (∐ X : TopCat.{u}) ≃ₜ (Σ i : α, X i) :=
  TopCat.homeoOfIso
    (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (TopCat.sigmaCofanIsColimit X))

private theorem topCatCoproductHomeo_symm_mk {α : Type u} (X : α → TopCat.{u}) (i : α) (x : X i) :
    (topCatCoproductHomeo X).symm ⟨i, x⟩ = Limits.Sigma.ι X i x := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom (TopCat.sigmaCofanIsColimit X)
    (colimit.isColimit _) ⟨i⟩
  exact ConcreteCategory.congr_hom h x

/-- Continuity of a fiberwise map out of `T × (Σ i, X i)`. -/
private theorem continuous_prod_sigma {T : Type*} [TopologicalSpace T] {α : Type u}
    {X Y : α → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (F : ∀ i : α, C(T × X i, Y i)) :
    Continuous (fun p : T × (Σ i : α, X i) ↦ (⟨p.2.1, F p.2.1 (p.1, p.2.2)⟩ : Σ i : α, Y i)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, ⟨i, x⟩⟩
  have hEmb : Topology.IsOpenEmbedding (Prod.map (id : T → T) (Sigma.mk i : X i → Σ j, X j)) :=
    Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.sigmaMk
  have hCont : Continuous
      ((fun p : T × (Σ j : α, X j) ↦ (⟨p.2.1, F p.2.1 (p.1, p.2.2)⟩ : Σ j : α, Y j)) ∘
        Prod.map (id : T → T) (Sigma.mk i)) :=
    continuous_sigmaMk.comp (F i).continuous
  exact hEmb.continuousAt_iff.1 (hCont.continuousAt (x := (t, x)))

/-- Fiberwise homotopies assemble into a homotopy on the categorical coproduct in `TopCat`. -/
theorem sigmaMap_homotopic {α : Type u} {X Y : α → TopCat.{u}} {f g : ∀ i, X i ⟶ Y i}
    (H : ∀ i, (f i).hom.Homotopic (g i).hom) :
    (Limits.Sigma.map f).hom.Homotopic (Limits.Sigma.map g).hom := by
  let eX := topCatCoproductHomeo X
  let eY := topCatCoproductHomeo Y
  let h : ∀ i, ContinuousMap.Homotopy (f i).hom (g i).hom := fun i ↦ Classical.choice (H i)
  let Φ : C(unitInterval × (Σ i, X i), Σ i, Y i) :=
    ⟨fun p ↦ ⟨p.2.1, h p.2.1 (p.1, p.2.2)⟩,
      continuous_prod_sigma (fun i ↦ (h i).toContinuousMap)⟩
  refine ⟨{
    toFun := fun p ↦ eY.symm (Φ (p.1, eX p.2))
    continuous_toFun := eY.symm.continuous.comp
      (Φ.continuous.comp (continuous_fst.prodMk (eX.continuous.comp continuous_snd)))
    map_zero_left := fun x ↦ by
      obtain ⟨⟨i, a⟩, rfl⟩ := eX.symm.surjective x
      dsimp only [Φ]
      rw [eX.apply_symm_apply]
      change eY.symm ⟨i, (h i) (0, a)⟩ = (Limits.Sigma.map f) (eX.symm ⟨i, a⟩)
      rw [ContinuousMap.Homotopy.apply_zero, topCatCoproductHomeo_symm_mk,
        topCatCoproductHomeo_symm_mk]
      exact (ConcreteCategory.congr_hom (Limits.Sigma.ι_map f i) a).symm
    map_one_left := fun x ↦ by
      obtain ⟨⟨i, a⟩, rfl⟩ := eX.symm.surjective x
      dsimp only [Φ]
      rw [eX.apply_symm_apply]
      change eY.symm ⟨i, (h i) (1, a)⟩ = (Limits.Sigma.map g) (eX.symm ⟨i, a⟩)
      rw [ContinuousMap.Homotopy.apply_one, topCatCoproductHomeo_symm_mk,
        topCatCoproductHomeo_symm_mk]
      exact (ConcreteCategory.congr_hom (Limits.Sigma.ι_map g i) a).symm }⟩

/-- Componentwise homotopy equivalences assemble into a homotopy equivalence of coproducts. -/
def sigmaHomotopyEquiv {α : Type u} {X Y : α → TopCat.{u}}
    (e : ∀ i, ContinuousMap.HomotopyEquiv (X i) (Y i)) :
    ContinuousMap.HomotopyEquiv (∐ X : TopCat.{u}) (∐ Y : TopCat.{u}) where
  toFun := (Limits.Sigma.map (fun i ↦ TopCat.ofHom (e i).toFun)).hom
  invFun := (Limits.Sigma.map (fun i ↦ TopCat.ofHom (e i).invFun)).hom
  left_inv := by
    have hcomp : (Limits.Sigma.map (fun i ↦ TopCat.ofHom (e i).invFun)).hom.comp
        (Limits.Sigma.map (fun i ↦ TopCat.ofHom (e i).toFun)).hom =
        (Limits.Sigma.map (fun i ↦ TopCat.ofHom (e i).toFun ≫ TopCat.ofHom (e i).invFun)).hom := by
      change (Limits.Sigma.map (fun i ↦ TopCat.ofHom (e i).toFun) ≫
        Limits.Sigma.map (fun i ↦ TopCat.ofHom (e i).invFun)).hom = _
      rw [Limits.Sigma.map_comp_map]
    rw [hcomp]
    have hid : ContinuousMap.id (∐ X : TopCat.{u}) =
        (Limits.Sigma.map (fun i ↦ 𝟙 (X i))).hom := by
      ext x
      obtain ⟨⟨i, a⟩, rfl⟩ := (topCatCoproductHomeo X).symm.surjective x
      rw [topCatCoproductHomeo_symm_mk]
      exact (ConcreteCategory.congr_hom (Limits.Sigma.ι_map (fun i ↦ 𝟙 (X i)) i) a).symm.trans
        (by simp)
    rw [hid]
    exact sigmaMap_homotopic (fun i ↦ (e i).left_inv)
  right_inv := by
    have hcomp : (Limits.Sigma.map (fun i ↦ TopCat.ofHom (e i).toFun)).hom.comp
        (Limits.Sigma.map (fun i ↦ TopCat.ofHom (e i).invFun)).hom =
        (Limits.Sigma.map (fun i ↦ TopCat.ofHom (e i).invFun ≫ TopCat.ofHom (e i).toFun)).hom := by
      change (Limits.Sigma.map (fun i ↦ TopCat.ofHom (e i).invFun) ≫
        Limits.Sigma.map (fun i ↦ TopCat.ofHom (e i).toFun)).hom = _
      rw [Limits.Sigma.map_comp_map]
    rw [hcomp]
    have hid : ContinuousMap.id (∐ Y : TopCat.{u}) =
        (Limits.Sigma.map (fun i ↦ 𝟙 (Y i))).hom := by
      ext y
      obtain ⟨⟨i, b⟩, rfl⟩ := (topCatCoproductHomeo Y).symm.surjective y
      rw [topCatCoproductHomeo_symm_mk]
      exact (ConcreteCategory.congr_hom (Limits.Sigma.ι_map (fun i ↦ 𝟙 (Y i)) i) b).symm.trans
        (by simp)
    rw [hid]
    exact sigmaMap_homotopic (fun i ↦ (e i).right_inv)

/-! ### Coproducts of `TopCat.CWComplex` spaces -/

private def sigmaCofanFlatten {α : Type u} {ι : α → Type u} {X : (i : α) → ι i → TopCat.{u}}
    (c : ∀ i, Cofan (X i)) (hc : ∀ i, IsColimit (c i)) :
    IsColimit (Cofan.mk (∐ fun i ↦ (c i).pt)
      (fun p : Σ i, ι i ↦ (c p.1).inj p.2 ≫ Limits.Sigma.ι (fun i ↦ (c i).pt) p.1)) where
  desc s := Limits.Sigma.desc fun i ↦ (hc i).desc (Cofan.mk s.pt fun k ↦ s.ι.app ⟨⟨i, k⟩⟩)
  fac s := by
    rintro ⟨⟨i, k⟩⟩
    change ((c i).inj k ≫ Limits.Sigma.ι (fun i ↦ (c i).pt) i) ≫ _ = s.ι.app ⟨⟨i, k⟩⟩
    rw [Category.assoc, Limits.Sigma.ι_comp_desc]
    exact (hc i).fac (Cofan.mk s.pt fun k ↦ s.ι.app ⟨⟨i, k⟩⟩) ⟨k⟩
  uniq s m hm := by
    refine Limits.Sigma.hom_ext _ _ fun i ↦ (hc i).hom_ext fun ⟨k⟩ ↦ ?_
    have h := hm ⟨⟨i, k⟩⟩
    change ((c i).inj k ≫ Limits.Sigma.ι (fun i ↦ (c i).pt) i) ≫ m = s.ι.app ⟨⟨i, k⟩⟩ at h
    rw [Category.assoc] at h
    rw [Limits.Sigma.ι_comp_desc]
    exact h.trans ((hc i).fac (Cofan.mk s.pt fun k ↦ s.ι.app ⟨⟨i, k⟩⟩) ⟨k⟩).symm

private def sigmaAttachCells {α : Type u} {β : Type*} {A B : β → TopCat.{u}}
    {g : ∀ b, A b ⟶ B b} {X₁ X₂ : α → TopCat.{u}} {f : ∀ i, X₁ i ⟶ X₂ i}
    (a : ∀ i, AttachCells.{u} g (f i)) :
    AttachCells.{u} g (Limits.Sigma.map f) where
  ι := Σ i : α, (a i).ι
  π p := (a p.1).π p.2
  cofan₁ := Cofan.mk (∐ fun i ↦ (a i).cofan₁.pt)
    (fun p ↦ (a p.1).cofan₁.inj p.2 ≫ Limits.Sigma.ι (fun i ↦ (a i).cofan₁.pt) p.1)
  cofan₂ := Cofan.mk (∐ fun i ↦ (a i).cofan₂.pt)
    (fun p ↦ (a p.1).cofan₂.inj p.2 ≫ Limits.Sigma.ι (fun i ↦ (a i).cofan₂.pt) p.1)
  isColimit₁ := sigmaCofanFlatten (fun i ↦ (a i).cofan₁) (fun i ↦ (a i).isColimit₁)
  isColimit₂ := sigmaCofanFlatten (fun i ↦ (a i).cofan₂) (fun i ↦ (a i).isColimit₂)
  m := Limits.Sigma.map (fun i ↦ (a i).m)
  hm p := by
    change ((a p.1).cofan₁.inj p.2 ≫ Limits.Sigma.ι (fun i ↦ (a i).cofan₁.pt) p.1) ≫
        Limits.Sigma.map (fun i ↦ (a i).m) =
      g ((a p.1).π p.2) ≫
        (a p.1).cofan₂.inj p.2 ≫ Limits.Sigma.ι (fun i ↦ (a i).cofan₂.pt) p.1
    rw [Category.assoc, Limits.Sigma.ι_map, ← Category.assoc, (a p.1).hm p.2, Category.assoc]
  g₁ := Limits.Sigma.map (fun i ↦ (a i).g₁)
  g₂ := Limits.Sigma.map (fun i ↦ (a i).g₂)
  isPushout := by
    have hcomm : Limits.Sigma.map (fun i ↦ (a i).g₁) ≫ Limits.Sigma.map f =
        Limits.Sigma.map (fun i ↦ (a i).m) ≫ Limits.Sigma.map (fun i ↦ (a i).g₂) :=
      Limits.Sigma.hom_ext _ _ fun i ↦ by
        rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc,
          Limits.Sigma.ι_map, ← Category.assoc, ← Category.assoc, (a i).isPushout.w]
    refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm
      (fun s ↦ Limits.Sigma.desc fun i ↦ (a i).isPushout.desc
        (Limits.Sigma.ι X₁ i ≫ s.inl) (Limits.Sigma.ι (fun i ↦ (a i).cofan₂.pt) i ≫ s.inr)
        (by
          have hi := congrArg (Limits.Sigma.ι (fun i ↦ (a i).cofan₁.pt) i ≫ ·) s.condition
          simpa only [Limits.Sigma.ι_map_assoc, Category.assoc] using hi))
      (fun s ↦ Limits.Sigma.hom_ext _ _ fun i ↦ by
        rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc, IsPushout.inl_desc])
      (fun s ↦ Limits.Sigma.hom_ext _ _ fun i ↦ by
        rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc, IsPushout.inr_desc])
      (fun s m hm₁ hm₂ ↦ Limits.Sigma.hom_ext _ _ fun i ↦ (a i).isPushout.hom_ext
        (by
          have h1 : Limits.Sigma.map f ≫ m = s.inl := hm₁
          rw [← Category.assoc, ← Limits.Sigma.ι_map, Category.assoc, h1,
            Limits.Sigma.ι_comp_desc, IsPushout.inl_desc])
        (by
          have h2 : Limits.Sigma.map (fun i ↦ (a i).g₂) ≫ m = s.inr := hm₂
          rw [← Category.assoc, ← Limits.Sigma.ι_map (fun i ↦ (a i).g₂) i, Category.assoc, h2,
            Limits.Sigma.ι_comp_desc, IsPushout.inr_desc])))

/-- An arbitrary coproduct of `TopCat.CWComplex` spaces is a `TopCat.CWComplex`. -/
def cwComplexCoproduct {α : Type u} {K : α → TopCat.{u}}
    (c : ∀ i, TopCat.CWComplex (K i)) : TopCat.CWComplex (∐ K) where
  F :=
    { obj := fun j ↦ ∐ fun i ↦ (c i).F.obj j
      map := fun φ ↦ Limits.Sigma.map fun i ↦ (c i).F.map φ
      map_id := fun j ↦ Limits.Sigma.hom_ext _ _ fun i ↦ by
        rw [Limits.Sigma.ι_map, (c i).F.map_id, Category.id_comp, Category.comp_id]
      map_comp := fun φ ψ ↦ Limits.Sigma.hom_ext _ _ fun i ↦ by
        rw [Limits.Sigma.ι_map, (c i).F.map_comp, Category.assoc, Limits.Sigma.ι_map_assoc,
          Limits.Sigma.ι_map] }
  isoBot :=
    { hom := Limits.Sigma.desc fun i ↦ (c i).isoBot.hom
      inv := initial.to _
      hom_inv_id := Limits.Sigma.hom_ext _ _ fun i ↦ by
        rw [Limits.Sigma.ι_comp_desc_assoc, Category.comp_id]
        exact (initialIsInitial.ofIso (c i).isoBot.symm).hom_ext _ _
      inv_hom_id := initialIsInitial.hom_ext _ _ }
  incl :=
    { app := fun j ↦ Limits.Sigma.map fun i ↦ (c i).incl.app j
      naturality := fun j k φ ↦ Limits.Sigma.hom_ext _ _ fun i ↦ by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
          Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map]
        rw [← Category.assoc]
        exact congrArg (· ≫ Limits.Sigma.ι K i) ((c i).incl.naturality φ) }
  isColimit :=
    { desc := fun s ↦ Limits.Sigma.desc fun i ↦ (c i).isColimit.desc
        { pt := s.pt
          ι :=
            { app := fun j ↦ Limits.Sigma.ι (fun i ↦ (c i).F.obj j) i ≫ s.ι.app j
              naturality := fun j k φ ↦ by
                have hn := s.ι.naturality φ
                simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at hn ⊢
                rw [← Category.assoc, ← Limits.Sigma.ι_map (fun i ↦ (c i).F.map φ) i,
                  Category.assoc, hn] } }
      fac := fun s j ↦ Limits.Sigma.hom_ext _ _ fun i ↦ by
        rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc]
        exact (c i).isColimit.fac _ j
      uniq := fun s m hm ↦ Limits.Sigma.hom_ext _ _ fun i ↦ (c i).isColimit.hom_ext fun j ↦ by
        rw [Limits.Sigma.ι_comp_desc, (c i).isColimit.fac]
        have h := congrArg (Limits.Sigma.ι (fun i ↦ (c i).F.obj j) i ≫ ·) (hm j)
        simpa only [Limits.Sigma.ι_map_assoc] using h }
  fac := initialIsInitial.hom_ext _ _
  attachCells j hj := sigmaAttachCells (fun i ↦ (c i).attachCells j hj)

/-- Every cell of `cwComplexCoproduct c` comes from a cell of the same dimension in one summand. -/
theorem cwComplexCoproduct_cells_le {α : Type u} {K : α → TopCat.{u}}
    (c : ∀ i, TopCat.CWComplex (K i)) {n : WithBot ℕ}
    (hc : ∀ i, ∀ e : (c i).Cells, ((e.j : ℕ) : WithBot ℕ) ≤ n) :
    ∀ e : (cwComplexCoproduct c).Cells, ((e.j : ℕ) : WithBot ℕ) ≤ n := by
  intro e
  let p : Σ i : α, ((c i).attachCells e.j e.hj).ι := e.k
  exact hc p.1 ⟨e.j, e.hj, p.2⟩

/-! ### Componentwise reduction of HTT Example 7.2.1.4 for all `n : WithBot ℕ` -/

/-- Each nonempty connected component of `|X|` is a strict continuous retract of `|X|`. -/
private theorem exists_component_retraction (X : SSet.{u}) (c : π₀ X) :
    ∃ ρ : toTop.obj X ⟶ toTop.obj (componentSubcomplex (· = c) : SSet.{u}),
      toTop.map (componentSubcomplex (· = c)).ι ≫ ρ = 𝟙 _ := by
  classical
  have : PathConnectedSpace (toTop.obj (componentSubcomplex (· = c) : SSet.{u})) :=
    pathConnectedSpace_toTop_componentSubcomplex X c
  obtain ⟨x₀⟩ : Nonempty (toTop.obj (componentSubcomplex (· = c) : SSet.{u})) := inferInstance
  let desc : (∐ fun d : π₀ X ↦ toTop.obj (componentSubcomplex (· = d) : SSet.{u})) ⟶
      toTop.obj (componentSubcomplex (· = c) : SSet.{u}) :=
    Limits.Sigma.desc fun d ↦
      if h : d = c then
        eqToHom (by rw [h])
      else
        TopCat.ofHom (ContinuousMap.const _ x₀)
  refine ⟨(realizationComponentCoproductIso X).inv ≫ desc, ?_⟩
  rw [← sigma_ι_realizationComponentCoproductIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  change Limits.Sigma.ι _ c ≫ desc = 𝟙 _
  rw [Limits.Sigma.ι_comp_desc]
  simp

/-- Condition (2) of HTT Example 7.2.1.4 holds for `|X|` if and only if it holds on every connected
component of `X`. -/
theorem isHomotopyRetractOfCWComplex_toTop_iff_forall_component (X : SSet.{u}) (n : WithBot ℕ) :
    IsHomotopyRetractOfCWComplex (toTop.obj X) n ↔
      ∀ c : π₀ X, IsHomotopyRetractOfCWComplex (toTop.obj (componentSubcomplex (· = c) : SSet.{u}))
        n := by
  constructor
  · rintro ⟨K, cw, hcw, s, r, H⟩ c
    obtain ⟨ρ, hρ⟩ := exists_component_retraction X c
    refine ⟨K, cw, hcw, toTop.map (componentSubcomplex (· = c)).ι ≫ s, r ≫ ρ, ?_⟩
    have hcomp :
        ((toTop.map (componentSubcomplex (· = c)).ι ≫ s) ≫ (r ≫ ρ)).hom =
          (ρ.hom.comp (s ≫ r).hom).comp (toTop.map (componentSubcomplex (· = c)).ι).hom := rfl
    rw [hcomp]
    refine (((ContinuousMap.Homotopic.refl ρ.hom).comp H).comp
      (.refl (toTop.map (componentSubcomplex (· = c)).ι).hom)).trans ?_
    have hid : (ρ.hom.comp (ContinuousMap.id _)).comp
        (toTop.map (componentSubcomplex (· = c)).ι).hom =
        (toTop.map (componentSubcomplex (· = c)).ι ≫ ρ).hom := rfl
    rw [hid, hρ]
    exact .refl _
  · intro h
    choose K cw hcw s r H using h
    let e := realizationComponentCoproductIso X
    refine ⟨∐ K, cwComplexCoproduct cw, cwComplexCoproduct_cells_le cw hcw,
      e.inv ≫ Limits.Sigma.map s, Limits.Sigma.map r ≫ e.hom, ?_⟩
    have hsr : (e.inv ≫ Limits.Sigma.map s) ≫ (Limits.Sigma.map r ≫ e.hom) =
        e.inv ≫ Limits.Sigma.map (fun c ↦ s c ≫ r c) ≫ e.hom := by
      simp only [Category.assoc, ← Limits.Sigma.map_comp_map]
    rw [hsr]
    have hH : (Limits.Sigma.map (fun c ↦ s c ≫ r c)).hom.Homotopic
        (Limits.Sigma.map
          (fun c ↦ 𝟙 (toTop.obj (componentSubcomplex (· = c) : SSet.{u})))).hom :=
      sigmaMap_homotopic H
    have h1 : (e.inv ≫ Limits.Sigma.map (fun c ↦ s c ≫ r c) ≫ e.hom).hom.Homotopic
        (e.inv ≫ Limits.Sigma.map
          (fun c ↦ 𝟙 (toTop.obj (componentSubcomplex (· = c) : SSet.{u}))) ≫
          e.hom).hom :=
      ((ContinuousMap.Homotopic.refl e.hom.hom).comp hH).comp (.refl e.inv.hom)
    refine h1.trans ?_
    have hid : e.inv ≫ Limits.Sigma.map
        (fun c ↦ 𝟙 (toTop.obj (componentSubcomplex (· = c) : SSet.{u}))) ≫
        e.hom = 𝟙 (toTop.obj X) := by
      have hId : Limits.Sigma.map
          (fun c : π₀ X ↦ 𝟙 (toTop.obj (componentSubcomplex (· = c) : SSet.{u}))) =
          𝟙 (∐ fun c : π₀ X ↦ toTop.obj (componentSubcomplex (· = c) : SSet.{u})) :=
        Limits.Sigma.hom_ext _ _ fun c ↦ by
          rw [Limits.Sigma.ι_map, Category.id_comp, Category.comp_id]
      rw [hId, Category.id_comp, Iso.inv_hom_id]
    rw [hid]
    exact .refl _

/-- Condition (1) of HTT Example 7.2.1.4 holds for a Kan complex `X` if and only if it holds for
every connected component `kanComponent X c`. -/
theorem hasHomotopyDimensionLE_slice_spaces_iff_forall_component (X : KanCat.{u}) (n : WithBot ℕ) :
    HasHomotopyDimensionLE
        (simplicialOvercategory (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        (overcategoryVertex (Edge.id (spaces.ofKan X))) n ↔
      ∀ c : π₀ X.obj,
        HasHomotopyDimensionLE
          (simplicialOvercategory (SSet.const (spaces.ofKan (kanComponent X c)) :
            (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
          (overcategoryVertex (Edge.id (spaces.ofKan (kanComponent X c)))) n := by
  rw [hasHomotopyDimensionLE_slice_spaces_iff,
    isHomotopyRetractOfCWComplex_toTop_iff_forall_component]
  exact forall_congr' fun c ↦ (hasHomotopyDimensionLE_slice_spaces_iff (kanComponent X c) n).symm

/-- Condition (3) of HTT Example 7.2.1.4 holds for `|X|` if it holds on every connected component
of `X`. -/
theorem isHomotopyEquivToCWComplex_toTop_of_forall_component (X : SSet.{u}) (n : WithBot ℕ)
    (h : ∀ c : π₀ X,
      IsHomotopyEquivToCWComplex (toTop.obj (componentSubcomplex (· = c) : SSet.{u})) n) :
    IsHomotopyEquivToCWComplex (toTop.obj X) n := by
  choose K cw hcw he using h
  let e : ∀ c : π₀ X,
      ContinuousMap.HomotopyEquiv (toTop.obj (componentSubcomplex (· = c) : SSet.{u})) (K c) :=
    fun c ↦ Classical.choice (he c)
  exact ⟨∐ K, cwComplexCoproduct cw, cwComplexCoproduct_cells_le cw hcw,
    ⟨(TopCat.homeoOfIso (realizationComponentCoproductIso X).symm).toHomotopyEquiv.trans
      (sigmaHomotopyEquiv e)⟩⟩

/-! ### Complete `(1) ⇔ (2) ⇔ (3)` for `n = -1` and `n = 0` -/

private theorem cwComplex_empty_cells :
    ∀ e : (realizationCW (⊥_ SSet.{u})).Cells, ((e.j : ℕ) : WithBot ℕ) ≤ ⊥ := by
  intro e
  let s := realizationCWCellsEquiv _ e
  exact False.elim
    ((initialIsInitial.to ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).app _ s.simplex).2

/-- For `n = -1`, conditions (2) and (3) are equivalent for every topological space `Z` (and both
mean that `Z` is empty). -/
theorem isHomotopyRetractOfCWComplex_bot_iff_isHomotopyEquivToCWComplex (Z : TopCat.{u}) :
    IsHomotopyRetractOfCWComplex Z ⊥ ↔ IsHomotopyEquivToCWComplex Z ⊥ := by
  refine ⟨fun h ↦ ?_, IsHomotopyEquivToCWComplex.isHomotopyRetractOfCWComplex⟩
  obtain ⟨K, c, hc, s, -, -⟩ := h
  have hK : IsEmpty K := by
    let q : TopCat.of PEmpty.{u + 1} ⟶ K := TopCat.ofHom ⟨PEmpty.elim, by fun_prop⟩
    have hq : HasLiftingProperty (initial.to K) q := by
      let W : MorphismProperty TopCat.{u} := MorphismProperty.ofHoms fun _ : Unit ↦ q
      have hW {A B : TopCat.{u}} (f : A ⟶ B) : W.llp f ↔ HasLiftingProperty f q :=
        ⟨fun hf ↦ hf _ ⟨⟨⟩⟩, fun hf _ _ _ ⟨⟨⟩⟩ ↦ hf⟩
      have htrans : W.llp.TransfiniteCompositionOfShape ℕ (initial.to K) :=
        { c.toTransfiniteCompositionOfShape with
          map_mem j hj := by
            let a := c.attachCells j hj
            have hEmpty : IsEmpty a.ι :=
              ⟨fun k ↦ WithBot.not_coe_le_bot j (hc ⟨j, hj, k⟩)⟩
            let inv : a.cofan₂.pt ⟶ a.cofan₁.pt :=
              a.isColimit₂.desc (Cofan.mk a.cofan₁.pt fun k ↦ hEmpty.elim k)
            have hinv₁ : a.m ≫ inv = 𝟙 a.cofan₁.pt :=
              a.isColimit₁.hom_ext fun ⟨k⟩ ↦ hEmpty.elim k
            have hinv₂ : inv ≫ a.m = 𝟙 a.cofan₂.pt :=
              a.isColimit₂.hom_ext fun ⟨k⟩ ↦ hEmpty.elim k
            have : IsIso (c.F.map (homOfLE (Order.le_succ j))) := by
              refine ⟨a.isPushout.desc (𝟙 _) (inv ≫ a.g₁)
                  (by rw [Category.comp_id, ← Category.assoc, hinv₁, Category.id_comp]),
                a.isPushout.inl_desc _ _ _, a.isPushout.hom_ext ?_ ?_⟩
              · rw [← Category.assoc, a.isPushout.inl_desc, Category.id_comp, Category.comp_id]
              · rw [← Category.assoc, a.isPushout.inr_desc, Category.assoc, a.isPushout.w,
                  ← Category.assoc, hinv₂, Category.id_comp, Category.comp_id]
            exact (hW _).2 inferInstance }
      exact (hW _).1 (W.llp.transfiniteCompositionsOfShape_le _ _ htrans.mem)
    have sq : CommSq (initial.to (TopCat.of PEmpty.{u + 1})) (initial.to K) q (𝟙 K) :=
      ⟨initial.hom_ext _ _⟩
    exact ⟨fun x ↦ (sq.lift x : PEmpty.{u + 1}).elim⟩
  have hZ : IsEmpty Z := ⟨fun z ↦ hK.false (s z)⟩
  have hTop : IsEmpty (toTop.obj (⊥_ SSet.{u})) := by
    let f₀ : toTop.obj (⊥_ SSet.{u}) ⟶ TopCat.of PEmpty.{u + 1} :=
      (PreservesInitial.iso toTop.{u}).hom ≫ initial.to (TopCat.of PEmpty.{u + 1})
    exact ⟨fun x ↦ (f₀ x : PEmpty.{u + 1}).elim⟩
  refine ⟨toTop.obj (⊥_ SSet.{u}), realizationCW (⊥_ SSet.{u}), cwComplex_empty_cells, ⟨{
    toFun := ⟨fun z ↦ hZ.elim z, by continuity⟩
    invFun := ⟨fun x ↦ hTop.elim x, by continuity⟩
    left_inv := ⟨{
      toFun := fun p ↦ hZ.elim p.2
      continuous_toFun := by continuity
      map_zero_left := fun z ↦ hZ.elim z
      map_one_left := fun z ↦ hZ.elim z }⟩
    right_inv := ⟨{
      toFun := fun p ↦ hTop.elim p.2
      continuous_toFun := by continuity
      map_zero_left := fun x ↦ hTop.elim x
      map_one_left := fun x ↦ hTop.elim x }⟩ }⟩⟩

/-- **HTT Example 7.2.1.4, `(1) ⇔ (3)` for `n = -1`.** The slice `𝒮/X` has homotopy dimension
at most `-1` if and only if `|X|` is homotopy equivalent to an empty CW complex. -/
theorem hasHomotopyDimensionLE_slice_spaces_bot_iff_isHomotopyEquivToCWComplex (X : KanCat.{u}) :
    HasHomotopyDimensionLE
        (simplicialOvercategory (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        (overcategoryVertex (Edge.id (spaces.ofKan X))) ⊥ ↔
      IsHomotopyEquivToCWComplex (toTop.obj X.obj) ⊥ :=
  (hasHomotopyDimensionLE_slice_spaces_iff X ⊥).trans
    (isHomotopyRetractOfCWComplex_bot_iff_isHomotopyEquivToCWComplex _)

/-- The point `toTop.obj Δ[0]` is a `0`-dimensional CW complex. -/
private theorem cwComplex_point_cells_le_zero :
    ∀ e : (realizationCW (Δ[0] : SSet.{u})).Cells, ((e.j : ℕ) : WithBot ℕ) ≤ (0 : ℕ) := by
  intro e
  let s := realizationCWCellsEquiv _ e
  have h : s.dim = e.j := realizationCWCellsEquiv_dim _ e
  have hs := (Δ[0] : SSet.{u}).dim_lt_of_nonDegenerate ⟨_, s.nonDegenerate⟩ 1
  exact WithBot.coe_le_coe.2 (h ▸ Nat.lt_succ_iff.1 hs)

private theorem contractibleSpace_toTop_point : ContractibleSpace (toTop.obj (Δ[0] : SSet.{u})) :=
  letI : Unique (toTop.obj (Δ[0] : SSet.{u})) := (⦋0⦌.toTopHomeo.{u}.toEquiv).unique
  inferInstance

/-- Any contractible space is homotopy equivalent to the `0`-dimensional CW complex `|Δ[0]|`. -/
private theorem isHomotopyEquivToCWComplex_zero_of_contractible {Z : TopCat.{u}}
    [ContractibleSpace Z] : IsHomotopyEquivToCWComplex Z (0 : ℕ) :=
  have := contractibleSpace_toTop_point.{u}
  ⟨toTop.obj (Δ[0] : SSet.{u}), realizationCW (Δ[0] : SSet.{u}),
    cwComplex_point_cells_le_zero, ContractibleSpace.hequiv Z (toTop.obj (Δ[0] : SSet.{u}))⟩

/-- For `n = 0`, a simplicial realization `|X|` is a homotopy retract of a `0`-dimensional CW
complex if and only if every connected component of `|X|` is contractible. -/
theorem isHomotopyRetractOfCWComplex_zero_iff_forall_contractible (X : SSet.{u}) :
    IsHomotopyRetractOfCWComplex (toTop.obj X) (0 : ℕ) ↔
      ∀ c : π₀ X, ContractibleSpace (toTop.obj (componentSubcomplex (· = c) : SSet.{u})) := by
  rw [isHomotopyRetractOfCWComplex_toTop_iff_forall_component]
  refine forall_congr' fun c ↦ ?_
  have : PathConnectedSpace (toTop.obj (componentSubcomplex (· = c) : SSet.{u})) :=
    pathConnectedSpace_toTop_componentSubcomplex X c
  exact ⟨fun h ↦ h.contractibleSpace, fun _ ↦
    isHomotopyEquivToCWComplex_zero_of_contractible.isHomotopyRetractOfCWComplex⟩

/-- For `n = 0`, conditions (2) and (3) of HTT Example 7.2.1.4 are equivalent for every simplicial
set `X` (not necessarily path-connected). -/
theorem isHomotopyRetractOfCWComplex_zero_iff_isHomotopyEquivToCWComplex (X : SSet.{u}) :
    IsHomotopyRetractOfCWComplex (toTop.obj X) (0 : ℕ) ↔
      IsHomotopyEquivToCWComplex (toTop.obj X) (0 : ℕ) := by
  refine ⟨fun h ↦ ?_, IsHomotopyEquivToCWComplex.isHomotopyRetractOfCWComplex⟩
  have hC := (isHomotopyRetractOfCWComplex_zero_iff_forall_contractible X).1 h
  exact isHomotopyEquivToCWComplex_toTop_of_forall_component X 0 fun c ↦
    @isHomotopyEquivToCWComplex_zero_of_contractible _ (hC c)

/-- **HTT Example 7.2.1.4, `(1) ⇔ (3)` for `n = 0`.** For any (possibly disconnected) Kan complex
`X`, the slice `𝒮/X` has homotopy dimension at most `0` if and only if `|X|` is homotopy
equivalent to a CW complex of dimension at most `0`. -/
theorem hasHomotopyDimensionLE_slice_spaces_zero_iff_isHomotopyEquivToCWComplex (X : KanCat.{u}) :
    HasHomotopyDimensionLE
        (simplicialOvercategory (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        (overcategoryVertex (Edge.id (spaces.ofKan X))) (0 : ℕ) ↔
      IsHomotopyEquivToCWComplex (toTop.obj X.obj) (0 : ℕ) :=
  (hasHomotopyDimensionLE_slice_spaces_iff X 0).trans
    (isHomotopyRetractOfCWComplex_zero_iff_isHomotopyEquivToCWComplex X.obj)

/-- For any Kan complex `X`, `𝒮/X` has homotopy dimension at most `0` if and only if `|X|` is
homotopy equivalent to the discrete space `π₀ X`. -/
theorem hasHomotopyDimensionLE_slice_spaces_zero_iff_homotopyEquiv_discrete (X : KanCat.{u}) :
    HasHomotopyDimensionLE
        (simplicialOvercategory (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        (overcategoryVertex (Edge.id (spaces.ofKan X))) (0 : ℕ) ↔
      Nonempty (ContinuousMap.HomotopyEquiv
        (toTop.obj X.obj) (TopCat.discrete.obj (π₀ X.obj))) := by
  rw [hasHomotopyDimensionLE_slice_spaces_iff,
    isHomotopyRetractOfCWComplex_zero_iff_forall_contractible]
  let ptCoprod : TopCat.{u} := ∐ fun _ : π₀ X.obj ↦ toTop.obj (Δ[0] : SSet.{u})
  have hDisc : Nonempty (ContinuousMap.HomotopyEquiv
      ptCoprod (TopCat.discrete.obj (π₀ X.obj))) := by
    let : Unique (toTop.obj (Δ[0] : SSet.{u})) := (⦋0⦌.toTopHomeo.{u}.toEquiv).unique
    let e₁ : ptCoprod ≃ₜ (Σ _ : π₀ X.obj, toTop.obj (Δ[0] : SSet.{u})) :=
      topCatCoproductHomeo (fun _ : π₀ X.obj ↦ toTop.obj (Δ[0] : SSet.{u}))
    let e₂ : (Σ _ : π₀ X.obj, toTop.obj (Δ[0] : SSet.{u})) ≃ₜ TopCat.discrete.obj (π₀ X.obj) :=
      { toFun := fun p ↦ p.1
        invFun := fun c ↦ ⟨c, default⟩
        left_inv := fun ⟨c, x⟩ ↦ by
          have hx : x = default := Subsingleton.elim x default
          rw [hx]
        right_inv := fun _ ↦ rfl
        continuous_toFun := by
          change Continuous (fun p : (Σ _ : π₀ X.obj, toTop.obj (Δ[0] : SSet.{u})) ↦
            (show TopCat.discrete.obj (π₀ X.obj) from p.1))
          rw [continuous_sigma_iff]
          intro c
          exact continuous_const
        continuous_invFun := continuous_of_discreteTopology }
    exact ⟨(e₁.trans e₂).toHomotopyEquiv⟩
  constructor
  · intro hC
    obtain ⟨hD⟩ := hDisc
    have hPt : ContractibleSpace (toTop.obj (Δ[0] : SSet.{u})) := contractibleSpace_toTop_point.{u}
    let eComp : ∀ c : π₀ X.obj, ContinuousMap.HomotopyEquiv
        (toTop.obj (componentSubcomplex (· = c) : SSet.{u})) (toTop.obj (Δ[0] : SSet.{u})) :=
      fun c ↦ Classical.choice (@ContractibleSpace.hequiv _ _ _ _ (hC c) hPt)
    exact ⟨((TopCat.homeoOfIso (realizationComponentCoproductIso X.obj).symm).toHomotopyEquiv.trans
      (sigmaHomotopyEquiv eComp)).trans hD⟩
  · rintro ⟨e⟩
    obtain ⟨hD⟩ := hDisc
    have h0 : IsHomotopyEquivToCWComplex ptCoprod 0 :=
      ⟨ptCoprod, cwComplexCoproduct (fun _ : π₀ X.obj ↦ realizationCW (Δ[0] : SSet.{u})),
        cwComplexCoproduct_cells_le _ (fun _ ↦ cwComplex_point_cells_le_zero), ⟨.refl _⟩⟩
    exact (isHomotopyRetractOfCWComplex_zero_iff_forall_contractible X.obj).1
      (h0.congr (hD.trans e.symm)).isHomotopyRetractOfCWComplex

/-! ### Explicit skeleton-retraction receiver for all `n : ℕ` -/

private theorem small_simplexCategoryNerve_op_local :
    FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := by
  intro d
  change Small.{u} (ComposableArrows (AsSmall.{u + 1} SimplexCategory)
    (SimplexCategory.rev.obj d.unop).len)
  let e : ComposableArrows (AsSmall.{u + 1} SimplexCategory) (SimplexCategory.rev.obj d.unop).len ≃
      ComposableArrows SimplexCategory (SimplexCategory.rev.obj d.unop).len :=
    { toFun := fun F ↦ F ⋙ AsSmall.down
      invFun := fun G ↦ G ⋙ AsSmall.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact small_of_injective e.injective

private def unitKan' (X : KanCat.{u}) : X ⟶ singularKan.obj (toTop.obj X.obj) :=
  ObjectProperty.homMk (sSetTopAdj.unit.app X.obj)

private theorem isIso_homMk_unitKan' (X : KanCat.{u}) :
    IsIso (homMk (spacesEdgeOfHom (unitKan' X))) :=
  isIso_homMk_spacesEdgeOfHom_of_weakEquivalence _ (simplicialGeometricWeakEquivalences_unit _)

private theorem exists_homotopy_of_section' {X Y : KanCat.{u}} (p : Y ⟶ X)
    (h : ∃ s : HomotopyCategory.mk (spaces.ofKan X) ⟶ HomotopyCategory.mk (spaces.ofKan Y),
      s ≫ homMk (spacesEdgeOfHom p) = 𝟙 _) :
    ∃ s : X ⟶ Y, Nonempty (SSet.Homotopy (s ≫ p).hom (𝟙 X.obj)) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom s
  let e' : Edge (spaces.ofKan X) (spaces.ofKan Y) := e
  let g : X ⟶ Y := spacesHom e'
  have hg : spacesEdgeOfHom g = e' := spacesEdgeOfHom_spacesHom e'
  have hs' : homMk (spacesEdgeOfHom (g ≫ p)) = 𝟙 _ := by
    rw [homMk_spacesEdgeOfHom_comp, hg]
    exact hs
  have hi : IsIso (homMk (spacesEdgeOfHom (g ≫ p))) := by
    rw [hs']
    infer_instance
  obtain ⟨t, -, ht⟩ := hasSimplicialHomotopyInverse_of_isIso_homMk _ hi
  exact ⟨ObjectProperty.homMk t ≫ g, ht⟩

/-- **Explicit skeleton retraction for all `n : ℕ`.** If `𝒮/X` has homotopy dimension at most `n`,
then the realization of the inclusion `X.skeleton (n + 1) ↪ X` (whose cells have dimension at most
`n`) admits a continuous right homotopy inverse `|X| ⟶ |X.skeleton (n + 1)|`. This exports the
canonical skeleton domination needed by both the `n = 1` graph argument and Wall's `n ≥ 3`
stabilization argument for HTT Example 7.2.1.4. -/
theorem exists_skeleton_retraction_of_hasHomotopyDimensionLE (X : KanCat.{u}) (n : ℕ)
    (h : HasHomotopyDimensionLE
      (simplicialOvercategory (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      (overcategoryVertex (Edge.id (spaces.ofKan X))) n) :
    ∃ s : toTop.obj X.obj ⟶ toTop.obj (X.obj.skeleton (n + 1) : SSet.{u}),
      (s ≫ toTop.map (X.obj.skeleton (n + 1)).ι).hom.Homotopic (ContinuousMap.id _) := by
  have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op :=
    small_simplexCategoryNerve_op_local
  have hsec := (hasHomotopyDimensionLE_slice_iff_forall_section
    exists_isInfinityColimit_spaces (spaces.ofKan X) n).1 h
  have hd : ∀ k : ℕ, ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤
      ((n : WithBot ℕ).map (fun k : ℕ ↦ (k : WithTop ℕ))) → k < n + 1 := fun k hk ↦
    Nat.lt_succ_of_le (WithTop.coe_le_coe.1 (WithBot.coe_le_coe.1 hk))
  let ι := (X.obj.skeleton (n + 1)).ι
  let j := singularKan.map (toTop.map ι)
  have hj := isNConnective_singularKan_map_skeleton X.obj hd
  have hu := isIso_homMk_unitKan' X
  obtain ⟨p₀, hp₀⟩ := exists_edge_of_homotopyCategory_hom
    (homMk (spacesEdgeOfHom j) ≫ inv (homMk (spacesEdgeOfHom (unitKan' X))))
  let p : Edge (spaces.ofKan (singularKan.obj (toTop.obj (X.obj.skeleton (n + 1) : SSet.{u}))))
      (spaces.ofKan X) := p₀
  have hp : homMk p = homMk (spacesEdgeOfHom j) ≫ inv (homMk (spacesEdgeOfHom (unitKan' X))) :=
    hp₀
  have hpj : homMk p ≫ homMk (spacesEdgeOfHom (unitKan' X)) = homMk (spacesEdgeOfHom j) := by
    rw [hp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨s, hs⟩ := hsec _ p ((isNConnective_iff_of_commSq (Iso.refl _)
    (asIso (homMk (spacesEdgeOfHom (unitKan' X))))
      (hpj.trans (Category.id_comp (homMk (spacesEdgeOfHom j))).symm) _).2 hj)
  obtain ⟨t, ⟨H⟩⟩ := exists_homotopy_of_section' j
    ⟨inv (homMk (spacesEdgeOfHom (unitKan' X))) ≫ s, by
      refine (congrArg (_ ≫ ·) hpj.symm).trans ?_
      rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp, IsIso.inv_hom_id]⟩
  let a : X.obj ⟶ TopCat.toSSet.obj (toTop.obj (X.obj.skeleton (n + 1) : SSet.{u})) :=
    (unitKan' X ≫ t).hom
  refine ⟨(sSetTopAdj.homEquiv _ _).symm a, ?_⟩
  refine (homotopic_iff_singularAdjoint (_ ≫ _) (𝟙 _)).2 ?_
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_id]
  exact LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_precomp
    (sSetTopAdj.unit.app X.obj) H

/-- Variant of `exists_skeleton_retraction_of_hasHomotopyDimensionLE` starting directly from
condition (2) (`IsHomotopyRetractOfCWComplex`). -/
theorem exists_skeleton_retraction_of_isHomotopyRetractOfCWComplex (X : KanCat.{u}) (n : ℕ)
    (h : IsHomotopyRetractOfCWComplex (toTop.obj X.obj) n) :
    ∃ s : toTop.obj X.obj ⟶ toTop.obj (X.obj.skeleton (n + 1) : SSet.{u}),
      (s ≫ toTop.map (X.obj.skeleton (n + 1)).ι).hom.Homotopic (ContinuousMap.id _) :=
  exists_skeleton_retraction_of_hasHomotopyDimensionLE X n
    ((hasHomotopyDimensionLE_slice_spaces_iff X n).2 h)

end

end HigherToposTheory
