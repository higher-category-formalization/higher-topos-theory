module

public import HigherToposTheory.Chapter6.LocalicSheafRestriction
public import HigherToposTheory.Chapter6.TruncatedToposSiteRecognition
public import Mathlib.Data.ENat.Basic

import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.PresheafColimitAdjunction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CocartesianULift
import all HigherToposTheory.Chapter5.StronglySaturatedUniverseLift
import all HigherToposTheory.Chapter6.AdjunctionUniverseLift
import all HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import all HigherToposTheory.Chapter6.LocalicTopoi
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.AccessibleFunctorPresentations
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.LeftExactLocalizations
import HigherToposTheory.Chapter6.PresheafLeftExactness
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.TopologicalLocalizations
import HigherToposTheory.Chapter6.TopologicalLocalizations.SheafCorrespondence
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# Characterization of `n`-localic ∞-topoi and HTT Proposition 6.4.5.9

This module completes the unconditional formalization of
[HTT Proposition 6.4.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=675)
(April 9, 2017, PDF p. 675, printed p. 657) and the accompanying characterization of
`n`-localic ∞-topoi from the proof of HTT Proposition 6.4.5.7:

1. `exists_categoricalEquivalences_of_isLocalic`: uniqueness of localic envelopes — two
   `n`-localic ∞-topoi whose `(n - 1)`-truncations are categorically equivalent are themselves
   categorically equivalent.
2. `localicPresheafCharacterization`: unconditional proof of `LocalicPresheafCharacterization.{u, v} n`
   for every `n : ℕ` and all universes `u, v`: an ∞-topos `X` is `n`-localic if and only if there
   exist a small `n`-category `C` **which admits finite limits** and a topological localization
   `𝒫(C) ⟶ X`.
3. `localicSiteCharacterization`: site characterization at universe `{u, u + 1}` — `X` is
   `n`-localic if and only if `X` is categorically equivalent to `Shv(C, J)` for a small
   `n`-category `C` admitting finite limits and a Grothendieck topology `J` on `C`.
4. `IsLocalic.of_categoricalEquivalences`: invariance of `IsLocalic.{u, v} n` under categorical
   equivalences.
5. `localicStableUnderTopologicalLocalization`: finite-`n` case (`n : ℕ`) of HTT Proposition
   6.4.5.9 — every topological localization of an `n`-localic ∞-topos is `n`-localic.
6. `isInfinityTopos_of_isTopologicalLocalization`: the `n = ∞` case of HTT Proposition 6.4.5.9 —
   every topological localization of an ∞-topos is an ∞-topos (via HTT Corollary 6.2.1.6).
7. `IsENatLocalic` and `isENatLocalic_of_isTopologicalLocalization`: unified `0 ≤ n ≤ ∞`
   (`n : ENat`) packaging of **HTT Proposition 6.4.5.9** covering both finite `n : ℕ` and
   `n = ∞` (`⊤`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Restriction of equivalences and uniqueness of localic envelopes -/

private theorem areHomotopic_iff_nonempty_homotopyIso_fun {A B : SSet.{w}} [B.Quasicategory]
    (f g : A ⟶ B) :
    AreHomotopic f g ↔
      Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv A B f) ≅
        HomotopyCategory.mk (functionSpaceVertexEquiv A B g)) := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq]
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

private theorem geometricMorphisms_ι_geometricVertex {A B : SSet.{w}}
    (f : A ⟶ B) (hf : IsGeometricPushforward f) :
    (geometricMorphisms A B).ι.app (op ⦋0⦌) (geometricVertex f hf) =
      functionSpaceVertexEquiv A B f := by
  have h : ClosedComplementSubtopos.functorOfVertex
      ((geometricMorphisms A B).ι.app (op ⦋0⦌) (geometricVertex f hf)) = f :=
    functorOfVertex_geometricVertex f hf
  rw [functorOfVertex_eq_functionSpaceVertexEquiv_symm] at h
  exact (Equiv.symm_apply_eq (functionSpaceVertexEquiv A B)).1 h

private theorem mapHomotopyCategory_geometricMorphisms_ι_geometricVertex {A B : SSet.{w}}
    (f : A ⟶ B) (hf : IsGeometricPushforward f) :
    (mapHomotopyCategory (geometricMorphisms A B).ι).obj
        (HomotopyCategory.mk (geometricVertex f hf)) =
      HomotopyCategory.mk (functionSpaceVertexEquiv A B f) := by
  rw [mapHomotopyCategory_obj_mk, geometricMorphisms_ι_geometricVertex]

private theorem areHomotopic_of_geometricVertex_iso {A B : SSet.{w}} [B.Quasicategory]
    {f g : A ⟶ B} {hf : IsGeometricPushforward f} {hg : IsGeometricPushforward g}
    (h : Nonempty (HomotopyCategory.mk (geometricVertex f hf) ≅
      HomotopyCategory.mk (geometricVertex g hg))) :
    AreHomotopic f g := by
  obtain ⟨iso⟩ := h
  refine (areHomotopic_iff_nonempty_homotopyIso_fun f g).2 ⟨?_⟩
  exact eqToIso (mapHomotopyCategory_geometricMorphisms_ι_geometricVertex f hf).symm ≪≫
    (mapHomotopyCategory (geometricMorphisms A B).ι).mapIso iso ≪≫
    eqToIso (mapHomotopyCategory_geometricMorphisms_ι_geometricVertex g hg)

private theorem geometricVertex_iso_of_areHomotopic {A B : SSet.{w}} [B.Quasicategory]
    {f g : A ⟶ B} {hf : IsGeometricPushforward f} {hg : IsGeometricPushforward g}
    (h : AreHomotopic f g) :
    Nonempty (HomotopyCategory.mk (geometricVertex f hf) ≅
      HomotopyCategory.mk (geometricVertex g hg)) := by
  obtain ⟨iso⟩ := (areHomotopic_iff_nonempty_homotopyIso_fun f g).1 h
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (C := (ihom A).obj B)
    (fun F ↦ ClosedComplementSubtopos.IsGeometricMorphism
      (ClosedComplementSubtopos.functorOfVertex (HomotopyCategory.objEquiv F)))).ordinary
  let iso' : (mapHomotopyCategory (geometricMorphisms A B).ι).obj
        (HomotopyCategory.mk (geometricVertex f hf)) ≅
      (mapHomotopyCategory (geometricMorphisms A B).ι).obj
        (HomotopyCategory.mk (geometricVertex g hg)) :=
    eqToIso (mapHomotopyCategory_geometricMorphisms_ι_geometricVertex f hf) ≪≫ iso ≪≫
      eqToIso (mapHomotopyCategory_geometricMorphisms_ι_geometricVertex g hg).symm
  exact ⟨ff.preimageIso iso'⟩

private theorem truncatedObjectsMap_comp {A B D : SSet.{w}} (f : A ⟶ B) (g : B ⟶ D) (k : ℤ)
    (hf : ∀ x : A _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (f.app (op ⦋0⦌) x))
    (hg : ∀ y : B _⦋0⦌, IsTruncatedObject k y → IsTruncatedObject k (g.app (op ⦋0⦌) y)) :
    truncatedObjectsMap f k hf ≫ truncatedObjectsMap g k hg =
      truncatedObjectsMap (f ≫ g) k (fun x hx ↦ hg _ (hf x hx)) := by
  apply (cancel_mono (truncatedObjects k D).ι).1
  simp only [Category.assoc, truncatedObjectsMap_ι, truncatedObjectsMap_ι_assoc]

private theorem truncatedObjectsMap_id (A : SSet.{w}) (k : ℤ) :
    truncatedObjectsMap (𝟙 A) k (fun _ hx ↦ hx) = 𝟙 (truncatedObjects k A : SSet.{w}) := by
  apply (cancel_mono (truncatedObjects k A).ι).1
  simp only [truncatedObjectsMap_ι, Category.comp_id, Category.id_comp]

private theorem areHomotopic_truncatedObjectsMap {A B : SSet.{w}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) (k : ℤ)
    (hf : ∀ x : A _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (f.app (op ⦋0⦌) x))
    (hg : ∀ x : A _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (g.app (op ⦋0⦌) x)) :
    let : (truncatedObjects k B : SSet.{w}).Quasicategory := fullSubcategory_quasicategory _
    AreHomotopic (truncatedObjectsMap f k hf) (truncatedObjectsMap g k hg) := by
  let : (truncatedObjects k B : SSet.{w}).Quasicategory := fullSubcategory_quasicategory _
  have hComp : AreHomotopic (truncatedObjectsMap f k hf ≫ (truncatedObjects k B).ι)
      (truncatedObjectsMap g k hg ≫ (truncatedObjects k B).ι) := by
    rw [truncatedObjectsMap_ι, truncatedObjectsMap_ι]
    exact h.comp_left (truncatedObjects k A).ι
  obtain ⟨iso⟩ := (areHomotopic_iff_nonempty_homotopyIso_fun _ _).1 hComp
  let j := (ihom (truncatedObjects k A : SSet.{w})).map (truncatedObjects k B).ι
  have hjFF : SimplicialMap.IsFullyFaithful j :=
    FunctorAccessibility.isFullyFaithful_ihom_map_fullSubcategory
      (truncatedObjects k A : SSet.{w}) B (truncatedObjectProperty k B)
  obtain ⟨ffj⟩ := hjFF.ordinary
  have hApp (φ : (truncatedObjects k A : SSet.{w}) ⟶ (truncatedObjects k B : SSet.{w})) :
      (mapHomotopyCategory j).obj (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ φ)) =
        HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (φ ≫ (truncatedObjects k B).ι)) := by
    rw [mapHomotopyCategory_obj_mk]
    congr 1
  exact (areHomotopic_iff_nonempty_homotopyIso_fun _ _).2
    ⟨ffj.preimageIso (eqToIso (hApp _) ≪≫ iso ≪≫ eqToIso (hApp _).symm)⟩

/-- A categorical equivalence between quasicategories restricts to a categorical equivalence on
`k`-truncated objects. -/
theorem categoricalEquivalences_truncatedObjectsMap {A B : SSet.{w}} [A.Quasicategory]
    [B.Quasicategory] {e : A ⟶ B} (he : categoricalEquivalences e) (k : ℤ)
    (heT : ∀ x : A _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (e.app (op ⦋0⦌) x) :=
      fun x hx ↦ (isTruncatedObject_iff_of_categoricalEquivalence he x).2 hx) :
    categoricalEquivalences (truncatedObjectsMap e k heT) := by
  let : (truncatedObjects k A : SSet.{w}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k B : SSet.{w}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨s, hs, h₁, h₂⟩ := exists_homotopyInverse he
  have hsT : ∀ y : B _⦋0⦌, IsTruncatedObject k y → IsTruncatedObject k (s.app (op ⦋0⦌) y) :=
    fun y hy ↦ (isTruncatedObject_iff_of_categoricalEquivalence hs y).2 hy
  refine (categoricalEquivalences_iff_exists_inverse _).2
    ⟨truncatedObjectsMap s k hsT, ?_, ?_⟩
  · rw [truncatedObjectsMap_comp, ← areHomotopic_iff_functionSpaceIsoClass_eq,
      ← truncatedObjectsMap_id A k]
    exact areHomotopic_truncatedObjectsMap h₁ k _ _
  · rw [truncatedObjectsMap_comp, ← areHomotopic_iff_functionSpaceIsoClass_eq,
      ← truncatedObjectsMap_id B k]
    exact areHomotopic_truncatedObjectsMap h₂ k _ _

/-- **Uniqueness of localic envelopes.** Two `n`-localic ∞-topoi whose `(n - 1)`-truncations are
categorically equivalent are themselves categorically equivalent. -/
theorem exists_categoricalEquivalences_of_isLocalic {n : ℕ}
    {X Y : SSet.{max (u + 1) v}} (hX : IsLocalic.{u, v} n X) (hY : IsLocalic.{u, v} n Y)
    {e : (truncatedObjects ((n : ℤ) - 1) X : SSet.{max (u + 1) v}) ⟶
      (truncatedObjects ((n : ℤ) - 1) Y : SSet.{max (u + 1) v})}
    (he : categoricalEquivalences e) :
    ∃ f : X ⟶ Y, categoricalEquivalences f := by
  let : X.Quasicategory := hX.1.quasicategory
  let : Y.Quasicategory := hY.1.quasicategory
  let : (truncatedObjects ((n : ℤ) - 1) X : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (truncatedObjects ((n : ℤ) - 1) Y : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hXfin : AdmitsFiniteColimits X.op := hX.1.admitsFiniteColimits_op
  have hYfin : AdmitsFiniteColimits Y.op := hY.1.admitsFiniteColimits_op
  obtain ⟨e', he', hee', he'e⟩ := exists_homotopyInverse he
  have hge : IsGeometricPushforward e := isGeometricPushforward_of_categoricalEquivalences he
  have hge' : IsGeometricPushforward e' := isGeometricPushforward_of_categoricalEquivalences he'
  -- Lift `e` along `truncationRestriction : Fun_*(X, Y) ⟶ Fun_*(τ≤n-1 X, τ≤n-1 Y)`.
  have hEqXY : (mapHomotopyCategory (truncationRestriction hXfin hYfin ((n : ℤ) - 1))).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (hY.2 X hX.1)).isEquivalence_mapHomotopyCategory
  obtain ⟨vf, ⟨hvfIso⟩⟩ := Functor.EssSurj.mem_essImage
    (F := mapHomotopyCategory (truncationRestriction hXfin hYfin ((n : ℤ) - 1)))
    (HomotopyCategory.mk (geometricVertex e hge))
  induction vf using HomotopyCategory.rec with
  | mk vf =>
    let f : X ⟶ Y := (functionSpaceVertexEquiv X Y).symm vf.val
    have hf : IsGeometricPushforward f := isGeometricPushforward_vertex vf
    have hvfEq : vf = geometricVertex f hf := by
      apply Subtype.ext
      exact (Equiv.apply_symm_apply (functionSpaceVertexEquiv X Y) vf.val).symm
    have hResF : AreHomotopic (truncatedObjectsMap f ((n : ℤ) - 1) (hf.isTruncatedObject_map hXfin _)) e := by
      have h1 : (mapHomotopyCategory (truncationRestriction hXfin hYfin ((n : ℤ) - 1))).obj
            (HomotopyCategory.mk vf) =
          HomotopyCategory.mk (geometricVertex
            (truncatedObjectsMap f ((n : ℤ) - 1) (hf.isTruncatedObject_map hXfin _))
            (hf.restrict_truncatedObjects hXfin hYfin _)) := by
        rw [mapHomotopyCategory_obj_mk, hvfEq, truncationRestriction_vertex]
      exact areHomotopic_of_geometricVertex_iso
        (hf := hf.restrict_truncatedObjects hXfin hYfin _) (hg := hge) ⟨eqToIso h1.symm ≪≫ hvfIso⟩
    -- Lift `e'` along `truncationRestriction : Fun_*(Y, X) ⟶ Fun_*(τ≤n-1 Y, τ≤n-1 X)`.
    have hEqYX : (mapHomotopyCategory (truncationRestriction hYfin hXfin ((n : ℤ) - 1))).IsEquivalence :=
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (hX.2 Y hY.1)).isEquivalence_mapHomotopyCategory
    obtain ⟨vg, ⟨hvgIso⟩⟩ := Functor.EssSurj.mem_essImage
      (F := mapHomotopyCategory (truncationRestriction hYfin hXfin ((n : ℤ) - 1)))
      (HomotopyCategory.mk (geometricVertex e' hge'))
    induction vg using HomotopyCategory.rec with
    | mk vg =>
      let g : Y ⟶ X := (functionSpaceVertexEquiv Y X).symm vg.val
      have hg : IsGeometricPushforward g := isGeometricPushforward_vertex vg
      have hvgEq : vg = geometricVertex g hg := by
        apply Subtype.ext
        exact (Equiv.apply_symm_apply (functionSpaceVertexEquiv Y X) vg.val).symm
      have hResG : AreHomotopic (truncatedObjectsMap g ((n : ℤ) - 1) (hg.isTruncatedObject_map hYfin _)) e' := by
        have h1 : (mapHomotopyCategory (truncationRestriction hYfin hXfin ((n : ℤ) - 1))).obj
              (HomotopyCategory.mk vg) =
            HomotopyCategory.mk (geometricVertex
              (truncatedObjectsMap g ((n : ℤ) - 1) (hg.isTruncatedObject_map hYfin _))
              (hg.restrict_truncatedObjects hYfin hXfin _)) := by
          rw [mapHomotopyCategory_obj_mk, hvgEq, truncationRestriction_vertex]
        exact areHomotopic_of_geometricVertex_iso
          (hf := hg.restrict_truncatedObjects hYfin hXfin _) (hg := hge') ⟨eqToIso h1.symm ≪≫ hvgIso⟩
      -- Show `AreHomotopic (f ≫ g) (𝟙 X)` via `hX.2 X hX.1`.
      have hfg : AreHomotopic (f ≫ g) (𝟙 X) := by
        have hEqXX : (mapHomotopyCategory (truncationRestriction hXfin hXfin ((n : ℤ) - 1))).IsEquivalence :=
          (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
            (hX.2 X hX.1)).isEquivalence_mapHomotopyCategory
        let rXX := truncationRestriction hXfin hXfin ((n : ℤ) - 1)
        have hIdX : IsGeometricPushforward (𝟙 X) :=
          isGeometricPushforward_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)
        have hResFG : AreHomotopic
            (truncatedObjectsMap (f ≫ g) ((n : ℤ) - 1) ((hf.comp hg).isTruncatedObject_map hXfin _))
            (truncatedObjectsMap (𝟙 X) ((n : ℤ) - 1) (hIdX.isTruncatedObject_map hXfin _)) := by
          rw [← truncatedObjectsMap_comp f g ((n : ℤ) - 1)
            (hf.isTruncatedObject_map hXfin _) (hg.isTruncatedObject_map hYfin _),
            truncatedObjectsMap_id]
          exact ((hResF.comp_right _).trans (hResG.comp_left e)).trans hee'
        obtain ⟨isoRes⟩ := geometricVertex_iso_of_areHomotopic (hf := (hf.comp hg).restrict_truncatedObjects hXfin hXfin _)
          (hg := hIdX.restrict_truncatedObjects hXfin hXfin _) hResFG
        let isoMap : (mapHomotopyCategory rXX).obj (HomotopyCategory.mk (geometricVertex (f ≫ g) (hf.comp hg))) ≅
            (mapHomotopyCategory rXX).obj (HomotopyCategory.mk (geometricVertex (𝟙 X) hIdX)) :=
          eqToIso (by rw [mapHomotopyCategory_obj_mk, truncationRestriction_vertex]) ≪≫ isoRes ≪≫
            eqToIso (by rw [mapHomotopyCategory_obj_mk, truncationRestriction_vertex])
        exact areHomotopic_of_geometricVertex_iso
          ⟨(Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory rXX)).preimageIso isoMap⟩
      -- Show `AreHomotopic (g ≫ f) (𝟙 Y)` via `hY.2 Y hY.1`.
      have hgf : AreHomotopic (g ≫ f) (𝟙 Y) := by
        have hEqYY : (mapHomotopyCategory (truncationRestriction hYfin hYfin ((n : ℤ) - 1))).IsEquivalence :=
          (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
            (hY.2 Y hY.1)).isEquivalence_mapHomotopyCategory
        let rYY := truncationRestriction hYfin hYfin ((n : ℤ) - 1)
        have hIdY : IsGeometricPushforward (𝟙 Y) :=
          isGeometricPushforward_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)
        have hResGF : AreHomotopic
            (truncatedObjectsMap (g ≫ f) ((n : ℤ) - 1) ((hg.comp hf).isTruncatedObject_map hYfin _))
            (truncatedObjectsMap (𝟙 Y) ((n : ℤ) - 1) (hIdY.isTruncatedObject_map hYfin _)) := by
          rw [← truncatedObjectsMap_comp g f ((n : ℤ) - 1)
            (hg.isTruncatedObject_map hYfin _) (hf.isTruncatedObject_map hXfin _),
            truncatedObjectsMap_id]
          exact ((hResG.comp_right _).trans (hResF.comp_left e')).trans he'e
        obtain ⟨isoRes⟩ := geometricVertex_iso_of_areHomotopic (hf := (hg.comp hf).restrict_truncatedObjects hYfin hYfin _)
          (hg := hIdY.restrict_truncatedObjects hYfin hYfin _) hResGF
        let isoMap : (mapHomotopyCategory rYY).obj (HomotopyCategory.mk (geometricVertex (g ≫ f) (hg.comp hf))) ≅
            (mapHomotopyCategory rYY).obj (HomotopyCategory.mk (geometricVertex (𝟙 Y) hIdY)) :=
          eqToIso (by rw [mapHomotopyCategory_obj_mk, truncationRestriction_vertex]) ≪≫ isoRes ≪≫
            eqToIso (by rw [mapHomotopyCategory_obj_mk, truncationRestriction_vertex])
        exact areHomotopic_of_geometricVertex_iso
          ⟨(Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory rYY)).preimageIso isoMap⟩
      exact ⟨f, (categoricalEquivalences_iff_exists_inverse f).2
        ⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hfg,
          (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hgf⟩⟩

/-! ### Section 2: Ambient universe descent for ∞-topoi and lift for topological localizations -/

private theorem isCocartesianEdge_of_ulift_any {X Y : SSet.{v}} (p : X ⟶ Y)
    (e : (Δ[1] : SSet.{v}) ⟶ X)
    (he : IsCocartesianEdge ((SSet.uliftFunctor.{w, v}).map p)
      ((LeanFormalizations.Quasicategories.uliftStdIso.{v, w} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{w, v}).map e)) :
    IsCocartesianEdge p e := by
  let L := SSet.uliftFunctor.{w, v}
  let ff := fullyFaithfulSSetULift.{v, w}
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn p e).2
  intro n d c sq hed
  let m := 0 + n + 2
  let A := LeanFormalizations.Quasicategories.uliftHornIso.{v, w} m 0
  let B := LeanFormalizations.Quasicategories.uliftStdIso.{v, w} ⦋m⦌
  have hAB : A.inv ≫ L.map (horn m 0).ι = (horn m 0).ι ≫ B.inv := by
    dsimp only [A, B, m]
    rw [Iso.inv_comp_eq, ← Category.assoc, LeanFormalizations.Quasicategories.uliftHornIso_ι,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hsqL : CommSq (A.inv ≫ L.map d) (horn m 0).ι (L.map p) (B.inv ≫ L.map c) := by
    refine ⟨?_⟩
    rw [Category.assoc, ← L.map_comp, sq.w, L.map_comp, ← Category.assoc, hAB, Category.assoc]
  have hEdgeFwd : (LeanFormalizations.Quasicategories.uliftStdIso.{v, w} ⦋1⦌).hom ≫
        LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{max v w} n =
      L.map (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{v} n) ≫ A.hom := by
    apply (cancel_mono (horn (0 + n + 2) 0).ι).1
    dsimp only [A, m]
    rw [Category.assoc, Category.assoc, LeanFormalizations.Quasicategories.uliftHornIso_ι,
      ← Functor.map_comp_assoc,
      LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι,
      LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
    rfl
  have hEdgeA : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{max v w} n ≫ A.inv =
      (LeanFormalizations.Quasicategories.uliftStdIso.{v, w} ⦋1⦌).inv ≫
        L.map (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{v} n) := by
    rw [Iso.comp_inv_eq, Category.assoc, ← hEdgeFwd, Iso.inv_hom_id_assoc]
  have hedL : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{max v w} n ≫
        (A.inv ≫ L.map d) =
      (LeanFormalizations.Quasicategories.uliftStdIso.{v, w} ⦋1⦌).inv ≫ L.map e := by
    rw [← Category.assoc, hEdgeA, Category.assoc, ← L.map_comp, hed]
  obtain ⟨k⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 he n hsqL hedL).exists_lift
  refine CommSq.HasLift.mk' ⟨ff.preimage (B.hom ≫ k.l), ?_, ?_⟩
  · apply ff.map_injective
    rw [L.map_comp, ff.map_preimage, ← Category.assoc,
      ← LeanFormalizations.Quasicategories.uliftHornIso_ι, Category.assoc, k.fac_left]
    exact A.hom_inv_id_assoc _
  · apply ff.map_injective
    rw [L.map_comp, ff.map_preimage, Category.assoc, k.fac_right]
    exact B.hom_inv_id_assoc _

set_option maxHeartbeats 600000 in
/-- `SSet.uliftFunctor.{w, v}` reflects `IsQuasicategoryLeftAdjoint` for arbitrary universes. -/
private theorem isQuasicategoryLeftAdjoint_of_uliftFunctor_map_any {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} {G : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint ((SSet.uliftFunctor.{w, v}).map F)
      ((SSet.uliftFunctor.{w, v}).map G)) :
    IsQuasicategoryLeftAdjoint F G := by
  let L := SSet.uliftFunctor.{w, v}
  let ff := fullyFaithfulSSetULift.{v, w}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : PreservesLimitsOfShape WalkingCospan L := by
    unfold L SSet.uliftFunctor; infer_instance
  let M := CartesianIntervalCorrespondence.correspondence G
  have hM : IsCartesianFibration M.projection :=
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence G
  have hMG : M.IsAssociatedRight G := CartesianIntervalCorrespondence.isAssociatedRight G
  let pL : L.obj M.total ⟶ (Δ[1] : SSet.{max v w}) :=
    L.map M.projection ≫ (uliftStdIso.{v, w} ⦋1⦌).hom
  have hpL : IsCartesianFibration pL :=
    AdjunctionUniverseLift.isCartesianFibration_comp_iso (L.map M.projection) (uliftStdIso.{v, w} ⦋1⦌)
      (AdjunctionUniverseLift.isCartesianFibration_ulift M.projection hM)
  let fiberIso (i : Fin 2) : L.obj (correspondenceFiber M.projection i) ≅
      correspondenceFiber pL i := by
    have pb := (IsPullback.of_hasPullback M.projection
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{v}) ⟶ Δ[1])).map L
    have pb' : IsPullback (L.map (pullback.fst M.projection _))
        (L.map (pullback.snd M.projection _) ≫ (uliftStdIso.{v, w} ⦋0⦌).hom)
        pL (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{max v w}) ⟶ Δ[1]) :=
      pb.of_iso (Iso.refl _) (Iso.refl _) (uliftStdIso.{v, w} ⦋0⦌) (uliftStdIso.{v, w} ⦋1⦌)
        (by simp) (by simp) (by simp [pL]) (by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl)
    exact pb'.isoPullback
  let M_L : IntervalCorrespondence (L.obj C) (L.obj D) :=
    { total := L.obj M.total
      projection := pL
      source := L.map M.source ≫ (fiberIso 0).hom
      target := L.map M.target ≫ (fiberIso 1).hom
      sourceEquivalence := categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map M.sourceEquivalence)
        (categoricalEquivalences.of_isIso _)
      targetEquivalence := categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map M.targetEquivalence)
        (categoricalEquivalences.of_isIso _) }
  have hSrcInc : M_L.sourceInclusion = L.map M.sourceInclusion := by
    change (L.map M.source ≫ (fiberIso 0).hom) ≫ pullback.fst _ _ = L.map (M.source ≫ pullback.fst _ _)
    rw [Category.assoc, IsPullback.isoPullback_hom_fst, L.map_comp]
  have hTgtInc : M_L.targetInclusion = L.map M.targetInclusion := by
    change (L.map M.target ≫ (fiberIso 1).hom) ≫ pullback.fst _ _ = L.map (M.target ≫ pullback.fst _ _)
    rw [Category.assoc, IsPullback.isoPullback_hom_fst, L.map_comp]
  have hM_LG : M_L.IsAssociatedRight (L.map G) := by
    obtain ⟨R, hR⟩ := hMG
    refine ⟨⟨(AdjunctionUniverseLift.uliftIntervalProdIso D).hom ≫ L.map R.hom, ?_, ?_, ?_⟩, fun y ↦ ?_⟩
    · rw [Category.assoc, ← L.map_comp_assoc, R.over, AdjunctionUniverseLift.uliftIntervalProdIso_snd]
    · have hAt0 : ι₀ ≫ R.hom = G ≫ M.sourceInclusion := R.atSource
      change (ι₀ ≫ (AdjunctionUniverseLift.uliftIntervalProdIso D).hom) ≫ L.map R.hom = _
      rw [AdjunctionUniverseLift.uliftIntervalProdIso_ι₀, ← L.map_comp, hAt0, L.map_comp, hSrcInc]
    · have hAt1 : ι₁ ≫ R.hom = M.targetInclusion := R.atTarget
      change (ι₁ ≫ (AdjunctionUniverseLift.uliftIntervalProdIso D).hom) ≫ L.map R.hom = _
      rw [AdjunctionUniverseLift.uliftIntervalProdIso_ι₁, ← L.map_comp, hAt1, hTgtInc]
    · obtain ⟨y, rfl⟩ := ULift.up_surjective y
      let y' : (L.obj D) _⦋0⦌ := ULift.up y
      have hEdge : IntervalCorrespondence.intervalEdge y' ≫
          (AdjunctionUniverseLift.uliftIntervalProdIso D).hom ≫ L.map R.hom =
          (uliftStdIso.{v, w} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge y ≫ R.hom) := by
        rw [← Category.assoc, AdjunctionUniverseLift.uliftIntervalProdIso_intervalEdge D y,
          Category.assoc, ← L.map_comp]
      change IsCartesianEdge pL (IntervalCorrespondence.intervalEdge y' ≫ _)
      rw [hEdge]
      exact (AdjunctionUniverseLift.isCartesianEdge_comp_iso_iff (L.map M.projection)
        (uliftStdIso.{v, w} ⦋1⦌) _).2 (AdjunctionUniverseLift.isCartesianEdge_ulift M.projection _ (hR y))
  obtain ⟨A, hAF, hAG⟩ := h
  obtain ⟨W, a, b, hW, _, ha, hb, wa, wb, ha₀, hb₀, ha₁, hb₁⟩ :=
    CartesianIntervalCorrespondence.exists_commonCartesianIntervalCorrespondence
      A.toIntervalCorrespondence M_L (L.map G) A.cartesian hpL hAG hM_LG
  have hWF := (isAssociatedLeft_iff_of_equivalence W A.toIntervalCorrespondence a (L.map F)
    wa ha₀ ha₁ ha hW A.cartesian).2 hAF
  have hM_LF : M_L.IsAssociatedLeft (L.map F) :=
    (isAssociatedLeft_iff_of_equivalence W M_L b (L.map F) wb hb₀ hb₁ hb hW hpL).1 hWF
  obtain ⟨H_L, hH_L⟩ := hM_LF
  let H_hom : C ⊗ (Δ[1] : SSet.{v}) ⟶ M.total :=
    ff.preimage ((AdjunctionUniverseLift.uliftIntervalProdIso C).inv ≫ H_L.hom)
  have hH_hom : L.map H_hom = (AdjunctionUniverseLift.uliftIntervalProdIso C).inv ≫ H_L.hom :=
    ff.map_preimage _
  have hMF : M.IsAssociatedLeft F := by
    refine ⟨⟨H_hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · apply ff.map_injective
      apply (cancel_mono (uliftStdIso.{v, w} ⦋1⦌).hom).1
      rw [L.map_comp, Category.assoc, hH_hom, Category.assoc]
      change (AdjunctionUniverseLift.uliftIntervalProdIso C).inv ≫ H_L.hom ≫ pL = _
      rw [H_L.over, ← AdjunctionUniverseLift.uliftIntervalProdIso_snd, Iso.inv_hom_id_assoc]
    · have hAt0 : ι₀ ≫ H_L.hom = M_L.sourceInclusion := H_L.atSource
      apply ff.map_injective
      rw [L.map_comp, hH_hom, ← Category.assoc]
      change (L.map ι₀ ≫ (AdjunctionUniverseLift.uliftIntervalProdIso C).inv) ≫ H_L.hom = _
      rw [← AdjunctionUniverseLift.uliftIntervalProdIso_ι₀, Category.assoc, Category.assoc,
        Iso.hom_inv_id_assoc, hAt0, hSrcInc]
    · have hAt1 : ι₁ ≫ H_L.hom = L.map F ≫ M_L.targetInclusion := H_L.atTarget
      apply ff.map_injective
      rw [L.map_comp, hH_hom, ← Category.assoc]
      change (L.map ι₁ ≫ (AdjunctionUniverseLift.uliftIntervalProdIso C).inv) ≫ H_L.hom = _
      rw [← AdjunctionUniverseLift.uliftIntervalProdIso_ι₁, Category.assoc, Category.assoc,
        Iso.hom_inv_id_assoc, hAt1, hTgtInc, ← L.map_comp]
    · apply isCocartesianEdge_of_ulift_any M.projection
      let x' : (L.obj C) _⦋0⦌ := ULift.up x
      have hEdge₀ : ((uliftStdIso.{v, w} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge x)) ≫
          (AdjunctionUniverseLift.uliftIntervalProdIso C).inv = IntervalCorrespondence.intervalEdge x' := by
        apply (cancel_mono (AdjunctionUniverseLift.uliftIntervalProdIso C).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact (AdjunctionUniverseLift.uliftIntervalProdIso_intervalEdge C x).symm
      have hEdge : (uliftStdIso.{v, w} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge x ≫ H_hom) =
          IntervalCorrespondence.intervalEdge x' ≫ H_L.hom := by
        rw [L.map_comp, hH_hom, ← Category.assoc, ← Category.assoc, hEdge₀]
      rw [hEdge]
      exact (AdjunctionUniverseLift.isCocartesianEdge_comp_iso_iff (L.map M.projection)
        (uliftStdIso.{v, w} ⦋1⦌) _).1 (hH_L x')
  exact (isQuasicategoryLeftAdjoint_iff_isAssociatedLeft_correspondence F G).2 hMF

/-- The `SSet.uliftFunctor` image of a full subcategory is isomorphic to the full subcategory on
the lifted property. -/
private def uliftFullSubcategoryIso {C : SSet.{v}}
    (P : ObjectProperty C.HomotopyCategory)
    (Q : ObjectProperty ((SSet.uliftFunctor.{w, v}).obj C).HomotopyCategory)
    (hPQ : ∀ x : C _⦋0⦌, P (HomotopyCategory.mk x) ↔ Q (HomotopyCategory.mk (ULift.up x))) :
    (SSet.uliftFunctor.{w, v}).obj (fullSubcategory C P : SSet.{v}) ≅
      (fullSubcategory ((SSet.uliftFunctor.{w, v}).obj C) Q : SSet.{max v w}) where
  hom :=
    { app _ := TypeCat.ofHom fun x ↦
        ⟨ULift.up x.down.val, fun α ↦ (hPQ _).1 (x.down.property α)⟩
      naturality _ _ _ := rfl }
  inv :=
    { app _ := TypeCat.ofHom fun x ↦
        ULift.up ⟨x.val.down, fun α ↦ (hPQ _).2 (x.property α)⟩
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

private theorem uliftFullSubcategoryIso_hom_ι {C : SSet.{v}}
    (P : ObjectProperty C.HomotopyCategory)
    (Q : ObjectProperty ((SSet.uliftFunctor.{w, v}).obj C).HomotopyCategory)
    (hPQ : ∀ x : C _⦋0⦌, P (HomotopyCategory.mk x) ↔ Q (HomotopyCategory.mk (ULift.up x))) :
    (uliftFullSubcategoryIso P Q hPQ).hom ≫ (fullSubcategory _ Q).ι =
      (SSet.uliftFunctor.{w, v}).map (fullSubcategory C P).ι :=
  rfl

/-- `τ≤k` commutes with `SSet.uliftFunctor.{w, v}`. -/
def truncatedObjectsUliftIso (C : SSet.{v}) [C.Quasicategory] (k : ℤ) :
    (SSet.uliftFunctor.{w, v}).obj (truncatedObjects k C : SSet.{v}) ≅
      (truncatedObjects k ((SSet.uliftFunctor.{w, v}).obj C) : SSet.{max v w}) :=
  uliftFullSubcategoryIso (truncatedObjectProperty k C)
    (truncatedObjectProperty k ((SSet.uliftFunctor.{w, v}).obj C))
    (fun x ↦ (isTruncatedObject_uliftFunctor_iff.{v, w} (k := k) x).symm)

/-- **Ambient universe descent for ∞-topoi.** Every `IsInfinityTopos.{u, v} X` is categorically
equivalent to `PresheafAmbient.ambientLift.{u, v}.obj X₀` for an `X₀ : SSet.{u + 1}` with
`IsInfinityTopos.{u, u + 1} X₀`. -/
theorem exists_ambientLift_isInfinityTopos {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) :
    ∃ (X₀ : SSet.{u + 1}) (_ : X₀.Quasicategory), IsInfinityTopos.{u, u + 1} X₀ ∧
      ∃ e : PresheafAmbient.ambientLift.{u, v}.obj X₀ ⟶ X, categoricalEquivalences e := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨A, hA, L, G, hAdj, hGff, hLex, κ, hκCont⟩ := hX
  let U := PresheafAmbient.ambientLift.{u, v}
  let ff := fullyFaithfulSSetULift.{u + 1, v}
  let P : SSet.{u + 1} := presheaves A
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (U.obj P).Quasicategory := (quasicategory_ulift_iff P).2 inferInstance
  let prop : ObjectProperty P.HomotopyCategory := fun p ↦
    fullVertexImageObjects G (HomotopyCategory.mk (ULift.up (HomotopyCategory.objEquiv p)))
  let X₀Sub : P.Subcomplex := fullSubcategory P prop
  let X₀ : SSet.{u + 1} := X₀Sub.toSSet
  let : X₀.Quasicategory := fullSubcategory_quasicategory _
  let : (U.obj X₀).Quasicategory := (quasicategory_ulift_iff X₀).2 inferInstance
  let : (fullVertexImage G : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  let eImg : U.obj X₀ ≅ (fullVertexImage G : SSet.{max (u + 1) v}) :=
    uliftFullSubcategoryIso prop (fullVertexImageObjects G) (fun _ ↦ Iff.rfl)
  have heImgι : eImg.hom ≫ (fullVertexImage G).ι = U.map X₀Sub.ι :=
    uliftFullSubcategoryIso_hom_ι _ _ _
  have hToImg : categoricalEquivalences (toFullVertexImage G) :=
    ((isCategoricalEquivalence_toFullVertexImage_iff G).2 hGff).categoricalEquivalences
  let eTo : X ⟶ U.obj X₀ := toFullVertexImage G ≫ eImg.inv
  have heTo : categoricalEquivalences eTo :=
    categoricalEquivalences.comp_mem _ _ hToImg (categoricalEquivalences.of_isIso _)
  obtain ⟨eFrom, heFrom, heToFrom, heFromTo⟩ := exists_homotopyInverse heTo
  let L₀ : P ⟶ X₀ := ff.preimage (L ≫ eTo)
  have hL₀ : U.map L₀ = L ≫ eTo := ff.map_preimage _
  have hG₀ : AreHomotopic (U.map X₀Sub.ι) (eFrom ≫ G) := by
    have h1 : eTo ≫ U.map X₀Sub.ι = G := by
      dsimp only [eTo]
      rw [Category.assoc, ← heImgι, Iso.inv_hom_id_assoc]
      exact toFullVertexImage_ι G
    have h2 : AreHomotopic (eFrom ≫ eTo ≫ U.map X₀Sub.ι) (𝟙 _ ≫ U.map X₀Sub.ι) := by
      rw [← Category.assoc]
      exact heFromTo.comp_right _
    rw [h1, Category.id_comp] at h2
    exact h2.symm
  have hAdjU : IsQuasicategoryLeftAdjoint (U.map L₀) (U.map X₀Sub.ι) := by
    rw [hL₀]
    exact (isQuasicategoryLeftAdjoint_comp L eTo G eFrom hAdj
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id heToFrom heFromTo)).of_areHomotopic_right
        hG₀.symm
  have hAdj₀ : IsQuasicategoryLeftAdjoint L₀ X₀Sub.ι :=
    isQuasicategoryLeftAdjoint_of_uliftFunctor_map_any hAdjU
  have hLex₀ : IsLeftExact L₀ := by
    rw [← isLeftExact_ulift_iff.{u + 1, v} L₀, hL₀]
    exact hLex.comp (isLeftExact_of_categoricalEquivalences heTo)
  have hCont₀ : IsKappaContinuousOfSize.{u} (L₀ ≫ X₀Sub.ι) κ := by
    refine ⟨inferInstance, inferInstance, hκCont.isRegular, ?_, ?_⟩
    · intro K hKs hK d
      have hK' : IsKappaFiltered (U.obj K) κ :=
        (isKappaFiltered_iff_shared (U.obj K) κ).2
          ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K κ).2
            ((isKappaFiltered_iff_shared K κ).1 hK))
      have : FunctorToTypes.Small.{u} (U.obj K) := IndAmbient.small_lift K
      obtain ⟨c', hc'Fac, hc'Colim⟩ := hκCont.exists_colimit hK' (U.map d)
      let c : simplicialRightCone K ⟶ P := IndAmbient.descendCone.{u + 1, v} c'
      have hcLift : IndAmbient.liftCone.{u + 1, v} c = c' := IndAmbient.liftCone_descendCone c'
      refine ⟨c, ?_, (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, v} c).1 (hcLift ▸ hc'Colim)⟩
      apply ff.map_injective
      exact (IndAmbient.liftCone_diagram.{u + 1, v} c).symm.trans (by rw [hcLift, hc'Fac])
    · intro K hKs hK c hc
      have hK' : IsKappaFiltered (U.obj K) κ :=
        (isKappaFiltered_iff_shared (U.obj K) κ).2
          ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K κ).2
            ((isKappaFiltered_iff_shared K κ).1 hK))
      have : FunctorToTypes.Small.{u} (U.obj K) := IndAmbient.small_lift K
      have hc' : IsColimitDiagram (IndAmbient.liftCone.{u + 1, v} c) :=
        (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, v} c).2 hc
      have hLG : AreHomotopic (U.map (L₀ ≫ X₀Sub.ι)) (L ≫ G) := by
        rw [U.map_comp, hL₀, Category.assoc]
        have h1 : eTo ≫ U.map X₀Sub.ι = G := by
          dsimp only [eTo]
          rw [Category.assoc, ← heImgι, Iso.inv_hom_id_assoc]
          exact toFullVertexImage_ι G
        rw [h1]
        exact .refl _
      have hColimLG : IsColimitDiagram (IndAmbient.liftCone.{u + 1, v} c ≫ (L ≫ G)) :=
        hκCont.preserves_colimit hK' _ hc'
      have hColimU : IsColimitDiagram (IndAmbient.liftCone.{u + 1, v} (c ≫ (L₀ ≫ X₀Sub.ι))) := by
        have hComp : IndAmbient.liftCone.{u + 1, v} (c ≫ (L₀ ≫ X₀Sub.ι)) =
            IndAmbient.liftCone.{u + 1, v} c ≫ U.map (L₀ ≫ X₀Sub.ι) := by
          dsimp only [IndAmbient.liftCone]
          rw [Functor.map_comp, Category.assoc]
        rw [hComp]
        exact (isColimitDiagram_comp_iff_of_areHomotopic hLG _).2 hColimLG
      exact (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, v} _).1 hColimU
  have hX₀Top : IsInfinityTopos.{u, u + 1} X₀ := by
    let eP : PresheafAmbient.presheaves.{u, u + 1} A ≅ P :=
      uliftFunctorSelfIso.{u + 1} P
    let : (PresheafAmbient.presheaves.{u, u + 1} A).Quasicategory :=
      (quasicategory_ulift_iff P).2 inferInstance
    have hAdjP : IsQuasicategoryLeftAdjoint (eP.hom ≫ L₀) (X₀Sub.ι ≫ eP.inv) :=
      isQuasicategoryLeftAdjoint_comp eP.hom L₀ eP.inv X₀Sub.ι
        (isQuasicategoryLeftAdjoint_of_iso eP) hAdj₀
    have hFFP : SimplicialMap.IsFullyFaithful (X₀Sub.ι ≫ eP.inv) :=
      (isFullyFaithful_fullSubcategory_ι prop).comp
        (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
          (categoricalEquivalences.of_isIso _))
    have hLexP : IsLeftExact (eP.hom ≫ L₀) :=
      (isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)).comp hLex₀
    have hContP : IsKappaContinuousOfSize.{u} ((eP.hom ≫ L₀) ≫ (X₀Sub.ι ≫ eP.inv)) κ := by
      refine ⟨inferInstance, inferInstance, hCont₀.isRegular, ?_, ?_⟩
      · intro K hKs hK d
        obtain ⟨c, hcFac, hcColim⟩ := hCont₀.exists_colimit hK (d ≫ eP.hom)
        refine ⟨c ≫ eP.inv, ?_,
          (isColimitDiagram_comp_iff_of_categoricalEquivalences
            (categoricalEquivalences.of_isIso eP.inv) c).2 hcColim⟩
        rw [← Category.assoc, hcFac, Category.assoc, eP.hom_inv_id, Category.comp_id]
      · intro K hKs hK c hc
        have hc1 : IsColimitDiagram (c ≫ eP.hom) :=
          (isColimitDiagram_comp_iff_of_categoricalEquivalences
            (categoricalEquivalences.of_isIso eP.hom) c).2 hc
        have hc2 : IsColimitDiagram ((c ≫ eP.hom) ≫ (L₀ ≫ X₀Sub.ι)) :=
          hCont₀.preserves_colimit hK _ hc1
        have hc3 : IsColimitDiagram (((c ≫ eP.hom) ≫ (L₀ ≫ X₀Sub.ι)) ≫ eP.inv) :=
          (isColimitDiagram_comp_iff_of_categoricalEquivalences
            (categoricalEquivalences.of_isIso eP.inv) _).2 hc2
        simpa only [Category.assoc] using hc3
    exact ⟨A, hA, eP.hom ≫ L₀, X₀Sub.ι ≫ eP.inv, hAdjP, hFFP, hLexP, κ, hContP⟩
  exact ⟨X₀, inferInstance, hX₀Top, eFrom, heFrom⟩

private theorem isEquivalenceEdge_uliftStdMapEquiv_iff {A : SSet.{v}} [A.Quasicategory]
    (f : (Δ[1] : SSet.{v}) ⟶ A) :
    let : ((SSet.uliftFunctor.{w, v}).obj A).Quasicategory :=
      (quasicategory_ulift_iff A).2 inferInstance
    IsEquivalenceEdge (uliftStdMapEquiv.{v, w} ⦋1⦌ A f) ↔ IsEquivalenceEdge f := by
  let U := SSet.uliftFunctor.{w, v}
  let : (U.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  have h1 : IsEquivalenceEdge (uliftStdMapEquiv.{v, w} ⦋1⦌ A f) ↔
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (uliftStdMapEquiv.{v, w} ⦋1⦌ A f)))) :=
    Iff.rfl
  have h2 : IsEquivalenceEdge f ↔ IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f))) :=
    Iff.rfl
  rw [h1, h2]
  have hEdge : (Edge.mk' (SSet.yonedaEquiv (uliftStdMapEquiv.{v, w} ⦋1⦌ A f))).edge =
      ULift.up (SSet.yonedaEquiv f) := rfl
  let F : A.HomotopyCategory ⥤ (U.obj A).HomotopyCategory :=
    SSet.Truncated.HomotopyCategory.lift (V := (SSet.truncation 2).obj A)
      (fun x ↦ HomotopyCategory.mk (ULift.up x))
      (fun {x y} e ↦ HomotopyCategory.homMk
        (Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)))
      (fun x ↦ by
        have hId : Edge.mk (X := U.obj A) (x₀ := ULift.up x) (x₁ := ULift.up x)
            (ULift.up ((SSet.Truncated.Edge.id x).edge))
            (congrArg ULift.up (SSet.Truncated.Edge.id x).src_eq)
            (congrArg ULift.up (SSet.Truncated.Edge.id x).tgt_eq) =
            Edge.id (X := U.obj A) (ULift.up x) := Edge.ext rfl
        rw [hId]; exact HomotopyCategory.homMk_id _)
      (fun cs ↦ HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (ULift.up cs.simplex)
          (congrArg ULift.up cs.d₂) (congrArg ULift.up cs.d₀) (congrArg ULift.up cs.d₁)))
  let G : (U.obj A).HomotopyCategory ⥤ A.HomotopyCategory :=
    SSet.Truncated.HomotopyCategory.lift (V := (SSet.truncation 2).obj (U.obj A))
      (fun x ↦ HomotopyCategory.mk x.down)
      (fun {x y} e ↦ HomotopyCategory.homMk
        (Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)))
      (fun x ↦ by
        have hId : Edge.mk (X := A) (x₀ := x.down) (x₁ := x.down)
            ((SSet.Truncated.Edge.id x).edge.down)
            (congrArg ULift.down (SSet.Truncated.Edge.id x).src_eq)
            (congrArg ULift.down (SSet.Truncated.Edge.id x).tgt_eq) =
            Edge.id (X := A) x.down := Edge.ext rfl
        rw [hId]; exact HomotopyCategory.homMk_id _)
      (fun cs ↦ HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk cs.simplex.down
          (congrArg ULift.down cs.d₂) (congrArg ULift.down cs.d₀) (congrArg ULift.down cs.d₁)))
  have hMap : F.map (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f))) =
      HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (uliftStdMapEquiv.{v, w} ⦋1⦌ A f))) := by
    change HomotopyCategory.homMk (Edge.mk (X := U.obj A) (ULift.up (SSet.yonedaEquiv f)) _ _) = _
    congr 1
  have hMapInv : G.map (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (uliftStdMapEquiv.{v, w} ⦋1⦌ A f)))) =
      HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f)) := by
    change HomotopyCategory.homMk (Edge.mk (X := A) _ _ _) = _
    rfl
  constructor
  · intro hi
    rw [← hMapInv]
    exact Functor.map_isIso G _
  · intro hi
    rw [← hMap]
    exact Functor.map_isIso F _

private theorem liftArrowFamily_minSquare {A : SSet.{v}} (f : (Δ[1] : SSet.{v}) ⟶ A) :
    liftArrowFamily.{v, w} (minSquare f) =
      minSquare (uliftStdMapEquiv.{v, w} ⦋1⦌ A f) := by
  apply uncurry_injective
  rw [uncurry_liftArrowFamily]
  dsimp only [minSquare]
  rw [uncurry_curry, uncurry_curry, Functor.map_comp, uliftStdMapEquiv_apply,
    ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  let g : ((Δ[1] : SSet.{max v w}) ⊗ Δ[1]) ⟶ (SSet.uliftFunctor.{w, v}).obj (Δ[1] ⊗ Δ[1]) :=
    { app d := TypeCat.ofHom fun z ↦
        ULift.up (((uliftStdIso.{v, w} ⦋1⦌).inv.app d z.1).down,
          ((uliftStdIso.{v, w} ⦋1⦌).inv.app d z.2).down)
      naturality _ _ _ := rfl }
  have hg : ((uliftStdIso.{v, w} ⦋1⦌).inv ⊗ₘ (uliftStdIso.{v, w} ⦋1⦌).inv) ≫
        Functor.LaxMonoidal.μ (SSet.uliftFunctor.{w, v}) Δ[1] Δ[1] = g := by
    apply liftProd_ext
    · rw [Category.assoc, Functor.Monoidal.μ_fst, tensorHom_fst]; rfl
    · rw [Category.assoc, Functor.Monoidal.μ_snd, tensorHom_snd]; rfl
  rw [hg]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
  apply ULift.ext
  apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
  funext i; rfl

private theorem uliftStdMapEquiv_mem_monomorphismArrows {A : SSet.{v}} [A.Quasicategory]
    (hCart : IsCartesianFibration (arrowEndpoint A 1))
    {f : (Δ[1] : SSet.{v}) ⟶ A} (hf : f ∈ monomorphismArrows A) :
    let : ((SSet.uliftFunctor.{w, v}).obj A).Quasicategory :=
      (quasicategory_ulift_iff A).2 inferInstance
    uliftStdMapEquiv.{v, w} ⦋1⦌ A f ∈ monomorphismArrows ((SSet.uliftFunctor.{w, v}).obj A) := by
  let : ((SSet.uliftFunctor.{w, v}).obj A).Quasicategory :=
    (quasicategory_ulift_iff A).2 inferInstance
  have hMin : IsCartesianEdge (arrowEndpoint A 1) (minSquare f) := by
    have h := (isMonomorphism_iff_isCartesianEdge_minSquare hCart
      (Edge.mk' (SSet.yonedaEquiv f))).1 hf
    rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at h
  have hMinU : IsCartesianEdge (arrowEndpoint ((SSet.uliftFunctor.{w, v}).obj A) 1)
      (minSquare (uliftStdMapEquiv.{v, w} ⦋1⦌ A f)) := by
    rw [← liftArrowFamily_minSquare]
    exact (ulift_isCartesianEdge_arrowTarget_iff (minSquare f)).2 hMin
  refine isMonomorphism_of_isCartesianEdge_minSquare _ ?_
  rwa [Edge.mk'_edge, Equiv.symm_apply_apply]

/-- Lifting a topological localization of `presheaves C` along `PresheafAmbient.ambientLift.{u, v}`
yields a topological localization of `PresheafAmbient.presheaves.{u, v} C`. -/
theorem isTopologicalLocalization_ambientLift_presheaves {C : SSet.{u}} [C.Quasicategory]
    {Y : SSet.{u + 1}} [Y.Quasicategory] {L : presheaves C ⟶ Y}
    (hL : IsTopologicalLocalization.{u + 1, u} L) :
    IsTopologicalLocalization.{max (u + 1) v, u}
      (PresheafAmbient.ambientLift.{u, v}.map L :
        PresheafAmbient.presheaves.{u, v} C ⟶ PresheafAmbient.ambientLift.{u, v}.obj Y) := by
  let U := PresheafAmbient.ambientLift.{u, v}
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (U.obj (presheaves C)).Quasicategory :=
    (quasicategory_ulift_iff (presheaves C)).2 inferInstance
  let : (U.obj Y).Quasicategory := (quasicategory_ulift_iff Y).2 inferInstance
  have hLocU : IsLocalizationFunctor (U.map L) := hL.1.ulift
  have hPColim : PresheafAmbient.AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u, v} C) :=
    admitsSmallColimits_presheaves C
  have hYColim : PresheafAmbient.AdmitsSmallColimits.{u} (U.obj Y) := fun d ↦
    hLocU.hasColimitsOfShape (fun p ↦ hPColim p) d
  have hLPres : PresheafAmbient.PreservesSmallColimits.{u} (U.map L) := by
    obtain ⟨R, hAdj, -⟩ := hLocU
    exact fun q hq ↦ hAdj.isColimitDiagram_comp q hq
  have hSatU : IsStronglySaturated.{max (u + 1) v, u} (invertedArrows (U.map L)) := by
    have hEq : {f | IsEquivalenceEdge (f ≫ U.map L)} = invertedArrows (U.map L) := by
      ext f
      exact isIso_homMk_iff_nonempty_invStruct _
    rw [← hEq]
    exact isStronglySaturated_equivalenceKernel (U.map L) hPColim hYColim hLPres
  have hLex₀ : IsLeftExact L :=
    isLeftExact_of_isTopologicalLocalization L (presheaves_hasFiniteLimits C) hL
  have hLexU : IsLeftExact (U.map L) := (isLeftExact_ulift_iff.{u + 1, v} L).2 hLex₀
  have hPbU : IsPullbackStableArrowClass (invertedArrows (U.map L)) :=
    hLexU.isPullbackStable_invertedArrows
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
        (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C))
  have hInvIff (f₀ : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) :
      uliftStdMapEquiv.{u + 1, v} ⦋1⦌ (presheaves C) f₀ ∈ invertedArrows (U.map L) ↔
        f₀ ∈ invertedArrows L := by
    change Nonempty _ ↔ Nonempty _
    rw [← isIso_homMk_iff_nonempty_invStruct, ← isIso_homMk_iff_nonempty_invStruct]
    change IsEquivalenceEdge (uliftStdMapEquiv.{u + 1, v} ⦋1⦌ (presheaves C) f₀ ≫ U.map L) ↔
      IsEquivalenceEdge (f₀ ≫ L)
    have hPost : uliftStdMapEquiv.{u + 1, v} ⦋1⦌ (presheaves C) f₀ ≫ U.map L =
        uliftStdMapEquiv.{u + 1, v} ⦋1⦌ Y (f₀ ≫ L) := by
      rw [uliftStdMapEquiv_apply, uliftStdMapEquiv_apply, Category.assoc, ← Functor.map_comp]
    rw [hPost]
    exact isEquivalenceEdge_uliftStdMapEquiv_iff.{u + 1, v} (f₀ ≫ L)
  obtain ⟨M₀, hM₀sub, hM₀mono, hM₀gen⟩ := hL.2.exists_monomorphism_generators
  let M : Set ((Δ[1] : SSet.{max (u + 1) v}) ⟶ PresheafAmbient.presheaves.{u, v} C) :=
    uliftStdMapEquiv.{u + 1, v} ⦋1⦌ (presheaves C) '' M₀
  have hMsub : M ⊆ invertedArrows (U.map L) := by
    rintro _ ⟨f₀, hf₀, rfl⟩
    exact (hInvIff f₀).2 (hM₀sub hf₀)
  have hCartP : IsCartesianFibration (arrowEndpoint (presheaves C) 1) :=
    isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun p ↦
      presheaves_hasFiniteLimits C (Λ[2, 2] : SSet.{u + 1}) p
  have hMmono : M ⊆ monomorphismArrows (PresheafAmbient.presheaves.{u, v} C) := by
    rintro _ ⟨f₀, hf₀, rfl⟩
    exact uliftStdMapEquiv_mem_monomorphismArrows hCartP (hM₀mono hf₀)
  have hMgen : stronglySaturatedClosure.{max (u + 1) v, u} M = invertedArrows (U.map L) := by
    apply Set.Subset.antisymm
    · exact (stronglySaturatedClosure_subset_iff hSatU).2 hMsub
    · intro f hf
      let f₀ := (uliftStdMapEquiv.{u + 1, v} ⦋1⦌ (presheaves C)).symm f
      have hf₀ : uliftStdMapEquiv.{u + 1, v} ⦋1⦌ (presheaves C) f₀ = f :=
        Equiv.apply_symm_apply _ f
      rw [← hf₀] at hf ⊢
      have hf₀Inv : f₀ ∈ invertedArrows L := (hInvIff f₀).1 hf
      rw [← hM₀gen] at hf₀Inv
      have hSub₀ : M₀ ⊆ {g | uliftStdMapEquiv.{u + 1, v} ⦋1⦌ (presheaves C) g ∈
          stronglySaturatedClosure.{max (u + 1) v, u} M} := fun g hg ↦
        subset_stronglySaturatedClosure M ⟨g, hg, rfl⟩
      exact (stronglySaturatedClosure_subset_iff
        (isStronglySaturated_stronglySaturatedClosure M).of_uliftFunctor).2 hSub₀ hf₀Inv
  exact ⟨hLocU, ⟨hSatU, ⟨M, hMsub, hMmono, hMgen⟩, hPbU⟩⟩

private theorem isIso_homMk_iff_of_edge_eq {D : SSet.{w}} {a b a' b' : D _⦋0⦌}
    {e₁ : Edge a b} {e₂ : Edge a' b'} (h : e₁.edge = e₂.edge) :
    IsIso (HomotopyCategory.homMk e₁) ↔ IsIso (HomotopyCategory.homMk e₂) := by
  obtain rfl : a = a' := e₁.src_eq.symm.trans (h ▸ e₂.src_eq)
  obtain rfl : b = b' := e₁.tgt_eq.symm.trans (h ▸ e₂.tgt_eq)
  rw [Edge.ext h]

/-- Composing a topological localization with a categorical equivalence yields a topological
localization. -/
theorem isTopologicalLocalization_comp_categoricalEquivalences {A B D : SSet.{w}}
    [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
    {L : A ⟶ B} {e : B ⟶ D}
    (hL : IsTopologicalLocalization.{w, u} L) (he : categoricalEquivalences e) :
    IsTopologicalLocalization.{w, u} (L ≫ e) := by
  obtain ⟨s, hs, h₁, h₂⟩ := exists_homotopyInverse he
  have hLocE : IsLocalizationFunctor e :=
    ⟨s, isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂,
      AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences hs⟩
  have hInvEq : invertedArrows (L ≫ e) = invertedArrows L := by
    ext f
    change Nonempty _ ↔ Nonempty _
    rw [← isIso_homMk_iff_nonempty_invStruct, ← isIso_homMk_iff_nonempty_invStruct]
    have hEqE : (mapHomotopyCategory e).IsEquivalence :=
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he).isEquivalence_mapHomotopyCategory
    rw [← Category.assoc]
    have hEdgeEq : ((Edge.mk' (SSet.yonedaEquiv (f ≫ L))).map e).edge =
        (Edge.mk' (SSet.yonedaEquiv ((f ≫ L) ≫ e))).edge := by
      rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp (f ≫ L) e]
    have hIsoMap : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv ((f ≫ L) ≫ e)))) ↔
        IsIso ((mapHomotopyCategory e).map
          (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ L))))) := by
      rw [mapHomotopyCategory_map_homMk, ← isIso_homMk_iff_of_edge_eq hEdgeEq]
    rw [hIsoMap]
    exact ⟨fun _ ↦ isIso_of_reflects_iso _ (mapHomotopyCategory e),
      fun _ ↦ Functor.map_isIso (mapHomotopyCategory e) _⟩
  refine ⟨hL.1.comp hLocE, ?_⟩
  rw [hInvEq]
  exact hL.2

/-! ### Section 3: Characterization of `n`-localic ∞-topoi and HTT Proposition 6.4.5.9 -/

/-- **Characterization of `n`-localic ∞-topoi** (from the proof of HTT Proposition 6.4.5.7, as
used in HTT Proposition 6.4.5.9): in any universes `u, v`, an ∞-topos `X` is `n`-localic if and
only if there exist a small `n`-category `C` admitting finite limits and a topological localization
`𝒫(C) ⟶ X`. -/
theorem localicPresheafCharacterization (n : ℕ) :
    LocalicPresheafCharacterization.{u, v} n := by
  intro X
  constructor
  · intro hX
    let : X.Quasicategory := hX.1.quasicategory
    obtain ⟨X₀, _, hX₀, eX, heX⟩ := exists_ambientLift_isInfinityTopos hX.1
    obtain ⟨C, _, hCn, hCfin, J, g₀, hg₀⟩ :=
      exists_categoricalEquivalences_truncatedSiteSheaves hX₀ n
    obtain ⟨LJ, hLJAdj, hLJSat⟩ := isTopologicalReflectiveSubcategory_siteSheaves J
    let : (siteSheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    have hLJTop : IsTopologicalLocalization.{u + 1, u} LJ :=
      ⟨⟨(siteSheaves J).ι, hLJAdj, isFullyFaithful_fullSubcategory_ι _⟩, hLJSat⟩
    let U := PresheafAmbient.ambientLift.{u, v}
    let S : SSet.{max (u + 1) v} := U.obj (siteSheaves J : SSet.{u + 1})
    let : S.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
    let LS : PresheafAmbient.presheaves.{u, v} C ⟶ S := U.map LJ
    have hLSTop : IsTopologicalLocalization.{max (u + 1) v, u} LS :=
      isTopologicalLocalization_ambientLift_presheaves hLJTop
    have hSLoc : IsLocalic.{u, v} n S :=
      isLocalic_of_isTopologicalLocalization_presheaves hCn hCfin hLSTop
    -- Assemble a categorical equivalence `τ≤n-1 S ⟶ τ≤n-1 X`.
    let : (U.obj X₀).Quasicategory := (quasicategory_ulift_iff X₀).2 inferInstance
    let : (truncatedObjects ((n : ℤ) - 1) X₀ : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let : (truncatedObjects ((n : ℤ) - 1) (siteSheaves J : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let : (U.obj (truncatedObjects ((n : ℤ) - 1) X₀ : SSet.{u + 1})).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    let : (U.obj (truncatedObjects ((n : ℤ) - 1) (siteSheaves J : SSet.{u + 1}) : SSet.{u + 1})).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    let : (truncatedObjects ((n : ℤ) - 1) (U.obj X₀) : SSet.{max (u + 1) v}).Quasicategory :=
      fullSubcategory_quasicategory _
    let : (truncatedObjects ((n : ℤ) - 1) S : SSet.{max (u + 1) v}).Quasicategory :=
      fullSubcategory_quasicategory _
    let : (truncatedObjects ((n : ℤ) - 1) X : SSet.{max (u + 1) v}).Quasicategory :=
      fullSubcategory_quasicategory _
    obtain ⟨g₀Inv, hg₀Inv, -, -⟩ := exists_homotopyInverse hg₀
    let eSX : (truncatedObjects ((n : ℤ) - 1) S : SSet.{max (u + 1) v}) ⟶
        (truncatedObjects ((n : ℤ) - 1) X : SSet.{max (u + 1) v}) :=
      (truncatedObjectsUliftIso.{u + 1, v} (siteSheaves J : SSet.{u + 1}) ((n : ℤ) - 1)).inv ≫
        U.map g₀Inv ≫
        (truncatedObjectsUliftIso.{u + 1, v} X₀ ((n : ℤ) - 1)).hom ≫
        truncatedObjectsMap eX ((n : ℤ) - 1)
          (fun x hx ↦ (isTruncatedObject_iff_of_categoricalEquivalence heX x).2 hx)
    have heSX : categoricalEquivalences eSX :=
      categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hg₀Inv)
          (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
            (categoricalEquivalences_truncatedObjectsMap heX ((n : ℤ) - 1))))
    obtain ⟨φ, hφ⟩ := exists_categoricalEquivalences_of_isLocalic hSLoc hX heSX
    exact ⟨C, inferInstance, hCn, hCfin, LS ≫ φ,
      isTopologicalLocalization_comp_categoricalEquivalences hLSTop hφ⟩
  · rintro ⟨C, _, hCn, hCfin, L, hL⟩
    let : X.Quasicategory := by
      obtain ⟨_, hAdj, -⟩ := hL.1
      obtain ⟨M, -, -⟩ := hAdj
      exact M.targetQuasicategory
    exact isLocalic_of_isTopologicalLocalization_presheaves hCn hCfin hL

/-- **Site characterization of `n`-localic ∞-topoi** (HTT Proposition 6.4.5.7 / 6.4.5.9):
an ∞-topos `X : SSet.{u + 1}` is `n`-localic if and only if it is categorically equivalent to
`Shv(C, J)` for a small `n`-category `C` **which admits finite limits** and a Grothendieck
topology `J` on `C`. -/
theorem localicSiteCharacterization (n : ℕ) (X : SSet.{u + 1}) [X.Quasicategory] :
    IsLocalic.{u, u + 1} n X ↔
      ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory (n : ℤ) C ∧ AdmitsFiniteColimits C.op ∧
        ∃ (J : InfinityGrothendieckTopology C)
          (e : X ⟶ (siteSheaves J : SSet.{u + 1})),
          categoricalEquivalences e := by
  constructor
  · intro hX
    obtain ⟨C, _, hCn, hCfin, J, g, hg⟩ :=
      exists_categoricalEquivalences_truncatedSiteSheaves hX.1 n
    have hSLoc : IsLocalic.{u, u + 1} n (siteSheaves J : SSet.{u + 1}) :=
      isLocalic_siteSheaves hCn hCfin J
    obtain ⟨e, he⟩ := exists_categoricalEquivalences_of_isLocalic hX hSLoc hg
    exact ⟨C, inferInstance, hCn, hCfin, J, e, he⟩
  · rintro ⟨C, _, hCn, hCfin, J, e, he⟩
    let : (siteSheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    obtain ⟨s, hs, -, -⟩ := exists_homotopyInverse he
    obtain ⟨C', hC', hC'n, hC'fin, L₀, hL₀⟩ :=
      (localicPresheafCharacterization.{u, u + 1} n (siteSheaves J : SSet.{u + 1})).1
        (isLocalic_siteSheaves hCn hCfin J)
    exact (localicPresheafCharacterization.{u, u + 1} n X).2
      ⟨C', hC', hC'n, hC'fin, L₀ ≫ s,
        isTopologicalLocalization_comp_categoricalEquivalences hL₀ hs⟩

/-- Being `n`-localic is invariant under categorical equivalences. -/
theorem IsLocalic.of_categoricalEquivalences {n : ℕ}
    {X Y : SSet.{max (u + 1) v}} [Y.Quasicategory]
    (hX : IsLocalic.{u, v} n X) {e : X ⟶ Y} (he : categoricalEquivalences e) :
    IsLocalic.{u, v} n Y := by
  let : X.Quasicategory := hX.1.quasicategory
  obtain ⟨C, hC, hCn, hCfin, L, hL⟩ := (localicPresheafCharacterization.{u, v} n X).1 hX
  exact (localicPresheafCharacterization.{u, v} n Y).2
    ⟨C, hC, hCn, hCfin, L ≫ e, isTopologicalLocalization_comp_categoricalEquivalences hL he⟩

/-- **HTT Proposition 6.4.5.9, finite-`n` case.** Let `X` be an `n`-localic ∞-topos for a finite
`n : ℕ` in arbitrary ambient universe `max (u + 1) v`. Then every topological localization
`L : X ⟶ X'` of `X` is also `n`-localic. See `isInfinityTopos_of_isTopologicalLocalization`
for the `n = ∞` case and `isENatLocalic_of_isTopologicalLocalization` for the unified `0 ≤ n ≤ ∞`
(`n : ENat`) statement. -/
theorem localicStableUnderTopologicalLocalization (n : ℕ) :
    LocalicStableUnderTopologicalLocalization.{u, v} n :=
  localicStableUnderTopologicalLocalization_of_presheafCharacterization
    (localicPresheafCharacterization.{u, v} n)

/-- **HTT Proposition 6.4.5.9, `n = ∞` case.** Every topological localization `L : X ⟶ X'` of an
∞-topos `X` (in arbitrary ambient universe `max (u + 1) v`) is again an ∞-topos: since `X` is
accessible with universal small colimits and finite limits, `L` is accessible and left exact
(HTT Corollary 6.2.1.6), so composing with a presheaf presentation `𝒫(C) ⟶ X` exhibits `X'` as an
accessible left exact localization of `𝒫(C)`. -/
theorem isInfinityTopos_of_isTopologicalLocalization
    {X X' : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) (L : X ⟶ X')
    (hL : let : X.Quasicategory := hX.quasicategory
      IsTopologicalLocalization.{max (u + 1) v, u} L) :
    IsInfinityTopos.{u, v} X' := by
  let : X.Quasicategory := hX.quasicategory
  let : X'.Quasicategory := by
    obtain ⟨_, hAdj, -⟩ := hL.1
    obtain ⟨M, -, -⟩ := hAdj
    exact M.targetQuasicategory
  obtain ⟨κ_acc, hAcc⟩ := InfinityToposIsSemitopos.isKappaAccessibleQuasicategory_of_isInfinityTopos hX
  have hFin := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hX.admitsFiniteColimits_op
  obtain ⟨hLex, G, hAdj, hG, κ₁, -, h₁⟩ :=
    isAccessibleOfSize_and_isLeftExact_of_isTopologicalLocalization L hAcc
      hX.admitsSmallColimits hFin hX.hasSmallUniversalColimits_anyUniverse hL
  obtain ⟨C, hC, L₀, R₀, hAdj₀, hR₀, hlex₀, κ₀, h₀⟩ := hX
  let : (PresheafAmbient.presheaves.{u, v} C).Quasicategory := h₀.sourceQuasicategory
  have hκ : (max κ₀ κ₁).IsRegular := by
    rcases max_choice κ₀ κ₁ with h | h <;> rw [h]
    exacts [h₀.isRegular, h₁.isRegular]
  refine ⟨C, hC, L₀ ≫ L, G ≫ R₀,
    isQuasicategoryLeftAdjoint_comp L₀ L R₀ G hAdj₀ hAdj,
    hG.comp hR₀, hlex₀.comp hLex, max κ₀ κ₁,
    inferInstance, inferInstance, hκ,
    fun hK d ↦ h₀.exists_colimit (hK.of_le h₀.isRegular (le_max_left _ _)) d,
    fun hK c hc ↦ ?_⟩
  have hK₀ := hK.of_le h₀.isRegular (le_max_left _ _)
  have h := hAdj₀.isColimitDiagram_comp_right hR₀ (h₀.exists_colimit hK₀)
    (h₀.preserves_colimit hK₀) _ (h₁.preserves_colimit (hK.of_le h₁.isRegular (le_max_right _ _)) _
      (hAdj₀.isColimitDiagram_comp c hc))
  exact (congrArg IsColimitDiagram (show c ≫ (L₀ ≫ L) ≫ G ≫ R₀ =
    ((c ≫ L₀) ≫ L ≫ G) ≫ R₀ by simp only [Category.assoc])).mpr h

set_option linter.checkUnivs false in
/-- `n`-localic ∞-topoi for `n : ENat` (`0 ≤ n ≤ ∞`), matching HTT Definition 6.4.5.8:
`IsLocalic.{u, v} m X` for finite `n = (m : ℕ)` and `IsInfinityTopos.{u, v} X` for `n = ⊤` (`∞`,
where every ∞-topos is `∞`-localic). -/
@[expose] def IsENatLocalic (n : ENat) (X : SSet.{max (u + 1) v}) : Prop :=
  match n with
  | (m : ℕ) => IsLocalic.{u, v} m X
  | ⊤ => IsInfinityTopos.{u, v} X

/-- Every `n`-localic ∞-topos (for any `0 ≤ n ≤ ∞`) is an ∞-topos. -/
theorem IsENatLocalic.isInfinityTopos {n : ENat} {X : SSet.{max (u + 1) v}}
    (h : IsENatLocalic.{u, v} n X) : IsInfinityTopos.{u, v} X := by
  cases n with
  | top => exact h
  | coe m => exact IsLocalic.isInfinityTopos h

/-- **HTT Proposition 6.4.5.9.** Let `X` be an `n`-localic ∞-topos for any `0 ≤ n ≤ ∞` (`n : ENat`)
and arbitrary ambient universe `max (u + 1) v`. Then every topological localization `L : X ⟶ X'` of
`X` is also `n`-localic (combining `localicStableUnderTopologicalLocalization` for finite `n : ℕ`
and `isInfinityTopos_of_isTopologicalLocalization` for `n = ∞`). -/
theorem isENatLocalic_of_isTopologicalLocalization (n : ENat)
    {X X' : SSet.{max (u + 1) v}} (hX : IsENatLocalic.{u, v} n X) (L : X ⟶ X')
    (hL : let : X.Quasicategory := hX.isInfinityTopos.quasicategory
      IsTopologicalLocalization.{max (u + 1) v, u} L) :
    IsENatLocalic.{u, v} n X' := by
  cases n with
  | top => exact isInfinityTopos_of_isTopologicalLocalization hX L hL
  | coe m => exact localicStableUnderTopologicalLocalization.{u, v} m X X' hX L hL

end

end HigherToposTheory
