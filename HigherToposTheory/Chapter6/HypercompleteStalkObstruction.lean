module

public import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample
public import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
public import HigherToposTheory.Chapter7.DirectImageStalks
public import HigherToposTheory.Chapter7.StalkwiseEquivalences

import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.HypercompleteMorphisms
import HigherToposTheory.Chapter6.HypercompletionLocalization
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter7.AdjunctionRestriction
import HigherToposTheory.Chapter7.HypercompletionExistence
import HigherToposTheory.Chapter7.HypercompletionInverseImages
import HigherToposTheory.Chapter7.SheafKSheafEquivalence
import HigherToposTheory.Chapter7.SheafLimits
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Hypercomplete stalkwise detection versus the stalk-vs-fiber-sections obstruction

[HTT Remark 6.5.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=705) (April 9, 2017,
printed p. 687) and the accompanying discussion in §6.5.4(6) (printed pp. 686–687).

Working with the hypercomplete `∞`-topoi `Shv(X)^∧` and `Shv(Y)^∧` resolves the first obstacle in
the cell-like map discussion: for **every** small topological space `Y`, the hypercompletion
`Shv(Y)^∧` has enough points, and in fact equivalences in `Shv(Y)^∧` — in particular the adjunction
unit `u : F ⟶ p_*^∧ (p^*)^∧ F` of any continuous map `p : X ⟶ Y` — are detected on the stalks at
the points `y ∈ Y`.

However, because proper base change fails in the hypercomplete context (HTT Counterexample 6.5.4.2,
`HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample`), the direct-image stalk
`(p_*^∧ G)_y` is not generally equivalent to the fiber global sections `Γ(X_y, (G|_{X_y})^∧)`.
Consequently, the hypercomplete analogue of `DirectImageStalks.isStalkEquivalence_sheafDirectImage_iff`
fails even for the proper projection `p : Q × [0, 1] ⟶ [0, 1]` at `y = 0`.

## Scope relative to printed Remark 6.5.4.9

* **First half (proved unconditionally for every small space `Y` and continuous map `p : X ⟶ Y`)**:
  `hasEnoughPoints_hypercompletion_sheavesOfSpace`,
  `isIso_homMk_hypercompletion_iff_forall_isIso_map`,
  `isIso_homMk_hypercompletion_iff_forall_isStalkEquivalence`,
  `isIso_homotopyCategory_hypercompletion_iff_forall_isIso_map`,
  `isIso_unit_app_hypercomplete_iff_forall_stalk`, and
  `isIso_unit_hypercomplete_iff_forall_stalk`.
* **Second half (general hypercomplete sheaf `G` on `Q × [0, 1]`)**:
  Using `counterexampleSheaf` (`G ∈ Shv(Q × [0, 1])^∧`), we prove that for any terminal sheaf `tX`
  and morphism `f : G ⟶ tX` in `Shv(Q × [0, 1])^∧`, the hypercomplete fiber restriction and fiber
  global sections map `Γ(Q, (G|_{Q × {0}})^∧) ⟶ Γ(Q, (tX|_{Q × {0}})^∧)` are equivalences
  (`isIso_fiberPullback_counterexampleSheaf`, `isIso_fiberGlobalSections_counterexampleSheaf`),
  whereas the direct-image stalk map `(p_*^∧ f)_0` is not an equivalence
  (`not_isIso_stalk_pushforward_counterexampleSheaf`,
  `not_isStalkEquivalence_pushforward_counterexampleSheaf`), and in fact no equivalence exists in
  `h(𝒮)` between `(p_*^∧ G)_0` and `Γ(Q, (G|_{Q × {0}})^∧)`
  (`isEmpty_iso_stalk_fiberGlobalSections_counterexampleSheaf`). By contrast, on non-hypercomplete
  sheaves `DirectImageStalks.isStalkEquivalence_sheafDirectImage_iff` identifies stalkwise
  equivalence of `p_* f` at `0` with equivalence of non-hypercomplete fiber sections
  (`not_isIso_nonHypercomplete_fiberGlobalSections_counterexampleSheaf`).
* **Remaining open slice**: Printed Remark 6.5.4.9 writes the stalk-vs-fiber-sections mismatch for
  a pullback sheaf `p^* F` (with `F ∈ Shv(Y)^∧`), whereas `counterexampleSheaf` is a general
  hypercomplete sheaf on `Q × [0, 1]` not realized as `(p^*)^∧ F` for `F ∈ Shv([0, 1])^∧`.

## Main results

* `hypercompletion_spaces_eq_top`: the `∞`-topos `𝒮` of spaces is hypercomplete.
* `hypercompletePointOfSpace`: the point `y_*^∧ : 𝒮 ⟶ Shv(Y)^∧` of `Shv(Y)^∧` associated to `y ∈ Y`.
* `isIso_homMk_hypercompletion_iff_forall_isIso_map` and
  `isIso_homMk_hypercompletion_iff_forall_isStalkEquivalence`: equivalences in `Shv(Y)^∧` are
  detected on stalks at points of `Y`.
* `hasEnoughPoints_hypercompletion_sheavesOfSpace`: `Shv(Y)^∧` has enough points for every small
  topological space `Y`.
* `hypercompleteSheafDirectImage`, `exists_inverseImage_hypercompleteSheafDirectImage`,
  `hypercompleteGeometricMorphism`, `hypercompleteSheafDirectImage_properBaseChangeProj`, and
  `hypercompleteSheafDirectImage_properBaseChangeFiberIncl`: the hypercomplete geometric morphism
  `p_*^∧ : Shv(X)^∧ ⟶ Shv(Y)^∧` and its identification with the proper-base-change functors on
  `Q × [0, 1]`.
* `isIso_unit_app_hypercomplete_iff_forall_stalk` and
  `isIso_unit_hypercomplete_iff_forall_stalk`: testing the unit `u : F ⟶ p_*^∧ (p^*)^∧ F` (and full
  faithfulness of `(p^*)^∧`) on stalks.
* `isIso_fiberPullback_counterexampleSheaf`, `isIso_fiberGlobalSections_counterexampleSheaf`,
  `not_isIso_stalk_pushforward_counterexampleSheaf`,
  `not_isStalkEquivalence_pushforward_counterexampleSheaf`,
  `isEmpty_iso_stalk_fiberGlobalSections_counterexampleSheaf`,
  `not_isIso_nonHypercomplete_fiberGlobalSections_counterexampleSheaf`, and
  `hypercompleteStalkVsFiberObstruction`: the stalk-vs-fiber-sections obstruction on
  `Q × [0, 1] ⟶ [0, 1]` and its non-hypercomplete contrast.
-/

public section

open CategoryTheory Limits Opposite SSet TopologicalSpace Topology
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory.HypercompleteStalkObstruction

noncomputable section

/-! ### Section 1: Hypercomplete points and stalkwise detection in `Shv(Y)^∧` -/

/-- The `∞`-topos `𝒮` of spaces is hypercomplete (Whitehead's theorem for spaces). -/
theorem hypercompletion_spaces_eq_top : hypercompletion spaces.{u} = ⊤ :=
  hypercompletion_eq_top_iff.2 fun _ hf ↦ hf.isIso_homMk_spaces

private theorem nonempty_isTerminal_of_isFinal {C : SSet.{u}} [C.Quasicategory] {t : C _⦋0⦌}
    (ht : IsFinal C t) : Nonempty (IsTerminal (HomotopyCategory.mk t)) :=
  ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory

private theorem isIso_homMk_of_isFinal {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hx : IsFinal C x) (hy : IsFinal C y) (e : Edge x y) : IsIso (homMk e) :=
  (isTruncatedMorphism_neg_two_iff_isIso e).1 ((isTruncatedObject_source_iff_isTruncatedMorphism
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hy) e).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hx))

private theorem isLeftExact_hypercompletionInclusion (X : SSet.{u + 1})
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsLeftExact (hypercompletionInclusion X) := by
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  obtain ⟨L, hL⟩ := IsInfinityTopos.exists_accessibleLeftExactLocalization_hypercompletion hX
  exact hL.adjunction.isLeftExact_right
    (IsInfinityTopos.isInfinityTopos_hypercompletion hX).admitsFiniteColimits_op

private def liftEdgeHypercompletion {C : SSet.{u}} {x y : (hypercompletion C : SSet.{u}) _⦋0⦌}
    (e : Edge x.1 y.1) : Edge x y :=
  Edge.mk
    ⟨e.edge, (mem_fullSubcategory_obj _ e.edge).2 fun v ↦ by
      match hv0 : v.toOrderHom 0 with
      | ⟨0, _⟩ =>
        have hv : v = SimplexCategory.δ (1 : Fin 2) := by
          ext i; fin_cases i; exact congrArg Fin.val hv0
        subst hv
        have hsrc : C.map (SimplexCategory.δ (1 : Fin 2)).op e.edge = x.1 := e.src_eq
        change LocalEquivalences.IsLocal (infinityConnectiveEdges C)
          (C.map (SimplexCategory.δ (1 : Fin 2)).op e.edge)
        rw [hsrc]
        exact (mem_hypercompletion_vertex_iff x.1).1 x.2
      | ⟨1, _⟩ =>
        have hv : v = SimplexCategory.δ (0 : Fin 2) := by
          ext i; fin_cases i; exact congrArg Fin.val hv0
        subst hv
        have htgt : C.map (SimplexCategory.δ (0 : Fin 2)).op e.edge = y.1 := e.tgt_eq
        change LocalEquivalences.IsLocal (infinityConnectiveEdges C)
          (C.map (SimplexCategory.δ (0 : Fin 2)).op e.edge)
        rw [htgt]
        exact (mem_hypercompletion_vertex_iff y.1).1 y.2⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)

section GeneralSpace

variable {Y : Type (u + 1)} [TopologicalSpace Y] [Small.{u} Y]

private theorem range_pointOfSpace_pushforward_le_hypercompletion (y : Y) :
    SSet.Subcomplex.range (pointOfSpace y).pushforward ≤
      hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) :=
  range_le_fullSubcategory_of_vertices _ _ fun A ↦ by
    have hA : A ∈ (hypercompletion spaces.{u}).obj (op ⦋0⦌) := by
      rw [hypercompletion_spaces_eq_top]; trivial
    exact (mem_hypercompletion_vertex_iff _).1 ((pointOfSpace y).mem_hypercompletion_pushforward hA)

/-- **The hypercomplete point `y_*^∧ : 𝒮 ⟶ Shv(Y)^∧`** associated to a point `y` of a small
topological space `Y`. Its pushforward is the restriction of the skyscraper sheaf functor
`(pointOfSpace y).pushforward` to hypercomplete sheaves, and its inverse image is the restriction of
the stalk functor `(pointOfSpace y).inverseImage` to `Shv(Y)^∧`. -/
def hypercompletePointOfSpace (y : Y) :
    InfinityToposPoint (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) :
      SSet.{u + 1}) where
  sourceTopos := isInfinityTopos_spaces
  targetTopos := IsInfinityTopos.isInfinityTopos_hypercompletion (isInfinityTopos_sheavesOfSpace Y)
  pushforward :=
    SSet.Subcomplex.lift (pointOfSpace y).pushforward
      (range_pointOfSpace_pushforward_le_hypercompletion y)
  inverseImage :=
    hypercompletionInclusion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) ≫
      (pointOfSpace y).inverseImage
  adjunction := by
    let : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).Quasicategory :=
      (isInfinityTopos_sheavesOfSpace Y).connectivityAmbient.quasicategory
    have hlift : SSet.Subcomplex.lift (pointOfSpace y).pushforward
          (range_pointOfSpace_pushforward_le_hypercompletion y) ≫
        hypercompletionInclusion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) =
        (pointOfSpace y).pushforward :=
      SSet.Subcomplex.lift_ι _ _
    exact (hlift.symm ▸ (pointOfSpace y).adjunction).restrict
  leftExact :=
    (isLeftExact_hypercompletionInclusion _ (isInfinityTopos_sheavesOfSpace Y)).comp
      (pointOfSpace y).leftExact

@[simp]
theorem hypercompletePointOfSpace_inverseImage (y : Y) :
    (hypercompletePointOfSpace y).inverseImage =
      hypercompletionInclusion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) ≫
        (pointOfSpace y).inverseImage := by
  rfl

@[reassoc]
theorem hypercompletePointOfSpace_pushforward_ι (y : Y) :
    (hypercompletePointOfSpace y).pushforward ≫
        hypercompletionInclusion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) =
      (pointOfSpace y).pushforward :=
  SSet.Subcomplex.lift_ι (pointOfSpace y).pushforward
    (range_pointOfSpace_pushforward_le_hypercompletion y)

/-- A morphism in the hypercompletion `C^∧` whose image in `C` is `∞`-connective is an equivalence
in `C^∧`, provided `C` has a final object. -/
theorem isIso_homMk_of_isNConnective_top_hypercompletion {C : SSet.{u}} [C.Quasicategory]
    (hFin : ∃ t : C _⦋0⦌, IsFinal C t)
    {F G : (hypercompletion C : SSet.{u}) _⦋0⦌} {f : Edge F G}
    (hf : IsNConnective ⊤ (f.map (hypercompletionInclusion C))) :
    IsIso (homMk f) := by
  obtain ⟨t, ht⟩ := hFin
  obtain ⟨hTerm⟩ := nonempty_isTerminal_of_isFinal ht
  obtain ⟨gFRaw, h1F, h0F⟩ := ht.exists_hom F.1
  obtain ⟨gGRaw, h1G, h0G⟩ := ht.exists_hom G.1
  let gF : Edge F.1 t := Edge.mk gFRaw h1F h0F
  let gG : Edge G.1 t := Edge.mk gGRaw h1G h0G
  have hgF : IsHypercompleteMorphism gF :=
    (mem_hypercompletion_iff_isHypercompleteMorphism ht gF).1 F.2
  have hgG : IsHypercompleteMorphism gG :=
    (mem_hypercompletion_iff_isHypercompleteMorphism ht gG).1 G.2
  have hcomp : homMk (f.map (hypercompletionInclusion C)) ≫ homMk gG = homMk gF :=
    hTerm.hom_ext _ _
  have hhyp : IsHypercompleteMorphism (f.map (hypercompletionInclusion C)) :=
    (isHypercompleteMorphism_iff_of_homMk_comp_eq hcomp hgG).2 hgF
  have hisoC : IsIso (homMk (f.map (hypercompletionInclusion C))) :=
    isIso_homMk_of_isNConnective_top_of_isHypercompleteMorphism hf hhyp
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (C := C)
    (fun x ↦ LocalEquivalences.IsLocal (infinityConnectiveEdges C)
      (HomotopyCategory.objEquiv x))).ordinary
  have hmap : IsIso ((SSet.mapHomotopyCategory (hypercompletionInclusion C)).map (homMk f)) := by
    rwa [SSet.mapHomotopyCategory_map_homMk]
  exact @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ ff _ _ (homMk f) hmap

/-- **Stalkwise detection in `Shv(Y)^∧` (point inverse images).** For every small topological space
`Y`, a morphism `f : F ⟶ G` in `Shv(Y)^∧` is an equivalence if and only if its stalk
`(hypercompletePointOfSpace y).inverseImage` is an equivalence for every `y ∈ Y`. -/
theorem isIso_homMk_hypercompletion_iff_forall_isIso_map
    {F G : (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G) :
    IsIso (homMk f) ↔
      ∀ y : Y, IsIso (homMk (f.map (hypercompletePointOfSpace y).inverseImage)) := by
  let : (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  constructor
  · intro hf y
    rw [← SSet.mapHomotopyCategory_map_homMk]
    exact (SSet.mapHomotopyCategory (hypercompletePointOfSpace y).inverseImage).map_isIso (homMk f)
  · intro h
    have hconn : IsNConnective ⊤ (f.map (hypercompletionInclusion _)) :=
      isNConnective_top_iff_forall_isIso_map.2 fun y ↦
        isIso_homMk_of_edge_eq _ _ rfl (h y)
    exact isIso_homMk_of_isNConnective_top_hypercompletion
      (isInfinityTopos_sheavesOfSpace Y).connectivityAmbient.exists_isFinal hconn

/-- **Stalkwise detection in `Shv(Y)^∧` (colimit stalks).** A morphism `f : F ⟶ G` in `Shv(Y)^∧` is
an equivalence if and only if its underlying morphism in `Shv(Y)` is an equivalence on stalks at
every point `y ∈ Y`. -/
theorem isIso_homMk_hypercompletion_iff_forall_isStalkEquivalence
    {F G : (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G) :
    IsIso (homMk f) ↔ ∀ y : Y, IsStalkEquivalence (f.map (hypercompletionInclusion _)) y :=
  (isIso_homMk_hypercompletion_iff_forall_isIso_map f).trans (forall_congr' fun y ↦
    ⟨fun hy ↦ (isIso_map_pointOfSpace_iff (f.map (hypercompletionInclusion _)) y).1
        (isIso_homMk_of_edge_eq _ _ rfl hy),
      fun hy ↦ isIso_homMk_of_edge_eq _ _ rfl
        ((isIso_map_pointOfSpace_iff (f.map (hypercompletionInclusion _)) y).2 hy)⟩)

/-- Homotopy-category form of stalkwise detection in `Shv(Y)^∧`: any morphism `u : F ⟶ G` in
`h(Shv(Y)^∧)` is an isomorphism if and only if its stalk at every point `y ∈ Y` is an isomorphism in
`h(𝒮)`. -/
theorem isIso_homotopyCategory_hypercompletion_iff_forall_isIso_map
    {F G : (hypercompletion (sheavesOfSpace Y spaces.{u} :
      SSet.{u + 1})).toSSet.HomotopyCategory}
    (u : F ⟶ G) :
    IsIso u ↔
      ∀ y : Y, IsIso ((SSet.mapHomotopyCategory (hypercompletePointOfSpace y).inverseImage).map u) := by
  let : (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom u
  rw [← he]
  refine (isIso_homMk_hypercompletion_iff_forall_isIso_map e).trans (forall_congr' fun y ↦ ?_)
  have h : (SSet.mapHomotopyCategory (hypercompletePointOfSpace y).inverseImage).map (homMk e) =
      homMk (e.map (hypercompletePointOfSpace y).inverseImage) :=
    SSet.mapHomotopyCategory_map_homMk (hypercompletePointOfSpace y).inverseImage e
  exact ⟨fun hx ↦ h ▸ hx, fun hx ↦ h ▸ hx⟩

/-- **HTT §6.5.4(6).** For every small topological space `Y`, the hypercomplete `∞`-topos
`Shv(Y)^∧` has enough points. -/
theorem hasEnoughPoints_hypercompletion_sheavesOfSpace (Y : Type (u + 1)) [TopologicalSpace Y]
    [Small.{u} Y] :
    HasEnoughPoints (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) :
      SSet.{u + 1}) :=
  fun _ _ f h ↦ (isIso_homMk_hypercompletion_iff_forall_isIso_map f).2 fun y ↦
    h (hypercompletePointOfSpace y)

end GeneralSpace

/-! ### Section 2: Hypercomplete direct image `p_*^∧` and stalkwise testing of `u : F ⟶ p_*^∧ (p^*)^∧ F` -/

section ContinuousMap

variable {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y] [Small.{u} X] [Small.{u} Y]

/-- **The hypercomplete direct image `p_*^∧ : Shv(X)^∧ ⟶ Shv(Y)^∧`** induced by any continuous map
`p : X ⟶ Y` of small topological spaces. -/
def hypercompleteSheafDirectImage (p : C(X, Y)) :
    (hypercompletion (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) ⟶
      (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift
    (hypercompletionInclusion (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ≫
      sheafDirectImage p spaces.{u})
    (range_le_fullSubcategory_of_vertices _ _ fun E ↦
      (mem_hypercompletion_vertex_iff _).1 (mem_hypercompletion_sheafDirectImage p E.2))

/-- The hypercomplete direct image `p_*^∧` is the restriction of `p_*` along the hypercompletion
inclusions. -/
@[reassoc]
theorem hypercompleteSheafDirectImage_ι (p : C(X, Y)) :
    hypercompleteSheafDirectImage p ≫
        hypercompletionInclusion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) =
      hypercompletionInclusion (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ≫
        sheafDirectImage p spaces.{u} := by
  exact SSet.Subcomplex.lift_ι _ _

/-- The hypercomplete direct image `p_*^∧ : Shv(X)^∧ ⟶ Shv(Y)^∧` admits a left exact left adjoint
`(p^*)^∧ : Shv(Y)^∧ ⟶ Shv(X)^∧`. -/
theorem exists_inverseImage_hypercompleteSheafDirectImage (p : C(X, Y)) :
    ∃ L, IsQuasicategoryLeftAdjoint L (hypercompleteSheafDirectImage p) ∧ IsLeftExact L :=
  (geometricMorphismOfContinuousMap p).exists_inverseImage_hypercompletion
    (hypercompleteSheafDirectImage_ι p)

/-- **The hypercomplete geometric morphism `p_*^∧ : Shv(X)^∧ ⟶ Shv(Y)^∧`** of a continuous map
`p : X ⟶ Y` of small topological spaces. -/
def hypercompleteGeometricMorphism (p : C(X, Y)) :
    GeometricMorphism.{u, u + 1}
      (hypercompletion (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1})
      (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) where
  sourceTopos := IsInfinityTopos.isInfinityTopos_hypercompletion (isInfinityTopos_sheavesOfSpace X)
  targetTopos := IsInfinityTopos.isInfinityTopos_hypercompletion (isInfinityTopos_sheavesOfSpace Y)
  pushforward := hypercompleteSheafDirectImage p
  inverseImage := (exists_inverseImage_hypercompleteSheafDirectImage p).choose
  adjunction := (exists_inverseImage_hypercompleteSheafDirectImage p).choose_spec.1
  leftExact := (exists_inverseImage_hypercompleteSheafDirectImage p).choose_spec.2

@[simp]
theorem hypercompleteGeometricMorphism_pushforward (p : C(X, Y)) :
    (hypercompleteGeometricMorphism p).pushforward = hypercompleteSheafDirectImage p := by
  rfl

/-- **HTT Remark 6.5.4.9 (first half, objectwise).** For any continuous map `p : X ⟶ Y` of small
topological spaces, any left adjoint `(p^*)^∧` of `p_*^∧ : Shv(X)^∧ ⟶ Shv(Y)^∧` (which exists by
`exists_inverseImage_hypercompleteSheafDirectImage`), and any hypercomplete sheaf `F ∈ Shv(Y)^∧`,
the unit morphism `u : F ⟶ p_*^∧ (p^*)^∧ F` is an equivalence in `Shv(Y)^∧` if and only if its
stalk at every point `y ∈ Y` is an equivalence of spaces. -/
theorem isIso_unit_app_hypercomplete_iff_forall_stalk (p : C(X, Y))
    {pL : (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).toSSet.HomotopyCategory}
    (adj : pL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage p))
    (F : (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})).toSSet.HomotopyCategory) :
    IsIso (adj.unit.app F) ↔
      ∀ y : Y, IsIso ((SSet.mapHomotopyCategory (hypercompletePointOfSpace y).inverseImage).map
        (adj.unit.app F)) :=
  isIso_homotopyCategory_hypercompletion_iff_forall_isIso_map (adj.unit.app F)

/-- **HTT Remark 6.5.4.9 (first half, global unit).** The unit transformation
`u : Id ⟶ p_*^∧ (p^*)^∧` is a natural isomorphism (i.e. `(p^*)^∧` is fully faithful) if and only if
for every `F ∈ Shv(Y)^∧` and every `y ∈ Y`, the stalk of `u_F` at `y` is an equivalence. -/
theorem isIso_unit_hypercomplete_iff_forall_stalk (p : C(X, Y))
    {pL : (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).toSSet.HomotopyCategory}
    (adj : pL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage p)) :
    IsIso adj.unit ↔
      ∀ (F : (hypercompletion (sheavesOfSpace Y spaces.{u} :
          SSet.{u + 1})).toSSet.HomotopyCategory) (y : Y),
        IsIso ((SSet.mapHomotopyCategory (hypercompletePointOfSpace y).inverseImage).map
          (adj.unit.app F)) :=
  (NatTrans.isIso_iff_isIso_app adj.unit).trans
    (forall_congr' fun F ↦ isIso_unit_app_hypercomplete_iff_forall_stalk p adj F)

end ContinuousMap

/-! ### Section 3: Hypercomplete stalk-vs-fiber-sections obstruction (HTT Remark 6.5.4.9) -/

section Obstruction

/-- The lifted point `0 ∈ ULift [0, 1]`. -/
abbrev zeroPointU : ULift.{u + 1} IntervalU.{u} :=
  ULift.up (ULift.up (0 : unitInterval))

/-- The counterexample sheaf `G` of HTT Counterexample 6.5.4.2 viewed as an object of
`Shv(Q × [0, 1])^∧`. -/
abbrev counterexampleSheafHyp :
    (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
      SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨counterexampleSheaf.{u}, mem_hypercompletion_counterexampleSheaf.{u}⟩

/-- `hypercompleteSheafDirectImage` along `π : Q × [0, 1] ⟶ [0, 1]` agrees strictly with
`hypercompleteProperBaseChangeProj`. -/
theorem hypercompleteSheafDirectImage_properBaseChangeProj :
    hypercompleteSheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) =
      hypercompleteProperBaseChangeProj.{u} := by
  apply (cancel_mono (hypercompletionInclusion
    (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} : SSet.{u + 1}))).1
  rw [hypercompleteSheafDirectImage_ι, hypercompleteProperBaseChangeProj_ι]

/-- `hypercompleteSheafDirectImage` along `ψ' : Q ↪ Q × [0, 1]` agrees strictly with
`hypercompleteProperBaseChangeFiberIncl`. -/
theorem hypercompleteSheafDirectImage_properBaseChangeFiberIncl :
    hypercompleteSheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u}) =
      hypercompleteProperBaseChangeFiberIncl.{u} := by
  apply (cancel_mono (hypercompletionInclusion
    (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}))).1
  rw [hypercompleteSheafDirectImage_ι, hypercompleteProperBaseChangeFiberIncl_ι]

/-- Every final object of `spaces` has a `0`-simplex. -/
private theorem nonempty_of_isFinal_spaces {x : spaces.{u} _⦋0⦌} (hx : IsFinal spaces.{u} x) :
    Nonempty ((spaces.vertexEquiv x).obj _⦋0⦌) := by
  obtain ⟨eRaw, h1, h0⟩ := hx.exists_hom (spaces.ofKan (discreteKan PUnit.{u + 1}))
  let e : Edge (spaces.ofKan (discreteKan PUnit.{u + 1})) x := Edge.mk eRaw h1 h0
  exact ⟨(spacesHom e).hom.app (op ⦋0⦌) PUnit.unit⟩

/-- Every left adjoint `j'L` of `hypercompleteProperBaseChangeFiberIncl` sends the terminal morphism
`f : G ⟶ tX` in `Shv(Q × [0, 1])^∧` to an isomorphism in `h(Shv(Q)^∧)`. -/
theorem isIso_fiberPullback_counterexampleSheaf
    {tX : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htX : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) tX)
    (f : Edge counterexampleSheafHyp.{u} ⟨tX, mem_hypercompletion_of_isFinal htX⟩)
    {j'L : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adj' : j'L ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}) :
    IsIso (j'L.map (homMk f)) := by
  let ShX := (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1})
  let ShQ := (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1})
  let iX := hypercompletionInclusion ShX
  let iQ := hypercompletionInclusion ShQ
  let : ShX.Quasicategory := (isInfinityTopos_sheavesOfSpace _).connectivityAmbient.quasicategory
  let : ShQ.Quasicategory := (isInfinityTopos_sheavesOfSpace _).connectivityAmbient.quasicategory
  let : (hypercompletion ShX : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (hypercompletion ShQ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let j' := properBaseChangeFiberIncl.{u}
  have hj' : IsClosedEmbedding j' := isClosedEmbedding_properBaseChangeFiberIncl
  let L' := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces
    (show Function.Injective (uliftContinuousMap.{u, u + 1} j') from hj'.uliftMap.injective)
  have hAdj' : IsQuasicategoryLeftAdjoint L'
      (sheafDirectImage (uliftContinuousMap.{u, u + 1} j') spaces.{u}) :=
    sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      hj'.uliftMap
  obtain ⟨RQ, hRQ⟩ := IsInfinityTopos.exists_accessibleLeftExactLocalization_hypercompletion
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}))
  have hcomp0 : IsQuasicategoryLeftAdjoint (L' ≫ RQ)
      (iQ ≫ sheafDirectImage (uliftContinuousMap.{u, u + 1} j') spaces.{u}) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj' hRQ.adjunction
  have hcomp1 : IsQuasicategoryLeftAdjoint (iX ≫ (L' ≫ RQ))
      hypercompleteProperBaseChangeFiberIncl.{u} :=
    (hypercompleteProperBaseChangeFiberIncl_ι.{u}.symm ▸ hcomp0).restrict
  obtain ⟨adjComp⟩ := hcomp1.nonempty_adjunction
  let θ : j'L ≅ SSet.mapHomotopyCategory (iX ≫ (L' ≫ RQ)) := adj'.leftAdjointUniq adjComp
  have hconn : IsNConnective ⊤ ((f.map iX).map L') :=
    isNConnective_top_sheafInverseImage_counterexampleSheaf htX (f.map iX)
  have hIsoRQ : IsIso (homMk (((f.map iX).map L').map RQ)) :=
    (hRQ.isIso_homMk_map_iff_isNConnective_top (isInfinityTopos_sheavesOfSpace _) _).2 hconn
  have hIsoComp : IsIso ((SSet.mapHomotopyCategory (iX ≫ (L' ≫ RQ))).map (homMk f)) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    exact isIso_homMk_of_edge_eq _ _ rfl hIsoRQ
  exact (NatIso.isIso_map_iff θ (homMk f)).2 hIsoComp

/-- Consequently, on hypercomplete global sections over the fiber `Q × {0}`, the morphism `f : G ⟶ tX`
induces an isomorphism `Γ(Q, (G|_{Q × {0}})^∧) ⟶ Γ(Q, (tX|_{Q × {0}})^∧)` in `h(𝒮)`. -/
theorem isIso_fiberGlobalSections_counterexampleSheaf
    {tX : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htX : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) tX)
    (f : Edge counterexampleSheafHyp.{u} ⟨tX, mem_hypercompletion_of_isFinal htX⟩)
    {j'L : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adj' : j'L ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}) :
    IsIso ((SSet.mapHomotopyCategory
      (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
        SSet.{u + 1}) ≫ sheafGlobalSections (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u})).map
      (j'L.map (homMk f))) := by
  have := isIso_fiberPullback_counterexampleSheaf htX f adj'
  infer_instance

/-- **HTT Remark 6.5.4.9 (stalkwise failure for hypercomplete direct images).** For the terminal
morphism `f : G ⟶ tX` in `Shv(Q × [0, 1])^∧`, the stalk at `0 ∈ [0, 1]` of the hypercomplete direct
image `π_*^∧ f` is **not** an equivalence of spaces. -/
theorem not_isIso_stalk_pushforward_counterexampleSheaf
    {tX : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htX : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) tX)
    (f : Edge counterexampleSheafHyp.{u} ⟨tX, mem_hypercompletion_of_isFinal htX⟩) :
    ¬ IsIso (homMk ((f.map hypercompleteProperBaseChangeProj.{u}).map
      (hypercompletePointOfSpace zeroPointU.{u}).inverseImage)) := by
  intro hIso
  let pU := uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}
  let pf : Edge ((sheafDirectImage pU spaces.{u}).app (op ⦋0⦌) counterexampleSheaf.{u})
      ((sheafDirectImage pU spaces.{u}).app (op ⦋0⦌) tX) :=
    (f.map (hypercompletionInclusion _)).map (sheafDirectImage pU spaces.{u})
  have hedge : ((f.map hypercompleteProperBaseChangeProj.{u}).map
      (hypercompletePointOfSpace zeroPointU.{u}).inverseImage).edge =
      (pf.map (pointOfSpace zeroPointU.{u}).inverseImage).edge := by
    exact congrArg (fun k : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u})
          spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) ⟶ _ ↦
        (k ≫ (pointOfSpace zeroPointU.{u}).inverseImage).app (op ⦋1⦌) f.edge)
      hypercompleteProperBaseChangeProj_ι.{u}
  have hIso' : IsIso (homMk (pf.map (pointOfSpace zeroPointU.{u}).inverseImage)) :=
    isIso_homMk_of_edge_eq _ _ hedge hIso
  -- `π_* tX` is final in `Shv([0, 1])`, so its global sections are nonempty.
  have htI : IsFinal (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} : SSet.{u + 1})
      ((sheafDirectImage pU spaces.{u}).app (op ⦋0⦌) tX) := by
    refine (isFinal_sheavesOfSpace_iff isInfinityTopos_spaces.connectivityAmbient.exists_isFinal _).2
      fun V ↦ ?_
    rw [sheafEvaluation_app_vertex]
    change IsFinal spaces.{u} (sheafValue _ V)
    rw [sheafValue_sheafDirectImage]
    have h := (isFinal_sheavesOfSpace_iff isInfinityTopos_spaces.connectivityAmbient.exists_isFinal
      tX).1 htX (preimageOpens pU V)
    rwa [sheafEvaluation_app_vertex] at h
  have htopFinal : IsFinal spaces.{u}
      (sheafValue ((sheafDirectImage pU spaces.{u}).app (op ⦋0⦌) tX) ⊤) := by
    have h := (isFinal_sheavesOfSpace_iff isInfinityTopos_spaces.connectivityAmbient.exists_isFinal
      _).1 htI ⊤
    rwa [sheafEvaluation_app_vertex] at h
  obtain ⟨s0⟩ := nonempty_of_isFinal_spaces htopFinal
  let c : π₀ (sheafSections ((sheafDirectImage pU spaces.{u}).app (op ⦋0⦌) tX) ⊤) :=
    SSet.π₀.mk s0
  obtain ⟨W, -, h0W, x, -⟩ :=
    exists_restriction_mem_range_of_isIso_map hIso' (by trivial : zeroPointU.{u} ∈ (⊤ : Opens _)) c
  obtain ⟨sW, -⟩ := SSet.π₀.mk_surjective x
  have hval : sheafValue ((sheafDirectImage pU spaces.{u}).app (op ⦋0⦌) counterexampleSheaf.{u}) W =
      sheafValue counterexampleSheaf.{u} (preimageOpens pU W) :=
    sheafValue_sheafDirectImage _ _ _
  let sPre : (sheafSections counterexampleSheaf.{u} (preimageOpens pU W)) _⦋0⦌ :=
    cast (congrArg (fun z ↦ (spaces.vertexEquiv z).obj _⦋0⦌) hval) sW
  exact (isEmpty_sheafSections_counterexampleSheaf (preimageOpens pU W) fun q ↦ h0W).false sPre

/-- Colimit-stalk form of `not_isIso_stalk_pushforward_counterexampleSheaf`: `π_* f` is not an
equivalence on stalks at `0 ∈ [0, 1]`. -/
theorem not_isStalkEquivalence_pushforward_counterexampleSheaf
    {tX : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htX : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) tX)
    (f : Edge counterexampleSheafHyp.{u} ⟨tX, mem_hypercompletion_of_isFinal htX⟩) :
    ¬ IsStalkEquivalence
      ((f.map hypercompleteProperBaseChangeProj.{u}).map (hypercompletionInclusion _))
      zeroPointU.{u} := by
  intro hStalk
  apply not_isIso_stalk_pushforward_counterexampleSheaf htX f
  exact isIso_homMk_of_edge_eq _ _ rfl
    ((isIso_map_pointOfSpace_iff _ zeroPointU.{u}).2 hStalk)

/-- **Object-level stalk-vs-fiber-sections separation.** For every left adjoint `j'L` of
`hypercompleteProperBaseChangeFiberIncl`, there is **no** isomorphism in `h(𝒮)` between the
direct-image stalk `(π_*^∧ G)_0` and the hypercomplete fiber global sections
`Γ(Q, (G|_{Q × {0}})^∧)`. -/
theorem isEmpty_iso_stalk_fiberGlobalSections_counterexampleSheaf
    {j'L : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adj' : j'L ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}) :
    IsEmpty
      ((SSet.mapHomotopyCategory (hypercompletePointOfSpace zeroPointU.{u}).inverseImage).obj
          ((SSet.mapHomotopyCategory hypercompleteProperBaseChangeProj.{u}).obj
            (HomotopyCategory.mk counterexampleSheafHyp.{u})) ≅
        (SSet.mapHomotopyCategory
          (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
            SSet.{u + 1}) ≫ sheafGlobalSections (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u})).obj
          (j'L.obj (HomotopyCategory.mk counterexampleSheafHyp.{u}))) := by
  refine ⟨fun e ↦ ?_⟩
  let ShX := (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1})
  let ShQ := (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1})
  let ShI := (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} : SSet.{u + 1})
  let : ShX.Quasicategory := (isInfinityTopos_sheavesOfSpace _).connectivityAmbient.quasicategory
  let : ShQ.Quasicategory := (isInfinityTopos_sheavesOfSpace _).connectivityAmbient.quasicategory
  let : ShI.Quasicategory := (isInfinityTopos_sheavesOfSpace _).connectivityAmbient.quasicategory
  let : (hypercompletion ShX : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (hypercompletion ShQ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (hypercompletion ShI : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨tX, htX⟩ := exists_isFinal_sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u})
    isInfinityTopos_spaces.connectivityAmbient.exists_isFinal
  obtain ⟨fRaw, h1, h0⟩ := htX.exists_hom counterexampleSheaf.{u}
  let tXHyp : (hypercompletion ShX : SSet.{u + 1}) _⦋0⦌ := ⟨tX, mem_hypercompletion_of_isFinal htX⟩
  let f : Edge counterexampleSheafHyp.{u} tXHyp := liftEdgeHypercompletion (Edge.mk fRaw h1 h0)
  have htXHyp : IsFinal (hypercompletion ShX : SSet.{u + 1}) tXHyp :=
    isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _) htX
  obtain ⟨L_hyp, hL_hyp, hLex_hyp⟩ := exists_inverseImage_hypercompleteProperBaseChangeFiberIncl.{u}
  obtain ⟨adj_hyp⟩ := hL_hyp.nonempty_adjunction
  let θ : j'L ≅ SSet.mapHomotopyCategory L_hyp := adj'.leftAdjointUniq adj_hyp
  have htL : IsFinal (hypercompletion ShQ : SSet.{u + 1}) (L_hyp.app (op ⦋0⦌) tXHyp) :=
    hLex_hyp.isFinal_image htXHyp
  have htLiQ : IsFinal ShQ
      ((hypercompletionInclusion ShQ).app (op ⦋0⦌) (L_hyp.app (op ⦋0⦌) tXHyp)) :=
    (isLeftExact_hypercompletionInclusion ShQ (isInfinityTopos_sheavesOfSpace _)).isFinal_image htL
  have hGammaFinal : IsFinal spaces.{u}
      ((hypercompletionInclusion ShQ ≫
          sheafGlobalSections (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u}).app (op ⦋0⦌)
        (L_hyp.app (op ⦋0⦌) tXHyp)) :=
    (isFinal_sheavesOfSpace_iff isInfinityTopos_spaces.connectivityAmbient.exists_isFinal
      _).1 htLiQ ⊤
  have := isIso_fiberGlobalSections_counterexampleSheaf htX f adj'
  let Γ := SSet.mapHomotopyCategory (hypercompletionInclusion ShQ ≫
    sheafGlobalSections (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u})
  let eStalkFinal :
      (SSet.mapHomotopyCategory (hypercompletePointOfSpace zeroPointU.{u}).inverseImage).obj
          ((SSet.mapHomotopyCategory hypercompleteProperBaseChangeProj.{u}).obj
            (HomotopyCategory.mk counterexampleSheafHyp.{u})) ≅
        HomotopyCategory.mk
          ((hypercompletionInclusion ShQ ≫
              sheafGlobalSections (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u}).app (op ⦋0⦌)
            (L_hyp.app (op ⦋0⦌) tXHyp)) :=
    e ≪≫ asIso (Γ.map (j'L.map (homMk f))) ≪≫ Γ.mapIso (θ.app (HomotopyCategory.mk tXHyp))
  have hStalkGFinal : IsFinal spaces.{u}
      ((hypercompletePointOfSpace zeroPointU.{u}).inverseImage.app (op ⦋0⦌)
        (hypercompleteProperBaseChangeProj.{u}.app (op ⦋0⦌) counterexampleSheafHyp.{u})) :=
    isFinal_of_iso eStalkFinal.symm hGammaFinal
  have htI : IsFinal ShI ((hypercompletionInclusion ShI).app (op ⦋0⦌)
      (hypercompleteProperBaseChangeProj.{u}.app (op ⦋0⦌) tXHyp)) := by
    refine (isFinal_sheavesOfSpace_iff isInfinityTopos_spaces.connectivityAmbient.exists_isFinal _).2
      fun V ↦ ?_
    have hEq : (hypercompletionInclusion ShI).app (op ⦋0⦌)
        (hypercompleteProperBaseChangeProj.{u}.app (op ⦋0⦌) tXHyp) =
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u}).app
          (op ⦋0⦌) tX :=
      congrArg (fun k : (hypercompletion ShX : SSet.{u + 1}) ⟶ ShI ↦
        k.app (op ⦋0⦌) tXHyp) hypercompleteProperBaseChangeProj_ι.{u}
    rw [hEq, sheafEvaluation_app_vertex]
    change IsFinal spaces.{u} (sheafValue _ V)
    rw [sheafValue_sheafDirectImage]
    have h := (isFinal_sheavesOfSpace_iff isInfinityTopos_spaces.connectivityAmbient.exists_isFinal
      tX).1 htX (preimageOpens (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) V)
    rwa [sheafEvaluation_app_vertex] at h
  have htIHyp : IsFinal (hypercompletion ShI : SSet.{u + 1})
      (hypercompleteProperBaseChangeProj.{u}.app (op ⦋0⦌) tXHyp) :=
    isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _) htI
  have hStalkTFinal : IsFinal spaces.{u}
      ((hypercompletePointOfSpace zeroPointU.{u}).inverseImage.app (op ⦋0⦌)
        (hypercompleteProperBaseChangeProj.{u}.app (op ⦋0⦌) tXHyp)) :=
    (hypercompletePointOfSpace zeroPointU.{u}).leftExact.isFinal_image htIHyp
  exact not_isIso_stalk_pushforward_counterexampleSheaf htX f
    (isIso_homMk_of_isFinal hStalkGFinal hStalkTFinal _)

/-- **Non-hypercomplete positive contrast.** By `DirectImageStalks.isStalkEquivalence_sheafDirectImage_iff`,
in the non-hypercomplete `∞`-topos `Shv(-)`, the stalk of `π_* f` at `0` *does* agree with global
sections of the non-hypercomplete fiber restriction `j'^* f` over `Q × {0}`. Hence
`Γ(Q, j'^* f)` is **not** an equivalence (whereas `Γ(Q, (j'^*)^∧ f)` is an equivalence by
`isIso_fiberGlobalSections_counterexampleSheaf`). -/
theorem not_isIso_nonHypercomplete_fiberGlobalSections_counterexampleSheaf
    {tX : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htX : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) tX)
    (f : Edge counterexampleSheafHyp.{u} ⟨tX, mem_hypercompletion_of_isFinal htX⟩) :
    ¬ IsIso (homMk ((f.map (hypercompletionInclusion _)).map
      (sheafInverseImage.{u + 1, u} hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
        (i := uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u})
        (ULift.map_injective.2 isClosedEmbedding_properBaseChangeFiberIncl.injective) ≫
        sheafGlobalSections (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u}))) := by
  intro hFib
  have hW : Set.range properBaseChangeFiberIncl.{u} =
      properBaseChangeProj.{u} ⁻¹' {ULift.up (0 : unitInterval)} := by
    ext ⟨q, t⟩
    constructor
    · rintro ⟨q', hq'⟩
      exact congrArg Prod.snd hq'.symm
    · intro ht
      exact ⟨q, Prod.ext rfl ht.symm⟩
  have hStalk : IsStalkEquivalence
      ((f.map (hypercompletionInclusion _)).map
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u}))
      zeroPointU.{u} :=
    (isStalkEquivalence_sheafDirectImage_iff (f.map (hypercompletionInclusion _))
      isProperMap_properBaseChangeProj
      isClosedEmbedding_properBaseChangeFiberIncl.injective hW).2 hFib
  have hStalk' : IsStalkEquivalence
      ((f.map hypercompleteProperBaseChangeProj.{u}).map (hypercompletionInclusion _))
      zeroPointU.{u} := by
    rw [← isIso_map_pointOfSpace_iff] at hStalk ⊢
    have hedge : ((f.map hypercompleteProperBaseChangeProj.{u}).map
          (hypercompletionInclusion _) |>.map (pointOfSpace zeroPointU.{u}).inverseImage).edge =
        (((f.map (hypercompletionInclusion _)).map
          (sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u})).map
          (pointOfSpace zeroPointU.{u}).inverseImage).edge :=
      congrArg (fun k : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u})
            spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) ⟶ _ ↦
          (k ≫ (pointOfSpace zeroPointU.{u}).inverseImage).app (op ⦋1⦌) f.edge)
        hypercompleteProperBaseChangeProj_ι.{u}
    exact isIso_homMk_of_edge_eq _ _ hedge.symm hStalk
  exact not_isStalkEquivalence_pushforward_counterexampleSheaf htX f hStalk'

/-- **HTT Remark 6.5.4.9 (packaged stalk-vs-fiber-sections obstruction).** On the proper projection
`π : Q × [0, 1] ⟶ [0, 1]` at `0 ∈ [0, 1]`:
1. `Shv([0, 1])^∧` has enough points, and equivalences in `Shv([0, 1])^∧` are detected on stalks.
2. The hypercomplete fiber restriction `j'L ⊣ hypercompleteProperBaseChangeFiberIncl` exists.
3. There is a hypercomplete morphism `f : G ⟶ tX` in `Shv(Q × [0, 1])^∧` (with `G = counterexampleSheaf`
   and `tX` final) such that for every left adjoint `j'L`:
   - on hypercomplete fiber global sections `Γ(Q, j'L f)` IS an equivalence;
   - on direct-image stalks `(π_*^∧ f)_0` is NOT an equivalence (nor is `π_* f` a stalk equivalence
     at `0`);
   - there is NO isomorphism in `h(𝒮)` between `(π_*^∧ G)_0` and `Γ(Q, (G|_{Q × {0}})^∧)`;
   - whereas for non-hypercomplete sheaves, `Γ(Q, j'^* f)` fails to be an equivalence in exact
     agreement with `(π_* f)_0`. -/
theorem hypercompleteStalkVsFiberObstruction :
    HasEnoughPoints (hypercompletion (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} :
      SSet.{u + 1}) : SSet.{u + 1}) ∧
    (∃ j'L, Nonempty (j'L ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u})) ∧
    ∃ (tX : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (htX : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) tX)
      (f : Edge counterexampleSheafHyp.{u} ⟨tX, mem_hypercompletion_of_isFinal htX⟩),
      ¬ IsIso (homMk ((f.map hypercompleteProperBaseChangeProj.{u}).map
          (hypercompletePointOfSpace zeroPointU.{u}).inverseImage)) ∧
      ¬ IsStalkEquivalence
          ((f.map hypercompleteProperBaseChangeProj.{u}).map (hypercompletionInclusion _))
          zeroPointU.{u} ∧
      ¬ IsIso (homMk ((f.map (hypercompletionInclusion _)).map
          (sheafInverseImage.{u + 1, u} hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
            (i := uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u})
            (ULift.map_injective.2 isClosedEmbedding_properBaseChangeFiberIncl.injective) ≫
            sheafGlobalSections (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u}))) ∧
      ∀ {j'L}, (j'L ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}) →
        IsIso ((SSet.mapHomotopyCategory
          (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
            SSet.{u + 1}) ≫ sheafGlobalSections (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u})).map
          (j'L.map (homMk f))) ∧
        IsEmpty
          ((SSet.mapHomotopyCategory (hypercompletePointOfSpace zeroPointU.{u}).inverseImage).obj
              ((SSet.mapHomotopyCategory hypercompleteProperBaseChangeProj.{u}).obj
                (HomotopyCategory.mk counterexampleSheafHyp.{u})) ≅
            (SSet.mapHomotopyCategory
              (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
                SSet.{u + 1}) ≫ sheafGlobalSections (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u})).obj
              (j'L.obj (HomotopyCategory.mk counterexampleSheafHyp.{u}))) := by
  let ShX := (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1})
  let : ShX.Quasicategory := (isInfinityTopos_sheavesOfSpace _).connectivityAmbient.quasicategory
  let : (hypercompletion ShX : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
    SSet.{u + 1}) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L', hL', -⟩ := exists_inverseImage_hypercompleteProperBaseChangeFiberIncl.{u}
  obtain ⟨tX, htX⟩ := exists_isFinal_sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u})
    isInfinityTopos_spaces.connectivityAmbient.exists_isFinal
  obtain ⟨fRaw, h1, h0⟩ := htX.exists_hom counterexampleSheaf.{u}
  let tXHyp : (hypercompletion ShX : SSet.{u + 1}) _⦋0⦌ := ⟨tX, mem_hypercompletion_of_isFinal htX⟩
  let f : Edge counterexampleSheafHyp.{u} tXHyp := liftEdgeHypercompletion (Edge.mk fRaw h1 h0)
  exact ⟨hasEnoughPoints_hypercompletion_sheavesOfSpace _,
    ⟨SSet.mapHomotopyCategory L', hL'.nonempty_adjunction⟩,
    tX, htX, f,
    not_isIso_stalk_pushforward_counterexampleSheaf htX f,
    not_isStalkEquivalence_pushforward_counterexampleSheaf htX f,
    not_isIso_nonHypercomplete_fiberGlobalSections_counterexampleSheaf htX f,
    fun adj' ↦ ⟨isIso_fiberGlobalSections_counterexampleSheaf htX f adj',
      isEmpty_iso_stalk_fiberGlobalSections_counterexampleSheaf adj'⟩⟩

end Obstruction

end

end HigherToposTheory.HypercompleteStalkObstruction
