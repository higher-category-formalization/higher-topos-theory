module

public import HigherToposTheory.Chapter7.ClosedBaseChange
public import HigherToposTheory.Chapter7.SheafStalks

import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.SheafKSheafEquivalence
import all HigherToposTheory.Chapter7.SheafStalks

/-!
# Proper direct images are tested on fibres

Let `p : X ⟶ Y` be a proper map of locally compact Hausdorff spaces, where `Y` is also paracompact
of finite covering dimension. Let `f : F ⟶ G` be a morphism of sheaves of spaces on `X`. We show
that `p_* f : p_* F ⟶ p_* G` is an equivalence if and only if for every point `y` of `Y` the map
```
  Γ(X_y, F|X_y) ⟶ Γ(X_y, G|X_y)
```
on global sections over the fibre `X_y = p⁻¹(y)` is an equivalence of spaces.

## Method

By `SheafStalks` a morphism of sheaves on `Y` is an equivalence if and only if it is an equivalence
on stalks. By `ClosedBaseChange` the stalk of `p_* F` at `y` is `Γ(X_y, F|X_y)`, naturally in `F`.
This uses the base change of `p` to the point `y`, a special case of
[HTT Corollary 7.3.1.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=774).

The two modules describe stalks in different ways. In the first one the stalk is the cone point of
any colimit diagram over the open neighbourhoods of `y`, and a map of stalks is the edge at the cone
point of a transformation of such diagrams. In the second one it is the value at the compact subset
`{y}` of the `K`-sheaf of `F`, as a functor of `F`. We compare them for every locally compact
Hausdorff space and all coefficients `C` with left exact filtered colimits. The left Kan extension
of a morphism `f` of sheaves to all compact and open subsets is a transformation of diagrams on this
partially ordered set. Its restriction to `{y}` and the open neighbourhoods of `y` is a
transformation of colimit diagrams, and its edge at the cone point is the value at `{y}`.

## Hypotheses

The covering dimension and paracompactness of `Y` are only needed to detect equivalences on stalks.
If `p_* f` is an equivalence, then so are the maps on the fibres, without these conditions on `Y`
and for all coefficients `C` with small limits and left exact filtered colimits. Nothing is assumed
about the dimension of `X` or of the fibres.

## Main results

- `exists_isStalkTransformation_kSheafEvaluation`: the comparison of the two maps of stalks, with
  `isStalkEquivalence_iff_isIso_kSheafEvaluation` for sheaves of spaces.
- `isStalkEquivalence_sheafDirectImage_iff`: `p_* f` is an equivalence on stalks at `y` if and only
  if `f` induces an equivalence of global sections on the fibre over `y`.
- `isIso_homMk_fibre_of_isIso_sheafDirectImage`: if `p_* f` is an equivalence, then so are the maps
  on global sections of the fibres.
- `HasCoveringDimLE.isIso_homMk_sheafDirectImage_iff`: the test on fibres. In
  `HasCoveringDimLE.isIso_homMk_sheafDirectImage_iff_preimage` the fibres are the subsets
  `p⁻¹(y)` of `X`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace
open HigherToposTheory.CompactOrOpen
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- Homotopic functors send an edge to equivalences at the same time. -/
theorem AreHomotopic.isIso_homMk_map_iff {A B : SSet.{u}} [B.Quasicategory] {g g' : A ⟶ B}
    (h : AreHomotopic g g') {x y : A _⦋0⦌} (e : Edge x y) :
    IsIso (homMk (e.map g)) ↔ IsIso (homMk (e.map g')) :=
  have ⟨θ⟩ := h.nonempty_mapHomotopyCategory_iso
  NatIso.isIso_map_iff θ (homMk e)

/-! ### Edges of functor categories -/

section Edges

variable {K C : SSet.{u}} {F G : ((ihom K).obj C) _⦋0⦌} (e : Edge F G)

/-- Precomposition with a map of index simplicial sets. -/
private theorem whiskerRight_edgeTransformation {L : SSet.{u}} (k : L ⟶ K) :
    k ▷ (Δ[1] : SSet.{u}) ≫ edgeTransformation e =
      edgeTransformation (e.map ((pre k).app C)) := by
  rw [edgeTransformation, edgeTransformation, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange,
    Category.assoc, ← uncurry_eq]

/-- The value at a vertex. -/
private theorem transformationEdge_edgeTransformation (v : K _⦋0⦌) :
    transformationEdge (edgeTransformation e) v =
      SSet.yonedaEquiv.symm (e.map (evalAtVertex v C)).edge := by
  rw [transformationEdge, edgeTransformation, ← comp_evalAtVertex, SSet.yonedaEquiv_symm_comp]
  rfl

end Edges

/-! ### Two descriptions of the map of stalks -/

section Stalks

variable {X : Type u} [TopologicalSpace X]

/-- The open neighbourhoods of `x`, as the open sets above the compact set `{x}` in the partially
ordered set of compact and open subsets. -/
private def nhdsIso (x : X) : nerve {V : Opens X // x ∈ V}ᵒᵖ ≅
    nerve (posetSubAbove (fun S : CompactOrOpen X ↦ IsOpen S.1)
      (fromCompact (pointCompact x)))ᵒᵖ :=
  nerveOpOrderIso
    { toFun U := ⟨fromOpen U.1, Set.singleton_subset_iff.2 U.2, U.1.2⟩
      invFun S := ⟨⟨S.1.1, S.2.2⟩, Set.singleton_subset_iff.1 S.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }

/-- The cone over the open sets above `{x}`, as a map from `simplicialRightCone`. -/
private def pointCone (x : X) :
    simplicialRightCone (nerve (posetSubAbove (fun S : CompactOrOpen X ↦ IsOpen S.1)
      (fromCompact (pointCompact x)))ᵒᵖ) ⟶ nerve (CompactOrOpen X)ᵒᵖ :=
  posetCocone _ (fromCompact (pointCompact x))

/-- The cone of the open neighbourhoods of `x` with cone point `{x}`. -/
private def nhdsCone (x : X) :
    simplicialRightCone (nerve {V : Opens X // x ∈ V}ᵒᵖ) ⟶ nerve (CompactOrOpen X)ᵒᵖ :=
  simplicialRightConeFunctor.map (nhdsIso x).hom ≫ pointCone x

private theorem nhdsCone_base (x : X) :
    simplicialRightConeDiagram.app _ ≫ nhdsCone x = openNhdsNerve x ≫ iU X := by
  rw [nhdsCone, ← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
  exact (congrArg ((nhdsIso x).hom ≫ ·) (posetCocone_inl _ _)).trans rfl

private theorem nhdsCone_vertex (x : X) :
    (nhdsCone x).app (op ⦋0⦌) (simplicialRightConeVertex _) =
      posetOpVertex (fromCompact (pointCompact x)) := by
  have h : (nhdsCone x).app (op ⦋0⦌) (simplicialRightConeVertex _) =
      (pointCone x).app (op ⦋0⦌) ((simplicialRightConeFunctor.map (nhdsIso x).hom).app (op ⦋0⦌)
        (simplicialRightConeVertex _)) := rfl
  rw [h, simplicialRightConeVertex_map]
  exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    (posetCocone_inr _ _)).trans (SSet.yonedaEquiv_const _))

private theorem isColimitDiagram_nhdsCone (x : X) {C : SSet.{u}} [C.Quasicategory]
    {H : nerve (CompactOrOpen X)ᵒᵖ ⟶ C}
    (hH : IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) H) :
    IsColimitDiagram (nhdsCone x ≫ H) := by
  refine (isColimitDiagram_restrict_iff (isCofinal_of_isIso (nhdsIso x).hom)
    (pointCone x ≫ H)).1 ?_
  by_cases hx : IsOpen ({x} : Set X)
  · exact isColimitDiagram_posetCocone_of_prop H hx
  · exact (isPointwiseLeftKan_posetObjProp_iff _ H).1 hH _ hx

variable [T2Space X] [LocallyCompactSpace X] [Small.{v} X] {C : SSet.{u}} [C.Quasicategory]
  (hC : HasLeftExactFilteredColimits.{u, v} C)

/-- **The two maps of stalks agree.** Let `f : F ⟶ G` be a morphism of sheaves on a locally compact
Hausdorff space and `x` a point. There is a transformation of colimit diagrams over the open
neighbourhoods of `x`, given by `f` on these neighbourhoods, whose edge at the cone point is the map
`F_K({x}) ⟶ G_K({x})` of the values at `{x}` of the corresponding `K`-sheaves. -/
theorem exists_isStalkTransformation_kSheafEvaluation
    {F G : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌} (f : Edge F G) (x : X) :
    ∃ Q, IsStalkTransformation f x Q ∧ transformationEdge Q (simplicialRightConeVertex _) =
      SSet.yonedaEquiv.symm
        (f.map (sheavesToKSheaves X C hC ≫ kSheafEvaluation C (pointCompact x))).edge := by
  let S := compactOrOpenSheaves X C
  let e := (f.map (sheafExtension X C hC)).map S.ι
  have hKan (y : (S : SSet.{u}) _⦋0⦌) :
      IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1)
        ((functionSpaceVertexEquiv _ C).symm (S.ι.app (op ⦋0⦌) y)) := by
    refine ((mem_compactOrOpenSheaves_iff_isSheaf _).1 ?_).2
    rw [Equiv.apply_symm_apply]
    exact y.property
  refine ⟨nhdsCone x ▷ (Δ[1] : SSet.{u}) ≫ edgeTransformation e, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- The left Kan extension restricts to `f` on the open subsets.
    have h : iU X ▷ (Δ[1] : SSet.{u}) ≫ edgeTransformation e = sheafTransformation f := by
      rw [whiskerRight_edgeTransformation, sheafTransformation, edgeTransformation,
        SSet.yonedaEquiv_symm_comp]
      refine congrArg (fun z ↦ uncurry (SSet.yonedaEquiv.symm z)) ?_
      have h' := congrArg (fun k : (sheavesOfSpace X C : SSet.{u}) ⟶ _ ↦
        k.app (op ⦋1⦌) f.edge) (sheafExtension_restrictionToSheaves_assoc X C hC
          (sheavesOfSpace X C).ι)
      rw [restrictionToSheaves_ι] at h'
      exact h'
    rw [← Category.assoc, ← comp_whiskerRight, nhdsCone_base, comp_whiskerRight, Category.assoc, h]
  · have h := isColimitDiagram_nhdsCone x (hKan ((sheafExtension X C hC).app (op ⦋0⦌) F))
    rw [← ι₀_edgeTransformation e] at h
    exact h
  · have h := isColimitDiagram_nhdsCone x (hKan ((sheafExtension X C hC).app (op ⦋0⦌) G))
    rw [← ι₁_edgeTransformation e] at h
    exact h
  · have h : sheavesToKSheaves X C hC ≫ kSheafEvaluation C (pointCompact x) =
        sheafExtension X C hC ≫ S.ι ≫
          evalAtVertex (posetOpVertex (fromCompact (pointCompact x))) C := by
      rw [sheavesToKSheaves, kSheafEvaluation, Category.assoc, restrictionToKSheaves_ι_assoc,
        evalAtVertex_pre, iK_compactVertex]
    rw [transformationEdge, ← Category.assoc, lift_whiskerRight, SSet.const_comp, nhdsCone_vertex]
    refine (transformationEdge_edgeTransformation e _).trans (congrArg SSet.yonedaEquiv.symm ?_)
    exact (congrArg (fun k : (sheavesOfSpace X C : SSet.{u}) ⟶ C ↦ k.app (op ⦋1⦌) f.edge) h).symm

end Stalks

/-- Let `X` be a locally compact Hausdorff space and `f` a morphism of sheaves of spaces on `X`.
Then `f` is an equivalence on stalks at `x` if and only if it induces an equivalence
`F_K({x}) ⟶ G_K({x})` of the values at `{x}` of the corresponding `K`-sheaves. -/
theorem isStalkEquivalence_iff_isIso_kSheafEvaluation {X : Type u} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G) (x : ULift.{u + 1} X) :
    IsStalkEquivalence f x ↔ IsIso (homMk (f.map (sheavesToKSheaves (ULift.{u + 1} X) spaces.{u}
      hasLeftExactFilteredColimits_spaces ≫ kSheafEvaluation spaces.{u} (pointCompact x)))) := by
  obtain ⟨Q, hQ, h⟩ :=
    exists_isStalkTransformation_kSheafEvaluation hasLeftExactFilteredColimits_spaces f x
  rw [hQ.isStalkEquivalence_iff, h]
  exact ⟨isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _),
    isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm⟩

/-! ### Direct images -/

/-- **Fibres of an equivalence of direct images.** Let `p : X ⟶ Y` be a proper map of locally
compact Hausdorff spaces, `f : F ⟶ G` a morphism of sheaves on `X` with values in a quasicategory
with small limits and left exact filtered colimits, and `j` the inclusion of the fibre `W` of `p`
over `y`. If `p_* f` is an equivalence, then so is the map `Γ(W, j^* F) ⟶ Γ(W, j^* G)` of global
sections on the fibre. -/
theorem isIso_homMk_fibre_of_isIso_sheafDirectImage {X Y W : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace W] [T2Space X] [T2Space Y] [T2Space W]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] [CompactSpace W] [Small.{v} X] [Small.{v} Y]
    [Small.{v} W] {p : C(X, Y)} (hp : IsProperMap p) {j : C(W, X)} (hj : Function.Injective j)
    {y : Y} (hW : Set.range j = p ⁻¹' {y}) {C : SSet.{u}} [C.Quasicategory]
    (hC : HasLeftExactFilteredColimits.{u, v} C) (hLim : AdmitsSmallLimits.{u, v} C)
    {F G : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌} {f : Edge F G}
    (hf : IsIso (homMk (f.map (sheafDirectImage p C)))) :
    IsIso (homMk (f.map (sheafInverseImage hC hLim hj ≫ sheafGlobalSections W C))) :=
  ((areHomotopic_sheafDirectImage_stalk hp hj hW hC hLim).isIso_homMk_map_iff f).1
    (inferInstanceAs (IsIso ((mapHomotopyCategory (sheavesToKSheaves Y C hC ≫
      kSheafEvaluation C (pointCompact y))).map (homMk (f.map (sheafDirectImage p C))))))

section Spaces

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [LocallyCompactSpace X] [LocallyCompactSpace Y] {p : C(X, Y)}
  {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G)

/-- **The map of stalks of a proper direct image.** Let `p : X ⟶ Y` be a proper map of locally
compact Hausdorff spaces, `f : F ⟶ G` a morphism of sheaves of spaces on `X`, and `j` the inclusion
of the fibre `W` of `p` over `y`. Then `p_* f` is an equivalence on stalks at `y` if and only if the
map `Γ(W, j^* F) ⟶ Γ(W, j^* G)` of global sections on the fibre is an equivalence. -/
theorem isStalkEquivalence_sheafDirectImage_iff (hp : IsProperMap p) {W : Type u}
    [TopologicalSpace W] [T2Space W] [CompactSpace W] {j : C(W, X)} (hj : Function.Injective j)
    {y : Y} (hW : Set.range j = p ⁻¹' {y}) :
    IsStalkEquivalence (f.map (sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}))
        (ULift.up y) ↔
      IsIso (homMk (f.map (sheafInverseImage hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces (i := uliftContinuousMap.{u, u + 1} j)
          (ULift.map_injective.2 hj) ≫ sheafGlobalSections (ULift.{u + 1} W) spaces.{u}))) := by
  have hW' : Set.range (uliftContinuousMap.{u, u + 1} j) =
      uliftContinuousMap.{u, u + 1} p ⁻¹' {ULift.up y} := by
    ext x
    refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ ULift.ext (hW.subset ⟨w.down, rfl⟩), fun hx ↦ ?_⟩
    obtain ⟨w, hw⟩ := hW.superset (show p x.down = y from congrArg ULift.down hx)
    exact ⟨⟨w⟩, ULift.ext hw⟩
  rw [isStalkEquivalence_iff_isIso_kSheafEvaluation]
  exact (areHomotopic_sheafDirectImage_stalk (isProperMap_uliftContinuousMap hp) _ hW'
    hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces).isIso_homMk_map_iff f

/-- **Proper direct images are tested on fibres.** Let `p : X ⟶ Y` be a proper map of locally
compact Hausdorff spaces, where `Y` is paracompact of finite covering dimension, and let
`f : F ⟶ G` be a morphism of sheaves of spaces on `X`. For every point `y` of `Y` let `j y` be the
inclusion of a space `W y` which is mapped homeomorphically to the fibre of `p` over `y`. Then
`p_* f : p_* F ⟶ p_* G` is an equivalence if and only if for every `y` the map
`Γ(W y, (j y)^* F) ⟶ Γ(W y, (j y)^* G)` is an equivalence. -/
theorem HasCoveringDimLE.isIso_homMk_sheafDirectImage_iff [ParacompactSpace Y] {n : ℕ}
    (hY : HasCoveringDimLE Y n) (hp : IsProperMap p) {W : Y → Type u} [∀ y, TopologicalSpace (W y)]
    [∀ y, T2Space (W y)] [∀ y, CompactSpace (W y)] {j : ∀ y, C(W y, X)}
    (hj : ∀ y, Function.Injective (j y)) (hW : ∀ y, Set.range (j y) = p ⁻¹' {y}) :
    IsIso (homMk (f.map (sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}))) ↔
      ∀ y, IsIso (homMk (f.map (sheafInverseImage hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces (i := uliftContinuousMap.{u, u + 1} (j y))
          (ULift.map_injective.2 (hj y)) ≫
            sheafGlobalSections (ULift.{u + 1} (W y)) spaces.{u}))) :=
  hY.isIso_homMk_iff_forall_isStalkEquivalence.trans
    ⟨fun h y ↦ (isStalkEquivalence_sheafDirectImage_iff f hp (hj y) (hW y)).1 (h _),
      fun h y ↦ (isStalkEquivalence_sheafDirectImage_iff f hp (hj y.down) (hW y.down)).2 (h _)⟩

/-- **Proper direct images are tested on fibres**, for the fibres `p⁻¹(y)` as subsets of `X`. They
are compact since `p` is proper. -/
theorem HasCoveringDimLE.isIso_homMk_sheafDirectImage_iff_preimage [ParacompactSpace Y] {n : ℕ}
    (hY : HasCoveringDimLE Y n) (hp : IsProperMap p) :
    haveI (y : Y) : CompactSpace (p ⁻¹' {y}) :=
      isCompact_iff_compactSpace.1 (hp.isCompact_preimage isCompact_singleton)
    IsIso (homMk (f.map (sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}))) ↔
      ∀ y, IsIso (homMk (f.map (sheafInverseImage hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces
          (i := uliftContinuousMap.{u, u + 1} (⟨((↑) : p ⁻¹' {y} → X), continuous_subtype_val⟩))
          (ULift.map_injective.2 Subtype.val_injective) ≫
            sheafGlobalSections (ULift.{u + 1} (p ⁻¹' {y})) spaces.{u}))) :=
  haveI (y : Y) : CompactSpace (p ⁻¹' {y}) :=
    isCompact_iff_compactSpace.1 (hp.isCompact_preimage isCompact_singleton)
  hY.isIso_homMk_sheafDirectImage_iff f hp
    (j := fun y ↦ ⟨((↑) : p ⁻¹' {y} → X), continuous_subtype_val⟩)
    (fun _ ↦ Subtype.val_injective) fun _ ↦ Subtype.range_coe

end Spaces

end

end HigherToposTheory
