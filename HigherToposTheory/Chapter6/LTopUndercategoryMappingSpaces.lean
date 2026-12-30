module

public import HigherToposTheory.Chapter5.UndercategoryNerveMappingSpaces
public import HigherToposTheory.Chapter6.LTopSliceMappingSpaces
public import HigherToposTheory.Chapter5.AdjointMappingSpaceVertices
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter6.LTopSlicePushouts
public import HigherToposTheory.Chapter6.SectionPairEdges
public import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter6.LTopEdges
import all HigherToposTheory.Chapter6.LTopSlicePushouts
import all HigherToposTheory.Chapter6.SliceClassifyingTopos
import all HigherToposTheory.Chapter6.UniversalArrows
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Mapping spaces between slices in the undercategory of `LTop`

Let `U` and `V` be objects of an ∞-topos `X`. By the last part of
[HTT Remark 6.3.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=636), the mapping space
`Map_X(V, U)` is equivalent to the mapping space from `X_{/U}` to `X_{/V}` in the undercategory of
`LTop` at `X`. Here `LTop` is the ∞-category of ∞-topoi and inverse image functors.

- `LTopUnderPoint hp hφ`: the maps `σ` from `p : X ⟶ A` to `φ : X ⟶ Z` in the undercategory of
  `LTop` at `X`.
- `LTopUnderPoint.HasFunctor`, `LTopUnderPoint.comparison`: a map `σ` consists of an inverse image
  functor `ψ : A ⟶ Z` and an equivalence from `φ` to `p ≫ ψ`.
- `exists_equivalence_leftMappingSpace_lTop`: if `A` classifies sections of `U`, these maps form the
  space of sections of `φ(U)`.
- `exists_equivalence_leftMappingSpace_lTop_slice_slice`: the equivalence of the remark, described
  on points. An arrow `a : V ⟶ U` goes to the path component of `σ` if and only if the equivalence
  from `ρ*` to `π* ≫ ψ` takes the section `1 ⟶ ρ*(U)` given by `a` to the image under `ψ` of the
  diagonal section `1 ⟶ π*(U)` (`LTopUnderPoint.MatchesSections`).
- `component_eq_iff_exists_matchesSections`: the functor `ψ` and the equivalence from `ρ*` to
  `π* ≫ ψ` determine the path component of `σ`.
- `homMk_eq_of_matchesSections`: a map `σ` matches at most one homotopy class of arrows `a`.

The functor `ψ` alone does not determine the path component. For example, let `X` be the ∞-topos of
spaces with an action of a discrete group `G`, and let `U = V = G`. Then `Map_X(V, U)` is `G`, but
all functors `ψ` are equivalent. The points differ in the equivalence from `ρ*` to `π* ≫ ψ`.

The description on points determines the equivalence on path components only. For example, let `X`
be the ∞-topos of spaces, `V` a point and `U` a circle. Then both mapping spaces are connected, so
the description holds for every equivalence. The equivalence itself is determined as follows.

- `IsSliceComparison`: the map is homotopic to a composite of named maps. The first is given by the
  adjunction, the second by the pairs `(ρ*, β)`, and the third by the evaluation
  `ψ ↦ (π* ≫ ψ, ψ(δ))` at the diagonal section `δ`.
- `IsSliceComparison.unique`: two such maps are homotopic. So the equivalence of the remark is
  canonical.

The equivalence is not shown to be natural in `U` and `V`.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace HigherToposTheory

open SliceClassification

noncomputable section

/-! ### Edges of a core in a larger universe -/

section Core

variable {K B : SSet.{u}} {H : SSet.{u + 1}}
  (e : H ≅ (SSet.uliftFunctor.{u + 1, u}).obj (equivalenceCore B : SSet.{u}))

/-- The edge of `B` given by an edge of a copy of its core. -/
private def coreEdge (h : (Δ[1] : SSet.{u + 1}) ⟶ H) : B _⦋1⦌ :=
  (e.hom.app (op ⦋1⦌) (SSet.yonedaEquiv h)).down.val

private theorem yonedaEquiv_δ {X : SSet.{u}} (i : Fin 2) (h : (Δ[1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ h) = X.δ i (SSet.yonedaEquiv h) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem δ_coreEdge {h : (Δ[1] : SSet.{u + 1}) ⟶ H} {i : Fin 2}
    {b : (equivalenceCore B : SSet.{u}) _⦋0⦌}
    (hi : (stdSimplex.δ i ≫ h) ≫ e.hom = SSet.const (ULift.up b)) :
    B.δ i (coreEdge e h) = b.val := by
  have h₁ := congrArg SSet.yonedaEquiv hi
  rw [Category.assoc, yonedaEquiv_δ, SSet.yonedaEquiv_comp] at h₁
  replace h₁ := h₁.trans (SSet.yonedaEquiv_const
    (X := (SSet.uliftFunctor.{u + 1, u}).obj (equivalenceCore B : SSet.{u})) (ULift.up b))
  exact congrArg (fun a ↦ (ULift.down a).val) h₁

/-- Edges of the core of the total space of a left fibration over a given edge of the core of the
base. -/
private theorem pathOver_core_iff [K.Quasicategory] [B.Quasicategory] {q : K ⟶ B}
    (hq : IsLeftFibration q)
    (h : (Δ[1] : SSet.{u + 1}) ⟶ H) (v w : K _⦋0⦌) :
    PathOver ((SSet.uliftFunctor.{u + 1, u}).map (equivalenceCoreMap q) ≫ e.inv) h
        (SSet.yonedaEquiv.symm (ULift.up (equivalenceCoreVertex v)))
        (SSet.yonedaEquiv.symm (ULift.up (equivalenceCoreVertex w))) ↔
      ∃ E : Edge v w, q.app (op ⦋1⦌) E.edge = coreEdge e h := by
  constructor
  · rintro ⟨m, h₁, h₀, hm⟩
    have h₂ := (yonedaEquiv_δ 1 m).symm.trans ((congrArg SSet.yonedaEquiv h₁).trans
      (Equiv.apply_symm_apply _ _))
    have h₃ := (yonedaEquiv_δ 0 m).symm.trans ((congrArg SSet.yonedaEquiv h₀).trans
      (Equiv.apply_symm_apply _ _))
    refine ⟨Edge.mk (SSet.yonedaEquiv m).down.val (congrArg (fun a ↦ (ULift.down a).val) h₂)
      (congrArg (fun a ↦ (ULift.down a).val) h₃), ?_⟩
    rw [← Category.assoc, Iso.comp_inv_eq] at hm
    have h₄ := congrArg SSet.yonedaEquiv hm
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h₄
    exact congrArg (fun a ↦ (ULift.down a).val) h₄
  · rintro ⟨E, hE⟩
    let b : (Δ[1] : SSet.{u}) ⟶ (equivalenceCore B : SSet.{u}) :=
      SSet.yonedaEquiv.symm (e.hom.app (op ⦋1⦌) (SSet.yonedaEquiv h)).down
    have hb : SSet.yonedaEquiv.symm E.edge ≫ q = b ≫ (equivalenceCore B).ι := by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hE]
      rfl
    let l := (IsLeftFibration.isPullback_equivalenceCoreMap hq).lift _ _ hb
    have l₁ : (SSet.yonedaEquiv l).val = E.edge := by
      have := congrArg SSet.yonedaEquiv
        ((IsLeftFibration.isPullback_equivalenceCoreMap hq).lift_fst _ _ hb)
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
      exact this
    have l₂ : (equivalenceCoreMap q).app (op ⦋1⦌) (SSet.yonedaEquiv l) =
        (e.hom.app (op ⦋1⦌) (SSet.yonedaEquiv h)).down := by
      have := congrArg SSet.yonedaEquiv
        ((IsLeftFibration.isPullback_equivalenceCoreMap hq).lift_snd _ _ hb)
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
      exact this
    let m : (Δ[1] : SSet.{u + 1}) ⟶
        (SSet.uliftFunctor.{u + 1, u}).obj (equivalenceCore K : SSet.{u}) :=
      SSet.yonedaEquiv.symm (ULift.up (SSet.yonedaEquiv l))
    refine ⟨m, ?_, ?_, ?_⟩
    · refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ?_
      exact congrArg SSet.yonedaEquiv.symm (congrArg ULift.up (Subtype.ext
        ((congrArg (K.δ 1) l₁).trans E.src_eq)))
    · refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ?_
      exact congrArg SSet.yonedaEquiv.symm (congrArg ULift.up (Subtype.ext
        ((congrArg (K.δ 0) l₁).trans E.tgt_eq)))
    · rw [← Category.assoc, Iso.comp_inv_eq]
      refine (SSet.yonedaEquiv_symm_comp _ _).trans ((Equiv.symm_apply_eq _).2 ?_)
      exact (congrArg ULift.up l₂).trans (SSet.yonedaEquiv_comp h e.hom).symm

end Core

/-! ### Points of mapping spaces in the undercategory -/

/-- The point of a mapping space of `LTop` given by an inverse image functor. -/
abbrev lTopHomPoint {X Z : LTopStrict.{u}} {φ : X.val.1 ⟶ Z.val.1} (hφ : IsInverseImageFunctor φ) :
    (Δ[0] : SSet.{u + 2}) ⟶ (X ⟶[SSet.{u + 2}] Z) :=
  SSet.const ((eHomEquiv SSet.{u + 2} (LTopStrict.hom hφ)).app (op ⦋0⦌) PUnit.unit)

private theorem lTopHomPoint_homIso {X Z : LTopStrict.{u}} {φ : X.val.1 ⟶ Z.val.1}
    (hφ : IsInverseImageFunctor φ) : lTopHomPoint hφ ≫ (lTopHomIso X Z).hom =
      SSet.const (ULift.up (inverseImageCoreVertex hφ)) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const ((congrArg (fun a ↦
    (lTopHomIso X Z).hom.app (op ⦋0⦌) (a.app (op ⦋0⦌) PUnit.unit))
      (LTopStrict.eHomEquiv_hom hφ)).trans (lTopHomIso_lTopArrow hφ)))

/-- The points of a mapping space in the undercategory of `LTop` at `X`, from `p : X ⟶ A` to
`φ : X ⟶ Z`. -/
abbrev LTopUnderPoint {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    (hp : IsInverseImageFunctor p) {φ : X.val.1 ⟶ Z.val.1} (hφ : IsInverseImageFunctor φ) :=
  (Δ[0] : SSet.{u + 2}) ⟶ leftMappingSpace (undercategoryVertex (lTopEdge hp))
    (undercategoryVertex (lTopEdge hφ))

/-- The edge of `LTop` under the map `σ` is the edge of the functor `ψ : A ⟶ Z`. -/
def LTopUnderPoint.HasFunctor {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) {ψ : A.val.1 ⟶ Z.val.1} (hψ : IsInverseImageFunctor ψ) : Prop :=
  leftMappingSpaceEdge σ ≫ simplicialUndercategoryProjection _ =
    SSet.yonedaEquiv.symm (lTopEdge hψ).edge

/-- The definition of `LTopUnderPoint.HasFunctor`, for importing modules. -/
theorem LTopUnderPoint.hasFunctor_iff {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) {ψ : A.val.1 ⟶ Z.val.1} (hψ : IsInverseImageFunctor ψ) :
    σ.HasFunctor hψ ↔ leftMappingSpaceEdge σ ≫ simplicialUndercategoryProjection _ =
      SSet.yonedaEquiv.symm (lTopEdge hψ).edge := by
  rfl

private theorem lTopHomPoint_comp {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    (hp : IsInverseImageFunctor p) {ψ : A.val.1 ⟶ Z.val.1} (hψ : IsInverseImageFunctor ψ) :
    lTopHomPoint hψ ≫ eHomWhiskerRight SSet.{u + 2} (LTopStrict.hom hp) Z =
      lTopHomPoint (hp.comp hψ) := by
  refine (cancel_mono (lTopHomIso X Z).hom).1 ?_
  refine Eq.trans ?_ (lTopHomPoint_homIso (hp.comp hψ)).symm
  refine (Category.assoc _ _ _).trans ((congrArg (lTopHomPoint hψ ≫ ·)
    (LTopStrict.eHomWhiskerRight_hom hp Z)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lTopHomPoint_homIso hψ)).trans ?_)
  refine (SSet.const_comp _ _).trans (congrArg SSet.const (congrArg ULift.up (Subtype.ext ?_)))
  refine Eq.trans ?_ (inverseImageCoreVertex_val (hp.comp hψ)).symm
  exact (congrArg ((inverseImageRestriction hp Z.val.1).app (op ⦋0⦌))
    (inverseImageCoreVertex_val hψ)).trans (inverseImageRestriction_vertex hp hψ)

/-- The homotopy from `φ` to `p ≫ ψ` given by a map `σ` with underlying functor `ψ`, as an edge of
the mapping space of `LTop`. -/
def LTopUnderPoint.homotopy {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) : (Δ[1] : SSet.{u + 2}) ⟶ (X ⟶[SSet.{u + 2}] Z) :=
  undercategoryHomotopy (B := lTopSimplicial.{u}) lTopNerveIso.{u}
    (p := LTopStrict.hom hp) (φ := LTopStrict.hom hφ) σ

theorem LTopUnderPoint.homotopy_endpoints {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ}
    (h : σ.HasFunctor hψ) :
    stdSimplex.δ (1 : Fin 2) ≫ σ.homotopy = lTopHomPoint hφ ∧
      stdSimplex.δ (0 : Fin 2) ≫ σ.homotopy = lTopHomPoint (hp.comp hψ) := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have h₁ := kanComplex_lTopSimplicial_hom A Z
  have h₂ := kanComplex_lTopSimplicial_hom X Z
  obtain ⟨h₃, h₄⟩ := undercategoryHomotopy_endpoints (B := lTopSimplicial.{u}) lTopNerveIso.{u}
    (hyz := h₁) (hxz := h₂) (p := LTopStrict.hom hp) (φ := LTopStrict.hom hφ) σ
      (LTopStrict.hom hψ) h
  exact ⟨h₃, h₄.trans (lTopHomPoint_comp hp hψ)⟩

/-- **The comparison of a point.** A map `σ` from `p : X ⟶ A` to `φ : X ⟶ Z` in the undercategory of
`LTop` at `X`, with underlying functor `ψ`, contains an equivalence from `φ` to `p ≫ ψ`. It is given
here as an edge of the ∞-category `Fun*(X, Z)`. -/
def LTopUnderPoint.comparison {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ}
    (h : σ.HasFunctor hψ) : Edge (inverseImageVertex hφ) (inverseImageVertex (hp.comp hψ)) :=
  Edge.mk (coreEdge (lTopHomIso X Z) σ.homotopy)
    ((δ_coreEdge (lTopHomIso X Z) ((congrArg (· ≫ (lTopHomIso X Z).hom)
      (σ.homotopy_endpoints h).1).trans (lTopHomPoint_homIso hφ))).trans
        (inverseImageCoreVertex_val hφ))
    ((δ_coreEdge (lTopHomIso X Z) ((congrArg (· ≫ (lTopHomIso X Z).hom)
      (σ.homotopy_endpoints h).2).trans (lTopHomPoint_homIso (hp.comp hψ)))).trans
        (inverseImageCoreVertex_val (hp.comp hψ)))

/-- Let `α : 1 ⟶ p(U)` and `β : 1 ⟶ φ(U)` be sections. A map `σ` from `p` to `φ` in the
undercategory of `LTop`, with underlying functor `ψ` and equivalence `e : φ ≃ p ≫ ψ`, *matches the
sections* if `e_U ∘ β = ψ(α)` up to the arrow between the sources `1` and `ψ(1)`, in the homotopy
category. -/
@[expose] def LTopUnderPoint.MatchesSections {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ}
    (h : σ.HasFunctor hψ) {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌} (α : Edge o (p.app (op ⦋0⦌) U))
    {t : Z.val.1 _⦋0⦌} (β : Edge t (φ.app (op ⦋0⦌) U)) : Prop :=
  ∃ s : Edge t (ψ.app (op ⦋0⦌) o),
    homMk β ≫ homMk (inverseImageEdgeAt (σ.comparison h) U) = homMk s ≫ homMk (α.map ψ)

/-- The comparison of a point is an equivalence. -/
theorem LTopUnderPoint.isIso_homMk_comparison {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ}
    (h : σ.HasFunctor hψ) : IsIso (homMk (σ.comparison h)) := by
  have := IsInfinityTopos.quasicategory_ambient Z.property
  have := quasicategory_inverseImageFunctors X.val.1 Z.val.1
  exact (edge_mem_equivalenceCore_iff_isIso_homMk _).1 (Subtype.property _)

/-- A map `σ` in the undercategory gives a triangle under `X` which commutes up to equivalence. -/
theorem LTopUnderPoint.areHomotopic {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ}
    (h : σ.HasFunctor hψ) : AreHomotopic (p ≫ ψ) φ := by
  have := IsInfinityTopos.quasicategory_ambient Z.property
  have := σ.isIso_homMk_comparison h
  exact (areHomotopic_iff_nonempty_iso (hp.comp hψ) hφ).2 ⟨(asIso (homMk (σ.comparison h))).symm⟩

/-- A map `σ` in the undercategory matches at most one section `β : 1 ⟶ φ(U)`, up to homotopy. So
the functor `ψ` of `σ` and its equivalence from `φ` to `p ≫ ψ` determine `β`. -/
theorem LTopUnderPoint.MatchesSections.unique {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    {σ : LTopUnderPoint hp hφ} {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ}
    {h : σ.HasFunctor hψ} {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌} (ho : IsFinal A.val.1 o)
    {α : Edge o (p.app (op ⦋0⦌) U)} {t : Z.val.1 _⦋0⦌} {β β' : Edge t (φ.app (op ⦋0⦌) U)}
    (h₁ : σ.MatchesSections h α β) (h₂ : σ.MatchesSections h α β') : homMk β = homMk β' := by
  have := IsInfinityTopos.quasicategory_ambient Z.property
  obtain ⟨s, hs⟩ := h₁
  obtain ⟨s', hs'⟩ := h₂
  obtain ⟨T⟩ := nonempty_isTerminal_of_isFinal (hψ.isFinal ho)
  have : IsIso (homMk (inverseImageEdgeAt (σ.comparison h) U)) := by
    have := σ.isIso_homMk_comparison h
    exact isIso_homMk_inverseImageEdgeAt _ U
  rw [← cancel_mono (homMk (inverseImageEdgeAt (σ.comparison h) U)), hs, hs', T.hom_ext (homMk s)]

/-- Matching sections depends only on the homotopy class of the section. -/
theorem LTopUnderPoint.MatchesSections.congr {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    {σ : LTopUnderPoint hp hφ} {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ}
    {h : σ.HasFunctor hψ} {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌} {α : Edge o (p.app (op ⦋0⦌) U)}
    {t : Z.val.1 _⦋0⦌} {β β' : Edge t (φ.app (op ⦋0⦌) U)} (h₁ : σ.MatchesSections h α β)
    (hβ : homMk β = homMk β') : σ.MatchesSections h α β' := by
  obtain ⟨s, hs⟩ := h₁
  exact ⟨s, hβ ▸ hs⟩

/-- *The canonical comparison in the undercategory of `LTop`.* The property is
`IsUndercategoryComparison` with the following data:

- the coherent nerve is `LTop`, by `lTopNerveIso`,
- the arrows are `p : X ⟶ A` and `φ : X ⟶ Z`, as arrows of `lTopSimplicial` (`LTopStrict.hom`),
- `k : Hom(A, Z) ⟶ E` is the evaluation `ψ ↦ (p ≫ ψ, ψ(α))` (`lTopSectionEvaluation`), where `E` is
  the space of the pairs of an inverse image functor `φ' : X ⟶ Z` and a section `1 ⟶ φ'(U)`,
- `q : E ⟶ Hom(X, Z)` is the projection to `φ'` (`lTopSectionPairsProjection`).

So `Θ` is homotopic to the composite of the comparison of the fibres of `E` and of the space of
triangles with first edge `p` (`IsFibreComparison`), the isomorphism of the latter with the opposite
of a homotopy fibre of the composition with `p`, the natural isomorphism of a space with its
opposite, and the isomorphism `precompositionFiberIso` with the mapping space. This determines `Θ`
up to homotopy (`IsLTopUnderComparison.unique`). -/
def IsLTopUnderComparison {X A : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    (hp : IsInverseImageFunctor p) {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌}
    (α : Edge o (p.app (op ⦋0⦌) U)) (ho : IsFinal A.val.1 o) (Z : LTopStrict.{u})
    {φ : X.val.1 ⟶ Z.val.1} (hφ : IsInverseImageFunctor φ)
    (Θ : pullback (lTopSectionPairsProjection U Z) (lTopHomPoint hφ) ⟶
      leftMappingSpace (undercategoryVertex (lTopEdge hp)) (undercategoryVertex (lTopEdge hφ))) :
    Prop :=
  IsUndercategoryComparison (B := lTopSimplicial.{u}) lTopNerveIso.{u} (LTopStrict.hom hp)
    (LTopStrict.hom hφ) (lTopSectionEvaluation hp α ho Z) (lTopSectionPairsProjection U Z) Θ

/-- The canonical comparison is unique up to homotopy. -/
theorem IsLTopUnderComparison.unique {X A : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌}
    {α : Edge o (p.app (op ⦋0⦌) U)} {ho : IsFinal A.val.1 o} {Z : LTopStrict.{u}}
    (hα : categoricalEquivalences (lTopSectionEvaluation hp α ho Z))
    {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    {Θ Θ' : pullback (lTopSectionPairsProjection U Z) (lTopHomPoint hφ) ⟶
      leftMappingSpace (undercategoryVertex (lTopEdge hp)) (undercategoryVertex (lTopEdge hφ))}
    (h : IsLTopUnderComparison hp α ho Z hφ Θ) (h' : IsLTopUnderComparison hp α ho Z hφ Θ') :
    toKanHomotopyCategory.map Θ = toKanHomotopyCategory.map Θ' := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have h₁ := kanComplex_lTopSimplicial_hom A Z
  have h₂ := kanComplex_lTopSimplicial_hom X Z
  have h₃ := fibration_lTopSectionPairsProjection U Z
  exact IsUndercategoryComparison.unique (B := lTopSimplicial.{u}) lTopNerveIso.{u}
    (hyz := h₁) (hxz := h₂) (hq := h₃) hα h h'

/-- **Mapping spaces in the undercategory of `LTop`.** Let `p : X ⟶ A` be an inverse image functor
and let `α : 1 ⟶ p(U)` be an arrow of `A` with final source, such that evaluation at `α` identifies
the maps from `A` to `Z` with the pairs of an inverse image functor on `X` and a section. For
`φ : X ⟶ Z` the space of sections of `φ(U)` is equivalent to the mapping space from `p` to `φ` in
the undercategory of `LTop` at `X`. Let `σ` be such a map with underlying functor `ψ`. A point `P`
goes to the path component of `σ` if and only if `P` is joined with the pair `(p ≫ ψ, ψ(α))` by an
edge over the homotopy from `φ` to `p ≫ ψ` given by `σ`.

The equivalence is the canonical comparison `IsLTopUnderComparison` for the evaluation at `α`, so
it is determined up to homotopy. -/
theorem exists_equivalence_leftMappingSpace_lTop {X A : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    (hp : IsInverseImageFunctor p) {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌}
    (α : Edge o (p.app (op ⦋0⦌) U)) (ho : IsFinal A.val.1 o) (Z : LTopStrict.{u})
    (hα : categoricalEquivalences (lTopSectionEvaluation hp α ho Z)) {φ : X.val.1 ⟶ Z.val.1}
    (hφ : IsInverseImageFunctor φ) :
    ∃ Θ : pullback (lTopSectionPairsProjection U Z) (lTopHomPoint hφ) ⟶
        leftMappingSpace (undercategoryVertex (lTopEdge hp)) (undercategoryVertex (lTopEdge hφ)),
      categoricalEquivalences Θ ∧ (∀ (P : (Δ[0] : SSet.{u + 2}) ⟶ _) (σ : LTopUnderPoint hp hφ)
        {ψ : A.val.1 ⟶ Z.val.1} (hψ : IsInverseImageFunctor ψ), σ.HasFunctor hψ →
        (toKanHomotopyCategory.map (P ≫ Θ) = toKanHomotopyCategory.map σ ↔
          PathOver (lTopSectionPairsProjection U Z) σ.homotopy (P ≫ pullback.fst _ _)
            (lTopHomPoint hψ ≫ lTopSectionEvaluation hp α ho Z))) ∧
      IsLTopUnderComparison hp α ho Z hφ Θ := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have h₁ := kanComplex_lTopSimplicial_hom A Z
  have h₂ := kanComplex_lTopSimplicial_hom X Z
  have h₃ := fibration_lTopSectionPairsProjection U Z
  obtain ⟨Θ, hΘ, -, H, H'⟩ := exists_equivalence_leftMappingSpace_undercategoryVertex
    (B := lTopSimplicial.{u}) lTopNerveIso.{u} (LTopStrict.hom hp) (LTopStrict.hom hφ)
    (hyz := h₁) (hxz := h₂) hα (lTopSectionEvaluation_projection _ _ _ _)
  exact ⟨Θ, hΘ, fun P σ ψ hψ h ↦ H P σ (LTopStrict.hom hψ) h, H'⟩

/-- Every map in the undercategory of `LTop` has an underlying inverse image functor. -/
theorem LTopUnderPoint.exists_hasFunctor {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (P : LTopUnderPoint hp hφ) :
    ∃ (ψ : A.val.1 ⟶ Z.val.1) (hψ : IsInverseImageFunctor ψ), P.HasFunctor hψ := by
  let m := leftMappingSpaceEdge P ≫ simplicialUndercategoryProjection _
  have h₁ : stdSimplex.δ (1 : Fin 2) ≫ m = SSet.const (lTopVertex A) := by
    refine (congrArg (· ≫ _) (stdSimplex_δ_one_leftMappingSpaceEdge P)).trans ?_
    exact (SSet.const_comp _ _).trans
      (congrArg SSet.const (simplicialUndercategoryProjection_undercategoryVertex _))
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ m = SSet.const (lTopVertex Z) := by
    refine (congrArg (· ≫ _) (stdSimplex_δ_zero_leftMappingSpaceEdge P)).trans ?_
    exact (SSet.const_comp _ _).trans
      (congrArg SSet.const (simplicialUndercategoryProjection_undercategoryVertex _))
  let e : Edge (lTopVertex A) (lTopVertex Z) := Edge.mk (SSet.yonedaEquiv m)
    (by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, h₁,
        SSet.yonedaEquiv_symm_zero])
    (by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, h₀,
        SSet.yonedaEquiv_symm_zero])
  refine ⟨lTopEdgeFunctor e, isInverseImageFunctor_lTopEdgeFunctor e, ?_⟩
  rw [LTopUnderPoint.HasFunctor, lTopEdge_lTopEdgeFunctor]
  exact (SSet.yonedaEquiv.symm_apply_apply m).symm

/-! ### The fibre of the pairs, on vertices -/

private theorem isPullback_of_eq {K L M N : SSet.{u}} {a : K ⟶ L} {b : K ⟶ M} {p : L ⟶ N}
    {r r' : M ⟶ N} (h : IsPullback a b p r) (e : r = r') : IsPullback a b p r' :=
  e ▸ h

/-- The map `e` sends an arrow `β : t ⟶ φ(U)` to the pair `(φ, β)`: the first component of `e` is
the inclusion of `Map(t, φ(U))` in the arrows of `Z`, and the second component is constant. -/
@[expose] def IsSectionPairInclusion {X Z : SSet.{u + 1}} {φ : X ⟶ Z} (hφ : IsInverseImageFunctor φ)
    (U : X _⦋0⦌) {t : Z _⦋0⦌} (e : cylinderMappingFiber t (φ.app (op ⦋0⦌) U) ⟶
      (equivalenceCore (sectionPairs U Z) : SSet.{u + 1})) : Prop :=
  (e ≫ (equivalenceCore (sectionPairs U Z)).ι ≫
      pullback.fst (pointedObjectsTarget Z) (inverseImageEvaluation U Z)) ≫ (pointedObjects Z).ι =
        cylinderMappingFiberInclusion _ _ ∧
    e ≫ (equivalenceCore (sectionPairs U Z)).ι ≫
      pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z) =
        SSet.const (inverseImageVertex hφ)

theorem IsSectionPairInclusion.unique {X Z : SSet.{u + 1}} {φ : X ⟶ Z}
    {hφ : IsInverseImageFunctor φ} {U : X _⦋0⦌} {t : Z _⦋0⦌}
    {e e' : cylinderMappingFiber t (φ.app (op ⦋0⦌) U) ⟶
      (equivalenceCore (sectionPairs U Z) : SSet.{u + 1})}
    (h : IsSectionPairInclusion hφ U e) (h' : IsSectionPairInclusion hφ U e') : e = e' := by
  refine (cancel_mono (equivalenceCore (sectionPairs U Z)).ι).1 (pullback.hom_ext ?_ ?_)
  · refine (cancel_mono (pointedObjects Z).ι).1 ?_
    exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans ((h.1.trans h'.1.symm).trans
      (congrArg (· ≫ _) (Category.assoc _ _ _)).symm)
  · exact (Category.assoc _ _ _).trans ((h.2.trans h'.2.symm).trans (Category.assoc _ _ _).symm)

/-- The fibre over `φ` of the pairs `(φ, 1 ⟶ φ(U))`: an arrow `β` goes to the pair `(φ, β)`. -/
private theorem exists_sectionPairs_fiber {X Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {φ : X ⟶ Z} (hφ : IsInverseImageFunctor φ) (U : X _⦋0⦌) {t : Z _⦋0⦌} (ht : IsFinal Z t) :
    ∃ d : cylinderMappingFiber t (φ.app (op ⦋0⦌) U) ⟶
        pullback (equivalenceCoreMap (pullback.snd (pointedObjectsTarget Z)
            (inverseImageEvaluation U Z)))
          (SSet.const (inverseImageCoreVertex hφ) : (Δ[0] : SSet.{u + 1}) ⟶ inverseImageCore X Z),
      categoricalEquivalences d ∧ (∀ β : Edge t (φ.app (op ⦋0⦌) U),
        ((d ≫ pullback.fst _ _).app (op ⦋0⦌) ((cylinderMappingFiberVertexEquiv _ _).symm β)).val =
          sectionPair hZ hφ β ht) ∧ IsSectionPairInclusion hφ U (d ≫ pullback.fst _ _) := by
  have := hZ.quasicategory_ambient
  have := quasicategory_inverseImageFunctors X Z
  have : (sectionPairs U Z).Quasicategory := quasicategory_sectionPairs hZ U
  let q₀ : sectionPairs U Z ⟶ (inverseImageFunctors X Z : SSet.{u + 1}) := pullback.snd _ _
  have hq₀ : IsLeftFibration q₀ := isLeftFibration_sectionPairs_snd hZ U
  obtain ⟨d, hd, hd'⟩ := exists_mappingSpace_equivalence_pointedObjectsTarget_fiber ht
    (φ.app (op ⦋0⦌) U)
  have h := ((IsPullback.of_hasPullback (equivalenceCoreMap q₀)
    (SSet.const (inverseImageCoreVertex hφ) : (Δ[0] : SSet.{u + 1}) ⟶ _)).paste_horiz
      hq₀.isPullback_equivalenceCoreMap).paste_horiz
        (IsPullback.of_hasPullback (pointedObjectsTarget Z) (inverseImageEvaluation U Z))
  have hv : ((SSet.const (inverseImageCoreVertex hφ) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
      (equivalenceCore (inverseImageFunctors X Z : SSet.{u + 1})).ι) ≫
        inverseImageEvaluation U Z = SSet.const (φ.app (op ⦋0⦌) U) :=
    (congrArg (· ≫ inverseImageEvaluation U Z) (SSet.const_comp (inverseImageCoreVertex hφ)
      (equivalenceCore (inverseImageFunctors X Z : SSet.{u + 1})).ι)).trans <|
        (SSet.const_comp _ _).trans
          (congrArg SSet.const ((congrArg ((inverseImageEvaluation U Z).app (op ⦋0⦌))
            (inverseImageCoreVertex_val hφ)).trans
              (inverseImageEvaluation_app_inverseImageVertex hφ U)))
  replace h := isPullback_of_eq h hv
  let i := h.isoPullback.symm
  have hi : categoricalEquivalences i.hom := categoricalEquivalences.of_isIso i.hom
  have hif : i.hom ≫ (pullback.fst (equivalenceCoreMap q₀)
    (SSet.const (inverseImageCoreVertex hφ)) ≫
      (equivalenceCore (sectionPairs U Z)).ι) ≫ pullback.fst (pointedObjectsTarget Z)
        (inverseImageEvaluation U Z) = pullback.fst _ _ :=
    h.isoPullback_inv_fst
  have h₁ : ((d ≫ i.hom) ≫ pullback.fst (equivalenceCoreMap q₀)
        (SSet.const (inverseImageCoreVertex hφ)) ≫ (equivalenceCore (sectionPairs U Z)).ι ≫
          pullback.fst (pointedObjectsTarget Z) (inverseImageEvaluation U Z)) ≫
            (pointedObjects Z).ι = cylinderMappingFiberInclusion _ _ := by
    refine Eq.trans ?_ hd'
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    refine congrArg (d ≫ ·) ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pointedObjects Z).ι) ?_)
    exact (congrArg (i.hom ≫ ·) (Category.assoc _ _ _).symm).trans hif
  have h₂ : (d ≫ i.hom) ≫ pullback.fst (equivalenceCoreMap q₀)
      (SSet.const (inverseImageCoreVertex hφ)) ≫ (equivalenceCore (sectionPairs U Z)).ι ≫ q₀ =
        SSet.const (inverseImageVertex hφ) := by
    have hc := pullback.condition (f := equivalenceCoreMap q₀)
      (g := (SSet.const (inverseImageCoreVertex hφ) : (Δ[0] : SSet.{u + 1}) ⟶ _))
    have hc' := congrArg (· ≫ (equivalenceCore (inverseImageFunctors X Z : SSet.{u + 1})).ι) hc
    refine (congrArg ((d ≫ i.hom) ≫ ·) ((congrArg (_ ≫ ·) (equivalenceCoreMap_ι q₀).symm).trans
      ((Category.assoc _ _ _).symm.trans (hc'.trans (Category.assoc _ _ _))))).trans ?_
    refine (congrArg (fun a ↦ (d ≫ i.hom) ≫ pullback.snd _ _ ≫ a)
      (SSet.const_comp _ _)).trans ?_
    refine (congrArg _ (SSet.comp_const _ _)).trans ((SSet.comp_const _ _).trans ?_)
    exact congrArg SSet.const (inverseImageCoreVertex_val hφ)
  refine ⟨d ≫ i.hom, categoricalEquivalences.comp_mem _ _ hd hi, fun β ↦ ?_, ?_⟩
  swap
  · exact ⟨(congrArg (· ≫ (pointedObjects Z).ι) (Category.assoc _ _ _)).trans h₁,
      (Category.assoc _ _ _).trans h₂⟩
  refine sectionPairs_vertex_ext ?_ ?_
  · rw [sectionPair_fst]
    exact (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌))
      ((cylinderMappingFiberVertexEquiv _ _).symm β)).trans (arrowVertexOfEdge_eq β)
  · rw [sectionPair_snd]
    refine (ConcreteCategory.congr_hom (congr_app h₂ (op ⦋0⦌))
      ((cylinderMappingFiberVertexEquiv _ _).symm β)).trans ?_
    simp

private theorem isPullback_uliftFunctor {P K L M : SSet.{u}} {f : P ⟶ K} {g : P ⟶ L} {a : K ⟶ M}
    {b : L ⟶ M} (h : IsPullback f g a b) :
    IsPullback ((SSet.uliftFunctor.{u + 1, u}).map f) ((SSet.uliftFunctor.{u + 1, u}).map g)
      ((SSet.uliftFunctor.{u + 1, u}).map a) ((SSet.uliftFunctor.{u + 1, u}).map b) := by
  have : CategoryTheory.Limits.PreservesFiniteLimits (SSet.uliftFunctor.{u + 1, u}) := by
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  exact h.map _

/-- A model for a fibre in a smaller universe, with its map to the total space. -/
private theorem exists_fibre_uliftFunctor {E B F : SSet.{u}} {q : E ⟶ B} {b : B _⦋0⦌}
    {H : SSet.{u + 1}} (e : H ≅ (SSet.uliftFunctor.{u + 1, u}).obj B) (h : H _⦋0⦌)
    (hh : e.hom.app (op ⦋0⦌) h = ULift.up b)
    (d : F ⟶ pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) (hd : categoricalEquivalences d) :
    ∃ d' : (SSet.uliftFunctor.{u + 1, u}).obj F ⟶ pullback
        ((SSet.uliftFunctor.{u + 1, u}).map q ≫ e.inv) (SSet.const h : (Δ[0] : SSet.{u + 1}) ⟶ H),
      categoricalEquivalences d' ∧
        d' ≫ pullback.fst _ _ = (SSet.uliftFunctor.{u + 1, u}).map (d ≫ pullback.fst _ _) := by
  have hP := isPullback_uliftFunctor (IsPullback.of_hasPullback q
    (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))
  have hP' : IsPullback ((SSet.uliftFunctor.{u + 1, u}).map (pullback.fst q (SSet.const b)))
      ((SSet.uliftFunctor.{u + 1, u}).map (pullback.snd q (SSet.const b)) ≫
        (uliftStdIso.{u, u + 1} ⦋0⦌).hom)
      ((SSet.uliftFunctor.{u + 1, u}).map q ≫ e.inv) (SSet.const h) := by
    refine .of_iso hP (Iso.refl _) (Iso.refl _) (uliftStdIso.{u, u + 1} ⦋0⦌) e.symm ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, SSet.const_comp, hh]
      rfl
  refine ⟨(SSet.uliftFunctor.{u + 1, u}).map d ≫ hP'.isoPullback.hom,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hd)
      (categoricalEquivalences.of_isIso _), ?_⟩
  rw [Category.assoc, hP'.isoPullback_hom_fst, Functor.map_comp]

/-- The fibre of the pairs `(φ, 1 ⟶ φ(U))` over `φ`, in the universe of the mapping spaces of
`LTop`. An arrow `β` goes to the pair `(φ, β)`. -/
private theorem exists_lTopSectionPairs_fiber {X Z : LTopStrict.{u}}
    {φ : X.val.1 ⟶ Z.val.1} (hφ : IsInverseImageFunctor φ) (U : X.val.1 _⦋0⦌) {t : Z.val.1 _⦋0⦌}
    (ht : IsFinal Z.val.1 t) :
    ∃ d : (SSet.uliftFunctor.{u + 2, u + 1}).obj (cylinderMappingFiber t (φ.app (op ⦋0⦌) U)) ⟶
        pullback (lTopSectionPairsProjection U Z) (lTopHomPoint hφ),
      categoricalEquivalences d ∧ (∀ β : Edge t (φ.app (op ⦋0⦌) U),
        (d ≫ pullback.fst _ _).app (op ⦋0⦌)
            (ULift.up ((cylinderMappingFiberVertexEquiv _ _).symm β)) =
          ULift.up (equivalenceCoreVertex (sectionPair Z.property hφ β ht))) ∧
      ∃ e, IsSectionPairInclusion hφ U e ∧
        d ≫ pullback.fst _ _ = (SSet.uliftFunctor.{u + 2, u + 1}).map e := by
  obtain ⟨d, hd, hβ, he⟩ := exists_sectionPairs_fiber Z.property hφ U ht
  obtain ⟨d', hd', h⟩ := exists_fibre_uliftFunctor (lTopHomIso X Z) _ ((congrArg (fun a ↦
    (lTopHomIso X Z).hom.app (op ⦋0⦌) (a.app (op ⦋0⦌) PUnit.unit))
      (LTopStrict.eHomEquiv_hom hφ)).trans (lTopHomIso_lTopArrow hφ)) d hd
  refine ⟨d', hd', fun β ↦ ?_, _, he, h⟩
  refine (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) _).trans ?_
  exact congrArg ULift.up (Subtype.ext (hβ β))

/-! ### Path components -/

/-- Points have the same class in the homotopy category if and only if they lie in the same path
component. -/
private theorem component_eq_iff {K : SSet.{u}} (x y : (Δ[0] : SSet.{u}) ⟶ K) :
    π₀.mk (SSet.yonedaEquiv x) = π₀.mk (SSet.yonedaEquiv y) ↔
      toKanHomotopyCategory.map x = toKanHomotopyCategory.map y := by
  rw [← (localizedSimplexEquiv toKanHomotopyCategory ⦋0⦌ K).injective.eq_iff,
    localizedSimplexEquiv_vertex, localizedSimplexEquiv_vertex, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

private theorem component_uliftFunctor {K : SSet.{u}} {a b : K _⦋0⦌} (h : π₀.mk a = π₀.mk b) :
    π₀.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj K) (ULift.up a) =
      π₀.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj K) (ULift.up b) := by
  refine congrArg (π₀.lift (X := K)
    (fun v ↦ π₀.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj K) (ULift.up v)) fun v w e ↦ ?_) h
  exact π₀.sound (X := (SSet.uliftFunctor.{u + 1, u}).obj K) (Edge.mk (ULift.up e.edge)
    (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))

private theorem component_of_uliftFunctor {K : SSet.{u}} {a b : K _⦋0⦌}
    (h : π₀.mk (X := (SSet.uliftFunctor.{v, u}).obj K) (ULift.up a) =
      π₀.mk (X := (SSet.uliftFunctor.{v, u}).obj K) (ULift.up b)) : π₀.mk a = π₀.mk b := by
  refine congrArg (π₀.lift (X := (SSet.uliftFunctor.{v, u}).obj K)
    (fun v ↦ π₀.mk (X := K) (ULift.down v)) fun v w e ↦ ?_) h
  exact π₀.sound (X := K) (Edge.mk (ULift.down e.edge)
    (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq))

private theorem component_map {K L : SSet.{u}} (m : K ⟶ L) {a b : K _⦋0⦌} {a' b' : L _⦋0⦌}
    (ha : m.app (op ⦋0⦌) a = a') (hb : m.app (op ⦋0⦌) b = b') (h : π₀.mk a = π₀.mk b) :
    π₀.mk a' = π₀.mk b' := by
  subst ha hb
  exact congrArg (mapπ₀ m) h

/-- The evaluation at `α` sends the point of `ψ` to the pair of `p ≫ ψ` and `ψ(α)`. -/
private theorem lTopSectionEvaluation_point {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    (hp : IsInverseImageFunctor p) {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌}
    (α : Edge o (p.app (op ⦋0⦌) U)) (ho : IsFinal A.val.1 o) {ψ : A.val.1 ⟶ Z.val.1}
    (hψ : IsInverseImageFunctor ψ) :
    lTopHomPoint hψ ≫ lTopSectionEvaluation hp α ho Z = SSet.yonedaEquiv.symm (ULift.up
      (equivalenceCoreVertex (sectionPair Z.property (hp.comp hψ) (α.map ψ) (hψ.isFinal ho)))) := by
  refine (SSet.const_comp _ _).trans ?_
  rw [← SSet.yonedaEquiv_symm_zero]
  refine congrArg SSet.yonedaEquiv.symm ?_
  have h := (congrArg (fun a ↦ (lTopHomIso A Z).hom.app (op ⦋0⦌) (a.app (op ⦋0⦌) PUnit.unit))
    (LTopStrict.eHomEquiv_hom hψ)).trans (lTopHomIso_lTopArrow hψ)
  refine (congrArg (((SSet.uliftFunctor.{u + 2, u + 1}).map
    (equivalenceCoreMap (sectionComparison hp α ho Z.val.1))).app (op ⦋0⦌)) h).trans ?_
  refine congrArg ULift.up (Subtype.ext ?_)
  refine (congrArg ((sectionComparison hp α ho Z.val.1).app (op ⦋0⦌))
    (inverseImageCoreVertex_val hψ)).trans ?_
  exact sectionComparison_inverseImageVertex Z.property hp α ho hψ

/-- The mapping space equivalence of an adjunction, at an object `x` with a given image `c`. -/
private theorem exists_mappingSpace_equivalence_ofEq {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g)
    (hη : η.IsUnit) (x : C _⦋0⦌) {c : D _⦋0⦌} (hc : f.app (op ⦋0⦌) x = c) (y : D _⦋0⦌) :
    ∃ d : cylinderMappingFiber c y ⟶ cylinderMappingFiber x (g.app (op ⦋0⦌) y),
      categoricalEquivalences d ∧ (∀ a : Edge c y,
        homMk (cylinderMappingFiberVertexEquiv _ _
          (d.app (op ⦋0⦌) ((cylinderMappingFiberVertexEquiv _ _).symm a))) =
            homMk ((homEdge η x).ofEq rfl (congrArg (g.app (op ⦋0⦌)) hc)) ≫ homMk (a.map g)) ∧
      IsAdjunctionComparison η x y (eqToHom (congrArg (cylinderMappingFiber · y) hc) ≫ d) := by
  subst hc
  obtain ⟨d, hd, h, h'⟩ := η.exists_mappingSpace_equivalence_homMk hη x y
  exact ⟨d, hd, h, by rwa [eqToHom_refl, Category.id_comp]⟩

/-- *The canonical map from `Map_X(V, U)` to the mapping space from `X_{/U}` to `X_{/V}` under `X`.*
Up to homotopy, `Θ` is the composite of the following three maps:

- the map `Map_X(V, U) ⟶ Map(1, ρ*(U))` of the adjunction, which applies `ρ*` and composes with the
  unit `1 ⟶ ρ*(V)` (`IsAdjunctionComparison`),
- the map `β ↦ (ρ*, β)` to the fibre over `ρ*` of the pairs of an inverse image functor `φ` and a
  section of `φ(U)` (`IsSectionPairInclusion`),
- the comparison of this fibre with the mapping space (`IsLTopUnderComparison`), given by the
  evaluation `ψ ↦ (π* ≫ ψ, ψ(δ))` at the diagonal section `δ : 1 ⟶ π*(U)`.

By `IsSliceComparison.unique` this determines `Θ` up to homotopy. -/
@[expose] def IsSliceComparison {X : SSet.{u + 1}} {U V : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    [(simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (η : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π.inverseImage)
    (ρ : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (θ : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) ρ.inverseImage)
    (Θ : (SSet.uliftFunctor.{u + 2, u + 1}).obj (cylinderMappingFiber V U) ⟶
        leftMappingSpace
          (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
            (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)))
          (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
            (Y := LTopStrict.of ρ.sourceTopos) (.of_geometricMorphism ρ)))) : Prop :=
  letI := π.targetTopos.quasicategory_ambient
  ∃ (d₁ : cylinderMappingFiber V U ⟶
        cylinderMappingFiber (sliceOne V) (ρ.inverseImage.app (op ⦋0⦌) U)) (d : _ ⟶ _) (Θ₀ : _ ⟶ _)
      (e : _ ⟶ _),
    IsAdjunctionComparison θ (sliceOne V) U (eqToHom (congrArg (cylinderMappingFiber · U)
      (simplicialOvercategoryProjection_overcategoryVertex (Edge.id V))) ≫ d₁) ∧
    IsSectionPairInclusion (.of_geometricMorphism ρ) U e ∧
    d ≫ pullback.fst (lTopSectionPairsProjection (X := LTopStrict.of π.targetTopos) U
        (LTopStrict.of ρ.sourceTopos)) (lTopHomPoint (X := LTopStrict.of π.targetTopos)
          (Z := LTopStrict.of ρ.sourceTopos) (.of_geometricMorphism ρ)) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map e ∧
    IsLTopUnderComparison (X := LTopStrict.of π.targetTopos) (A := LTopStrict.of π.sourceTopos)
      (.of_geometricMorphism π) (sliceUnitSection η) (isFinal_overcategoryVertex_id U)
        (LTopStrict.of ρ.sourceTopos) (.of_geometricMorphism ρ) Θ₀ ∧
    Θ = (SSet.uliftFunctor.{u + 2, u + 1}).map d₁ ≫ d ≫ Θ₀

private theorem map_uliftFunctor_congr {K L : SSet.{u}} [L.KanComplex] {d d' : K ⟶ L}
    (h : Nonempty (SSet.Homotopy d d')) :
    toKanHomotopyCategory.map ((SSet.uliftFunctor.{v, u}).map d) =
      toKanHomotopyCategory.map ((SSet.uliftFunctor.{v, u}).map d') :=
  (map_into_kan_eq_iff_homotopy_of_geometric_localization toKanHomotopyCategory _ _).2
    ((homotopy_ulift_iff d d').2 h)

/-- **The equivalence is canonical.** Two maps from `Map_X(V, U)` to the mapping space from `X_{/U}`
to `X_{/V}` under `X` which are canonical in the sense of `IsSliceComparison` are homotopic. -/
theorem IsSliceComparison.unique {X : SSet.{u + 1}} {U V : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    [(simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (η : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π.inverseImage)
    (hη : η.IsUnit)
    (ρ : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (θ : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) ρ.inverseImage)
    {Θ Θ' : (SSet.uliftFunctor.{u + 2, u + 1}).obj (cylinderMappingFiber V U) ⟶
        leftMappingSpace
          (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
            (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)))
          (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
            (Y := LTopStrict.of ρ.sourceTopos) (.of_geometricMorphism ρ)))}
    (h : IsSliceComparison π η ρ θ Θ) (h' : IsSliceComparison π η ρ θ Θ') :
    toKanHomotopyCategory.map Θ = toKanHomotopyCategory.map Θ' := by
  have := π.targetTopos.quasicategory_ambient
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  obtain ⟨d₁, d, Θ₀, e, h₁, h₂, h₃, h₄, h₅⟩ := h
  obtain ⟨d₁', d', Θ₀', e', h₁', h₂', h₃', h₄', h₅'⟩ := h'
  have hd : d = d' := pullback.hom_ext (h₃.trans ((congrArg _ (h₂.unique h₂')).trans h₃'.symm))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have : (cylinderMappingFiber (sliceOne V) (ρ.inverseImage.app (op ⦋0⦌) U)).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  have hd₁ := map_uliftFunctor_congr.{u + 2} (h₁.homotopy h₁')
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, eqToHom_map,
    eqToHom_map, cancel_epi] at hd₁
  have hΘ := h₄.unique (categoricalEquivalences_lTopSectionEvaluation_slice π η hη _ _) h₄'
  subst hd
  rw [h₅, h₅', Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hd₁, hΘ]

/-- **[HTT Remark 6.3.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=636), maps between
slices in `LTop` under `X`.** Let `U` and `V` be objects of an ∞-topos `X`, with étale inverse
images `π* : X ⟶ X_{/U}` and `ρ* : X ⟶ X_{/V}`. The mapping space `Map_X(V, U)` is equivalent to the
mapping space from `π*` to `ρ*` in the undercategory of `LTop` at `X`.

The equivalence is described on points. A map `σ` from `π*` to `ρ*` consists of a functor
`ψ : X_{/U} ⟶ X_{/V}` and an equivalence of `ρ*` with `π* ≫ ψ` (`LTopUnderPoint.comparison`). An
arrow `a : V ⟶ U` goes to the path component of `σ` if and only if this equivalence takes the
section `1 ⟶ ρ*(V) ⟶ ρ*(U)` given by `a` to the image under `ψ` of the diagonal section
`1 ⟶ π*(U)` (`LTopUnderPoint.MatchesSections`).

The equivalence is canonical: it is a composite of named maps (`IsSliceComparison`), which determine
it up to homotopy (`IsSliceComparison.unique`). -/
theorem exists_equivalence_leftMappingSpace_lTop_slice_slice {X : SSet.{u + 1}} {U V : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    [(simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (η : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π.inverseImage)
    (hη : η.IsUnit)
    (ρ : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (θ : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) ρ.inverseImage)
    (hθ : θ.IsUnit) :
    ∃ Θ : (SSet.uliftFunctor.{u + 2, u + 1}).obj (cylinderMappingFiber V U) ⟶
        leftMappingSpace
          (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
            (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)))
          (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
            (Y := LTopStrict.of ρ.sourceTopos) (.of_geometricMorphism ρ))),
      categoricalEquivalences Θ ∧ IsSliceComparison π η ρ θ Θ ∧ ∀ (a : Edge V U)
        (σ : LTopUnderPoint (X := LTopStrict.of π.targetTopos) (A := LTopStrict.of π.sourceTopos)
          (Z := LTopStrict.of ρ.sourceTopos) (.of_geometricMorphism π) (.of_geometricMorphism ρ))
        {ψ : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
          simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)}
        {hψ : IsInverseImageFunctor ψ} (h : σ.HasFunctor hψ)
        (β : Edge (overcategoryVertex (Edge.id V)) (ρ.inverseImage.app (op ⦋0⦌) U)),
        homMk β = homMk (sliceUnitSection θ) ≫ homMk (a.map ρ.inverseImage) →
        (π₀.mk (Θ.app (op ⦋0⦌) (ULift.up ((cylinderMappingFiberVertexEquiv V U).symm a))) =
            π₀.mk (SSet.yonedaEquiv σ) ↔
          σ.MatchesSections h (sliceUnitSection η) β) := by
  have := π.targetTopos.quasicategory_ambient
  have := quasicategory_inverseImageFunctors X
    (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X))
  have : (sectionPairs U (simplicialOvercategory
      (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_sectionPairs ρ.sourceTopos U
  obtain ⟨Θ, hΘ, H, HΘ⟩ := exists_equivalence_leftMappingSpace_lTop
    (X := LTopStrict.of π.targetTopos) (A := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)
    (sliceUnitSection η) (isFinal_overcategoryVertex_id U) (LTopStrict.of ρ.sourceTopos)
    (categoricalEquivalences_lTopSectionEvaluation_slice π η hη _ _)
    (φ := ρ.inverseImage) (.of_geometricMorphism ρ)
  obtain ⟨d, hd, hdβ, e, he, hde⟩ := exists_lTopSectionPairs_fiber
    (X := LTopStrict.of π.targetTopos) (Z := LTopStrict.of ρ.sourceTopos) (φ := ρ.inverseImage)
    (.of_geometricMorphism ρ) U (isFinal_overcategoryVertex_id V)
  obtain ⟨d₁, hd₁, hda, hdη⟩ := exists_mappingSpace_equivalence_ofEq θ hθ (sliceOne V)
    (simplicialOvercategoryProjection_overcategoryVertex (Edge.id V)) U
  refine ⟨(SSet.uliftFunctor.{u + 2, u + 1}).map d₁ ≫ d ≫ Θ, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map hd₁) (categoricalEquivalences.comp_mem _ _ hd hΘ),
    ⟨d₁, d, Θ, e, hdη, he, hde, HΘ, rfl⟩, fun a σ ψ hψ h β hβ ↦ ?_⟩
  obtain ⟨b, hb⟩ := (cylinderMappingFiberVertexEquiv _ _).symm.surjective
    (d₁.app (op ⦋0⦌) ((cylinderMappingFiberVertexEquiv _ _).symm a))
  have hab := hda a
  rw [← hb, Equiv.apply_symm_apply] at hab
  have hbβ := component_uliftFunctor
    ((homMk_eq_iff_cylinderMappingFiber_component_eq b β).1 (hab.trans hβ.symm))
  let v : (Δ[0] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj
      (cylinderMappingFiber (sliceOne V) (ρ.inverseImage.app (op ⦋0⦌) U)) :=
    SSet.yonedaEquiv.symm (ULift.up ((cylinderMappingFiberVertexEquiv _ _).symm β))
  have h₁ := H (v ≫ d) σ hψ h
  have h₂ : (v ≫ d) ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm (ULift.up
      (equivalenceCoreVertex (sectionPair ρ.sourceTopos (.of_geometricMorphism ρ) β
        (isFinal_overcategoryVertex_id V)))) := by
    refine (Category.assoc _ _ _).trans ((SSet.yonedaEquiv_symm_comp _ _).trans ?_)
    exact congrArg SSet.yonedaEquiv.symm (hdβ β)
  have h₃ : SSet.yonedaEquiv ((v ≫ d) ≫ Θ) = (d ≫ Θ).app (op ⦋0⦌)
      (ULift.up ((cylinderMappingFiberVertexEquiv _ _).symm β)) := by
    refine (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans ?_
    exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))
  have h₄ := component_map (d ≫ Θ) (congrArg (fun x ↦ (d ≫ Θ).app (op ⦋0⦌) (ULift.up x)) hb)
    h₃.symm hbβ
  refine (iff_of_eq (congrArg (· = π₀.mk (SSet.yonedaEquiv σ)) h₄)).trans ?_
  refine (component_eq_iff _ _).trans (h₁.trans ?_)
  refine (iff_of_eq (congrArg₂ (PathOver _ σ.homotopy) h₂
    (lTopSectionEvaluation_point _ _ _ hψ))).trans ?_
  refine Iff.trans ?_ (exists_edge_sectionPair_iff ρ.sourceTopos β
    (isFinal_overcategoryVertex_id V) ((sliceUnitSection η).map ψ)
      (hψ.isFinal (isFinal_overcategoryVertex_id U)) (σ.comparison h))
  exact pathOver_core_iff (K := sectionPairs U (simplicialOvercategory
      (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X))) (B := inverseImageFunctors X
        (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)))
    (lTopHomIso (LTopStrict.of π.targetTopos) (LTopStrict.of ρ.sourceTopos))
    (isLeftFibration_sectionPairs_snd ρ.sourceTopos U) σ.homotopy _ _

/-- **The points of the mapping space.** Two maps `σ` and `σ'` from `π*` to `ρ*` in the
undercategory of `LTop` at `X` lie in the same path component if and only if they match the same
section `β : 1 ⟶ ρ*(U)`. So the path component of `σ` is determined by its functor `ψ` together
with its equivalence from `ρ*` to `π* ≫ ψ`. -/
theorem component_eq_iff_exists_matchesSections {X : SSet.{u + 1}} {U V : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    [(simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (η : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π.inverseImage)
    (hη : η.IsUnit)
    (ρ : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (θ : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) ρ.inverseImage)
    (hθ : θ.IsUnit)
    (σ σ' : LTopUnderPoint (X := LTopStrict.of π.targetTopos) (A := LTopStrict.of π.sourceTopos)
      (Z := LTopStrict.of ρ.sourceTopos) (.of_geometricMorphism π) (.of_geometricMorphism ρ))
    {ψ ψ' : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
      simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    {hψ : IsInverseImageFunctor ψ} {hψ' : IsInverseImageFunctor ψ'} (h : σ.HasFunctor hψ)
    (h' : σ'.HasFunctor hψ') :
    π₀.mk (SSet.yonedaEquiv σ) = π₀.mk (SSet.yonedaEquiv σ') ↔
      ∃ β : Edge (overcategoryVertex (Edge.id V)) (ρ.inverseImage.app (op ⦋0⦌) U),
        σ.MatchesSections h (sliceUnitSection η) β ∧
          σ'.MatchesSections h' (sliceUnitSection η) β := by
  have := π.targetTopos.quasicategory_ambient
  have := quasicategory_LTop.{u}
  obtain ⟨Θ, hΘ, -, H⟩ := exists_equivalence_leftMappingSpace_lTop_slice_slice π η hη ρ θ hθ
  have : (cylinderMappingFiber V U).KanComplex := cylinderMappingFiber_kanComplex V U
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (cylinderMappingFiber V U)).KanComplex :=
    inferInstance
  have : (leftMappingSpace
      (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
        (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)))
      (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
        (Y := LTopStrict.of ρ.sourceTopos) (.of_geometricMorphism ρ)))).KanComplex := by
    have := quasicategory_simplicialUndercategory (SSet.const (lTopVertex
      (LTopStrict.of π.targetTopos)) : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
    exact leftMappingSpace_kanComplex _ _
  obtain ⟨P, hP⟩ := exists_map_eq_of_categoricalEquivalences hΘ σ
  obtain ⟨a, ha⟩ := (cylinderMappingFiberVertexEquiv V U).symm.surjective (SSet.yonedaEquiv P).down
  have ha' : π₀.mk (Θ.app (op ⦋0⦌) (ULift.up ((cylinderMappingFiberVertexEquiv V U).symm a))) =
      π₀.mk (SSet.yonedaEquiv σ) := by
    rw [← component_eq_iff, SSet.yonedaEquiv_comp] at hP
    rw [ha]
    exact hP
  obtain ⟨β, hβ⟩ := exists_edge_of_homotopyCategory_hom
    (homMk (sliceUnitSection θ) ≫ homMk (a.map ρ.inverseImage))
  have h₁ := H a σ h β hβ
  have h₂ := H a σ' h' β hβ
  rw [ha'] at h₁ h₂
  constructor
  · exact fun e ↦ ⟨β, h₁.1 rfl, h₂.1 e⟩
  · rintro ⟨γ, hγ, hγ'⟩
    exact h₂.2 (hγ'.congr (hγ.unique (isFinal_overcategoryVertex_id U) (h₁.1 rfl)))

/-- **The points are separated.** If a map `σ` from `π*` to `ρ*` in the undercategory of `LTop` at
`X` matches the sections `1 ⟶ ρ*(V) ⟶ ρ*(U)` given by two arrows `a` and `a'` from `V` to
`U`, then `a` and `a'` are homotopic. -/
theorem homMk_eq_of_matchesSections {X : SSet.{u + 1}} {U V : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    [(simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (η : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π.inverseImage)
    (hη : η.IsUnit)
    (ρ : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (θ : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) ρ.inverseImage)
    (hθ : θ.IsUnit)
    (σ : LTopUnderPoint (X := LTopStrict.of π.targetTopos) (A := LTopStrict.of π.sourceTopos)
      (Z := LTopStrict.of ρ.sourceTopos) (.of_geometricMorphism π) (.of_geometricMorphism ρ))
    {ψ : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
      simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    {hψ : IsInverseImageFunctor ψ} (h : σ.HasFunctor hψ) (a a' : Edge V U)
    {β β' : Edge (overcategoryVertex (Edge.id V)) (ρ.inverseImage.app (op ⦋0⦌) U)}
    (hβ : homMk β = homMk (sliceUnitSection θ) ≫ homMk (a.map ρ.inverseImage))
    (hβ' : homMk β' = homMk (sliceUnitSection θ) ≫ homMk (a'.map ρ.inverseImage))
    (m : σ.MatchesSections h (sliceUnitSection η) β)
    (m' : σ.MatchesSections h (sliceUnitSection η) β') : homMk a = homMk a' := by
  have := π.targetTopos.quasicategory_ambient
  have := quasicategory_LTop.{u}
  obtain ⟨Θ, hΘ, -, H⟩ := exists_equivalence_leftMappingSpace_lTop_slice_slice π η hη ρ θ hθ
  have : (cylinderMappingFiber V U).KanComplex := cylinderMappingFiber_kanComplex V U
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (cylinderMappingFiber V U)).KanComplex :=
    inferInstance
  have : (leftMappingSpace
      (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
        (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)))
      (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
        (Y := LTopStrict.of ρ.sourceTopos) (.of_geometricMorphism ρ)))).KanComplex := by
    have := quasicategory_simplicialUndercategory (SSet.const (lTopVertex
      (LTopStrict.of π.targetTopos)) : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
    exact leftMappingSpace_kanComplex _ _
  have e := ((H a σ h β hβ).2 m).trans ((H a' σ h β' hβ').2 m').symm
  have hπ₀ : Function.Bijective (mapπ₀ Θ) := (isIso_iff_bijective (π₀Functor.map Θ)).1
    (simplicialGeometricWeakEquivalences_invertedBy_components Θ
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan Θ).1 hΘ)))
  exact (homMk_eq_iff_cylinderMappingFiber_component_eq a a').2
    (component_of_uliftFunctor (hπ₀.1 e))

end

end HigherToposTheory
