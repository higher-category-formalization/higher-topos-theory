module

public import HigherToposTheory.Chapter5.UndercategoryNerveMappingSpaces
public import HigherToposTheory.Chapter6.LTopSliceMappingSpaces
import HigherToposTheory.Chapter5.AdjointMappingSpaceVertices
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter6.LTopSlicePushouts
public import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter6.LTopEdges
import all HigherToposTheory.Chapter6.LTopSlicePushouts
import all HigherToposTheory.Chapter6.SliceClassifyingTopos
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion

/-!
# Mapping spaces between slices in the undercategory of `LTop`

Let `U` and `V` be objects of an ∞-topos `X`. By the last part of
[HTT Remark 6.3.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=636), the mapping space
`Map_X(V, U)` is equivalent to the mapping space from `X_{/U}` to `X_{/V}` in the undercategory of
`LTop` at `X`. Here `LTop` is the ∞-category of ∞-topoi and inverse image functors.

- `exists_equivalence_leftMappingSpace_lTop`: maps from `p : X ⟶ A` to `φ : X ⟶ Z` in the
  undercategory form the space of sections of `φ(U)`, if `A` classifies sections of `U`.
- `exists_inverseImageFunctor_leftMappingSpaceEdge`: a point of such a mapping space has an
  underlying inverse image functor.
- `exists_equivalence_leftMappingSpace_lTop_slice_slice`: the equivalence of the remark. An arrow
  `a : V ⟶ U` goes to a point with underlying functor `ψ : X_{/U} ⟶ X_{/V}`, which sends the pair of
  `π*` and the diagonal section to a pair equivalent to `ρ*` with the section given by `a`. This
  determines `ψ` up to equivalence (`IsMapOfSectionPairs.unique`).

The functor `ψ` alone does not determine the point of the mapping space. The point also contains an
equivalence of `π* ≫ ψ` with `ρ*`, and `IsMapOfSectionPairs` does not refer to it. So the
equivalence is not shown to be canonical, nor to be natural in `U` and `V`.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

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
private theorem pathOver_core_iff [K.Quasicategory] [B.Quasicategory] {q : K ⟶ B} (hq : IsLeftFibration q)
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

/-- The point `σ` has the underlying functor `ψ : A ⟶ Z`. -/
def LTopUnderPoint.HasFunctor {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) {ψ : A.val.1 ⟶ Z.val.1} (hψ : IsInverseImageFunctor ψ) : Prop :=
  leftMappingSpaceEdge σ ≫ simplicialUndercategoryProjection _ =
    SSet.yonedaEquiv.symm (lTopEdge hψ).edge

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

/-- Let `α : 1 ⟶ p(U)` and `β : 1 ⟶ φ(U)` be sections. A map `σ` from `p` to `φ` in the undercategory
of `LTop`, with underlying functor `ψ`, *matches the sections* if its equivalence from `φ` to
`p ≫ ψ` lifts to an arrow of pairs from `(φ, β)` to `(p ≫ ψ, ψ(α))`. So the equivalence takes the
section `β` to `ψ(α)`. -/
def LTopUnderPoint.MatchesSections {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ}
    (h : σ.HasFunctor hψ) {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌} (α : Edge o (p.app (op ⦋0⦌) U))
    (ho : IsFinal A.val.1 o) {t : Z.val.1 _⦋0⦌} (β : Edge t (φ.app (op ⦋0⦌) U))
    (ht : IsFinal Z.val.1 t) : Prop :=
  ∃ E : Edge (sectionPair Z.property hφ β ht)
      (sectionPair Z.property (hp.comp hψ) (α.map ψ) (hψ.isFinal ho)),
    (pullback.snd (pointedObjectsTarget Z.val.1) (inverseImageEvaluation U Z.val.1)).app (op ⦋1⦌)
      E.edge = (σ.comparison h).edge

/-- **Mapping spaces in the undercategory of `LTop`.** Let `p : X ⟶ A` be an inverse image functor
and let `α : 1 ⟶ p(U)` be an arrow of `A` with final source, such that evaluation at `α` identifies
the maps from `A` to `Z` with the pairs of an inverse image functor on `X` and a section. For
`φ : X ⟶ Z` the space of sections of `φ(U)` is equivalent to the mapping space from `p` to `φ` in
the undercategory of `LTop` at `X`. Let `σ` be such a map with underlying functor `ψ`. A point `P`
goes to the path component of `σ` if and only if `P` is joined with the pair `(p ≫ ψ, ψ(α))` by an
edge over the homotopy from `φ` to `p ≫ ψ` given by `σ`. -/
theorem exists_equivalence_leftMappingSpace_lTop {X A : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    (hp : IsInverseImageFunctor p) {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌}
    (α : Edge o (p.app (op ⦋0⦌) U)) (ho : IsFinal A.val.1 o) (Z : LTopStrict.{u})
    (hα : categoricalEquivalences (lTopSectionEvaluation hp α ho Z)) {φ : X.val.1 ⟶ Z.val.1}
    (hφ : IsInverseImageFunctor φ) :
    ∃ Θ : pullback (lTopSectionPairsProjection U Z) (lTopHomPoint hφ) ⟶
        leftMappingSpace (undercategoryVertex (lTopEdge hp)) (undercategoryVertex (lTopEdge hφ)),
      categoricalEquivalences Θ ∧ ∀ (P : (Δ[0] : SSet.{u + 2}) ⟶ _) (σ : LTopUnderPoint hp hφ)
        {ψ : A.val.1 ⟶ Z.val.1} (hψ : IsInverseImageFunctor ψ), σ.HasFunctor hψ →
        (toKanHomotopyCategory.map (P ≫ Θ) = toKanHomotopyCategory.map σ ↔
          PathOver (lTopSectionPairsProjection U Z) σ.homotopy (P ≫ pullback.fst _ _)
            (lTopHomPoint hψ ≫ lTopSectionEvaluation hp α ho Z)) := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have h₁ := kanComplex_lTopSimplicial_hom A Z
  have h₂ := kanComplex_lTopSimplicial_hom X Z
  have h₃ := fibration_lTopSectionPairsProjection U Z
  obtain ⟨Θ, hΘ, -, H⟩ := exists_equivalence_leftMappingSpace_undercategoryVertex
    (B := lTopSimplicial.{u}) lTopNerveIso.{u} (LTopStrict.hom hp) (LTopStrict.hom hφ)
    (hyz := h₁) (hxz := h₂) hα (lTopSectionEvaluation_projection _ _ _ _)
  exact ⟨Θ, hΘ, fun P σ ψ hψ h ↦ H P σ (LTopStrict.hom hψ) h⟩

/-- Every point of a mapping space in the undercategory of `LTop` has an underlying inverse image
functor. -/
theorem exists_inverseImageFunctor_leftMappingSpaceEdge {X A Z : LTopStrict.{u}}
    {p : X.val.1 ⟶ A.val.1} (hp : IsInverseImageFunctor p) {φ : X.val.1 ⟶ Z.val.1}
    (hφ : IsInverseImageFunctor φ) (P : (Δ[0] : SSet.{u + 2}) ⟶ leftMappingSpace
      (undercategoryVertex (lTopEdge hp)) (undercategoryVertex (lTopEdge hφ))) :
    ∃ (ψ : A.val.1 ⟶ Z.val.1) (hψ : IsInverseImageFunctor ψ),
      leftMappingSpaceEdge P ≫ simplicialUndercategoryProjection _ =
        SSet.yonedaEquiv.symm (lTopEdge hψ).edge := by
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
  rw [lTopEdge_lTopEdgeFunctor]
  exact (SSet.yonedaEquiv.symm_apply_apply m).symm

/-! ### The fibre of the pairs, on vertices -/

private theorem isPullback_of_eq {K L M N : SSet.{u}} {a : K ⟶ L} {b : K ⟶ M} {p : L ⟶ N}
    {r r' : M ⟶ N} (h : IsPullback a b p r) (e : r = r') : IsPullback a b p r' :=
  e ▸ h

/-- The fibre over `φ` of the pairs `(φ, 1 ⟶ φ(U))`: an arrow `β` goes to the pair `(φ, β)`. -/
private theorem exists_sectionPairs_fiber {X Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {φ : X ⟶ Z} (hφ : IsInverseImageFunctor φ) (U : X _⦋0⦌) {t : Z _⦋0⦌} (ht : IsFinal Z t) :
    ∃ d : cylinderMappingFiber t (φ.app (op ⦋0⦌) U) ⟶
        pullback (equivalenceCoreMap (pullback.snd (pointedObjectsTarget Z)
            (inverseImageEvaluation U Z)))
          (SSet.const (inverseImageCoreVertex hφ) : (Δ[0] : SSet.{u + 1}) ⟶ inverseImageCore X Z),
      categoricalEquivalences d ∧ ∀ β : Edge t (φ.app (op ⦋0⦌) U),
        ((d ≫ pullback.fst _ _).app (op ⦋0⦌) ((cylinderMappingFiberVertexEquiv _ _).symm β)).val =
          sectionPair hZ hφ β ht := by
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
  refine ⟨d ≫ i.hom, categoricalEquivalences.comp_mem _ _ hd hi, fun β ↦ ?_⟩
  refine sectionPairs_vertex_ext ?_ ?_
  · rw [sectionPair_fst]
    have h₁ : ((d ≫ i.hom) ≫ pullback.fst (equivalenceCoreMap q₀)
        (SSet.const (inverseImageCoreVertex hφ)) ≫ (equivalenceCore (sectionPairs U Z)).ι ≫
          pullback.fst (pointedObjectsTarget Z) (inverseImageEvaluation U Z)) ≫
            (pointedObjects Z).ι = cylinderMappingFiberInclusion _ _ := by
      refine Eq.trans ?_ hd'
      refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
      refine congrArg (d ≫ ·) ?_
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pointedObjects Z).ι) ?_)
      exact (congrArg (i.hom ≫ ·) (Category.assoc _ _ _).symm).trans hif
    exact (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌))
      ((cylinderMappingFiberVertexEquiv _ _).symm β)).trans (arrowVertexOfEdge_eq β)
  · rw [sectionPair_snd]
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
      categoricalEquivalences d ∧ ∀ β : Edge t (φ.app (op ⦋0⦌) U),
        (d ≫ pullback.fst _ _).app (op ⦋0⦌)
            (ULift.up ((cylinderMappingFiberVertexEquiv _ _).symm β)) =
          ULift.up (equivalenceCoreVertex (sectionPair Z.property hφ β ht)) := by
  obtain ⟨d, hd, hβ⟩ := exists_sectionPairs_fiber Z.property hφ U ht
  obtain ⟨d', hd', h⟩ := exists_fibre_uliftFunctor (lTopHomIso X Z) _ ((congrArg (fun a ↦
    (lTopHomIso X Z).hom.app (op ⦋0⦌) (a.app (op ⦋0⦌) PUnit.unit))
      (LTopStrict.eHomEquiv_hom hφ)).trans (lTopHomIso_lTopArrow hφ)) d hd
  refine ⟨d', hd', fun β ↦ ?_⟩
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
      categoricalEquivalences d ∧ ∀ a : Edge c y,
        homMk (cylinderMappingFiberVertexEquiv _ _
          (d.app (op ⦋0⦌) ((cylinderMappingFiberVertexEquiv _ _).symm a))) =
            homMk ((homEdge η x).ofEq rfl (congrArg (g.app (op ⦋0⦌)) hc)) ≫ homMk (a.map g) := by
  subst hc
  exact η.exists_mappingSpace_equivalence_homMk hη x y

/-- **[HTT Remark 6.3.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=636), maps between
slices in `LTop` under `X`.** Let `U` and `V` be objects of an ∞-topos `X`, with étale inverse
images `π* : X ⟶ X_{/U}` and `ρ* : X ⟶ X_{/V}`. The mapping space `Map_X(V, U)` is equivalent to the
mapping space from `π*` to `ρ*` in the undercategory of `LTop` at `X`.

The equivalence is described on points. A map `σ` from `π*` to `ρ*` consists of a functor
`ψ : X_{/U} ⟶ X_{/V}` and an equivalence of `ρ*` with `π* ≫ ψ` (`LTopUnderPoint.comparison`). An
arrow `a : V ⟶ U` goes to the path component of `σ` if and only if this equivalence takes the
section `1 ⟶ ρ*(V) ⟶ ρ*(U)` given by `a` to the image under `ψ` of the diagonal section
`1 ⟶ π*(U)` (`LTopUnderPoint.MatchesSections`). -/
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
      categoricalEquivalences Θ ∧ ∀ (a : Edge V U)
        (σ : LTopUnderPoint (X := LTopStrict.of π.targetTopos) (A := LTopStrict.of π.sourceTopos)
          (Z := LTopStrict.of ρ.sourceTopos) (.of_geometricMorphism π) (.of_geometricMorphism ρ))
        {ψ : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
          simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)}
        {hψ : IsInverseImageFunctor ψ} (h : σ.HasFunctor hψ)
        (β : Edge (overcategoryVertex (Edge.id V)) (ρ.inverseImage.app (op ⦋0⦌) U)),
        homMk β = homMk (sliceUnitSection θ) ≫ homMk (a.map ρ.inverseImage) →
        (π₀.mk (Θ.app (op ⦋0⦌) (ULift.up ((cylinderMappingFiberVertexEquiv V U).symm a))) =
            π₀.mk (SSet.yonedaEquiv σ) ↔
          σ.MatchesSections h (sliceUnitSection η)
            (@isFinal_overcategoryVertex_id _ π.targetTopos.quasicategory_ambient U) β
            (@isFinal_overcategoryVertex_id _ π.targetTopos.quasicategory_ambient V)) := by
  have := π.targetTopos.quasicategory_ambient
  have := quasicategory_inverseImageFunctors X
    (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X))
  have : (sectionPairs U (simplicialOvercategory
      (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_sectionPairs ρ.sourceTopos U
  obtain ⟨Θ, hΘ, H⟩ := exists_equivalence_leftMappingSpace_lTop
    (X := LTopStrict.of π.targetTopos) (A := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)
    (sliceUnitSection η) (isFinal_overcategoryVertex_id U) (LTopStrict.of ρ.sourceTopos)
    (categoricalEquivalences_lTopSectionEvaluation_slice π η hη _ _)
    (φ := ρ.inverseImage) (.of_geometricMorphism ρ)
  obtain ⟨d, hd, hdβ⟩ := exists_lTopSectionPairs_fiber
    (X := LTopStrict.of π.targetTopos) (Z := LTopStrict.of ρ.sourceTopos) (φ := ρ.inverseImage)
    (.of_geometricMorphism ρ) U (isFinal_overcategoryVertex_id V)
  obtain ⟨d₁, hd₁, hda⟩ := exists_mappingSpace_equivalence_ofEq θ hθ (sliceOne V)
    (simplicialOvercategoryProjection_overcategoryVertex (Edge.id V)) U
  refine ⟨(SSet.uliftFunctor.{u + 2, u + 1}).map d₁ ≫ d ≫ Θ, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map hd₁) (categoricalEquivalences.comp_mem _ _ hd hΘ),
    fun a σ ψ hψ h β hβ ↦ ?_⟩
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
  exact pathOver_core_iff (K := sectionPairs U (simplicialOvercategory
      (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X))) (B := inverseImageFunctors X
        (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)))
    (lTopHomIso (LTopStrict.of π.targetTopos) (LTopStrict.of ρ.sourceTopos))
    (isLeftFibration_sectionPairs_snd ρ.sourceTopos U) σ.homotopy _ _

end

end HigherToposTheory
