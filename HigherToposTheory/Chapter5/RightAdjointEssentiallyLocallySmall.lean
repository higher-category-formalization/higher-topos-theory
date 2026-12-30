module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.LiteralAccessibility

import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter5.IndFinitePosetDiagrams
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter5.RightFibrationColimits
import HigherToposTheory.Chapter5.RightFibrationCompleteCompactness
import HigherToposTheory.Chapter5.RightFibrationPresheaves
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.CompactSubobjectStability.SmallKanModel
import HigherToposTheory.Chapter7.ClosedComplementLocality
import HigherToposTheory.Chapter7.ClosedComplementSubtopos
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

/-!
# Right adjoint functor theorem for essentially locally small targets (HTT Remark 5.5.2.10)

By [HTT Remark 5.5.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=484)
(April 9, 2017, printed p. 466 / PDF p. 484), in part (1) of Corollary 5.5.2.9 it is not
necessary to assume that the target ∞-category `D` is presentable or admits small colimits:
if `C` is presentable and `D` is essentially locally small, then a functor `F : C ⟶ D` admits
a right adjoint if and only if `F` preserves small colimits.

## Proof outline and attribution

The proof follows the direct compact-generation route proposed by `@Yonoha` in
[Hub #4080#issuecomment-8037479582](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4080#issuecomment-8037479582)
together with the point-overcategory pullback colimit adapter from
[Hub #4080#issuecomment-8030795542](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4080#issuecomment-8030795542):

1. For each vertex `y` of `D`, form the right fibration `q : E := C ×_D D_{/y} ⟶ C`.
   Without assuming colimits in `D`, colimits of small diagrams in `C` preserved by `F` lift
   through `D_{/y} ⟶ D` to `E`, so `E` admits small colimits and `q` preserves them
   (`exists_isColimitDiagram_pullback_pointOvercategory`,
   `admitsSmallColimits_pullback_pointOvercategory`,
   `preservesSmallColimits_pullback_pointOvercategory_snd`).
2. `κ`-compact objects of `C` lift to `κ`-compact objects of `E` along a colimit-preserving
   right fibration (`IsKappaCompactObject.of_isRightFibration`, adapted from
   `@Yonoha`'s fragment in Hub `#4080#issuecomment-8037479582`).
3. Choosing a regular `κ : Cardinal.{u}` witnessing accessibility of `C`, the full subcategory
   `E_κ ⊆ E` on objects over `κ`-compact objects of `C` is isomorphic to
   `relativeLink (C^κ.ι ≫ F) (const y)`, hence essentially `u`-small (via essential local
   smallness of `D`) and `κ`-filtered.
4. A small model `Q ⟶ E_κ ↪ E` is `κ`-filtered and admits a colimit cone `c : Q▷ ⟶ E` with
   apex `t`. Compactness of objects in `E_κ` and full faithfulness of `Q ⟶ E` show that
   `Map^L_E(x, t)` is weakly contractible for every `x ∈ E_κ`, and lifting generating
   `κ`-filtered colimit cones from `C` to `E` extends this to every `x ∈ E`, making `t` final
   in `E`.
5. Varying `y` gives a right adjoint to `F` by HTT Proposition 5.2.4.2
   (`exists_rightAdjoint_iff_pullback_preservesRepresentability` and
   `preservesRepresentableRightFibrations_iff_pointOvercategories`).

Note that `HigherToposTheory/Chapter6/ElementaryToposCartesianClosed.lean` already supplies the
forward implication at fixed successor universe `SSet.{u + 1}` (`exists_rightAdjoint_of_isPresentable`);
the theorems here establish the full biconditional in arbitrary ambient universe `SSet.{max u v}`
(covering strict larger ambient universes `v = max (u + 1) w` and `v = u + 2`) as well as the
literal `IsIndAccessible` form at `SSet.{u + 1}` via `isPresentableQuasicategory_iff_isIndAccessible`.

## Main statements

* `IsKappaCompactObject.of_isRightFibration`: `κ`-compactness lifts along a colimit-preserving
  right fibration.
* `exists_isColimitDiagram_pullback_pointOvercategory`,
  `admitsSmallColimits_pullback_pointOvercategory`,
  `preservesSmallColimits_pullback_pointOvercategory_snd`: the pullback `X ×_D D_{/y}` admits
  `u`-small colimits preserved by the projection to `X` whenever `X` admits `u`-small colimits
  and `F : X ⟶ D` preserves them (with no cocompleteness assumption on `D`).
* `exists_rightAdjoint_iff_preservesSmallColimits_of_isLocallySmall`: **HTT Remark 5.5.2.10**
  in arbitrary ambient universe `SSet.{max u v}` under `IsPresentableQuasicategory` and
  `IsLocallySmallQuasicategory`.
* `exists_rightAdjoint_iff_preservesSmallColimits_of_isIndAccessible`: **HTT Remark 5.5.2.10**
  at `SSet.{u + 1}` under literal `IsIndAccessible` (HTT Definition 5.4.2.1) and
  `AdmitsSmallColimits` (HTT Definition 5.5.0.1).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open HigherToposTheory.PointwiseKanExtension (relativeLink quasicategory_fullSubcategory)
open LeanFormalizations.Quasicategories (IsFinal leftMappingSpace toKanHomotopyCategory)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Point-overcategory pullback colimits without target cocompleteness -/

/-- Let `X` admit `u`-small colimits and let `F : X ⟶ D` preserve `u`-small colimits, with no
cocompleteness hypothesis on `D`. For any vertex `y` of `D`, every `u`-small diagram in the
pullback `X ×_D D_{/y}` admits a colimit cone whose projection to `X` is a colimit cone. -/
theorem exists_isColimitDiagram_pullback_pointOvercategory
    {X D K : SSet.{v}} [X.Quasicategory] [D.Quasicategory]
    (hX : AdmitsSmallColimits.{u, v} X)
    {F : X ⟶ D} (hF : PreservesSmallColimits.{u, v} F)
    (y : D _⦋0⦌) [FunctorToTypes.Small.{u} K]
    (d : K ⟶ pullback (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D)) F) :
    ∃ c : simplicialRightCone K ⟶
        pullback (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D)) F,
      simplicialRightConeDiagram.app K ≫ c = d ∧
        IsColimitDiagram c ∧
        IsColimitDiagram (c ≫ pullback.snd
          (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D)) F) := by
  let y₀ : (Δ[0] : SSet.{v}) ⟶ D := SSet.const y
  let π := simplicialOvercategoryProjection y₀
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection y₀
  have : InnerFibration π := hπ.innerFibration
  have : (simplicialOvercategory y₀).Quasicategory := quasicategory_simplicialOvercategory y₀
  let p := d ≫ pullback.fst π F
  obtain ⟨a, ha, hac⟩ := hX (K := K) (d ≫ pullback.snd π F)
  have hfa : IsColimitDiagram (a ≫ F) := hF (K := K) a hac
  have hab : simplicialRightConeDiagram.app K ≫ (a ≫ F) = p ≫ π := by
    calc
      simplicialRightConeDiagram.app K ≫ (a ≫ F)
          = (simplicialRightConeDiagram.app K ≫ a) ≫ F := (Category.assoc _ _ _).symm
      _ = (d ≫ pullback.snd π F) ≫ F := congrArg (· ≫ F) ha
      _ = (d ≫ pullback.fst π F) ≫ π := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      _ = p ≫ π := rfl
  let c₀ := (simplicialUndercategoryVertexEquiv (p ≫ π)).symm ⟨a ≫ F, hab⟩
  have hc₀ : IsInfinityColimit (p ≫ π) c₀ := by
    apply (isInfinityColimit_iff_isColimitDiagram _ _).2
    change IsColimitDiagram
      ((simplicialUndercategoryVertexEquiv (p ≫ π))
        ((simplicialUndercategoryVertexEquiv (p ≫ π)).symm ⟨a ≫ F, hab⟩)).val
    rw [Equiv.apply_symm_apply]
    exact hfa
  obtain ⟨b, hb, hbc, hbq⟩ :=
    exists_isColimitDiagram_of_exists_isInfinityColimit_postcomp y₀ p ⟨c₀, hc₀⟩
  obtain ⟨l, hl, hlq, hlc⟩ :=
    exists_isColimitDiagram_lift_of_isRightFibration hπ hbc hbq hfa
      (hab.trans (congrArg (· ≫ π) hb.symm))
  let c : simplicialRightCone K ⟶ pullback π F := pullback.lift l a hlq
  have hcf : c ≫ pullback.fst π F = l := pullback.lift_fst _ _ _
  have hcs : c ≫ pullback.snd π F = a := pullback.lift_snd _ _ _
  have : InnerFibration (pullback.snd π F) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 inferInstance))
  have hrel : IsRelativeColimitDiagram (pullback.snd π F) c :=
    isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback π F) c
      (hcf.symm ▸ (isRelativeColimitDiagram_iff_of_isColimitDiagram_comp (hlq.symm ▸ hfa)).2 hlc)
  refine ⟨c, ?_, (isRelativeColimitDiagram_iff_of_isColimitDiagram_comp (hcs.symm ▸ hac)).1 hrel,
    hcs.symm ▸ hac⟩
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcf).trans (hl.trans hb))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcs).trans ha)

/-- The pullback `X ×_D D_{/y}` admits `u`-small colimits whenever `X` does and `F : X ⟶ D`
preserves them, without assuming cocompleteness of `D`. -/
theorem admitsSmallColimits_pullback_pointOvercategory
    {X D : SSet.{v}} [X.Quasicategory] [D.Quasicategory]
    (hX : AdmitsSmallColimits.{u, v} X)
    {F : X ⟶ D} (hF : PreservesSmallColimits.{u, v} F) (y : D _⦋0⦌) :
    AdmitsSmallColimits.{u, v}
      (pullback (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D)) F) :=
  fun {_} _ d ↦
    let ⟨c, hc, hcol, _⟩ := exists_isColimitDiagram_pullback_pointOvercategory hX hF y d
    ⟨c, hc, hcol⟩

/-- The projection `X ×_D D_{/y} ⟶ X` preserves `u`-small colimits whenever `X` admits
`u`-small colimits and `F : X ⟶ D` preserves them, without assuming cocompleteness of `D`. -/
theorem preservesSmallColimits_pullback_pointOvercategory_snd
    {X D : SSet.{v}} [X.Quasicategory] [D.Quasicategory]
    (hX : AdmitsSmallColimits.{u, v} X)
    {F : X ⟶ D} (hF : PreservesSmallColimits.{u, v} F) (y : D _⦋0⦌) :
    PreservesSmallColimits.{u, v}
      (pullback.snd
        (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D)) F) := by
  intro K _ c hc
  let y₀ : (Δ[0] : SSet.{v}) ⟶ D := SSet.const y
  let π := simplicialOvercategoryProjection y₀
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection y₀
  have : InnerFibration π := hπ.innerFibration
  have : InnerFibration (pullback.snd π F) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 inferInstance))
  have : (pullback π F).Quasicategory := quasicategory_of_innerFibration (pullback.snd π F)
  obtain ⟨c₀, h₀, hc₀, hc₀'⟩ :=
    exists_isColimitDiagram_pullback_pointOvercategory (K := K) hX hF y
      (simplicialRightConeDiagram.app K ≫ c)
  have hHom : AreHomotopic c₀ c :=
    areHomotopic_of_isColimitDiagram_same_base hc₀ hc h₀
  exact (isColimitDiagram_iff_of_areHomotopic (hHom.comp_right (pullback.snd π F))).1 hc₀'

/-! ### Section 2: `κ`-compact objects along colimit-preserving right fibrations -/

/-- **`κ`-compactness along a right fibration.** Let `q : E ⟶ C` be a right fibration of
quasicategories preserving `u`-small colimits, where `E` has `u`-small `κ`-filtered colimits.
Every vertex of `E` lying over a `κ`-compact vertex of `C` is `κ`-compact in `E`. -/
theorem IsKappaCompactObject.of_isRightFibration
    {E C : SSet.{v}} [E.Quasicategory] [C.Quasicategory]
    {q : E ⟶ C} (hq : IsRightFibration q) {κ : Cardinal.{u}}
    (hE : HasSmallKappaFilteredColimits.{v, u, u} E κ)
    (hqc : PreservesSmallColimits.{u, v} q)
    {x : E _⦋0⦌}
    (hx : IsKappaCompactObject.{v, u, u} κ (q.app (op ⦋0⦌) x)) :
    IsKappaCompactObject.{v, u, u} κ x := by
  refine ⟨hE, ?_⟩
  intro K _ hK c hc
  apply (isColimitDiagram_compactTestCone_iff x c).2
  apply geometric_undercategory_restriction_of_isRightFibration _ hq c _
  rw [SSet.const_comp]
  exact (isColimitDiagram_compactTestCone_iff (q.app (op ⦋0⦌) x) (c ≫ q)).1
    (hx.2 hK (c ≫ q) (hqc c hc))

/-! ### Section 3: Auxiliary contractibility, smallness, and full-subcategory lemmas -/

private def reverseEdgeLocal {X : SSet.{v}} {a b : X _⦋0⦌} (f : SSet.Edge a b) :
    SSet.Edge (X := X.op) (SSet.opObjEquiv.symm b) (SSet.opObjEquiv.symm a) :=
  SSet.Edge.mk (SSet.opObjEquiv.symm f.edge)
    (by
      change SSet.opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ 1)).op f.edge) =
        SSet.opObjEquiv.symm b
      have h : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
          SimplexCategory.δ (0 : Fin 2) := by
        ext i; fin_cases i; rfl
      rw [h]
      exact congrArg SSet.opObjEquiv.symm f.tgt_eq)
    (by
      change SSet.opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ 0)).op f.edge) =
        SSet.opObjEquiv.symm a
      have h : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
          SimplexCategory.δ (1 : Fin 2) := by
        ext i; fin_cases i; rfl
      rw [h]
      exact congrArg SSet.opObjEquiv.symm f.src_eq)

private def reverseCompStructLocal {X : SSet.{v}} {a b c : X _⦋0⦌}
    {f : SSet.Edge a b} {g : SSet.Edge b c} {h : SSet.Edge a c}
    (τ : SSet.Edge.CompStruct f g h) :
    SSet.Edge.CompStruct (reverseEdgeLocal g) (reverseEdgeLocal f) (reverseEdgeLocal h) :=
  SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm τ.simplex)
    (by
      change SSet.opObjEquiv.symm
          (X.map (SimplexCategory.rev.map (SimplexCategory.δ 2)).op τ.simplex) =
        SSet.opObjEquiv.symm g.edge
      have h2 : SimplexCategory.rev.map (SimplexCategory.δ (2 : Fin 3)) =
          SimplexCategory.δ (0 : Fin 3) := by
        ext i; fin_cases i <;> rfl
      rw [h2]
      exact congrArg SSet.opObjEquiv.symm τ.d₀)
    (by
      change SSet.opObjEquiv.symm
          (X.map (SimplexCategory.rev.map (SimplexCategory.δ 0)).op τ.simplex) =
        SSet.opObjEquiv.symm f.edge
      have h0 : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 3)) =
          SimplexCategory.δ (2 : Fin 3) := by
        ext i; fin_cases i <;> rfl
      rw [h0]
      exact congrArg SSet.opObjEquiv.symm τ.d₂)
    (by
      change SSet.opObjEquiv.symm
          (X.map (SimplexCategory.rev.map (SimplexCategory.δ 1)).op τ.simplex) =
        SSet.opObjEquiv.symm h.edge
      have h1 : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 3)) =
          SimplexCategory.δ (1 : Fin 3) := by
        ext i; fin_cases i <;> rfl
      rw [h1]
      exact congrArg SSet.opObjEquiv.symm τ.d₁)

private theorem reverseEdgeLocal_id {X : SSet.{v}} (a : X _⦋0⦌) :
    reverseEdgeLocal (SSet.Edge.id a) = SSet.Edge.id (X := X.op) (SSet.opObjEquiv.symm a) := by
  apply SSet.Edge.ext
  change SSet.opObjEquiv.symm (X.σ 0 a) =
    SSet.opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.σ 0)).op a)
  congr 2
  have h : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) =
      SimplexCategory.σ (0 : Fin 1) := by
    ext i; fin_cases i <;> rfl
  rw [h]; rfl

private theorem isWeaklyContractible_leftMappingSpace_iff_of_iso_left
    {C : SSet.{v}} [C.Quasicategory] {x y : C _⦋0⦌} (t : C _⦋0⦌)
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    IsWeaklyContractible (leftMappingSpace x t) ↔ IsWeaklyContractible (leftMappingSpace y t) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hOp (a : C _⦋0⦌) : IsWeaklyContractible (leftMappingSpace a t) ↔
      IsWeaklyContractible
        (LeanFormalizations.Quasicategories.rightMappingSpace (X := C.op)
          (SSet.opObjEquiv.symm t) (SSet.opObjEquiv.symm a)) := by
    have h1 := isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences.of_isIso
        (leftMappingSpaceIsoOpRightMappingSpace a t).hom)
    have h2 : IsWeaklyContractible
        (HigherToposTheory.rightMappingSpace (C := C.op)
          (SSet.opObjEquiv.symm t) (SSet.opObjEquiv.symm a)).op ↔
        IsWeaklyContractible
          (HigherToposTheory.rightMappingSpace (C := C.op)
            (SSet.opObjEquiv.symm t) (SSet.opObjEquiv.symm a)) :=
      isWeaklyContractible_op_iff _
    exact (h1.trans h2).trans
      (isWeaklyContractible_iff_of_iso
        (rightMappingSpaceIso (SSet.opObjEquiv.symm t) (SSet.opObjEquiv.symm a)))
  rw [hOp x, hOp y]
  obtain ⟨f₀, hf₀⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom e.hom
  obtain ⟨g₀, hg₀⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom e.inv
  let f : C.Edge x y := f₀
  let g : C.Edge y x := g₀
  have hf : HomotopyCategory.homMk f = e.hom := hf₀
  have hg : HomotopyCategory.homMk g = e.inv := hg₀
  have hfg : HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g =
      HomotopyCategory.homMk (SSet.Edge.id x) := by
    rw [hf, hg, e.hom_inv_id, ← HomotopyCategory.homMk_id]
  have hgf : HomotopyCategory.homMk g ≫ HomotopyCategory.homMk f =
      HomotopyCategory.homMk (SSet.Edge.id y) := by
    rw [hg, hf, e.inv_hom_id, ← HomotopyCategory.homMk_id]
  obtain ⟨τ₁⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hfg
  obtain ⟨τ₂⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hgf
  have hIso : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
        (X := C.op) (SSet.opObjEquiv.symm t) (reverseEdgeLocal g))) :=
    ⟨⟨toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
          (X := C.op) (SSet.opObjEquiv.symm t) (reverseEdgeLocal f)),
      (rightMappingSpacePostcompose_comp_in_homotopyCategory
        (SSet.opObjEquiv.symm t) (reverseCompStructLocal τ₁)).trans
        (by
          rw [reverseEdgeLocal_id]
          exact rightMappingSpacePostcompose_id_in_homotopyCategory
            (SSet.opObjEquiv.symm t) (SSet.opObjEquiv.symm x)),
      (rightMappingSpacePostcompose_comp_in_homotopyCategory
        (SSet.opObjEquiv.symm t) (reverseCompStructLocal τ₂)).trans
        (by
          rw [reverseEdgeLocal_id]
          exact rightMappingSpacePostcompose_id_in_homotopyCategory
            (SSet.opObjEquiv.symm t) (SSet.opObjEquiv.symm y))⟩⟩
  exact isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 hIso)

private theorem isFinal_of_forall_isWeaklyContractible_leftMappingSpace
    {E : SSet.{v}} [E.Quasicategory] (t : E _⦋0⦌)
    (h : ∀ x : E _⦋0⦌, IsWeaklyContractible (leftMappingSpace x t)) :
    IsFinal E t := by
  rw [isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace]
  intro x
  let e : Arrow.mk (terminal.from (rightMappingSpace x t)) ≅
      Arrow.mk (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace x t)) :=
    Arrow.isoMk (rightMappingSpaceIso x t) (Iso.refl _) (terminalIsTerminal.hom_ext _ _)
  rw [trivialKanFibrations.arrow_mk_iso_iff e]
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x t).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x t
  have hwk : IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace x t) :=
    (ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace x t).1
      (h x)
  have h0 : trivialKanFibrations
      (stdSimplex.isTerminalObj₀.from
        (LeanFormalizations.Quasicategories.rightMappingSpace x t)) :=
    (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex _).2 hwk
  let eT := terminalIsTerminal.uniqueUpToIso (stdSimplex.isTerminalObj₀.{v})
  let arr : Arrow.mk (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace x t)) ≅
      Arrow.mk (stdSimplex.isTerminalObj₀.from
        (LeanFormalizations.Quasicategories.rightMappingSpace x t)) :=
    Arrow.isoMk (Iso.refl _) eT (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (trivialKanFibrations.arrow_mk_iso_iff arr).2 h0

private theorem small_of_hasCardinalLT_local {X : SSet.{v}} {κ : Cardinal.{u}}
    (hX : HasCardinalLT X.N κ) :
    FunctorToTypes.Small.{u} X := by
  have : Small.{u} X.N := hX.small
  intro d
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let _ : Small.{u} (Σ s : X.N, (⦋n⦌ ⟶ ⦋s.dim⦌)) := small_sigma _
    apply small_of_surjective
      (f := fun pair : Σ s : X.N, (⦋n⦌ ⟶ ⦋s.dim⦌) ↦ X.map pair.2.op pair.1.simplex)
    intro x
    obtain ⟨m, f, _, ⟨a, ha⟩, hfx⟩ := X.exists_nonDegenerate x
    exact ⟨⟨SSet.N.mk a ha, f⟩, hfx.symm⟩

/-- The full subcategory of `E` on vertices whose image under `q : E ⟶ C` satisfies a property `P`
is canonically isomorphic to the pullback `E ×_C C_P`. -/
private def fullSubcategoryPreimageIsoPullback
    {E C : SSet.{v}} [E.Quasicategory] [C.Quasicategory]
    (q : E ⟶ C) (P : ObjectProperty C.HomotopyCategory) :
    (fullSubcategory E
      (fun x ↦ P (HomotopyCategory.mk (q.app (op ⦋0⦌) (HomotopyCategory.objEquiv x))))).toSSet ≅
      pullback q (fullSubcategory C P).ι := by
  let Q : ObjectProperty E.HomotopyCategory :=
    fun x ↦ P (HomotopyCategory.mk (q.app (op ⦋0⦌) (HomotopyCategory.objEquiv x)))
  have hFactor : ∀ {n : SimplexCategoryᵒᵖ} (σ : (fullSubcategory E Q).toSSet.obj n),
      q.app n σ.val ∈ (fullSubcategory C P).obj n := by
    intro n σ i
    have hσ := σ.property i
    have hv : C.map i.op (q.app n σ.val) = q.app (op ⦋0⦌) (E.map i.op σ.val) :=
      (ConcreteCategory.congr_hom (q.naturality i.op) σ.val).symm
    rw [hv]
    exact hσ
  let toC : (fullSubcategory E Q).toSSet ⟶ (fullSubcategory C P).toSSet :=
    Subcomplex.lift ((fullSubcategory E Q).ι ≫ q) (by rintro n _ ⟨σ, rfl⟩; exact hFactor σ)
  have hcomm : (fullSubcategory E Q).ι ≫ q = toC ≫ (fullSubcategory C P).ι :=
    (Subcomplex.lift_ι _ _).symm
  let hom : (fullSubcategory E Q).toSSet ⟶ pullback q (fullSubcategory C P).ι :=
    pullback.lift (fullSubcategory E Q).ι toC hcomm
  have hIsoApp : ∀ n : SimplexCategoryᵒᵖ, IsIso (hom.app n) := by
    intro n
    rw [isIso_iff_bijective]
    constructor
    · intro x y hxy
      have h1 : (hom ≫ pullback.fst q (fullSubcategory C P).ι).app n x =
          (hom ≫ pullback.fst q (fullSubcategory C P).ι).app n y :=
        congrArg (fun z ↦ (pullback.fst q (fullSubcategory C P).ι).app n z) hxy
      rw [pullback.lift_fst] at h1
      exact Subtype.ext h1
    · intro z
      let e0 : E.obj n := (pullback.fst q (fullSubcategory C P).ι).app n z
      let c0 : (fullSubcategory C P).toSSet.obj n :=
        (pullback.snd q (fullSubcategory C P).ι).app n z
      have hcond : q.app n e0 = c0.val :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := q) (g := (fullSubcategory C P).ι)) n) z
      have he0 : e0 ∈ (fullSubcategory E Q).obj n := by
        intro i
        have hi := c0.property i
        have hv : q.app (op ⦋0⦌) (E.map i.op e0) = C.map i.op c0.val := by
          rw [← hcond]
          exact ConcreteCategory.congr_hom (q.naturality i.op) e0
        change P (HomotopyCategory.mk (q.app (op ⦋0⦌) (E.map i.op e0)))
        rw [hv]
        exact hi
      let u : (fullSubcategory E Q).toSSet.obj n := ⟨e0, he0⟩
      refine ⟨u, ?_⟩
      apply (SSet.yonedaEquiv (X := pullback q (fullSubcategory C P).ι)).symm.injective
      apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.lift_fst (fullSubcategory E Q).ι toC hcomm) n) u
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        have hs := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.lift_snd (fullSubcategory E Q).ι toC hcomm) n) u
        exact hs.trans (Subtype.ext hcond)
  have : IsIso hom := NatIso.isIso_of_isIso_app hom
  exact asIso hom

private theorem isWeaklyContractible_leftMappingSpace_of_compact_colimit
    {Q E : SSet.{v}} [Q.Quasicategory] [E.Quasicategory]
    {κ : Cardinal.{u}} [FunctorToTypes.Small.{u} Q] (hQfilt : IsKappaFiltered Q κ)
    {a : Q ⟶ E} (haFF : SimplicialMap.IsFullyFaithful a)
    {c : simplicialRightCone Q ⟶ E} (hcBase : simplicialRightConeDiagram.app Q ≫ c = a)
    (hcCol : IsColimitDiagram c)
    (z : Q _⦋0⦌)
    (hCompact : IsKappaCompactObject.{v, u, u} κ (a.app (op ⦋0⦌) z)) :
    IsWeaklyContractible (leftMappingSpace (a.app (op ⦋0⦌) z) (colimitConeApex c)) := by
  let x : E _⦋0⦌ := a.app (op ⦋0⦌) z
  let pQ := simplicialUndercategoryProjection (SSet.const z : (Δ[0] : SSet.{v}) ⟶ Q)
  let pE := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ E)
  -- Step 1: `Q ×_E E_{x/}` is weakly contractible because `a` is fully faithful and `Q_{z/}` is.
  have hFFMap : simplicialGeometricWeakEquivalences
      (pullback.lift (f := pE) (g := 𝟙 Q ≫ a)
        (pullback.fst pQ (𝟙 Q) ≫
          simplicialUndercategoryChange (r := SSet.const x)
            (SSet.const z) (𝟙 (Δ[0] : SSet.{v})) a
            (by rw [Category.id_comp, SSet.const_comp]))
        (pullback.snd pQ (𝟙 Q))
        (by
          rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
            pullback.condition, Category.assoc])) :=
    simplicialGeometricWeakEquivalences_pullback_undercategory_of_fullyFaithful a haFF (𝟙 Q) z
  have hQwc : IsWeaklyContractible (pullback pQ (𝟙 Q)) :=
    (isWeaklyContractible_iff_of_iso (asIso (pullback.fst pQ (𝟙 Q)))).2
      (isWeaklyContractible_simplicialUndercategory_vertex z)
  have hBaseWC : IsWeaklyContractible (pullback pE a) := by
    have h1 : IsWeaklyContractible (pullback pE (𝟙 Q ≫ a)) :=
      (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hFFMap).1 hQwc
    exact (Category.id_comp a) ▸ h1
  -- Step 2: By `κ`-compactness of `x`, `Q ×_E E_{x/} ⟶ Q▷ ×_E E_{x/}` is a weak equivalence.
  have hRes : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pE c) (simplicialRightConeDiagram.app Q)) :=
    (isColimitDiagram_compactTestCone_iff x c).1 (hCompact.2 hQfilt c hcCol)
  have hPasteBase : IsPullback
      (pullback.fst (pullback.snd pE c) (simplicialRightConeDiagram.app Q) ≫ pullback.fst pE c)
      (pullback.snd (pullback.snd pE c) (simplicialRightConeDiagram.app Q))
      pE a := by
    have h := (IsPullback.of_hasPullback (pullback.snd pE c)
      (simplicialRightConeDiagram.app Q)).paste_horiz (IsPullback.of_hasPullback pE c)
    rwa [hcBase] at h
  have hPbBaseWC : IsWeaklyContractible
      (pullback (pullback.snd pE c) (simplicialRightConeDiagram.app Q)) :=
    (isWeaklyContractible_iff_of_iso hPasteBase.isoPullback).2 hBaseWC
  have hConeWC : IsWeaklyContractible (pullback pE c) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hRes).1 hPbBaseWC
  -- Step 3: Restriction to the cone apex `Δ[0] ⟶ Q▷` is cofinal along the left fibration
  -- `Q▷ ×_E E_{x/} ⟶ Q▷`, so the apex fiber `leftMappingSpace x (colimitConeApex c)` is
  -- weakly contractible.
  have hpE_lf : IsLeftFibration pE := isLeftFibration_simplicialUndercategoryProjection _
  have hCone_lf : IsLeftFibration (pullback.snd pE c) :=
    (isLeftFibration_iff_leftFibrations _).2
      (LeanFormalizations.Quasicategories.leftFibrations.of_isPullback
        (IsPullback.of_hasPullback pE c) ((isLeftFibration_iff_leftFibrations pE).1 hpE_lf))
  have hApexCof : IsCofinal
      (pullback.fst (pullback.snd pE c) (simplicialRightConePoint.app Q)) :=
    (isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint Q)).of_isPullback_isSmooth
      (IsPullback.of_hasPullback (pullback.snd pE c) (simplicialRightConePoint.app Q)).flip
      (isSmooth_of_isLeftFibration hCone_lf)
  have hApexPbWC : IsWeaklyContractible
      (pullback (pullback.snd pE c) (simplicialRightConePoint.app Q)) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_isCofinal hApexCof)).2 hConeWC
  have hApexEq : simplicialRightConePoint.app Q ≫ c = SSet.const (colimitConeApex c) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  have hPasteApex : IsPullback
      (pullback.fst (pullback.snd pE c) (simplicialRightConePoint.app Q) ≫ pullback.fst pE c)
      (pullback.snd (pullback.snd pE c) (simplicialRightConePoint.app Q))
      pE (SSet.const (colimitConeApex c)) := by
    have h := (IsPullback.of_hasPullback (pullback.snd pE c)
      (simplicialRightConePoint.app Q)).paste_horiz (IsPullback.of_hasPullback pE c)
    rwa [hApexEq] at h
  exact (isWeaklyContractible_iff_of_iso
    (hPasteApex.isoPullback ≪≫
      simplicialUndercategoryPointFiberIsoLeftMappingSpace x (colimitConeApex c))).1 hApexPbWC

/-! ### Section 4: Existence of a final object in `C ×_D D_{/y}` -/

private theorem exists_isFinal_pullback_pointOvercategory
    {C D : SSet.{max u v}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max u v} C)
    (hD : IsLocallySmallQuasicategory.{u, max u v} D)
    {F : C ⟶ D} (hF : PreservesSmallColimits.{u, max u v} F)
    (y : D _⦋0⦌) :
    ∃ t : (pullback (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{max u v}) ⟶ D)) F) _⦋0⦌,
      IsFinal (pullback (simplicialOvercategoryProjection
        (SSet.const y : (Δ[0] : SSet.{max u v}) ⟶ D)) F) t := by
  let y₀ : (Δ[0] : SSet.{max u v}) ⟶ D := SSet.const y
  let π := simplicialOvercategoryProjection y₀
  let E := pullback π F
  let q : E ⟶ C := pullback.snd π F
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection y₀
  have hq : IsRightFibration q := (isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (IsPullback.of_hasPullback π F) ((isRightFibration_iff_rightFibrations π).1 hπ))
  have : InnerFibration q := hq.innerFibration
  have : E.Quasicategory := quasicategory_of_innerFibration q
  have hECol : AdmitsSmallColimits.{u, max u v} E :=
    admitsSmallColimits_pullback_pointOvercategory hC.2 hF y
  have hqCol : PreservesSmallColimits.{u, max u v} q :=
    preservesSmallColimits_pullback_pointOvercategory_snd hC.2 hF y
  -- Unpack accessibility of `C` at some `u`-small regular cardinal `κ`.
  obtain ⟨κ, hκ⟩ := hC.1.2
  have hκReg : κ.IsRegular := hκ.1.isRegular
  have hEFilt : HasSmallKappaFilteredColimits.{max u v, u, u} E κ :=
    ⟨inferInstance, hκReg, fun {K} _ _ p ↦ hECol p⟩
  -- Form the full subcategory `E_κ ⊆ E` on objects whose image in `C` is `κ`-compact.
  let Cκ := kappaCompactObjects.{max u v, u, u} C κ
  let P_Cκ : ObjectProperty C.HomotopyCategory :=
    fun x ↦ IsKappaCompactObject.{max u v, u, u} κ (HomotopyCategory.objEquiv x)
  let P_Eκ : ObjectProperty E.HomotopyCategory :=
    fun x ↦ IsKappaCompactObject.{max u v, u, u} κ (q.app (op ⦋0⦌) (HomotopyCategory.objEquiv x))
  let Eκ := fullSubcategory E P_Eκ
  have : Cκ.toSSet.Quasicategory := quasicategory_fullSubcategory _
  have : Eκ.toSSet.Quasicategory := quasicategory_fullSubcategory _
  -- `E_κ` is essentially `u`-small via `E_κ ≅ E ×_C C^κ ≅ relativeLink (C^κ.ι ≫ F) y₀`.
  have hCκSmall : IsEssentiallySmallQuasicategory.{u} Cκ.toSSet :=
    isEssentiallySmallQuasicategory_kappaCompactObjects_of_le hC.1.1 hκ le_rfl
  have hRelSmall : IsEssentiallySmallQuasicategory.{u} (relativeLink (Cκ.ι ≫ F) y₀) :=
    isEssentiallySmallQuasicategory_relativeLink (Cκ.ι ≫ F) hCκSmall hD y
  let eEκ : Eκ.toSSet ≅ relativeLink (Cκ.ι ≫ F) y₀ :=
    fullSubcategoryPreimageIsoPullback q P_Cκ ≪≫ pullbackLeftPullbackSndIso π F Cκ.ι
  obtain ⟨Q, hQSmall, hQq, fRel, hfRel⟩ := hRelSmall
  let : Q.Quasicategory := hQq
  let : FunctorToTypes.Small.{u} Q := hQSmall
  let eQ : Q ⟶ Eκ.toSSet := fRel ≫ eEκ.inv
  have heQ : SSet.categoricalEquivalences eQ :=
    SSet.categoricalEquivalences.comp_mem _ _ hfRel (SSet.categoricalEquivalences.of_isIso eEκ.inv)
  -- `E_κ` is `κ`-filtered because `κ`-small colimits of `κ`-compacts in `C` stay `κ`-compact.
  have hEκFilt : IsKappaFiltered Eκ.toSSet κ := by
    rw [isKappaFiltered_iff_nonempty_simplicialUndercategory Eκ.toSSet hκReg]
    intro K hK p
    have : FunctorToTypes.Small.{u} K := small_of_hasCardinalLT_local hK
    obtain ⟨c, hcBase, hcCol, hcqCol⟩ :=
      exists_isColimitDiagram_pullback_pointOvercategory hC.2 hF y (p ≫ Eκ.ι)
    have hApexCompact : IsKappaCompactObject.{max u v, u, u} κ
        (colimitConeApex (c ≫ q)) := by
      refine IsKappaCompactObject.of_isColimitDiagram_isKappaSmall hκ.1 hK (c ≫ q) hcqCol ?_
      intro k
      have hdiag : simplicialRightConeDiagram.app K ≫ (c ≫ q) = p ≫ Eκ.ι ≫ q := by
        rw [← Category.assoc, hcBase, Category.assoc]
      rw [hdiag]
      exact (mem_fullSubcategory_obj_zero P_Eκ _).1 (p.app (op ⦋0⦌) k).property
    have hcMem : ∀ {n : SimplexCategoryᵒᵖ} (σ : (simplicialRightCone K).obj n),
        c.app n σ ∈ Eκ.obj n := by
      intro n σ i
      let v0 : (simplicialRightCone K) _⦋0⦌ := (simplicialRightCone K).map i.op σ
      have hnat : E.map i.op (c.app n σ) = c.app (op ⦋0⦌) v0 :=
        (ConcreteCategory.congr_hom (c.naturality i.op) σ).symm
      change IsKappaCompactObject.{max u v, u, u} κ (q.app (op ⦋0⦌) (E.map i.op (c.app n σ)))
      rw [hnat]
      rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{max u v}) v0 with
        ⟨k, hk⟩ | ⟨pt0, hpt0⟩
      · have hval : c.app (op ⦋0⦌) v0 = (p ≫ Eκ.ι).app (op ⦋0⦌) k := by
          rw [← hk]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hcBase (op ⦋0⦌)) k
        rw [hval]
        exact (mem_fullSubcategory_obj_zero P_Eκ _).1 (p.app (op ⦋0⦌) k).property
      · have hptEq : pt0 = stdSimplex.obj₀Equiv.symm 0 :=
          stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
        have hval : q.app (op ⦋0⦌) (c.app (op ⦋0⦌) v0) = colimitConeApex (c ≫ q) := by
          rw [← hpt0, hptEq]
          exact (colimitConeApex_eq_app_coneApex (c ≫ q)).symm
        rw [hval]
        exact hApexCompact
    let cEκ : simplicialRightCone K ⟶ Eκ.toSSet :=
      Subcomplex.lift c (by rintro _ _ ⟨σ, rfl⟩; exact hcMem σ)
    have hLift : cEκ ≫ Eκ.ι = c := Subcomplex.lift_ι c _
    have hcEκBase : simplicialJoinInl K Δ[0] ≫ cEκ = p := by
      apply (cancel_mono Eκ.ι).1
      exact (Category.assoc _ _ _).trans
        ((congrArg (simplicialRightConeDiagram.app K ≫ ·) hLift).trans hcBase)
    exact ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨cEκ, hcEκBase⟩⟩
  have hQFilt : IsKappaFiltered Q κ :=
    (isKappaFiltered_iff_of_categoricalEquivalence heQ).2 hEκFilt
  -- Take a colimit cone `c : Q▷ ⟶ E` on `a := eQ ≫ Eκ.ι`, with apex `t`.
  let a : Q ⟶ E := eQ ≫ Eκ.ι
  have heQGeo := (SimplicialMap.isGeometricEquivalence_iff eQ).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences eQ heQ)
  have haFF : SimplicialMap.IsFullyFaithful a :=
    SimplicialMap.IsFullyFaithful.comp heQGeo.1 (isFullyFaithful_fullSubcategory_ι P_Eκ)
  obtain ⟨c, hcBase, hcCol⟩ := hECol (K := Q) a
  let t : E _⦋0⦌ := colimitConeApex c
  -- Step A: `Map^L_E(x, t)` is weakly contractible for every `x` with `q(x)` `κ`-compact.
  have hCompactWC : ∀ x : E _⦋0⦌,
      IsKappaCompactObject.{max u v, u, u} κ (q.app (op ⦋0⦌) x) →
      IsWeaklyContractible (leftMappingSpace x t) := by
    intro x hx
    let xEκ : Eκ.toSSet _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero P_Eκ x).2 hx⟩
    let : (SSet.mapHomotopyCategory eQ).EssSurj := heQGeo.2
    let z0 := (SSet.mapHomotopyCategory eQ).objPreimage (HomotopyCategory.mk xEκ)
    let isoEκ : (SSet.mapHomotopyCategory eQ).obj z0 ≅ HomotopyCategory.mk xEκ :=
      (SSet.mapHomotopyCategory eQ).objObjPreimageIso (HomotopyCategory.mk xEκ)
    obtain ⟨z, hz⟩ := HomotopyCategory.objEquiv.symm.surjective z0
    have hIsoE : HomotopyCategory.mk (a.app (op ⦋0⦌) z) ≅ HomotopyCategory.mk x := by
      have hmap := (SSet.mapHomotopyCategory Eκ.ι).mapIso isoEκ
      refine (eqToIso (SSet.mapHomotopyCategory_obj_mk Eκ.ι (eQ.app (op ⦋0⦌) z))).symm ≪≫
        (eqToIso (congrArg (SSet.mapHomotopyCategory Eκ.ι).obj
          (SSet.mapHomotopyCategory_obj_mk eQ z))).symm ≪≫
        (eqToIso (congrArg (fun u ↦ (SSet.mapHomotopyCategory Eκ.ι).obj
          ((SSet.mapHomotopyCategory eQ).obj u)) hz)) ≪≫
        hmap ≪≫ eqToIso (SSet.mapHomotopyCategory_obj_mk Eκ.ι xEκ)
    have hza : IsKappaCompactObject.{max u v, u, u} κ (a.app (op ⦋0⦌) z) := by
      apply IsKappaCompactObject.of_isRightFibration hq hEFilt hqCol
      exact (mem_fullSubcategory_obj_zero P_Eκ _).1 (eQ.app (op ⦋0⦌) z).property
    exact (isWeaklyContractible_leftMappingSpace_iff_of_iso_left t hIsoE).1
      (isWeaklyContractible_leftMappingSpace_of_compact_colimit hQFilt haFF hcBase hcCol z hza)
  -- Step B: Extend to arbitrary `x : E _⦋0⦌` by lifting a generating `κ`-filtered colimit cone.
  refine ⟨t, isFinal_of_forall_isWeaklyContractible_leftMappingSpace t fun x ↦ ?_⟩
  obtain ⟨B, hBq, hBSmall, fB, hfBFF, hBComp, hGen⟩ := hκ.2
  obtain ⟨K, hKSmall, hKFilt, d, c₀, hc₀Base, hc₀Col, ⟨isoC⟩⟩ := hGen (q.app (op ⦋0⦌) x)
  let : FunctorToTypes.Small.{u} K := hKSmall
  -- Represent `isoC.inv : q(x) ≅ colimitConeApex c₀` by an edge and lift along `q`.
  obtain ⟨eC, heC⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom isoC.inv
  have heCIso : IsIso (HomotopyCategory.homMk eC) := by
    rw [heC]
    exact Iso.isIso_inv isoC
  obtain ⟨x', gE, hqx', -, hgIso⟩ :=
    exists_equivalence_lift_at_source_of_isRightFibration q hq eC heCIso
  have hIsoX : HomotopyCategory.mk x ≅ HomotopyCategory.mk x' := asIso (HomotopyCategory.homMk gE)
  -- Lift the cone `c₀` along `q` with prescribed apex `x'`.
  have hApexC₀ : simplicialRightConePoint.app K ≫ c₀ = SSet.const (q.app (op ⦋0⦌) x') := by
    rw [hqx']
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  obtain ⟨l, hlApex, hlq⟩ := exists_lift_rightCone_of_isRightFibration hq c₀ x' hApexC₀
  -- Show `l` is a colimit diagram in `E` via reflection along `q`.
  obtain ⟨l', hl'Base, hl'Col, hl'qCol⟩ :=
    exists_isColimitDiagram_pullback_pointOvercategory (K := K) hC.2 hF y
      (simplicialRightConeDiagram.app K ≫ l)
  have hlCol : IsColimitDiagram l :=
    isColimitDiagram_of_comp_isRightFibration hq hl'Base hl'Col hl'qCol (hlq.symm ▸ hc₀Col)
  -- Apply `ClosedComplementSubtopos.isWeaklyContractible_leftMappingSpace_of_colimitDiagram`.
  have hlApexWC : IsWeaklyContractible
      (leftMappingSpace
        (l.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))) t) := by
    refine ClosedComplementSubtopos.isWeaklyContractible_leftMappingSpace_of_colimitDiagram
      l hlCol t fun k ↦ ?_
    apply hCompactWC
    have hkq : q.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K ≫ l).app (op ⦋0⦌) k) =
        fB.app (op ⦋0⦌) (d.app (op ⦋0⦌) k) := by
      have hcomp : (simplicialRightConeDiagram.app K ≫ l) ≫ q = d ≫ fB := by
        rw [Category.assoc, hlq, hc₀Base]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) k
    rw [hkq]
    exact hBComp (d.app (op ⦋0⦌) k)
  have hlApexEq : l.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) = x' := by
    have h := congrArg SSet.yonedaEquiv hlApex
    rw [SSet.yonedaEquiv_const] at h
    exact (colimitConeApex_eq_app_coneApex l).symm.trans h
  rw [hlApexEq] at hlApexWC
  exact (isWeaklyContractible_leftMappingSpace_iff_of_iso_left t hIsoX).2 hlApexWC

/-! ### Section 5: Main theorems (HTT Remark 5.5.2.10) -/

/-- **HTT Remark 5.5.2.10** ([April 9, 2017, printed p. 466 / PDF p. 484](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=484)):
Right Adjoint Functor Theorem for an essentially locally small target in arbitrary ambient
universe `SSet.{max u v}`.

Let `C, D : SSet.{max u v}` be quasicategories with `C` presentable at smallness universe `u`
and `D` essentially locally `u`-small (with no presentability or cocompleteness assumption on `D`).
A functor `F : C ⟶ D` admits a right adjoint `G : D ⟶ C` if and only if `F` preserves all
`u`-small colimits. -/
theorem exists_rightAdjoint_iff_preservesSmallColimits_of_isLocallySmall
    {C D : SSet.{max u v}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max u v} C)
    (hD : IsLocallySmallQuasicategory.{u, max u v} D)
    (F : C ⟶ D) :
    (∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G) ↔
      PreservesSmallColimits.{u, max u v} F := by
  constructor
  · rintro ⟨G, hAdj⟩ K _ c hc
    exact hAdj.isColimitDiagram_comp c hc
  · intro hF
    rw [exists_rightAdjoint_iff_pullback_preservesRepresentability,
      preservesRepresentableRightFibrations_iff_pointOvercategories]
    intro y
    let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{max u v}) ⟶ D)
    have hq : IsRightFibration (pullback.snd π F) :=
      (isRightFibration_iff_rightFibrations _).2
        (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
          (IsPullback.of_hasPullback π F)
          ((isRightFibration_iff_rightFibrations π).1
            (isRightFibration_simplicialOvercategoryProjection _)))
    obtain ⟨t, ht⟩ := exists_isFinal_pullback_pointOvercategory hC hD hF y
    exact ⟨hq, t, ht⟩

/-- **HTT Remark 5.5.2.10** under literal `Ind_κ`-accessibility (HTT Definition 5.4.2.1 and
Definition 5.5.0.1) at `SSet.{u + 1}`.

Let `C, D : SSet.{u + 1}` be quasicategories with `C` accessible in the sense of HTT
Definition 5.4.2.1 (`IsIndAccessible.{u} C`) and admitting `u`-small colimits, and let `D` be
essentially locally `u`-small (with no cocompleteness hypothesis on `D`). Then `F : C ⟶ D`
admits a right adjoint if and only if `F` preserves `u`-small colimits. -/
theorem exists_rightAdjoint_iff_preservesSmallColimits_of_isIndAccessible
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C)
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D)
    (F : C ⟶ D) :
    (∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G) ↔
      PreservesSmallColimits.{u, u + 1} F :=
  exists_rightAdjoint_iff_preservesSmallColimits_of_isLocallySmall.{u, u + 1}
    (isPresentableQuasicategory_iff_isIndAccessible.2 hC) hD F

end

end HigherToposTheory
