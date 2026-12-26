module

public import HigherToposTheory.Chapter6.RelativeHomotopyEquivalenceTransport
public import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.RelativeHomotopyEquivalenceTransport
import all HigherToposTheory.Chapter6.OriginalHemisphereLongExactSequence
import all HigherToposTheory.Chapter6.OriginalHemispherePresheafExactness
import all HigherToposTheory.Chapter6.SquareShapeCharts
import all HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter4.OrdinaryNerveCones
import all HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.PresheafHomotopyDimension

/-!
# General ∞-topos and discrete-topos exactness of `RelativeHomotopySeq` (HTT Remark 6.5.1.5)

This module proves:
1. **Discrete-topos exactness bridge (`kernelSquare_isPullback_discreteObjectsCategory`,
   `isExactPointedPair_iff_discreteObjectsCategory`)**: for `0`-truncated pointed objects over a
   final object in an ∞-topos `E`, `IsExactPointedPair α β` in `E` is equivalent to ordinary
   exactness in `discreteObjectsCategory E = h(τ≤0 E)` (a pullback kernel `IsPullback` together
   with a `CategoryTheory.EffectiveEpi` factorization).
2. **Exactness in every ∞-topos (`isExact_of_edge_infinityTopos`,
   `isExact_discreteObjectsCategory_of_edge_infinityTopos`)**: for any ∞-topos `X`, any morphism
   `f : Edge x y` in `X`, and any `S : RelativeHomotopySeq f`, the sequence `S` is exact at all
   three positions in every degree `n : ℕ`, both in `pointSlice X x` and in the ordinary topos
   `discreteObjectsCategory (pointSlice X x)`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open HigherToposTheory.SquareShapeComparison
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.RelativeHomotopySequence

universe u

public section

noncomputable section

/-! ### Section 1: Discrete-topos (`Disc(E)`) exactness bridge -/

section DiscreteToposBridge

/-- View a `0`-truncated vertex of `C` as a vertex of `truncatedObjects 0 C`. -/
@[expose] def discreteObj {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌} (hx : IsTruncatedObject 0 x) :
    (truncatedObjects 0 C : SSet.{u}) _⦋0⦌ :=
  ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hx⟩

/-- Lift an edge between `0`-truncated vertices of `C` to an edge in `truncatedObjects 0 C`. -/
def discreteEdgeOf {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : Edge x y) (hx : IsTruncatedObject 0 x) (hy : IsTruncatedObject 0 y) :
    Edge (discreteObj hx) (discreteObj hy) := by
  have hle : Subcomplex.range (SSet.yonedaEquiv.symm e.edge : (Δ[1] : SSet.{u}) ⟶ C) ≤
      truncatedObjects 0 C := by
    refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
    change IsTruncatedObject 0 ((SSet.yonedaEquiv.symm e.edge : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋0⦌) v)
    generalize h : stdSimplex.obj₀Equiv v = k
    fin_cases k
    · have hv : v = stdSimplex.obj₀Equiv.symm 0 := by
        change stdSimplex.obj₀Equiv v = 0 at h; rw [← h, Equiv.symm_apply_apply]
      rw [hv]
      have h0 : (SSet.yonedaEquiv.symm e.edge : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = x := by
        have h1 := congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
          Equiv.apply_symm_apply] at h1
        exact h1
      rwa [h0]
    · have hv : v = stdSimplex.obj₀Equiv.symm 1 := by
        change stdSimplex.obj₀Equiv v = 1 at h; rw [← h, Equiv.symm_apply_apply]
      rw [hv]
      have h1 : (SSet.yonedaEquiv.symm e.edge : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1) = y := by
        have h2 := congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
          Equiv.apply_symm_apply] at h2
        exact h2
      rwa [h1]
  let g : (Δ[1] : SSet.{u}) ⟶ (truncatedObjects 0 C : SSet.{u}) :=
    Subcomplex.lift (SSet.yonedaEquiv.symm e.edge) hle
  have hgι : g ≫ (truncatedObjects 0 C).ι = SSet.yonedaEquiv.symm e.edge := Subcomplex.lift_ι _ _
  refine ⟨SSet.yonedaEquiv g, Subtype.ext ?_, Subtype.ext ?_⟩
  · change ((truncatedObjects 0 C).ι.app (op ⦋0⦌)) ((truncatedObjects 0 C : SSet.{u}).δ 1 (SSet.yonedaEquiv g)) = x
    rw [SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, hgι, Equiv.apply_symm_apply]
    exact e.src_eq
  · change ((truncatedObjects 0 C).ι.app (op ⦋0⦌)) ((truncatedObjects 0 C : SSet.{u}).δ 0 (SSet.yonedaEquiv g)) = y
    rw [SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, hgι, Equiv.apply_symm_apply]
    exact e.tgt_eq

theorem discreteEdgeOf_map_ι {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : Edge x y) (hx : IsTruncatedObject 0 x) (hy : IsTruncatedObject 0 y) :
    (discreteEdgeOf e hx hy).map (truncatedObjects 0 C).ι = e := by
  apply Edge.ext
  change (truncatedObjects 0 C).ι.app (op ⦋1⦌) (SSet.yonedaEquiv (Subcomplex.lift _ _)) = e.edge
  rw [← SSet.yonedaEquiv_comp, Subcomplex.lift_ι, Equiv.apply_symm_apply]

theorem mapHomotopyCategory_ι_homMk_discreteEdgeOf {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : Edge x y) (hx : IsTruncatedObject 0 x) (hy : IsTruncatedObject 0 y) :
    (mapHomotopyCategory (truncatedObjects 0 C).ι).map (homMk (discreteEdgeOf e hx hy)) =
      homMk e := by
  rw [mapHomotopyCategory_map_homMk, discreteEdgeOf_map_ι]
  rfl

/-- An ordinary exactness predicate in `discreteObjectsCategory C = h(τ≤0 C)`:
`α` and `β` form an exact pair of pointed morphisms (over `t`) in the ordinary category
`discreteObjectsCategory C` if `β` and `pt_C` admit a pullback `IsPullback` through which `α`
factors as a `CategoryTheory.EffectiveEpi`. -/
def IsExactPointedPairInDisc {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} {A B C' : PointedVertex C t}
    (α : PointedMorphism A B) (β : PointedMorphism B C')
    (ht : IsTruncatedObject 0 t) (hA : IsTruncatedObject 0 A.obj)
    (hB : IsTruncatedObject 0 B.obj) (hC : IsTruncatedObject 0 C'.obj) : Prop :=
  ∃ (K : discreteObjectsCategory C)
    (iK : K ⟶ HomotopyCategory.mk (discreteObj hB))
    (pK : K ⟶ HomotopyCategory.mk (discreteObj ht))
    (aBar : HomotopyCategory.mk (discreteObj hA) ⟶ K),
    IsPullback iK pK (homMk (discreteEdgeOf β.edge hB hC)) (homMk (discreteEdgeOf C'.point ht hC)) ∧
    aBar ≫ iK = homMk (discreteEdgeOf α.edge hA hB) ∧
    EffectiveEpi aBar

theorem isTruncatedObject_zero_of_isFinal {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} (ht : IsFinal C t) : IsTruncatedObject 0 t :=
  ((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (by decide)

private theorem faceSquareShapeIso_hom_inl_eq :
    simplicialJoinInl (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
      faceSquareShapeIso.hom = SSet.yonedaEquiv.symm (squareShapeVertex 0 0) := by
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Iso.refl_hom]
  simp only [Category.assoc]
  rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.id_comp,
    simplicialJoinInl_horn22LeftConeIsoSquare]
  apply nerve_poset_hom_ext
  intro x
  have hx : x = stdSimplex.obj₀Equiv.symm 0 := by
    apply stdSimplex.ext; intro i; fin_cases i; exact Fin.eq_zero _
  subst hx
  rfl

@[reassoc]
private theorem faceSquareShapeIso_hom_vertex (w : WalkingCospan) :
    SSet.yonedaEquiv.symm (nerveEquiv.symm (AsSmall.up.obj w) :
      (nerve SimplicialObjectRestriction.FaceCospan.{u}) _⦋0⦌) ≫
      simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
      faceSquareShapeIso.hom =
      SSet.yonedaEquiv.symm (squareShapeVertex
        (faceCospanPoint.{u} w).down.val.1 (faceCospanPoint.{u} w).down.val.2) := by
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Iso.refl_hom]
  simp only [Category.assoc]
  rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality]
  simp only [Category.assoc]
  rw [simplicialJoinInr_horn22LeftConeIsoSquare]
  dsimp only [nerveFaceCospanIsoHorn, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  apply nerve_poset_hom_ext
  intro x
  cases w with
  | none => rfl
  | some j => cases j <;> rfl

private theorem faceSquareShapeIso_hom_leg (w : WalkingCospan) :
    ordinaryNerveConeLeg (AsSmall.up.obj w) ≫ faceSquareShapeIso.{u}.hom =
      match w with
      | none => lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u}))
      | some WalkingPair.left => lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      | some WalkingPair.right => lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) := by
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  apply nerve_poset_hom_ext
  intro x
  have hApp (g : (Δ[1] : SSet.{u}) ⟶ nerve SquarePoset.{u}) (k : Fin 2) :
      g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) =
        SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm k) ≫ g) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  generalize hx : stdSimplex.obj₀Equiv x = k
  have hx' : x = stdSimplex.obj₀Equiv.symm k := by rw [← hx, Equiv.symm_apply_apply]
  subst hx'
  rw [hApp, hApp]
  fin_cases k
  · change SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ _) =
      SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ _)
    have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.δ (1 : Fin 2) := (stdSimplex.δ_one_eq_const.{u}).symm
    rw [hδ, ← Category.assoc (stdSimplex.δ 1), ← Category.assoc (stdSimplex.δ 1),
      ordinaryNerveConeLeg_source, faceSquareShapeIso_hom_inl_eq]
    congr 1
    cases w with
    | none =>
      rw [← Category.assoc]; congr 1
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
    | some j =>
      cases j
      · rw [← Category.assoc]; congr 1
        apply CartesianMonoidalCategory.hom_ext <;>
          (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
      · rw [← Category.assoc]; congr 1
        apply CartesianMonoidalCategory.hom_ext <;>
          (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
  · change SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ _) =
      SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ _)
    have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.δ (0 : Fin 2) := (stdSimplex.δ_zero_eq_const.{u}).symm
    rw [hδ, ← Category.assoc (stdSimplex.δ 0), ← Category.assoc (stdSimplex.δ 0),
      ordinaryNerveConeLeg_target, Category.assoc, Category.assoc,
      faceSquareShapeIso_hom_vertex_assoc w]
    congr 1
    cases w with
    | none =>
      rw [← Category.assoc]; congr 1
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
    | some j =>
      cases j
      · rw [← Category.assoc]; congr 1
        apply CartesianMonoidalCategory.hom_ext <;>
          (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
      · rw [← Category.assoc]; congr 1
        apply CartesianMonoidalCategory.hom_ext <;>
          (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)

set_option maxHeartbeats 1600000 in
/-- Every `KernelSquare β` between `0`-truncated objects has `0`-truncated kernel object and yields
an ordinary pullback square `CategoryTheory.IsPullback` in `discreteObjectsCategory C`. -/
theorem kernelSquare_isPullback_discreteObjectsCategory {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} {B C' : PointedVertex C t} {β : PointedMorphism B C'}
    (K : KernelSquare β)
    (ht : IsTruncatedObject 0 t) (hB : IsTruncatedObject 0 B.obj) (hC : IsTruncatedObject 0 C'.obj) :
    ∃ (hK : IsTruncatedObject 0 K.obj),
      IsPullback (homMk (discreteEdgeOf K.inclusion hK hB))
        (homMk (discreteEdgeOf K.toTerminal hK ht))
        (homMk (discreteEdgeOf β.edge hB hC))
        (homMk (discreteEdgeOf C'.point ht hC)) := by
  let : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let q : simplicialJoin (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ⟶ C :=
    faceSquareShapeIso.hom ≫ uncurry K.square
  have hqLim : IsLimitDiagram q :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram_faceSquareShapeIso K.square).1 K.isCartesian
  -- The 4 sides of `uncurry K.square : Δ[1] ⊗ Δ[1] ⟶ C`:
  have hBot : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      uncurry K.square = SSet.yonedaEquiv.symm β.edge.edge := by
    have h := MonomorphismCriteria.curry_arrowEndpoint_eq K.square 1
    rw [K.bottom_eq] at h; exact h.symm
  have hTop : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      uncurry K.square = SSet.yonedaEquiv.symm K.toTerminal.edge := by
    have h := MonomorphismCriteria.curry_arrowEndpoint_eq K.square 0
    rw [K.top_eq] at h; exact h.symm
  have hLeft : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      uncurry K.square = SSet.yonedaEquiv.symm K.inclusion.edge := by
    have h := arrowVertexEquiv_δ_comp K.square 1
    rw [K.left_eq] at h
    simpa only [stdSimplex.δ_one_eq_const, SSet.comp_const] using h.symm
  have hRight : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      uncurry K.square = SSet.yonedaEquiv.symm C'.point.edge := by
    have h := arrowVertexEquiv_δ_comp K.square 0
    rw [K.right_eq] at h
    simpa only [stdSimplex.δ_zero_eq_const, SSet.comp_const] using h.symm
  -- The 4 corners of `uncurry K.square`:
  have hUn_00 : SSet.yonedaEquiv.symm (squareShapeVertex 0 0) ≫ uncurry K.square =
      SSet.yonedaEquiv.symm K.obj := by
    have h1 : SSet.yonedaEquiv.symm (squareShapeVertex.{u} 0 0) =
        stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
    rw [h1, Category.assoc, hLeft, K.inclusion.δ_one_yonedaEquiv_symm]
  have hUn_10 : SSet.yonedaEquiv.symm (squareShapeVertex 1 0) ≫ uncurry K.square =
      SSet.yonedaEquiv.symm B.obj := by
    have h1 : SSet.yonedaEquiv.symm (squareShapeVertex.{u} 1 0) =
        stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
    rw [h1, Category.assoc, hLeft, K.inclusion.δ_zero_yonedaEquiv_symm]
  have hUn_01 : SSet.yonedaEquiv.symm (squareShapeVertex 0 1) ≫ uncurry K.square =
      SSet.yonedaEquiv.symm t := by
    have h1 : SSet.yonedaEquiv.symm (squareShapeVertex.{u} 0 1) =
        stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
    rw [h1, Category.assoc, hRight, C'.point.δ_one_yonedaEquiv_symm]
  have hUn_11 : SSet.yonedaEquiv.symm (squareShapeVertex 1 1) ≫ uncurry K.square =
      SSet.yonedaEquiv.symm C'.obj := by
    have h1 : SSet.yonedaEquiv.symm (squareShapeVertex.{u} 1 1) =
        stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
    rw [h1, Category.assoc, hRight, C'.point.δ_zero_yonedaEquiv_symm]
  -- Every vertex of `nerve FaceCospan` maps to `B.obj`, `t`, or `C'.obj`, hence is `0`-truncated.
  have hBaseVert (v : (nerve SimplicialObjectRestriction.FaceCospan.{u}) _⦋0⦌) :
      IsTruncatedObject 0 ((simplicialJoinInr (Δ[0] : SSet.{u})
        (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫ q).app (op ⦋0⦌) v) := by
    obtain ⟨⟨w⟩, hw⟩ := nerveEquiv.symm.surjective v
    have hVal : (simplicialJoinInr (Δ[0] : SSet.{u})
        (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫ q).app (op ⦋0⦌) v =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm (squareShapeVertex
          (faceCospanPoint.{u} w).down.val.1 (faceCospanPoint.{u} w).down.val.2) ≫
          uncurry K.square) := by
      have h1 : (simplicialJoinInr (Δ[0] : SSet.{u})
          (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫ q).app (op ⦋0⦌) v =
          SSet.yonedaEquiv (SSet.yonedaEquiv.symm v ≫ simplicialJoinInr _ _ ≫ q) := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [h1, ← hw]
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (nerveEquiv.symm (AsSmall.up.obj w) :
          (nerve SimplicialObjectRestriction.FaceCospan.{u}) _⦋0⦌) ≫
          simplicialJoinInr _ _ ≫ faceSquareShapeIso.hom ≫ uncurry K.square) = _
      rw [faceSquareShapeIso_hom_vertex_assoc w]
    rw [hVal]
    cases w with
    | none => simpa only [faceCospanPoint, hUn_11, Equiv.apply_symm_apply] using hC
    | some j =>
      cases j
      · simpa only [faceCospanPoint, hUn_10, Equiv.apply_symm_apply] using hB
      · simpa only [faceCospanPoint, hUn_01, Equiv.apply_symm_apply] using ht
  -- Lift `q` into `truncatedObjects 0 C`!
  have hRange : Subcomplex.range q ≤ truncatedObjects 0 C := hqLim.range_le_truncatedObjects hBaseVert
  have hApexEq : simplicialJoinInl (Δ[0] : SSet.{u})
      (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫ q = SSet.yonedaEquiv.symm K.obj := by
    dsimp only [q]; rw [← Category.assoc, faceSquareShapeIso_hom_inl_eq, hUn_00]
  have hId0 : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 := by
    apply stdSimplex.ext; intro i; fin_cases i; exact Fin.eq_zero _
  have hK : IsTruncatedObject 0 K.obj := by
    have hmem : K.obj ∈ (truncatedObjects 0 C).obj (op ⦋0⦌) := by
      refine hRange (op ⦋0⦌) ⟨(simplicialJoinInl (Δ[0] : SSet.{u})
        (nerve SimplicialObjectRestriction.FaceCospan.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0), ?_⟩
      change (simplicialJoinInl _ _ ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = K.obj
      rw [hApexEq, ← hId0]
      exact SSet.yonedaEquiv_symm_app_id K.obj
    exact (mem_fullSubcategory_obj_zero _ _).1 hmem
  refine ⟨hK, ?_⟩
  let q₀ : simplicialJoin (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ⟶
      (truncatedObjects 0 C : SSet.{u}) := Subcomplex.lift q hRange
  have hq₀ι : q₀ ≫ (truncatedObjects 0 C).ι = q := Subcomplex.lift_ι q hRange
  have hq₀Lim : IsLimitDiagram q₀ := IsLimitDiagram.isLimitDiagram_truncatedObjects (hq₀ι.symm ▸ hqLim)
  let η : (truncatedObjects 0 C : SSet.{u}) ⟶ nerve (discreteObjectsCategory C) :=
    nerveAdjunction.unit.app (truncatedObjects 0 C : SSet.{u})
  let : ((hoFunctor ⋙ nerveFunctor).obj (truncatedObjects 0 C).toSSet).Quasicategory :=
    inferInstanceAs (nerve (discreteObjectsCategory C)).Quasicategory
  have hqNLim : IsLimitDiagram (q₀ ≫ η) :=
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (C := (truncatedObjects 0 C : SSet.{u}))
      (isCategoricalEquivalence_truncatedObjects_zero_nerveUnit C) q₀).2 hq₀Lim
  -- Diagonal triangles of `uncurry K.square`:
  let dEdge : Edge K.obj C'.obj :=
    ⟨SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ uncurry K.square), by
      change C.δ 1 _ = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) =
          SSet.yonedaEquiv.symm (squareShapeVertex 0 0) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl)
      rw [h, hUn_00, Equiv.apply_symm_apply], by
      change C.δ 0 _ = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) =
          SSet.yonedaEquiv.symm (squareShapeVertex 1 1) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl)
      rw [h, hUn_11, Equiv.apply_symm_apply]⟩
  let diag0 : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩))
      (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩))
  let diag1 : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩))
      (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩))
  have hComp1 : Edge.CompStruct K.inclusion β.edge dEdge := by
    refine ⟨SSet.yonedaEquiv (diag0 ≫ uncurry K.square), ?_, ?_, ?_⟩
    · change C.δ 2 _ = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : stdSimplex.δ (2 : Fin 3) ≫ diag0 =
          lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
      rw [h, hLeft, Equiv.apply_symm_apply]; rfl
    · change C.δ 0 _ = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : stdSimplex.δ (0 : Fin 3) ≫ diag0 =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
      rw [h, hBot, Equiv.apply_symm_apply]; rfl
    · change C.δ 1 _ = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : stdSimplex.δ (1 : Fin 3) ≫ diag0 =
          lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
      rw [h]; rfl
  have hComp2 : Edge.CompStruct K.toTerminal C'.point dEdge := by
    refine ⟨SSet.yonedaEquiv (diag1 ≫ uncurry K.square), ?_, ?_, ?_⟩
    · change C.δ 2 _ = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : stdSimplex.δ (2 : Fin 3) ≫ diag1 =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
      rw [h, hTop, Equiv.apply_symm_apply]; rfl
    · change C.δ 0 _ = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : stdSimplex.δ (0 : Fin 3) ≫ diag1 =
          lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
      rw [h, hRight, Equiv.apply_symm_apply]; rfl
    · change C.δ 1 _ = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : stdSimplex.δ (1 : Fin 3) ≫ diag1 =
          lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
      rw [h]; rfl
  have hCommC : homMk K.inclusion ≫ homMk β.edge = homMk K.toTerminal ≫ homMk C'.point :=
    (HomotopyCategory.homMk_comp_homMk hComp1).trans (HomotopyCategory.homMk_comp_homMk hComp2).symm
  obtain ⟨ff⟩ : Nonempty (mapHomotopyCategory (truncatedObjects 0 C).ι).FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 C)).ordinary
  have hCommDisc :
      homMk (discreteEdgeOf K.inclusion hK hB) ≫ homMk (discreteEdgeOf β.edge hB hC) =
      homMk (discreteEdgeOf K.toTerminal hK ht) ≫ homMk (discreteEdgeOf C'.point ht hC) := by
    apply ff.map_injective
    simp only [Functor.map_comp, mapHomotopyCategory_ι_homMk_discreteEdgeOf]
    exact hCommC
  let c : PullbackCone (homMk (discreteEdgeOf β.edge hB hC)) (homMk (discreteEdgeOf C'.point ht hC)) :=
    PullbackCone.mk (homMk (discreteEdgeOf K.inclusion hK hB))
      (homMk (discreteEdgeOf K.toTerminal hK ht)) hCommDisc
  let eCospan : SimplicialObjectRestriction.FaceCospan.{u} ≌ WalkingCospan :=
    (AsSmall.equiv (C := WalkingCospan)).symm
  let cW := c.whisker eCospan.functor
  -- Helper: evaluate `u ≫ η` on a `1`-simplex `u` of `truncatedObjects 0 C`!
  have hEdgeEq {a b : (truncatedObjects 0 C : SSet.{u}) _⦋0⦌}
      (u : (Δ[1] : SSet.{u}) ⟶ (truncatedObjects 0 C : SSet.{u}))
      (e : Edge a b) (hu : u ≫ (truncatedObjects 0 C).ι =
        SSet.yonedaEquiv.symm (e.map (truncatedObjects 0 C).ι).edge) :
      SSet.yonedaEquiv (u ≫ η) = ComposableArrows.mk₁ (homMk e) := by
    have he : SSet.yonedaEquiv u = e.edge := by
      apply (ConcreteCategory.mono_iff_injective_of_preservesPullback
        ((truncatedObjects 0 C).ι.app (op ⦋1⦌))).1 inferInstance
      rw [← SSet.yonedaEquiv_comp, hu, Equiv.apply_symm_apply]; rfl
    rw [SSet.yonedaEquiv_comp, he]
    have hMkEq : ∀ (a' b' : (truncatedObjects 0 C : SSet.{u}) _⦋0⦌) (p : Edge a' b'),
        ComposableArrows.mk₁ (homMk (Edge.mk' p.edge)) = ComposableArrows.mk₁ (homMk p) := by
      rintro a' b' ⟨s, rfl, rfl⟩; rfl
    exact (nerveAdjunction_unit_edge e.edge).trans (hMkEq a b e)
  have hEqDiag : q₀ ≫ η = nerveConeDiagram cW := by
    refine eq_nerveConeDiagram cW (q₀ ≫ η) ?_ ?_ ?_
    · -- Cone point:
      apply SSet.yonedaEquiv.injective
      let ptN : (nerve (discreteObjectsCategory C)) _⦋0⦌ := nerveEquiv.symm cW.pt
      change SSet.yonedaEquiv ((simplicialJoinInl _ _ ≫ q₀) ≫ η) =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm ptN)
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      apply nerveEquiv.injective
      refine (nerveAdjunction_unit_vertex _).trans ?_
      change HomotopyCategory.mk _ = cW.pt
      refine congrArg HomotopyCategory.mk (Subtype.ext ?_)
      change (truncatedObjects 0 C).ι.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₀)) = K.obj
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hq₀ι, hApexEq, Equiv.apply_symm_apply]
    · -- Restriction to `nerve FaceCospan` via `nerve_hom_ext_mk₁`:
      apply nerve_hom_ext_mk₁
      intro i j f
      rcases i with ⟨i⟩; rcases j with ⟨j⟩; rcases f with ⟨f⟩
      change WidePullbackShape.Hom i j at f
      cases f with
      | id =>
        let edgeM : (nerve SimplicialObjectRestriction.FaceCospan.{u}) _⦋1⦌ :=
          ComposableArrows.mk₁ (𝟙 (AsSmall.up.obj i))
        have hApp1 : (simplicialJoinInr (Δ[0] : SSet.{u})
            (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫ q₀ ≫ η).app (op ⦋1⦌) edgeM =
            SSet.yonedaEquiv (SSet.yonedaEquiv.symm edgeM ≫ simplicialJoinInr _ _ ≫ q₀ ≫ η) := by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        change (simplicialJoinInr _ _ ≫ q₀ ≫ η).app (op ⦋1⦌) edgeM = _
        rw [hApp1]
        let vi : (nerve SimplicialObjectRestriction.FaceCospan.{u}) _⦋0⦌ :=
          nerveEquiv.symm (AsSmall.up.obj i)
        have h1 : SSet.yonedaEquiv.symm edgeM = SSet.const vi := by
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
          apply ComposableArrows.ext₁ <;> rfl
        have hIdObj : (simplicialJoinInr _ _ ≫ q₀).app (op ⦋0⦌) vi =
            match i with
            | none => discreteObj hC
            | some WalkingPair.left => discreteObj hB
            | some WalkingPair.right => discreteObj ht := by
          apply Subtype.ext
          change (simplicialJoinInr _ _ ≫ q₀ ≫ (truncatedObjects 0 C).ι).app (op ⦋0⦌) vi = _
          rw [hq₀ι]
          have hV : (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) vi =
              SSet.yonedaEquiv (SSet.yonedaEquiv.symm vi ≫ simplicialJoinInr _ _ ≫ q) := by
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rw [hV]
          change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (nerveEquiv.symm (AsSmall.up.obj i) :
              (nerve SimplicialObjectRestriction.FaceCospan.{u}) _⦋0⦌) ≫
              simplicialJoinInr _ _ ≫ faceSquareShapeIso.hom ≫ uncurry K.square) = _
          rw [faceSquareShapeIso_hom_vertex_assoc i]
          cases i with
          | none => simp only [faceCospanPoint, hUn_11, Equiv.apply_symm_apply, discreteObj]
          | some k =>
            cases k
            · simp only [faceCospanPoint, hUn_10, Equiv.apply_symm_apply, discreteObj]
            · simp only [faceCospanPoint, hUn_01, Equiv.apply_symm_apply, discreteObj]
        rw [h1, ← Category.assoc (simplicialJoinInr _ _) q₀ η,
          ← Category.assoc (SSet.const _) (simplicialJoinInr _ _ ≫ q₀) η,
          SSet.const_comp, hIdObj, SSet.const_comp]
        have hConstId : ∀ z : (nerve (discreteObjectsCategory C)) _⦋0⦌,
            SSet.yonedaEquiv (SSet.const z : (Δ[1] : SSet.{u}) ⟶ nerve (discreteObjectsCategory C)) =
              (nerve (discreteObjectsCategory C)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z :=
          fun _ ↦ rfl
        rw [hConstId]
        have hIdArrow (z : (truncatedObjects 0 C) _⦋0⦌) :
            (nerve (discreteObjectsCategory C)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
              (η.app (op ⦋0⦌) z) =
              ComposableArrows.mk₁ (𝟙 (HomotopyCategory.mk z : discreteObjectsCategory C)) := by
          have hU : η.app (op ⦋0⦌) z =
              nerveEquiv.symm (HomotopyCategory.mk z : discreteObjectsCategory C) :=
            nerveEquiv.injective
              ((nerveAdjunction_unit_vertex z).trans (Equiv.apply_symm_apply _ _).symm)
          rw [hU]
          exact ComposableArrows.ext₁ rfl rfl rfl
        cases i with
        | none =>
          exact (hIdArrow (discreteObj hC)).trans
            ((nerveMap_app_mk₁ (eCospan.functor ⋙ Limits.cospan (homMk (discreteEdgeOf β.edge hB hC))
              (homMk (discreteEdgeOf C'.point ht hC))) (𝟙 (AsSmall.up.obj WalkingCospan.one))).trans
              (by rw [CategoryTheory.Functor.map_id]; rfl)).symm
        | some k =>
          cases k
          · exact (hIdArrow (discreteObj hB)).trans
              ((nerveMap_app_mk₁ (eCospan.functor ⋙ Limits.cospan (homMk (discreteEdgeOf β.edge hB hC))
                (homMk (discreteEdgeOf C'.point ht hC)))
                (𝟙 (AsSmall.up.obj WalkingCospan.left))).trans
                (by rw [CategoryTheory.Functor.map_id]; rfl)).symm
          · exact (hIdArrow (discreteObj ht)).trans
              ((nerveMap_app_mk₁ (eCospan.functor ⋙ Limits.cospan (homMk (discreteEdgeOf β.edge hB hC))
                (homMk (discreteEdgeOf C'.point ht hC)))
                (𝟙 (AsSmall.up.obj WalkingCospan.right))).trans
                (by rw [CategoryTheory.Functor.map_id]; rfl)).symm
      | term k =>
        cases k
        · -- `inl : left ⟶ one` maps to `β.edge`:
          let edgeM : (nerve SimplicialObjectRestriction.FaceCospan.{u}) _⦋1⦌ :=
            ComposableArrows.mk₁ (AsSmall.up.map WalkingCospan.Hom.inl)
          have hApp1 : (simplicialJoinInr (Δ[0] : SSet.{u})
              (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫ q₀ ≫ η).app (op ⦋1⦌) edgeM =
              SSet.yonedaEquiv (SSet.yonedaEquiv.symm edgeM ≫ simplicialJoinInr _ _ ≫ q₀ ≫ η) := by
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          change (simplicialJoinInr _ _ ≫ q₀ ≫ η).app (op ⦋1⦌) edgeM = _
          rw [hApp1, ← Category.assoc, ← Category.assoc]
          refine (hEdgeEq _ (discreteEdgeOf β.edge hB hC) ?_).trans
            (nerveMap_app_mk₁ (eCospan.functor ⋙ Limits.cospan (homMk (discreteEdgeOf β.edge hB hC))
              (homMk (discreteEdgeOf C'.point ht hC))) (AsSmall.up.map WalkingCospan.Hom.inl)).symm
          rw [Category.assoc, Category.assoc, hq₀ι, discreteEdgeOf_map_ι]
          have hMap : SSet.yonedaEquiv.symm edgeM ≫
              simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
              faceSquareShapeIso.hom =
              lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
            apply (cancel_mono squareIsoNerve.{u}.hom).1
            dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
            rw [Iso.prod_hom, Iso.refl_hom]; simp only [Category.assoc]
            rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality]; simp only [Category.assoc]
            rw [simplicialJoinInr_horn22LeftConeIsoSquare]
            dsimp only [nerveFaceCospanIsoHorn, Iso.trans_hom, Iso.symm_hom]
            rw [Category.assoc, Iso.inv_hom_id_assoc]
            apply nerve_poset_hom_ext; intro x
            generalize hx : stdSimplex.obj₀Equiv x = m
            have hx' : x = stdSimplex.obj₀Equiv.symm m := by rw [← hx, Equiv.symm_apply_apply]
            subst hx'; fin_cases m <;> rfl
          dsimp only [q]
          calc
            (SSet.yonedaEquiv.symm edgeM ≫ simplicialJoinInr _ _) ≫
                faceSquareShapeIso.hom ≫ uncurry K.square
              = (SSet.yonedaEquiv.symm edgeM ≫ simplicialJoinInr _ _ ≫
                  faceSquareShapeIso.hom) ≫ uncurry K.square := by simp only [Category.assoc]
            _ = SSet.yonedaEquiv.symm β.edge.edge := by rw [hMap, hBot]
        · -- `inr : right ⟶ one` maps to `C'.point`:
          let edgeM : (nerve SimplicialObjectRestriction.FaceCospan.{u}) _⦋1⦌ :=
            ComposableArrows.mk₁ (AsSmall.up.map WalkingCospan.Hom.inr)
          have hApp1 : (simplicialJoinInr (Δ[0] : SSet.{u})
              (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫ q₀ ≫ η).app (op ⦋1⦌) edgeM =
              SSet.yonedaEquiv (SSet.yonedaEquiv.symm edgeM ≫ simplicialJoinInr _ _ ≫ q₀ ≫ η) := by
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          change (simplicialJoinInr _ _ ≫ q₀ ≫ η).app (op ⦋1⦌) edgeM = _
          rw [hApp1, ← Category.assoc, ← Category.assoc]
          refine (hEdgeEq _ (discreteEdgeOf C'.point ht hC) ?_).trans
            (nerveMap_app_mk₁ (eCospan.functor ⋙ Limits.cospan (homMk (discreteEdgeOf β.edge hB hC))
              (homMk (discreteEdgeOf C'.point ht hC))) (AsSmall.up.map WalkingCospan.Hom.inr)).symm
          rw [Category.assoc, Category.assoc, hq₀ι, discreteEdgeOf_map_ι]
          have hMap : SSet.yonedaEquiv.symm edgeM ≫
              simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
              faceSquareShapeIso.hom =
              lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
            apply (cancel_mono squareIsoNerve.{u}.hom).1
            dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
            rw [Iso.prod_hom, Iso.refl_hom]; simp only [Category.assoc]
            rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality]; simp only [Category.assoc]
            rw [simplicialJoinInr_horn22LeftConeIsoSquare]
            dsimp only [nerveFaceCospanIsoHorn, Iso.trans_hom, Iso.symm_hom]
            rw [Category.assoc, Iso.inv_hom_id_assoc]
            apply nerve_poset_hom_ext; intro x
            generalize hx : stdSimplex.obj₀Equiv x = m
            have hx' : x = stdSimplex.obj₀Equiv.symm m := by rw [← hx, Equiv.symm_apply_apply]
            subst hx'; fin_cases m <;> rfl
          dsimp only [q]
          calc
            (SSet.yonedaEquiv.symm edgeM ≫ simplicialJoinInr _ _) ≫
                faceSquareShapeIso.hom ≫ uncurry K.square
              = (SSet.yonedaEquiv.symm edgeM ≫ simplicialJoinInr _ _ ≫
                  faceSquareShapeIso.hom) ≫ uncurry K.square := by simp only [Category.assoc]
            _ = SSet.yonedaEquiv.symm C'.point.edge := by rw [hMap, hRight]
    · -- Cone legs:
      intro i
      rcases i with ⟨i⟩
      cases i with
      | none =>
        rw [← Category.assoc]
        refine (hEdgeEq _ (discreteEdgeOf dEdge hK hC) ?_).trans ?_
        · rw [Category.assoc, hq₀ι, discreteEdgeOf_map_ι]
          change (ordinaryNerveConeLeg (AsSmall.up.obj WalkingCospan.one) ≫ faceSquareShapeIso.hom) ≫
            uncurry K.square = _
          rw [faceSquareShapeIso_hom_leg WalkingCospan.one]
          exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
        · refine congrArg ComposableArrows.mk₁ ?_
          apply ff.map_injective
          change (mapHomotopyCategory (truncatedObjects 0 C).ι).map (homMk (discreteEdgeOf dEdge hK hC)) =
            (mapHomotopyCategory (truncatedObjects 0 C).ι).map
              (homMk (discreteEdgeOf K.inclusion hK hB) ≫ homMk (discreteEdgeOf β.edge hB hC))
          rw [Functor.map_comp, mapHomotopyCategory_ι_homMk_discreteEdgeOf,
            mapHomotopyCategory_ι_homMk_discreteEdgeOf, mapHomotopyCategory_ι_homMk_discreteEdgeOf]
          exact (HomotopyCategory.homMk_comp_homMk hComp1).symm
      | some k =>
        cases k
        · rw [← Category.assoc]
          refine (hEdgeEq _ (discreteEdgeOf K.inclusion hK hB) ?_).trans rfl
          rw [Category.assoc, hq₀ι, discreteEdgeOf_map_ι]
          change (ordinaryNerveConeLeg (AsSmall.up.obj WalkingCospan.left) ≫ faceSquareShapeIso.hom) ≫
            uncurry K.square = _
          rw [faceSquareShapeIso_hom_leg WalkingCospan.left, hLeft]
          rfl
        · rw [← Category.assoc]
          refine (hEdgeEq _ (discreteEdgeOf K.toTerminal hK ht) ?_).trans rfl
          rw [Category.assoc, hq₀ι, discreteEdgeOf_map_ι]
          change (ordinaryNerveConeLeg (AsSmall.up.obj WalkingCospan.right) ≫ faceSquareShapeIso.hom) ≫
            uncurry K.square = _
          rw [faceSquareShapeIso_hom_leg WalkingCospan.right, hTop]
          rfl
  rw [hEqDiag, isLimitDiagram_nerveConeDiagram_pullbackCone_iff] at hqNLim
  exact ⟨⟨hCommDisc⟩, hqNLim⟩

private theorem exists_edge_of_homMk {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌}
    (f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    ∃ e : Edge a b, homMk e = f := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom f
  exact ⟨e, he⟩

/-- Unique factorization of a zero-composite pointed morphism through a `KernelSquare` between
`0`-truncated objects over a final object. -/
theorem existsUnique_factor_kernelSquare_of_isTruncatedObject {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} (htFin : IsFinal C t)
    {A B C' : PointedVertex C t}
    (α : PointedMorphism A B) (β : PointedMorphism B C')
    (hA : IsTruncatedObject 0 A.obj) (hB : IsTruncatedObject 0 B.obj) (hC : IsTruncatedObject 0 C'.obj)
    (K : KernelSquare β)
    (hZero : homMk α.edge ≫ homMk β.edge =
      ((SimplicialMap.isHFinal_iff_isFinal _).2 htFin).isTerminal_homotopyCategory.some.from _ ≫
        homMk C'.point) :
    (∃ αBar : Edge A.obj K.obj, homMk αBar ≫ homMk K.inclusion = homMk α.edge) ∧
    (∀ (α₁ α₂ : Edge A.obj K.obj),
      homMk α₁ ≫ homMk K.inclusion = homMk α.edge →
      homMk α₂ ≫ homMk K.inclusion = homMk α.edge →
      homMk α₁ = homMk α₂) := by
  let : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have ht : IsTruncatedObject 0 t := isTruncatedObject_zero_of_isFinal htFin
  obtain ⟨hK, hPb⟩ := kernelSquare_isPullback_discreteObjectsCategory K ht hB hC
  obtain ⟨ff⟩ : Nonempty (mapHomotopyCategory (truncatedObjects 0 C).ι).FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 C)).ordinary
  let termC := ((SimplicialMap.isHFinal_iff_isFinal _).2 htFin).isTerminal_homotopyCategory.some
  let toT : HomotopyCategory.mk (discreteObj hA) ⟶ HomotopyCategory.mk (discreteObj ht) :=
    ff.preimage (termC.from (HomotopyCategory.mk A.obj))
  have hCommDisc : homMk (discreteEdgeOf α.edge hA hB) ≫ homMk (discreteEdgeOf β.edge hB hC) =
      toT ≫ homMk (discreteEdgeOf C'.point ht hC) := by
    apply ff.map_injective
    simp only [Functor.map_comp, mapHomotopyCategory_ι_homMk_discreteEdgeOf]
    have hToT : (mapHomotopyCategory (truncatedObjects 0 C).ι).map toT =
        termC.from (HomotopyCategory.mk A.obj) := ff.map_preimage _
    rw [hToT]
    exact hZero
  constructor
  · let uDisc : HomotopyCategory.mk (discreteObj hA) ⟶ HomotopyCategory.mk (discreteObj hK) :=
      hPb.lift (homMk (discreteEdgeOf α.edge hA hB)) toT hCommDisc
    let uC : HomotopyCategory.mk A.obj ⟶ HomotopyCategory.mk K.obj :=
      (mapHomotopyCategory (truncatedObjects 0 C).ι).map uDisc
    obtain ⟨αBar, hαBar⟩ := exists_edge_of_homMk uC
    refine ⟨αBar, ?_⟩
    rw [hαBar]
    have h1 : (mapHomotopyCategory (truncatedObjects 0 C).ι).map uDisc ≫
        (mapHomotopyCategory (truncatedObjects 0 C).ι).map (homMk (discreteEdgeOf K.inclusion hK hB)) =
        homMk α.edge := by
      rw [← Functor.map_comp, hPb.lift_fst, mapHomotopyCategory_ι_homMk_discreteEdgeOf]
    rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf] at h1
    exact h1
  · intro α₁ α₂ h₁ h₂
    have hEqDisc : homMk (discreteEdgeOf α₁ hA hK) = homMk (discreteEdgeOf α₂ hA hK) := by
      apply hPb.hom_ext
      · apply ff.map_injective
        simp only [Functor.map_comp, mapHomotopyCategory_ι_homMk_discreteEdgeOf]
        exact h₁.trans h₂.symm
      · apply ff.map_injective
        exact termC.hom_ext _ _
    have hEqC := congrArg (mapHomotopyCategory (truncatedObjects 0 C).ι).map hEqDisc
    rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf, mapHomotopyCategory_ι_homMk_discreteEdgeOf] at hEqC
    exact hEqC

/-- **Equivalence of exactness in an ∞-topos `E` and its ordinary topos of discrete objects
`Disc(E) = discreteObjectsCategory E`**: for `0`-truncated pointed objects over a final object `t`
in an ∞-topos `E`, `IsExactPointedPair α β` holds if and only if `IsExactPointedPairInDisc α β`. -/
theorem isExactPointedPair_iff_discreteObjectsCategory {E : SSet.{u + 1}} [E.Quasicategory]
    (hE : IsInfinityTopos.{u, u + 1} E)
    {t : E _⦋0⦌} (htFin : IsFinal E t)
    {A B C' : PointedVertex E t}
    (α : PointedMorphism A B) (β : PointedMorphism B C')
    (hA : IsTruncatedObject 0 A.obj) (hB : IsTruncatedObject 0 B.obj) (hC : IsTruncatedObject 0 C'.obj) :
    IsExactPointedPair α β ↔
      IsExactPointedPairInDisc α β (isTruncatedObject_zero_of_isFinal htFin) hA hB hC := by
  let : (truncatedObjects 0 E : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have ht : IsTruncatedObject 0 t := isTruncatedObject_zero_of_isFinal htFin
  obtain ⟨ff⟩ : Nonempty (mapHomotopyCategory (truncatedObjects 0 E).ι).FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 E)).ordinary
  constructor
  · rintro ⟨K, αBar, hFac, hEpi⟩
    obtain ⟨hK, hPb⟩ := kernelSquare_isPullback_discreteObjectsCategory K ht hB hC
    refine ⟨HomotopyCategory.mk (discreteObj hK),
      homMk (discreteEdgeOf K.inclusion hK hB),
      homMk (discreteEdgeOf K.toTerminal hK ht),
      homMk (discreteEdgeOf αBar hA hK), hPb, ?_, ?_⟩
    · apply ff.map_injective
      simp only [Functor.map_comp, mapHomotopyCategory_ι_homMk_discreteEdgeOf]
      exact hFac
    · rw [hE.effectiveEpi_homMk_iff_isEffectiveEpimorphism, discreteEdgeOf_map_ι]
      exact hEpi
  · rintro ⟨Kdisc, iK, pK, aBar, hPbDisc, hFacDisc, hEpiDisc⟩
    obtain ⟨q, hqBase, hqLim⟩ := hE.connectivityAmbient.exists_isLimitDiagram
      (Λ[2, 2] : SSet.{u + 1}) (cospanEdges β.edge C'.point)
    let K : KernelSquare β := kernelSquareOfLimitCone β q hqLim hqBase
    obtain ⟨hK, hPbK⟩ := kernelSquare_isPullback_discreteObjectsCategory K ht hB hC
    let e : Kdisc ≅ HomotopyCategory.mk (discreteObj hK) :=
      IsLimit.conePointUniqueUpToIso hPbDisc.isLimit hPbK.isLimit
    have heFst : e.hom ≫ homMk (discreteEdgeOf K.inclusion hK hB) = iK :=
      IsLimit.conePointUniqueUpToIso_hom_comp hPbDisc.isLimit hPbK.isLimit WalkingCospan.left
    let uDisc : HomotopyCategory.mk (discreteObj hA) ⟶ HomotopyCategory.mk (discreteObj hK) :=
      aBar ≫ e.hom
    obtain ⟨αBarRaw, hαBarRaw⟩ := exists_edge_of_homMk uDisc
    let αBar : Edge A.obj K.obj := αBarRaw.map (truncatedObjects 0 E).ι
    refine ⟨K, αBar, ?_, ?_⟩
    · have h1 : (mapHomotopyCategory (truncatedObjects 0 E).ι).map
          (homMk αBarRaw ≫ homMk (discreteEdgeOf K.inclusion hK hB)) =
          homMk α.edge := by
        rw [hαBarRaw]; dsimp only [uDisc]
        rw [Category.assoc, heFst, hFacDisc, mapHomotopyCategory_ι_homMk_discreteEdgeOf]
      rw [Functor.map_comp, mapHomotopyCategory_map_homMk,
        mapHomotopyCategory_ι_homMk_discreteEdgeOf] at h1
      exact h1
    · have : EffectiveEpi aBar := hEpiDisc
      have hEpiComp : EffectiveEpi (aBar ≫ e.hom) :=
        ⟨⟨{
          desc := fun {W} φ h ↦
            e.inv ≫ EffectiveEpi.desc aBar φ (fun u v h' ↦ h u v (by simp [← Category.assoc, h']))
          fac := fun {W} φ h ↦ by simp [Category.assoc]
          uniq := fun {W} φ h m hm ↦ by
            rw [Iso.eq_inv_comp]
            exact EffectiveEpi.uniq aBar φ _ _ (by simp [← Category.assoc, hm])
        }⟩⟩
      exact (hE.effectiveEpi_homMk_iff_isEffectiveEpimorphism αBarRaw).1
        (hαBarRaw.symm ▸ hEpiComp)

end DiscreteToposBridge

/-! ### Section 2: General ∞-topos exactness (`isExact_of_edge_infinityTopos`) -/

section InfinityToposExactness

/-- Generalization of `SphereHomotopyGroupsInverseImage.lean`: any left-exact functor `F : Y ⟶ X`
between ∞-topoi that preserves effective epimorphisms (e.g. evaluation `evalAtVertex s spaces` or
a left-exact left adjoint `L : P(A) ⟶ X`) preserves `0`-truncation localization morphisms in
point slices. -/
theorem isLocalizationMorphism_zero_map_pointSliceMap_of_isLeftExact
    {Y X : SSet.{u + 1}} [Y.Quasicategory] [X.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X)
    {F : Y ⟶ X} (hF : IsLeftExact F)
    (hEpi : ∀ {a b : Y _⦋0⦌} (e : Edge a b), IsEffectiveEpimorphism e → IsEffectiveEpimorphism (e.map F))
    (x : Y _⦋0⦌)
    {a t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌}
    (τ : Edge a t)
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge)) :
    letI : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (τ.map (pointSliceMap F x)).edge) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  have hc : IsNConnective (connectivityDegreeOfInt ((1 : ℕ) : ℤ))
      (τ.map (simplicialOvercategoryProjection _)) :=
    hY.isNConnective_map_of_isLocalizationMorphism_zero τ hτ
  rw [connectivityDegreeOfInt_natCast] at hc
  have hc' := hY.connectivityAmbient.isNConnective_map_of_isLeftExact hX.connectivityAmbient hF
    (fun _ _ _ he ↦ hEpi _ he) 1 hc
  have hedge : ((τ.map (pointSliceMap F x)).map (simplicialOvercategoryProjection _)).edge =
      ((τ.map (simplicialOvercategoryProjection _)).map F).edge :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (pointSliceMap_projection F x) (op ⦋1⦌)) τ.edge
  have ht : IsTruncatedObject 0 ((pointSliceMap F x).app (op ⦋0⦌) t) := by
    have ht0 := ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).1
    rw [← overcategoryVertex_overVertexEdgeStruct x t,
      ← isTruncatedMorphism_iff_isTruncatedObject_overcategory] at ht0
    rw [← overcategoryVertex_overVertexEdgeStruct x t, pointSliceMap_overcategoryVertex,
      ← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
    refine hF.isTruncatedMorphism_map (fun K hK p ↦ ?_) 0 _ ht0
    have := hK
    obtain ⟨q, rfl, hq⟩ := hY.connectivityAmbient.exists_isLimitDiagram K p
    exact ⟨(simplicialOvercategoryVertexEquiv _).symm ⟨q, rfl⟩,
      (isInfinityLimit_iff_isLimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩
  refine hX.connectivityAmbient.isLocalizationMorphism_overcategory _ (n := 0) ?_ ht
  change IsNConnective (connectivityDegreeOfInt ((1 : ℕ) : ℤ)) _
  rw [connectivityDegreeOfInt_natCast]
  exact (isNConnective_iff_of_edge_eq hedge _).2 hc'

private theorem isTruncatedObject_zero_map_pointSliceMap
    {Y X : SSet.{u + 1}} [Y.Quasicategory] [X.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {F : Y ⟶ X} (hF : IsLeftExact F)
    (x : Y _⦋0⦌) {v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌}
    (hv : letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      IsTruncatedObject 0 v) :
    letI : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    IsTruncatedObject 0 ((pointSliceMap F x).app (op ⦋0⦌) v) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  rw [← overcategoryVertex_overVertexEdgeStruct x v,
    ← isTruncatedMorphism_iff_isTruncatedObject_overcategory] at hv
  rw [← overcategoryVertex_overVertexEdgeStruct x v, pointSliceMap_overcategoryVertex,
    ← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
  refine hF.isTruncatedMorphism_map (fun K hK p ↦ ?_) 0 _ hv
  have := hK
  obtain ⟨q, rfl, hq⟩ := hY.connectivityAmbient.exists_isLimitDiagram K p
  exact ⟨(simplicialOvercategoryVertexEquiv _).symm ⟨q, rfl⟩,
    (isInfinityLimit_iff_isLimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩

/-- If a pointed pair `(α, β)` of `0`-truncated objects over a final object is exact, then the
unique factorization of `α` through ANY `KernelSquare β` is an effective epimorphism. -/
private theorem isEffectiveEpimorphism_of_kernelSquare_exact {E : SSet.{u}} [E.Quasicategory]
    {t : E _⦋0⦌} (htFin : IsFinal E t)
    {U V W : PointedVertex E t}
    (α : PointedMorphism U V) (β : PointedMorphism V W)
    (hU : IsTruncatedObject 0 U.obj) (hV : IsTruncatedObject 0 V.obj) (hW : IsTruncatedObject 0 W.obj)
    (K : KernelSquare β) (αBar : Edge U.obj K.obj)
    (hFac : homMk αBar ≫ homMk K.inclusion = homMk α.edge)
    (hExact : IsExactPointedPair α β) :
    IsEffectiveEpimorphism αBar := by
  let : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have ht0 := isTruncatedObject_zero_of_isFinal htFin
  obtain ⟨K', αBar', hFac', hEpi'⟩ := hExact
  obtain ⟨hK0, hPbK⟩ := kernelSquare_isPullback_discreteObjectsCategory K ht0 hV hW
  obtain ⟨hK'0, hPbK'⟩ := kernelSquare_isPullback_discreteObjectsCategory K' ht0 hV hW
  obtain ⟨ff⟩ : Nonempty (mapHomotopyCategory (truncatedObjects 0 E).ι).FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 E)).ordinary
  let eDisc : HomotopyCategory.mk (discreteObj hK'0) ≅ HomotopyCategory.mk (discreteObj hK0) :=
    IsLimit.conePointUniqueUpToIso hPbK'.isLimit hPbK.isLimit
  have heFst : eDisc.hom ≫ homMk (discreteEdgeOf K.inclusion hK0 hV) =
      homMk (discreteEdgeOf K'.inclusion hK'0 hV) :=
    IsLimit.conePointUniqueUpToIso_hom_comp hPbK'.isLimit hPbK.isLimit WalkingCospan.left
  let e : HomotopyCategory.mk K'.obj ≅ HomotopyCategory.mk K.obj :=
    (mapHomotopyCategory (truncatedObjects 0 E).ι).mapIso eDisc
  have hEqDisc : homMk (discreteEdgeOf αBar' hU hK'0) ≫ eDisc.hom =
      homMk (discreteEdgeOf αBar hU hK0) := by
    apply hPbK.hom_ext
    · rw [Category.assoc, heFst]
      apply ff.map_injective
      simp only [Functor.map_comp, mapHomotopyCategory_ι_homMk_discreteEdgeOf]
      exact hFac'.trans hFac.symm
    · apply ff.map_injective
      exact ((SimplicialMap.isHFinal_iff_isFinal _).2 htFin).isTerminal_homotopyCategory.some.hom_ext _ _
  have hC := congrArg (mapHomotopyCategory (truncatedObjects 0 E).ι).map hEqDisc
  simp only [Functor.map_comp, mapHomotopyCategory_ι_homMk_discreteEdgeOf] at hC
  exact (isEffectiveEpimorphism_iff_of_iso_square αBar' αBar (Iso.refl _) e
    (by simp only [Iso.refl_hom, Category.id_comp]; exact hC)).1 hEpi'

/-- Abstract left-exact functor step for `isExactPointedPair_pointSlice_printedPresheaves_of_pointwise`:
mapping a kernel factorization in a point slice of `P` along a left-exact functor `ev : P ⟶ Q`
to an exact pointed pair in `Q_{/ev(x)}` yields an effective epimorphism in `Q`. -/
private theorem isEffectiveEpimorphism_map_of_exact_pointSlice
    {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
    (hP : IsInfinityTopos.{u, u + 1} P) (hQ : IsInfinityTopos.{u, u + 1} Q)
    (ev : P ⟶ Q) (hEvLE : IsLeftExact ev) (x : P _⦋0⦌)
    [(simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ P)).Quasicategory]
    {U V W : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ P))
      (overcategoryVertex (Edge.id x))}
    (α : PointedMorphism U V) (β : PointedMorphism V W)
    (hU : IsTruncatedObject 0 U.obj) (hV : IsTruncatedObject 0 V.obj) (hW : IsTruncatedObject 0 W.obj)
    (K : KernelSquare β) (αBar : Edge U.obj K.obj)
    (hFac : homMk αBar ≫ homMk K.inclusion = homMk α.edge)
    (hPt : IsExactPointedPair (α.map (pointSliceMap ev x)) (β.map (pointSliceMap ev x))) :
    IsEffectiveEpimorphism
      ((αBar.map (simplicialOvercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ P))).map ev) := by
  let Ψ := pointSliceMap ev x
  let : (simplicialOvercategory (SSet.const (ev.app (op ⦋0⦌) x) :
    (Δ[0] : SSet.{u + 1}) ⟶ Q)).Quasicategory := quasicategory_simplicialOvercategory _
  have hEdgeEq : ((αBar.map (simplicialOvercategoryProjection _)).map ev).edge =
      ((αBar.map Ψ).map (simplicialOvercategoryProjection _)).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pointSliceMap_projection ev x) (op ⦋1⦌))
      αBar.edge).symm
  have hHom : AreHomotopic
      (SSet.yonedaEquiv.symm ((αBar.map (simplicialOvercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ P))).map ev).edge)
      (SSet.yonedaEquiv.symm ((αBar.map Ψ).map (simplicialOvercategoryProjection
        (SSet.const (ev.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u + 1}) ⟶ Q))).edge) := by
    rw [hEdgeEq]; exact AreHomotopic.refl _
  rw [isEffectiveEpimorphism_iff_of_areHomotopic hHom,
    ← isEffectiveEpimorphism_iff_map_sliceProjection (SSet.const (ev.app (op ⦋0⦌) x))
      hQ.connectivityAmbient.exists_isInfinityColimit]
  have hΨPb : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ P),
      IsLimitDiagram c → IsLimitDiagram (c ≫ Ψ) := fun c hc ↦
    isLimitDiagram_comp_pointSliceMap ev x hc fun r hr ↦
      hEvLE.isLimitDiagram_postcomp (finite_simplicialJoin (Λ[2, 2] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) hr
  have htFin : IsFinal (simplicialOvercategory (SSet.const (ev.app (op ⦋0⦌) x) :
      (Δ[0] : SSet.{u + 1}) ⟶ Q)) (Ψ.app (op ⦋0⦌) (overcategoryVertex (Edge.id x))) := by
    rw [pointSliceMap_id]; exact isFinal_overcategoryVertex_id _
  have hFacΨ : homMk (αBar.map Ψ) ≫ homMk (K.map hΨPb).inclusion = homMk (α.map Ψ).edge := by
    have h1 := congrArg (mapHomotopyCategory Ψ).map hFac
    rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk] at h1
    exact h1
  exact isEffectiveEpimorphism_of_kernelSquare_exact htFin (α.map Ψ) (β.map Ψ)
    (isTruncatedObject_zero_map_pointSliceMap hP hEvLE x hU)
    (isTruncatedObject_zero_map_pointSliceMap hP hEvLE x hV)
    (isTruncatedObject_zero_map_pointSliceMap hP hEvLE x hW)
    (K.map hΨPb) (αBar.map Ψ) hFacΨ hPt

/-- Pointwise exactness criterion in a point slice of `printedPresheaves A` for `0`-truncated
pointed objects over `id_x`. -/
private theorem isExactPointedPair_pointSlice_printedPresheaves_of_pointwise
    {A : SSet.{u}} [A.Quasicategory]
    (x : (printedPresheaves A) _⦋0⦌)
    [(simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves A)).Quasicategory]
    {U V W : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves A))
      (overcategoryVertex (Edge.id x))}
    (α : PointedMorphism U V) (β : PointedMorphism V W)
    (hU : IsTruncatedObject 0 U.obj) (hV : IsTruncatedObject 0 V.obj) (hW : IsTruncatedObject 0 W.obj)
    (hZero : homMk α.edge ≫ homMk β.edge =
      ((SimplicialMap.isHFinal_iff_isFinal _).2
        (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some.from _ ≫
      homMk W.point)
    (hPt : ∀ s : ((SSet.uliftFunctor.{u + 1, u}).obj A.op) _⦋0⦌,
      IsExactPointedPair
        (α.map (pointSliceMap (evalAtVertex s spaces.{u}) x))
        (β.map (pointSliceMap (evalAtVertex s spaces.{u}) x))) :
    IsExactPointedPair α β := by
  have hP : IsInfinityTopos.{u, u + 1} (printedPresheaves A) :=
    isInfinityTopos_of_iso_presheaves (Iso.refl (printedPresheaves A))
  have hPx : IsInfinityTopos.{u, u + 1}
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves A)) :=
    isInfinityTopos_simplicialOvercategory hP x
  obtain ⟨q, hqBase, hqLim⟩ := hPx.connectivityAmbient.exists_isLimitDiagram
    (Λ[2, 2] : SSet.{u + 1}) (cospanEdges β.edge W.point)
  obtain ⟨K⟩ : Nonempty (KernelSquare β) := ⟨kernelSquareOfLimitCone β q hqLim hqBase⟩
  obtain ⟨⟨αBar, hFac⟩, -⟩ := existsUnique_factor_kernelSquare_of_isTruncatedObject
    (isFinal_overcategoryVertex_id x) α β hU hV hW K hZero
  refine ⟨K, αBar, hFac, ?_⟩
  rw [isEffectiveEpimorphism_iff_map_sliceProjection (SSet.const x)
    hP.connectivityAmbient.exists_isInfinityColimit]
  exact (isEffectiveEpimorphism_functorSpaces_iff
    (S := (SSet.uliftFunctor.{u + 1, u}).obj A.op)
    (αBar.map (simplicialOvercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves A)))).2 fun s ↦
    isEffectiveEpimorphism_map_of_exact_pointSlice hP isInfinityTopos_spaces.{u}
      (evalAtVertex s spaces.{u}) (isLeftExact_evalAtVertex_spaces _ s) x α β hU hV hW K αBar hFac
      (hPt s)

/-- **Exactness of `RelativeHomotopySeq f` in `printedPresheaves A`** for any small ∞-category `A`
and any morphism `f : Edge x y` in `printedPresheaves A`. -/
theorem isExact_of_edge_printedPresheaves {A : SSet.{u}} [A.Quasicategory]
    {x y : (printedPresheaves A) _⦋0⦌} {f : Edge x y}
    (S : RelativeHomotopySeq f) :
    (∀ n : ℕ, IsExactPointedPair (S.iMap n) (S.jMap n)) ∧
    (∀ n : ℕ, IsExactPointedPair (S.δMap n) (S.iMap n)) ∧
    (∀ n : ℕ, IsExactPointedPair (S.jMap (n + 1)) (S.δMap n)) := by
  let P := printedPresheaves A
  have hP : IsInfinityTopos.{u, u + 1} P := isInfinityTopos_of_iso_presheaves (Iso.refl P)
  have hPt (s : ((SSet.uliftFunctor.{u + 1, u}).obj A.op) _⦋0⦌) :
      (∀ n, IsExactPointedPair ((S.iMap n).map (pointSliceMap (evalAtVertex s spaces.{u}) x))
        ((S.jMap n).map (pointSliceMap (evalAtVertex s spaces.{u}) x))) ∧
      (∀ n, IsExactPointedPair ((S.δMap n).map (pointSliceMap (evalAtVertex s spaces.{u}) x))
        ((S.iMap n).map (pointSliceMap (evalAtVertex s spaces.{u}) x))) ∧
      (∀ n, IsExactPointedPair ((S.jMap (n + 1)).map (pointSliceMap (evalAtVertex s spaces.{u}) x))
        ((S.δMap n).map (pointSliceMap (evalAtVertex s spaces.{u}) x))) := by
    let ev := evalAtVertex s spaces.{u}
    have hLim : ∀ {K : SSet.{u + 1}} [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ P),
        IsLimitDiagram q → IsLimitDiagram (q ≫ ev) := fun q hq ↦
      (isLimitDiagram_functorSpaces_iff q).1 hq s
    have hTrunc : ∀ {a t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ P)) _⦋0⦌}
        (τ : Edge a t),
        IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge) →
        IsLocalizationMorphism (truncatedObjectProperty 0 _)
          (SSet.yonedaEquiv.symm (τ.map (pointSliceMap ev x)).edge) := fun τ hτ ↦
      isLocalizationMorphism_zero_map_pointSliceMap_of_isLeftExact hP isInfinityTopos_spaces.{u}
        (isLeftExact_evalAtVertex_spaces _ s)
        (fun e he ↦ IsEffectiveEpimorphism.map_evalAtVertex he s) x τ hτ
    exact (S.exactness_map_iff_pointSliceMap ev hLim hTrunc).1
      (isExact_of_edge_spaces (S.map ev hLim hTrunc))
  have hCone {K : SSet.{u + 1}} [K.Finite] (π : K ⟶ (Δ[1] : SSet.{u + 1})) :
      Nonempty (EdgeLimitCone f π) := by
    obtain ⟨q, hq, hlim⟩ := hP.connectivityAmbient.exists_isLimitDiagram K (edgeDiagram f π)
    exact ⟨⟨q, hq, hlim⟩⟩
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves A)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · exact isExactPointedPair_pointSlice_printedPresheaves_of_pointwise x (S.iMap n) (S.jMap n)
      (S.isTruncatedObject_rel n) (S.isTruncatedObject_dom n) (S.isTruncatedObject_pull n)
      (S.iMap_comp_jMap_eq_terminal (hCone _) n) (fun s ↦ (hPt s).1 n)
  · let : (Lower.{u + 1} n).Finite := finite_lower n
    exact isExactPointedPair_pointSlice_printedPresheaves_of_pointwise x (S.δMap n) (S.iMap n)
      (S.isTruncatedObject_pull (n + 1)) (S.isTruncatedObject_rel n) (S.isTruncatedObject_dom n)
      (S.δMap_comp_iMap_eq_terminal n (hCone _)) (fun s ↦ (hPt s).2.1 n)
  · let : (Upper.{u + 1} n).Finite := finite_upper n
    exact isExactPointedPair_pointSlice_printedPresheaves_of_pointwise x (S.jMap (n + 1)) (S.δMap n)
      (S.isTruncatedObject_dom (n + 1)) (S.isTruncatedObject_pull (n + 1)) (S.isTruncatedObject_rel n)
      (S.jMap_comp_δMap_eq_terminal n (hCone _)) (fun s ↦ (hPt s).2.2 n)

private def pointSliceIsoOfIso {C D : SSet.{u}} (e : C ≅ D) (x : C _⦋0⦌) :
    simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≅
    simplicialOvercategory (SSet.const (e.hom.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D) :=
  { hom := pointSliceMap e.hom x
    inv := pointSliceMap e.inv (e.hom.app (op ⦋0⦌) x) ≫
      eqToHom (congrArg (fun z ↦ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C))
        (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x))
    hom_inv_id := by
      apply (simplicialOvercategoryHomEquiv _ _).injective; apply Subtype.ext
      have h : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
      have hEq : ∀ {a b : C _⦋0⦌} (hab : a = b) (T : SSet.{u})
          (w : T ⟶ simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)),
          (simplicialOvercategoryHomEquiv (SSet.const b) T
            (w ≫ eqToHom (congrArg (fun z ↦ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) hab))).val =
            (simplicialOvercategoryHomEquiv (SSet.const a) T w).val := by
        rintro a _ rfl T w; simp
      rw [← Category.assoc, hEq h, pointSliceMap, pointSliceMap,
        simplicialOvercategoryHomEquiv_change, ← Category.id_comp (simplicialOvercategoryChange _ _ _ _),
        simplicialOvercategoryHomEquiv_change]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
        e.hom_inv_id, Category.comp_id]
    inv_hom_id := by
      apply (simplicialOvercategoryHomEquiv _ _).injective; apply Subtype.ext
      have h : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
      have hEq : ∀ {a b : C _⦋0⦌} (hab : a = b) (T : SSet.{u})
          (w : T ⟶ simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)),
          (simplicialOvercategoryHomEquiv (SSet.const (e.hom.app (op ⦋0⦌) b)) T
            (w ≫ eqToHom (congrArg (fun z ↦ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) hab) ≫
              pointSliceMap e.hom b)).val =
            (simplicialOvercategoryHomEquiv (SSet.const a) T w).val ≫ e.hom := by
        rintro a _ rfl T w
        simp only [eqToHom_refl, Category.id_comp, pointSliceMap, simplicialOvercategoryHomEquiv_change,
          ← prod_id, CategoryTheory.Functor.map_id]
      rw [Category.assoc, hEq h, pointSliceMap, ← Category.id_comp (simplicialOvercategoryChange _ _ _ _),
        simplicialOvercategoryHomEquiv_change]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
        e.inv_hom_id, Category.comp_id] }

/-- **Exactness of `RelativeHomotopySeq f` in `PresheafAmbient.presheaves.{u, u + 1} A`**. -/
theorem isExact_of_edge_presheafAmbient {A : SSet.{u}} [A.Quasicategory]
    {x y : (PresheafAmbient.presheaves.{u, u + 1} A) _⦋0⦌} {f : Edge x y}
    (S : RelativeHomotopySeq f) :
    (∀ n : ℕ, IsExactPointedPair (S.iMap n) (S.jMap n)) ∧
    (∀ n : ℕ, IsExactPointedPair (S.δMap n) (S.iMap n)) ∧
    (∀ n : ℕ, IsExactPointedPair (S.jMap (n + 1)) (S.δMap n)) := by
  let e : PresheafAmbient.presheaves.{u, u + 1} A ≅ printedPresheaves A :=
    uliftFunctorSelfIso.{u + 1} (printedPresheaves A)
  let eSlice := pointSliceIsoOfIso e x
  have hSliceCat : categoricalEquivalences eSlice.hom := categoricalEquivalences.of_isIso eSlice.hom
  have hLim : ∀ {K : SSet.{u + 1}} [K.Finite]
      (q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ PresheafAmbient.presheaves.{u, u + 1} A),
      IsLimitDiagram q → IsLimitDiagram (q ≫ e.hom) := fun q hq ↦
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) q).2 hq
  have hTrunc : ∀ {a t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶
        PresheafAmbient.presheaves.{u, u + 1} A)) _⦋0⦌} (τ : Edge a t),
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge) →
      IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm (τ.map (pointSliceMap e.hom x)).edge) := fun τ hτ ↦
    isLocalizationMorphism_zero_map_of_categoricalEquivalences hSliceCat τ hτ
  have hEx := (S.exactness_map_iff_pointSliceMap e.hom hLim hTrunc).1
    (isExact_of_edge_printedPresheaves (S.map e.hom hLim hTrunc))
  let Sx := simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶
      PresheafAmbient.presheaves.{u, u + 1} A)
  let : Sx.Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (e.hom.app (op ⦋0⦌) x) :
      (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves A)).Quasicategory := quasicategory_simplicialOvercategory _
  let hRefl {t₀ : Sx _⦋0⦌}
      {U V W : PointedVertex Sx t₀} (α : PointedMorphism U V) (β : PointedMorphism V W)
      (h : IsExactPointedPair (α.map eSlice.hom) (β.map eSlice.hom)) :
      IsExactPointedPair α β := by
    have hBack := IsExactPointedPair.map_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso eSlice.inv) h
    have hComp (Z₁ Z₂ : PointedVertex Sx t₀) (m : PointedMorphism Z₁ Z₂) :
        (m.map eSlice.hom).map eSlice.inv = m.map (eSlice.hom ≫ eSlice.inv) := by
      cases Z₁; cases Z₂; cases m; rfl
    have hF (F₁ F₂ : Sx ⟶ Sx) (hF : F₁ = F₂) :
        IsExactPointedPair (α.map F₁) (β.map F₁) →
        IsExactPointedPair (α.map F₂) (β.map F₂) := by
      subst hF; exact id
    have hId := hF (eSlice.hom ≫ eSlice.inv) (𝟙 Sx) eSlice.hom_inv_id
      (by rw [← hComp U V α, ← hComp V W β]; exact hBack)
    have h1 : α.map (𝟙 Sx) = α := by cases U; cases V; cases α; rfl
    have h2 : β.map (𝟙 Sx) = β := by cases V; cases W; cases β; rfl
    rwa [h1, h2] at hId
  exact ⟨fun n ↦ hRefl _ _ (hEx.1 n), fun n ↦ hRefl _ _ (hEx.2.1 n), fun n ↦ hRefl _ _ (hEx.2.2 n)⟩

set_option maxHeartbeats 600000 in
/-- **Exactness of `RelativeHomotopySeq f` in ANY ∞-topos `X`** (HTT Remark 6.5.1.5, morphism case):
for any ∞-topos `X`, any morphism `f : Edge x y` in `X`, and any `S : RelativeHomotopySeq f`,
the sequence `S` is exact at all three positions in every degree `n : ℕ`. -/
theorem isExact_of_edge_infinityTopos {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} {f : Edge x y} (S : RelativeHomotopySeq f) :
    (∀ n : ℕ, IsExactPointedPair (S.iMap n) (S.jMap n)) ∧
    (∀ n : ℕ, IsExactPointedPair (S.δMap n) (S.iMap n)) ∧
    (∀ n : ℕ, IsExactPointedPair (S.jMap (n + 1)) (S.δMap n)) := by
  obtain ⟨A, _, L, G, hAdj, hG, hL, -⟩ := id hX
  let P := PresheafAmbient.presheaves.{u, u + 1} A
  have hP : IsInfinityTopos.{u, u + 1} P :=
    isInfinityTopos_of_iso_presheaves (uliftFunctorSelfIso.{u + 1} (printedPresheaves A)).symm
  -- Build a `RelativeHomotopySeq (f.map G)` in `P`, which is exact by `isExact_of_edge_presheafAmbient`.
  obtain ⟨SP⟩ := RelativeHomotopySeq.nonempty_of_isInfinityTopos hP (f.map G)
  have hSPExact := isExact_of_edge_presheafAmbient SP
  -- Push `SP` along the left-exact localization `L : P ⟶ X`!
  have hPLim : AdmitsFiniteColimits P.op := IsInfinityTopos.admitsFiniteColimits_op hP
  have hLimL : ∀ {K : SSet.{u + 1}} [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ P),
      IsLimitDiagram q → IsLimitDiagram (q ≫ L) := fun q hq ↦
    (isLeftExact_iff_preservesFiniteLimitDiagrams hPLim L).1 hL _ q hq
  have hTruncL : ∀ {a t : (simplicialOvercategory (SSet.const (G.app (op ⦋0⦌) x) :
        (Δ[0] : SSet.{u + 1}) ⟶ P)) _⦋0⦌} (τ : Edge a t),
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge) →
      IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm (τ.map (pointSliceMap L (G.app (op ⦋0⦌) x))).edge) := fun τ hτ ↦
    isLocalizationMorphism_zero_map_pointSliceMap_of_isLeftExact hP hX hL
      (fun e he ↦ hAdj.isEffectiveEpimorphism_map hL he) (G.app (op ⦋0⦌) x) τ hτ
  let SL := SP.map L hLimL hTruncL
  have hMapL {t₀ : (simplicialOvercategory (SSet.const (G.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u + 1}) ⟶ P)) _⦋0⦌}
      {U V W : PointedVertex (simplicialOvercategory (SSet.const (G.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u + 1}) ⟶ P)) t₀}
      (α : PointedMorphism U V) (β : PointedMorphism V W)
      (h : IsExactPointedPair α β) :
      IsExactPointedPair (α.map (pointSliceMap L (G.app (op ⦋0⦌) x)))
        (β.map (pointSliceMap L (G.app (op ⦋0⦌) x))) := by
    let : (simplicialOvercategory (SSet.const (G.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u + 1}) ⟶ P)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (SSet.const (L.app (op ⦋0⦌) (G.app (op ⦋0⦌) x)) :
        (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    rw [isExactPointedPair_pointSlice_iff_map_projection _ hX.connectivityAmbient.exists_isInfinityColimit]
    have hProj := (isExactPointedPair_pointSlice_iff_map_projection _
      hP.connectivityAmbient.exists_isInfinityColimit α β).1 h
    have hPush := hProj.map
      (fun c hc ↦ hLimL (K := (Λ[2, 2] : SSet.{u + 1})) c hc)
      (fun _ ↦ hL.isLeftExactAt _)
      (fun c hc ↦ hAdj.isColimitDiagram_comp c hc)
    have hComm : pointSliceMap L (G.app (op ⦋0⦌) x) ≫
        simplicialOvercategoryProjection (pointClass (L.app (op ⦋0⦌) (G.app (op ⦋0⦌) x))) =
        simplicialOvercategoryProjection (pointClass (G.app (op ⦋0⦌) x)) ≫ L := by
      simpa [pointSliceMapTo] using
        pointSliceMapTo_projection L (x := G.app (op ⦋0⦌) x)
          (y := L.app (op ⦋0⦌) (G.app (op ⦋0⦌) x)) rfl
    have hMapEq {F₁ F₂ : simplicialOvercategory (SSet.const (G.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u + 1}) ⟶ P) ⟶ X}
        (hF : F₁ = F₂) :
        IsExactPointedPair (α.map F₁) (β.map F₁) ↔ IsExactPointedPair (α.map F₂) (β.map F₂) := by
      subst hF; rfl
    have hComp {Y₀ : SSet.{u + 1}}
        (F₁ : simplicialOvercategory (SSet.const (G.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u + 1}) ⟶ P) ⟶ Y₀)
        (F₂ : Y₀ ⟶ X) {Z₁ Z₂ : PointedVertex _ t₀} (m : PointedMorphism Z₁ Z₂) :
        (m.map F₁).map F₂ = m.map (F₁ ≫ F₂) := by cases Z₁; cases Z₂; cases m; rfl
    rw [hComp _ _ α, hComp _ _ β]
    exact (hMapEq hComm).2 (by rw [← hComp _ _ α, ← hComp _ _ β]; exact hPush)
  have hSLExact :
      (∀ n, IsExactPointedPair (SL.iMap n) (SL.jMap n)) ∧
      (∀ n, IsExactPointedPair (SL.δMap n) (SL.iMap n)) ∧
      (∀ n, IsExactPointedPair (SL.jMap (n + 1)) (SL.δMap n)) :=
    (SP.exactness_map_iff_pointSliceMap L hLimL hTruncL).2
      ⟨fun n ↦ hMapL _ _ (hSPExact.1 n),
       fun n ↦ hMapL _ _ (hSPExact.2.1 n),
       fun n ↦ hMapL _ _ (hSPExact.2.2 n)⟩
  -- Transport exactness from `SL : RelativeHomotopySeq ((f.map G).map L)` to `S : RelativeHomotopySeq f`
  -- along the counit equivalence square `((yonedaEquiv.symm f.edge) ▷ Δ[1]) ≫ η.opCounit.h`!
  let : P.op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  have hCyl : IsEquivalenceCylinder η.opCounit.h := by
    have h := η.isEquivalenceCylinder_whisker_opCounit hη hG (𝟙 X)
    simpa only [MonoidalCategory.id_whiskerRight, Category.id_comp] using h
  let H : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X :=
    (SSet.yonedaEquiv.symm f.edge ▷ (Δ[1] : SSet.{u + 1})) ≫ η.opCounit.h
  have hH : IsEquivalenceCylinder H := by
    rw [isEquivalenceCylinder_iff] at hCyl ⊢
    intro v
    have hE : cylinderEdge H v =
        cylinderEdge η.opCounit.h ((SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) v) := by
      dsimp only [cylinderEdge, H]
      rw [← Category.assoc]
      have hLift : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
          (SSet.yonedaEquiv.symm f.edge ▷ (Δ[1] : SSet.{u + 1})) =
          lift (SSet.const ((SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) v)) (𝟙 (Δ[1] : SSet.{u + 1})) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, SSet.const_comp, lift_fst]
        · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
      rw [hLift]
    exact isIso_homMk_of_edge_eq (Edge.mk' (cylinderEdge η.opCounit.h _)) (Edge.mk' (cylinderEdge H v))
      hE.symm (hCyl _)
  have hH₀ : SSet.ι₀ ≫ H = SSet.yonedaEquiv.symm ((f.map G).map L).edge := by
    dsimp only [H]
    rw [SSet.ι₀_comp_assoc, η.opCounit.h₀]
    rw [← Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]; rfl
  have hH₁ : SSet.ι₁ ≫ H = SSet.yonedaEquiv.symm f.edge := by
    dsimp only [H]
    rw [SSet.ι₁_comp_assoc, η.opCounit.h₁, Category.comp_id]
  exact (RelativeHomotopySeq.exactness_iff_of_equivalenceSquare H hH hH₀ hH₁ SL S).1 hSLExact

/-- **Ordinary-topos (`Disc(X_{/x})`) exactness of `RelativeHomotopySeq f`** in every ∞-topos `X`:
for every `n : ℕ`, all three consecutive pairs of `S` are exact in the ordinary category
`discreteObjectsCategory (pointSlice X x)`. -/
theorem isExact_discreteObjectsCategory_of_edge_infinityTopos {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} {f : Edge x y} (S : RelativeHomotopySeq f) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let ht := isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x)
    (∀ n : ℕ, IsExactPointedPairInDisc (S.iMap n) (S.jMap n) ht
      (S.isTruncatedObject_rel n) (S.isTruncatedObject_dom n) (S.isTruncatedObject_pull n)) ∧
    (∀ n : ℕ, IsExactPointedPairInDisc (S.δMap n) (S.iMap n) ht
      (S.isTruncatedObject_pull (n + 1)) (S.isTruncatedObject_rel n) (S.isTruncatedObject_dom n)) ∧
    (∀ n : ℕ, IsExactPointedPairInDisc (S.jMap (n + 1)) (S.δMap n) ht
      (S.isTruncatedObject_dom (n + 1)) (S.isTruncatedObject_pull (n + 1)) (S.isTruncatedObject_rel n)) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hXx : IsInfinityTopos.{u, u + 1}
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    isInfinityTopos_simplicialOvercategory hX x
  have hEx := isExact_of_edge_infinityTopos hX S
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · exact (isExactPointedPair_iff_discreteObjectsCategory hXx (isFinal_overcategoryVertex_id x)
      (S.iMap n) (S.jMap n) (S.isTruncatedObject_rel n) (S.isTruncatedObject_dom n)
      (S.isTruncatedObject_pull n)).1 (hEx.1 n)
  · exact (isExactPointedPair_iff_discreteObjectsCategory hXx (isFinal_overcategoryVertex_id x)
      (S.δMap n) (S.iMap n) (S.isTruncatedObject_pull (n + 1)) (S.isTruncatedObject_rel n)
      (S.isTruncatedObject_dom n)).1 (hEx.2.1 n)
  · exact (isExactPointedPair_iff_discreteObjectsCategory hXx (isFinal_overcategoryVertex_id x)
      (S.jMap (n + 1)) (S.δMap n) (S.isTruncatedObject_dom (n + 1))
      (S.isTruncatedObject_pull (n + 1)) (S.isTruncatedObject_rel n)).1 (hEx.2.2 n)

end InfinityToposExactness

end

end

end HigherToposTheory.RelativeHomotopySequence
