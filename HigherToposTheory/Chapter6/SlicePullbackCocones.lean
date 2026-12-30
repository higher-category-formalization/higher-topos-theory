module

public import HigherToposTheory.Chapter6.CechTruncation
public import HigherToposTheory.Chapter6.PullbackSquaresOfColimits
public import HigherToposTheory.Chapter6.SlicePullbackSquares
public import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter6.PreservedPullbackSquares

/-!
# Pulling a colimit cocone back to a weakly contractible family of equivalences

Let `C` be a quasicategory in which `K`-indexed colimits exist and are universal, and let
`Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` be a diagram `d → V → X` whose inner cone exhibits `V` as a colimit of
`d : K ⟶ C`. Read `Φ` as a diagram `K ⋆ Δ⁰ ⟶ C_{/X}` (`CechTruncation.overDiagram`), and pull it
back along an edge `e : t ⟶ X` with a pullback functor `C_{/X} ⟶ C_{/t}` (`SlicePullback`).

`SlicePullback.isIso_apex_of_isColimitDiagram`: if `K` is weakly contractible and every object
`t ×_X d(k)` is equivalent to `t` (its structure map is an equivalence), then so is `t ×_X V`.

The structure maps of the pulled-back diagram form a natural transformation from it to the
constant diagram at `t`. The source is a colimit diagram by universality
(`isColimitDiagram_source_of_pullbackFamily`), the target because `K` is weakly contractible
(`isColimitDiagram_const_of_isWeaklyContractible`), and the transformation is an equivalence on `K`
by hypothesis, hence at the cone point (`isIso_apex_of_isColimitDiagram`).

This is the step of HTT Proposition 6.2.2.7 where the sphere folds `x ⊔ ... → y` of a monomorphism
`x → y` are shown to be pullbacks of it: there `d` is the diagram `x → y, ..., y` and `e` is the
monomorphism itself.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private theorem isIso_homMk_congr {C : SSet.{u}} {a b a' b' : C _⦋0⦌} {e : Edge a b}
    {e' : Edge a' b'} (h : e.edge = e'.edge) (he : IsIso (homMk e)) : IsIso (homMk e') := by
  have ha : a = a' := by rw [← e.src_eq, h, e'.src_eq]
  have hb : b = b' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  subst ha; subst hb
  rwa [show e' = e from Edge.ext h.symm]

/-- The arrow underlying an object of the slice over `t` ends at `t`. -/
private theorem overcategoryArrow_target {C : SSet.{u}} (t : C _⦋0⦌) :
    overcategoryArrow (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) ≫ arrowEndpoint C 1 =
      SSet.const t := by
  rw [overcategoryArrow, Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]

namespace SlicePullback

variable {K C : SSet.{u}} [C.Quasicategory]

/-- **Pullbacks of colimit cocones over weakly contractible shapes.** Let `K`-indexed colimits
in `C` exist and be universal, with `K` weakly contractible. Let `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` be a
diagram `d → V → X` whose inner cone is a colimit diagram, and let `P` be a pullback functor
`C_{/X} ⟶ C_{/t}` along an edge `e : t ⟶ X`. If the structure map `t ×_X d(k) ⟶ t` is an
equivalence for every vertex `k` of `K`, then so is `t ×_X V ⟶ t`. -/
theorem isIso_apex_of_isColimitDiagram (hU : HasUniversalColimitsOfShape K C)
    (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c) (hK : IsWeaklyContractible K)
    {Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Φ))
    {t : C _⦋0⦌} {e : Edge t (CechTruncation.target Φ)}
    (P : SlicePullback (SSet.const t) (SSet.const (CechTruncation.target Φ))
      (SSet.yonedaEquiv.symm e.edge))
    (hk : ∀ k : K _⦋0⦌, IsIso (homMk (overVertexEdgeStruct t
      (P.functor.app (op ⦋0⦌) (CechTruncation.base Φ k))))) :
    IsIso (homMk (overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) (CechTruncation.apex Φ)))) := by
  let Q := CechTruncation.overDiagram Φ
  let T := Q ▷ (Δ[1] : SSet.{u}) ≫ P.square
  have hT : T ≫ arrowEndpoint C 1 = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
    dsimp only [T]
    rw [Category.assoc, P.square_target, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
  have hcart (y : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋0⦌) : IsCartesianEdge (arrowEndpoint C 1)
      (IntervalCorrespondence.intervalEdge y ≫ T) := by
    have h : IntervalCorrespondence.intervalEdge y ≫ Q ▷ (Δ[1] : SSet.{u}) =
        IntervalCorrespondence.intervalEdge (Q.app (op ⦋0⦌) y) := by
      dsimp only [IntervalCorrespondence.intervalEdge]
      rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    dsimp only [T]
    rw [← Category.assoc, h]
    exact P.isCartesianEdge_square _
  have h₁ : IsColimitDiagram (SSet.ι₁ ≫ T ≫ arrowEndpoint C 0) := by
    dsimp only [T]
    simp only [Category.assoc]
    rw [← Category.assoc SSet.ι₁, SSet.ι₁_comp, Category.assoc]
    rw [← Category.assoc SSet.ι₁, P.square_one, overcategoryArrow_source,
      CechTruncation.overDiagram_projection]
    exact hΦ
  have h₀ := isColimitDiagram_source_of_pullbackFamily hU hColim T _ hT hcart h₁
  let α := Q ≫ P.functor ≫ overcategoryArrow (SSet.const t)
  have hα : SSet.ι₀ ≫ T = α := by
    dsimp only [T, α]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, P.square_zero]
  rw [← Category.assoc, hα] at h₀
  have h₁' : IsColimitDiagram (α ≫ arrowEndpoint C 1) := by
    dsimp only [α]
    rw [Category.assoc, Category.assoc, overcategoryArrow_target, SSet.comp_const, SSet.comp_const]
    exact isColimitDiagram_const_of_isWeaklyContractible hK t
  have h := _root_.HigherToposTheory.isIso_apex_of_isColimitDiagram α h₀ h₁' fun k ↦ by
    refine isIso_homMk_congr ?_ (hk k)
    rw [← arrowVertexEdge_overcategoryArrow]
    rfl
  refine isIso_homMk_congr ?_ h
  rw [← arrowVertexEdge_overcategoryArrow]
  congr 2

/-- **The pullback of a monomorphism along itself.** If `e : t ⟶ z` is a monomorphism, the
structure map `t ×_z t ⟶ t` of the pullback of the object `e` of `C_{/z}` is an equivalence. -/
theorem isIso_overVertexEdgeStruct_functor_of_isMonomorphism
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {t z : C _⦋0⦌} {e : Edge t z}
    (P : SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    (he : IsMonomorphism e) :
    IsIso (homMk (overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) (overcategoryVertex e)))) := by
  have hs₃ := (isMonomorphism_iff_isCartesianEdge_minSquare hC e).1 he
  rw [minSquare, isCartesianEdge_arrowTarget_iff_isPullbackSquare,
    uncurry_curry] at hs₃
  have h₁ : IsSquareWithSides (P.objectSquare (overcategoryVertex e))
      (overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) (overcategoryVertex e)))
      ((P.edge (overcategoryVertex e)).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex e))
      e e := by
    refine ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor _, (P.objectSquare_zero _).symm,
      (P.objectSquare_one _).symm, ?_⟩
    rw [← P.yonedaEquiv_symm_overVertexEdgeStruct, overVertexEdgeStruct_overcategoryVertex]
  obtain ⟨s₂, h₂⟩ := SliceClassification.exists_square_of_comp_eq e (Edge.id t) (Edge.id z) e
    (by rw [HomotopyCategory.homMk_id, HomotopyCategory.homMk_id, Category.comp_id,
      Category.id_comp])
  have hid (w : C _⦋0⦌) : IsIso (homMk (Edge.id w)) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  have hac : homMk e ≫ homMk (Edge.id z) = homMk e := by
    rw [HomotopyCategory.homMk_id, Category.comp_id]
  exact (IsPullbackSquare.isIso_homMk_iff (P.isPullbackSquare_objectSquare _) hs₃ h₁ h₂
    (PreservesPullbacksOver.isSquareWithSides_squareMin e) (hid t) (hid z) hac).2 (hid t)

end SlicePullback

end

end HigherToposTheory
