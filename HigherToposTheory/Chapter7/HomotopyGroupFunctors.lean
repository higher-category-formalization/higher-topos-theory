module

public import HigherToposTheory.Chapter7.HomotopyGroupBasePoint
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.ToposAdjointFunctors

/-!
# The homotopy group functors on pointed objects

For an ∞-topos `X`, `HomotopyGroupBasePoint` says when a functor `L : Z ⟶ X_*` is the `n`-th
homotopy group of a functor `G : Z ⟶ X_*`, `G(z) = (1 ⟶ x(z))`: it is the pullback of the pair
`id_x ⟶ πₙ(x)` of [HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676)
along the base points. Here we show that such a functor always exists. For `Z = X_*` and `G = id`
this is a functor `πₙ : X_* ⟶ X_*`, and its restrictions along functors `Z ⟶ X_*` are again homotopy
groups.

- `IsInfinityTopos.exists_isPointedHomotopyGroupFunctor`: every `G : Z ⟶ X_*` has an `n`-th homotopy
  group `L : Z ⟶ X_*`.
- `IsPointedHomotopyGroupFunctor.precomp`: if `L` is the `n`-th homotopy group of `G`, then `r ≫ L`
  is the `n`-th homotopy group of `r ≫ G`, for every `r : Z' ⟶ Z`.
- `IsInfinityTopos.exists_homotopyGroupFunctor`: there is one functor `πₙ : X_* ⟶ X_*` such that
  `G ≫ πₙ` is the `n`-th homotopy group of `G` for all `G : Z ⟶ X_*`. On `n`-truncated pointed
  objects it is `Ωⁿ`.

These are functors to pointed objects. The group structures for `n ≥ 1` are not considered.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory] {Z Z' : SSet.{u}}

omit [C.Quasicategory] in
/-- Diagrams of a finite shape have limit cones, if `C` has finite limits. -/
private theorem exists_isLimitDiagram_of_finite (hC : AdmitsFiniteColimits C.op) (K : SSet.{u})
    [K.Finite] (d : K ⟶ C) : ∃ c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
      simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c = d ∧ IsLimitDiagram c := by
  obtain ⟨v, hv⟩ := (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC) K d
  exact ⟨_, (simplicialOvercategoryVertexEquiv d v).property,
    (isInfinityLimit_iff_isLimitDiagram d v).1 hv⟩

/-- The target functor `Fun(Δ¹, C) ⟶ C` is a cartesian fibration, if `C` has finite limits. -/
private theorem isCartesianFibration_target_of_admits (hC : AdmitsFiniteColimits C.op) :
    IsCartesianFibration (arrowEndpoint C 1) :=
  isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun d ↦
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC) _ d

/-- The sources `z ↦ 1` of the base points form a final object of `Fun(Z, C)`. -/
private theorem isFinal_source_basePointEdge (G : Z ⟶ (pointedObjects C : SSet.{u})) :
    IsFinal ((ihom Z).obj C)
      (functionSpaceVertexEquiv Z C (G ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0)) :=
  SliceClassification.isFinal_functor_of_pointwise fun z ↦ by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    exact isFinal_of_mem_pointedObjects (G.app (op ⦋0⦌) z).2

/-! ### Morphisms with final source -/

omit [C.Quasicategory] in
/-- A morphism of `Fun(Z, C)` whose source is final is the base point of a functor `Z ⟶ C_*`. -/
theorem exists_basePointEdge_edge_eq {s t : ((ihom Z).obj C) _⦋0⦌}
    (hs : ∀ z : Z _⦋0⦌, IsFinal C ((evalAtVertex z C).app (op ⦋0⦌) s)) (f : Edge s t) :
    ∃ L : Z ⟶ (pointedObjects C : SSet.{u}), (basePointEdge L).edge = f.edge := by
  let g : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    SliceClassification.swapFamily (SSet.yonedaEquiv.symm f.edge)
  have hg : Subcomplex.range g ≤ pointedObjects C := by
    rw [pointedObjects_eq_fullSubcategory]
    refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ (stronglyFinal_iff_isFinal _).2 ?_
    have h : (arrowEndpoint C 0).app (op ⦋0⦌) (g.app (op ⦋0⦌) z) =
        (evalAtVertex z C).app (op ⦋0⦌) s := by
      refine (evalAtVertex_app_functionSpaceVertexEquiv (g ≫ arrowEndpoint C 0) z).symm.trans ?_
      refine congrArg _
        ((SliceClassification.swapFamily_app g (stdSimplex.obj₀Equiv.symm 0)).symm.trans ?_)
      rw [SliceClassification.swapFamily_swapFamily]
      have h := edge_δ_one (SSet.yonedaEquiv.symm f.edge)
      rw [Equiv.apply_symm_apply, f.src_eq] at h
      exact h.symm
    exact h ▸ hs z
  refine ⟨Subcomplex.lift g hg, ?_⟩
  change SSet.yonedaEquiv (SliceClassification.swapFamily (Subcomplex.lift g hg ≫ _)) = _
  rw [Subcomplex.lift_ι, SliceClassification.swapFamily_swapFamily, Equiv.apply_symm_apply]

/-! ### Restriction of families -/

/-- Restriction of functors along `r : Z' ⟶ Z`. -/
private abbrev restrict (r : Z' ⟶ Z) (C : SSet.{u}) : (ihom Z).obj C ⟶ (ihom Z').obj C :=
  (pre r).app C

/-- Restriction of functors preserves pullback squares. -/
private theorem isPullbackSquare_restrict (hC : AdmitsFiniteColimits C.op) (r : Z' ⟶ Z)
    {S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Z).obj C} (hS : IsPullbackSquare S) :
    IsPullbackSquare (S ≫ restrict r C) :=
  SliceClassification.isPullbackSquare_functor_of_pointwise fun z ↦ by
    rw [Category.assoc, SliceClassification.pre_evaluation]
    exact SliceClassification.isPullbackSquare_evaluation
      (isCartesianFibration_target_of_admits hC) hS _

omit [C.Quasicategory] in
private theorem restrict_functionSpaceVertexEquiv (r : Z' ⟶ Z) (F : Z ⟶ C) :
    (restrict r C).app (op ⦋0⦌) (functionSpaceVertexEquiv Z C F) =
      functionSpaceVertexEquiv Z' C (r ≫ F) :=
  functionSpaceVertexEquiv_pre r F

omit [C.Quasicategory] in
/-- Restriction takes the base point of `G` to the base point of `r ≫ G`. -/
private theorem map_restrict_basePointEdge (r : Z' ⟶ Z) (G : Z ⟶ (pointedObjects C : SSet.{u})) :
    ((basePointEdge G).map (restrict r C)).edge = (basePointEdge (r ≫ G)).edge := by
  change (restrict r C).app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
  rw [← SSet.yonedaEquiv_comp]
  exact congrArg _ (SliceClassification.swapFamily_pre r (G ≫ (pointedObjects C).ι))

/-- Homotopy groups in families are stable under restriction of the family. -/
private theorem IsSphereHomotopyGroupFamily.restrict {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}
    {x : ((ihom Z).obj C) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsSphereHomotopyGroupFamily n k b)
    (hC : AdmitsFiniteColimits C.op) (r : Z' ⟶ Z) :
    IsSphereHomotopyGroupFamily n k
      ((b.map (pointSliceMap ((pre r).app C) x)).ofEq
        ((pointSliceMap_overcategoryVertex _ _).trans
          (congrArg overcategoryVertex (Edge.map_id x _))) rfl) := by
  obtain ⟨q, κ, h, hlim, τ, hτb, hτ, hq⟩ := hb
  let F : (ihom Z).obj C ⟶ (ihom Z').obj C := (pre r).app C
  have hev (z : Z' _⦋0⦌) : F ≫ evalAtVertex z C = evalAtVertex (r.app (op ⦋0⦌) z) C :=
    SliceClassification.pre_evaluation r z
  have hs : (pointSliceMap F x).app (op ⦋0⦌) (cotensorEvaluation q h.inr_comp_target k) =
      cotensorEvaluation (q ≫ F) (h.comp F).inr_comp_target k := by
    rw [← ((h.comp F).constantPoint k).tgt_eq, h.comp_constantPoint_edge,
      ((h.constantPoint k).map _).tgt_eq]
  have hadm := exists_isLimitDiagram_of_finite hC (∂Δ[n + 1] : SSet.{u})
  have hlim' : IsLimitDiagram (q ≫ F) :=
    (isLimitDiagram_functor_iff _ fun z ↦ hadm _).2 fun z ↦ by
      rw [Category.assoc, hev]
      exact (isLimitDiagram_functor_iff q fun z ↦ hadm _).1 hlim _
  let σ := (τ.map (pointSliceMap F x)).ofEq hs rfl
  have key {D : SSet.{u}} {a a' b₁ b₁' c₁ : D _⦋0⦌} {f : Edge a b₁} {g : Edge b₁ c₁} {e : Edge a c₁}
      {f' : Edge a' b₁'} (ha : a = a') (hb : b₁ = b₁') (hf : f'.edge = f.edge)
      (H : homMk f ≫ homMk g = homMk e) :
      homMk f' ≫ homMk (g.ofEq hb rfl) = homMk (e.ofEq ha rfl) := by
    subst ha hb
    rw [Edge.ext hf]
    exact H
  refine ⟨q ≫ F, κ ≫ F, h.comp F, hlim', σ, ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · exact key _ hs (h.comp_constantPoint_edge F k)
      (((mapHomotopyCategory (pointSliceMap F x)).map_comp _ _).symm.trans
        (congrArg (mapHomotopyCategory (pointSliceMap F x)).map hτb))
  · refine (isNConnective_iff_of_edge_eq ?_ _).1 (hτ (r.app (op ⦋0⦌) z))
    have h₁ := (ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection F x) (op ⦋1⦌))
      τ.edge)
    refine Eq.trans ?_ (congrArg ((evalAtVertex z C).app (op ⦋1⦌)) h₁).symm
    exact (ConcreteCategory.congr_hom (congr_app (hev z) (op ⦋1⦌)) _).symm
  · refine (isTruncatedMorphism_iff_of_edge_eq ?_).1 (hq (r.app (op ⦋0⦌) z))
    have h₁ : (overVertexEdgeStruct _ ((pointSliceMap F x).app (op ⦋0⦌) t)).edge =
        F.app (op ⦋1⦌) (overVertexEdgeStruct x t).edge := by
      obtain ⟨a, ev, rfl⟩ : ∃ (a : _) (ev : Edge a x), t = overcategoryVertex ev :=
        ⟨_, _, (overcategoryVertex_overVertexEdgeStruct _ _).symm⟩
      rw [pointSliceMap_overcategoryVertex, overVertexEdgeStruct_overcategoryVertex]
      exact congrArg (F.app (op ⦋1⦌)) (overVertexEdgeStruct_overcategoryVertex ev).symm
    refine Eq.trans ?_ (congrArg ((evalAtVertex z C).app (op ⦋1⦌)) h₁).symm
    exact (ConcreteCategory.congr_hom (congr_app (hev z) (op ⦋1⦌)) _).symm

namespace IsPointedHomotopyGroupFunctor

variable {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌} {G L : Z ⟶ (pointedObjects C : SSet.{u})}

/-- **Restriction.** If `L : Z ⟶ C_*` is the `n`-th homotopy group of `G : Z ⟶ C_*`, then for every
functor `r : Z' ⟶ Z` the functor `r ≫ L` is the `n`-th homotopy group of `r ≫ G`. -/
theorem precomp (hL : IsPointedHomotopyGroupFunctor n k G L) (hC : AdmitsFiniteColimits C.op)
    (r : Z' ⟶ Z) : IsPointedHomotopyGroupFunctor n k (r ≫ G) (r ≫ L) := by
  obtain ⟨t, b, hb, P, h⟩ := hL
  have hb' := hb.restrict hC r
  let F : (ihom Z).obj C ⟶ (ihom Z').obj C := (pre r).app C
  have hx : F.app (op ⦋0⦌) (functionSpaceVertexEquiv Z C (G ≫ pointedObjectsTarget C)) =
      functionSpaceVertexEquiv Z' C ((r ≫ G) ≫ pointedObjectsTarget C) :=
    restrict_functionSpaceVertexEquiv r _
  have key {x : ((ihom Z').obj C) _⦋0⦌}
      (hx : F.app (op ⦋0⦌) (functionSpaceVertexEquiv Z C (G ≫ pointedObjectsTarget C)) = x)
      {s : ((ihom Z').obj C) _⦋0⦌} (hs : IsFinal _ s) (e : Edge s x)
      (he : ((basePointEdge G).map F).edge = e.edge) :
      ∃ (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (ihom Z').obj C)) _⦋0⦌)
        (b : Edge (overcategoryVertex (Edge.id _)) t), IsSphereHomotopyGroupFamily n k b ∧
          ∃ P : SlicePullback (SSet.const _) (SSet.const _) (SSet.yonedaEquiv.symm e.edge),
            IsEquivalentArrow (basePointEdge (r ≫ L)) (P.arrow b) := by
    subst hx
    obtain ⟨P'⟩ := nonempty_slicePullback
      (SliceClassification.isCartesianFibration_arrowEndpoint_functor
        (isCartesianFibration_target_of_admits hC) _) e
    refine ⟨_, _, hb', P', ?_⟩
    exact (IsEquivalentArrow.of_edge_eq (map_restrict_basePointEdge r L).symm).trans
      ((h.map F).trans (P.isEquivalentArrow_map_pointSliceMap F
        (fun _ hS ↦ isPullbackSquare_restrict hC r hS) (isFinal_source_basePointEdge G) hs he P'
          b _ rfl))
  exact key hx (isFinal_source_basePointEdge (r ≫ G)) _ (map_restrict_basePointEdge r G)

/-- The values of the homotopy group functor are discrete, that is, `0`-truncated. -/
theorem isTruncatedObject_zero (hL : IsPointedHomotopyGroupFunctor n k G L)
    (hC : ConnectivityAmbient C) (z : Z _⦋0⦌) :
    IsTruncatedObject 0 ((L ≫ pointedObjectsTarget C).app (op ⦋0⦌) z) := by
  obtain ⟨t, b, hb, P, -, j, -⟩ := hL
  obtain ⟨ε, -, -, hε⟩ := hb.exists_edge_basePointEdge hC P
  rw [← evalAtVertex_app_functionSpaceVertexEquiv]
  refine (isTruncatedObject_iff_of_iso
    ((mapHomotopyCategory (evalAtVertex z C)).mapIso j) 0).2 ?_
  exact ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).1 (hε z)).1

end IsPointedHomotopyGroupFunctor

/-- **Existence of the homotopy group functors.** Let `X` be an ∞-topos and `G : Z ⟶ X_*` a functor,
for example the identity of `X_*`. There is a functor `L : Z ⟶ X_*` which is the `n`-th homotopy
group of `G` with its base point. -/
theorem IsInfinityTopos.exists_isPointedHomotopyGroupFunctor {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {Z : SSet.{u + 1}} (n : ℕ)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) (G : Z ⟶ (pointedObjects X : SSet.{u + 1})) :
    ∃ L : Z ⟶ (pointedObjects X : SSet.{u + 1}), IsPointedHomotopyGroupFunctor n k G L := by
  have hC := isCartesianFibration_target_of_admits hX.connectivityAmbient.admitsFiniteColimits_op
  obtain ⟨t, b, hb⟩ := hX.exists_isSphereHomotopyGroupFamily n k
    (functionSpaceVertexEquiv Z X (G ≫ pointedObjectsTarget X))
  obtain ⟨P⟩ := nonempty_slicePullback
    (SliceClassification.isCartesianFibration_arrowEndpoint_functor hC _) (basePointEdge G)
  have hs (z : Z _⦋0⦌) : IsFinal X ((evalAtVertex z X).app (op ⦋0⦌)
      ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
        (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id _))))) := by
    have hfin := isFinal_source_basePointEdge G
    have i := ((SimplicialMap.isHFinal_iff_isFinal _).2 hfin).isTerminal_homotopyCategory.some
      |>.uniqueUpToIso ((SimplicialMap.isHFinal_iff_isFinal _).2
        (P.isFinal_functor_id hfin)).isTerminal_homotopyCategory.some
    have h₀ : IsFinal X ((evalAtVertex z X).app (op ⦋0⦌)
        (functionSpaceVertexEquiv Z X (G ≫ (pointedObjects X).ι ≫ arrowEndpoint X 0))) := by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact isFinal_of_mem_pointedObjects (G.app (op ⦋0⦌) z).2
    exact isFinal_of_nonempty_iso h₀ ⟨(mapHomotopyCategory (evalAtVertex z X)).mapIso i⟩
  obtain ⟨L, hL⟩ := exists_basePointEdge_edge_eq hs (P.arrow b)
  exact ⟨L, t, b, hb, P, .of_edge_eq hL⟩

/-- **The homotopy group functor of an ∞-topos.** There is a functor `πₙ : X_* ⟶ X_*` such that for
every functor `G : Z ⟶ X_*` the composition `G ≫ πₙ` is the `n`-th homotopy group of `G` with its
base point. If the objects under `G` are `n`-truncated, this composition is equivalent to `Ωⁿ G`. -/
theorem IsInfinityTopos.exists_homotopyGroupFunctor {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ) (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    ∃ P : (pointedObjects X : SSet.{u + 1}) ⟶ (pointedObjects X : SSet.{u + 1}),
      ∀ {Z : SSet.{u + 1}} (G : Z ⟶ (pointedObjects X : SSet.{u + 1})),
        IsPointedHomotopyGroupFunctor n k G (G ≫ P) ∧
          ((∀ z, IsTruncatedObject n ((G ≫ pointedObjectsTarget X).app (op ⦋0⦌) z)) →
            AreHomotopic (G ≫ P) (G ≫ iteratedLoopObject X
              hX.connectivityAmbient.hasZeroTruncationLimits n)) := by
  obtain ⟨P, hP⟩ := hX.exists_isPointedHomotopyGroupFunctor n k (𝟙 _)
  refine ⟨P, fun G ↦ ?_⟩
  have h := hP.precomp hX.connectivityAmbient.admitsFiniteColimits_op G
  rw [Category.comp_id] at h
  exact ⟨h, fun hG ↦ h.areHomotopic_iteratedLoopObject hX.connectivityAmbient hG⟩

end

end HigherToposTheory
