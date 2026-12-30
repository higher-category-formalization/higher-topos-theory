module

public import HigherToposTheory.Chapter6.ColimitTransformations
public import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
public import HigherToposTheory.Chapter6.FunctorFamilies
public import HigherToposTheory.Chapter6.SlicePullbackSquares
public import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter6.MonomorphismCriteria

/-!
# Pullback squares and universal colimits

Let `X` be an ∞-category in which `K`-indexed colimits exist and are universal, and let `T` be a
family of squares

```
s y ⟶ t y
 |      |
 a  ⟶  b
```

of `X`, parametrized by `y : K ⋆ Δ⁰` and with a fixed lower side `e : a ⟶ b`.

- If all squares are pullback squares and the `t y` form a colimit diagram, then so do the `s y`
  (`isColimitDiagram_source_of_pullbackFamily`). This restates universality.
- If the `s y` and the `t y` form colimit diagrams and the squares at the vertices of `K` are
  pullback squares, then the square at the cone point is one
  (`isCartesianEdge_apex_of_isColimitDiagram`).
- So a functor which preserves `K`-indexed colimits preserves the pullback of a colimit as soon as
  it preserves the pullbacks of its terms (`SlicePullback.isCartesianEdge_map_apex`).

These are tools for [HTT, §6.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=613);
universal colimits are those of
[HTT, §6.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=549).

## Route

The second statement is proved by comparison with the family of the pullbacks `a ×_b t y`. The
comparison is an equivalence at the vertices of `K` by hypothesis. Its two sides are colimit
diagrams, so it is an equivalence at the cone point. The comparison is constructed as a coherent
map of diagrams, by a Cartesian lift for `Fun(K ⋆ Δ⁰, Fun(Δ¹, X)) ⟶ Fun(K ⋆ Δ⁰, X)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Family

variable {Y X : SSet.{u}}

private theorem swapFamily_arrowEndpoint {Z : SSet.{u}} (t : (Δ[1] : SSet.{u}) ⟶ (ihom Y).obj Z)
    (i : Fin 2) : SliceClassification.swapFamily t ≫ arrowEndpoint Z i =
      lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry t := by
  rw [SliceClassification.swapFamily, LeanFormalizations.Quasicategories.curry_arrowEndpoint,
    ← Category.assoc]
  rfl

private theorem isPullbackSquare_fst_comp [X.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsPullbackSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
  let w : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X := curry (fst _ _ ≫ e)
  have h : curry (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) = SSet.const (SSet.yonedaEquiv w) := by
    have h₁ : curry (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ w := by
      rw [← curry_natural_left]
      simp
    rw [h₁, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})),
      ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [← uncurry_curry (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e),
    ← isCartesianEdge_arrowTarget_iff_isPullbackSquare, h]
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  exact isPCartesianEdge_const _ _

/-- Let `T` be a family of squares of `X`, parametrized by `Y`, whose lower sides are all equal to
`e`. If each square is a pullback square, then the upper sides form a Cartesian transformation. -/
theorem isCartesianTransformation_swapFamily [X.Quasicategory]
    (T : Y ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (hT : T ≫ arrowEndpoint X 1 = snd _ _ ≫ e)
    (h : ∀ y : Y _⦋0⦌, IsCartesianEdge (arrowEndpoint X 1)
      (IntervalCorrespondence.intervalEdge y ≫ T)) :
    IsCartesianTransformation (SliceClassification.swapFamily (curry (T ≫ arrowEndpoint X 0))) := by
  refine (isCartesianTransformation_iff_cartesianEdges _).2 fun σ ↦ ?_
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    lift (snd _ _ ≫ σ) (fst _ _) ≫ T
  have hσ : σ ≫ SliceClassification.swapFamily (curry (T ≫ arrowEndpoint X 0)) =
      curry (s ≫ arrowEndpoint X 0) := by
    rw [SliceClassification.swapFamily, ← curry_natural_left, uncurry_curry]
    rfl
  rw [hσ, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
  refine isPullbackSquare_source_of_isCartesianEdge_sides (fun b ↦ ?_) ?_
  · have hb : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm b)) ≫ s =
        IntervalCorrespondence.intervalEdge
          (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm b)) ≫ T := by
      rw [← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, SSet.const_comp]
    rw [hb]
    exact h _
  · rw [Category.assoc, hT, lift_snd_assoc]
    exact isPullbackSquare_fst_comp e

private theorem intervalEdge_comp_whiskerRight {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ f ▷ (Δ[1] : SSet.{u}) =
      IntervalCorrespondence.intervalEdge (f.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  · simp [IntervalCorrespondence.intervalEdge]

private theorem edgeOfMap_isIso {Z : SSet.{u}} {a : (Δ[1] : SSet.{u}) ⟶ Z} {x y : Z _⦋0⦌}
    {f : Edge x y} (h : f.edge = SSet.yonedaEquiv a) :
    IsIso (homMk f) ↔ IsEquivalenceEdge a := by
  obtain ⟨f, rfl, rfl⟩ := f
  obtain rfl := h
  rfl

private theorem isEquivalenceEdge_postcomp {Z W : SSet.{u}} {a : (Δ[1] : SSet.{u}) ⟶ Z}
    (h : IsEquivalenceEdge a) (q : Z ⟶ W) : IsEquivalenceEdge (a ≫ q) := by
  have : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv a))) := h
  exact (edgeOfMap_isIso (f := (Edge.mk' (SSet.yonedaEquiv a)).map q)
    (SSet.yonedaEquiv_comp a q).symm).1
      (Functor.map_isIso (SSet.hoFunctor.map q).toFunctor (homMk (Edge.mk' (SSet.yonedaEquiv a))))

private theorem isEquivalenceEdge_degenerate {Z : SSet.{u}} [Z.Quasicategory]
    (v : (Δ[0] : SSet.{u}) ⟶ Z) : IsEquivalenceEdge (stdSimplex.σ (0 : Fin 1) ≫ v) := by
  refine (edgeOfMap_isIso (f := Edge.id (SSet.yonedaEquiv v)) ?_).1 ?_
  · exact (NatTrans.naturality_apply v (SimplexCategory.σ (0 : Fin 1)).op
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).symm
  · rw [HomotopyCategory.homMk_id]
    infer_instance

private theorem isEquivalenceEdge_of_arrowEndpoint [X.Quasicategory]
    (a : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (h₀ : IsEquivalenceEdge (a ≫ arrowEndpoint X 0))
    (h₁ : IsEquivalenceEdge (a ≫ arrowEndpoint X 1)) : IsEquivalenceEdge a := by
  rw [isEquivalenceEdge_iff_pointwise]
  intro v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  have h (i : Fin 2) : a ≫ arrowEndpoint X i =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ uncurry a := comp_evalAtVertex _ a
  rw [← h]
  fin_cases i
  exacts [h₀, h₁]

private theorem isCartesianEdge_iff_isEquivalenceEdge {E S : SSet.{u}} [S.Quasicategory]
    (p : E ⟶ S) [InnerFibration p] {a : (Δ[1] : SSet.{u}) ⟶ E} (h : IsEquivalenceEdge (a ≫ p)) :
    IsCartesianEdge p a ↔ IsEquivalenceEdge a := by
  have := isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p (Edge.mk' (SSet.yonedaEquiv a))
  rw [edgeOfMap_isIso (a := a) rfl, edgeOfMap_isIso (a := a ≫ p)
    (f := (Edge.mk' (SSet.yonedaEquiv a)).map p) (SSet.yonedaEquiv_comp a p).symm] at this
  refine ⟨fun h' ↦ this.2 ⟨?_, h⟩, fun h' ↦ ?_⟩
  · exact (congrArg (IsCartesianEdge p) (Equiv.symm_apply_apply _ _)).mpr h'
  · exact (congrArg (IsCartesianEdge p) (Equiv.symm_apply_apply _ _)).mp (this.1 h').1

private theorem stdSimplex_δ_zero_δ_two' :
    (stdSimplex.δ 0 ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
      stdSimplex.δ 1 ≫ stdSimplex.δ (0 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j; (with_unfolding_all rfl)

private theorem stdSimplex_δ_one_δ_two' :
    (stdSimplex.δ 1 ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
      stdSimplex.δ 1 ≫ stdSimplex.δ (1 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j; (with_unfolding_all rfl)

private theorem lift_const_uncurry {Z : SSet.{u}} (a : (Δ[1] : SSet.{u}) ⟶ (ihom Y).obj Z)
    (i : Fin 2) : lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry a =
      lift (𝟙 Y) (stdSimplex.isTerminalObj₀.from Y) ≫ uncurry (stdSimplex.δ i.rev ≫ a) := by
  rw [uncurry_natural_left, ← Category.assoc, lift_whiskerLeft, stdSimplex_δ_rev, SSet.comp_const]

/-- Let `T` be a family of pullback squares of `X`, parametrized by the cone `K ⋆ Δ⁰`, whose lower
sides are all equal to `e`. If the upper right vertices form a colimit diagram and `K`-indexed
colimits are universal, then the upper left vertices form a colimit diagram. -/
theorem isColimitDiagram_source_of_pullbackFamily {K : SSet.{u}} [X.Quasicategory]
    (hU : HasUniversalColimitsOfShape K X) (hColim : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (T : simplicialJoin K (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (hT : T ≫ arrowEndpoint X 1 = snd _ _ ≫ e)
    (h : ∀ y, IsCartesianEdge (arrowEndpoint X 1) (IntervalCorrespondence.intervalEdge y ≫ T))
    (h₁ : IsColimitDiagram (SSet.ι₁ ≫ T ≫ arrowEndpoint X 0)) :
    IsColimitDiagram (SSet.ι₀ ≫ T ≫ arrowEndpoint X 0) := by
  have := (hasUniversalColimitsOfShape_iff_cartesianTransformation hU.1 hColim).1 hU _
    (isCartesianTransformation_swapFamily T e hT h)
  rw [swapFamily_arrowEndpoint, swapFamily_arrowEndpoint, uncurry_curry] at this
  exact this h₁

/-- **Colimits of pullback squares.** Let `T` be a family of squares of `X`, parametrized by the
cone `K ⋆ Δ⁰`, whose lower sides are all equal to `e`. Suppose that both families of upper vertices
are colimit diagrams, and that `K`-indexed colimits in `X` exist and are universal. If the square at
each vertex of `K` is a pullback square, so is the square at the cone point. -/
theorem isCartesianEdge_apex_of_isColimitDiagram {K : SSet.{u}} [X.Quasicategory]
    (hU : HasUniversalColimitsOfShape K X) (hColim : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (T : simplicialJoin K (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (hT : T ≫ arrowEndpoint X 1 = snd _ _ ≫ e)
    (h₀ : IsColimitDiagram (SSet.ι₀ ≫ T ≫ arrowEndpoint X 0))
    (h₁ : IsColimitDiagram (SSet.ι₁ ≫ T ≫ arrowEndpoint X 0))
    (hK : ∀ k : K _⦋0⦌, IsCartesianEdge (arrowEndpoint X 1) (IntervalCorrespondence.intervalEdge
      ((simplicialJoinInl K (Δ[0] : SSet.{u})).app (op ⦋0⦌) k) ≫ T)) :
    IsCartesianEdge (arrowEndpoint X 1) (IntervalCorrespondence.intervalEdge
      (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}))) ≫ T) := by
  let Y := simplicialJoin K (Δ[0] : SSet.{u})
  let O := (ihom (Δ[1] : SSet.{u})).obj X
  let p : O ⟶ X := arrowEndpoint X 1
  have hp : IsCartesianFibration p := hU.1
  have : InnerFibration p := hp.1
  have hO : O.Quasicategory := functorSimplicialSet_quasicategory _ X
  let P := (ihom Y).map p
  have hP : IsCartesianFibration P := isCartesianFibration_ihom_map hp Y
  let t : (Δ[1] : SSet.{u}) ⟶ (ihom Y).obj O := curry T
  obtain ⟨c, hc₀, hcP, hc⟩ := hP.2 (t ≫ P) (stdSimplex.δ 0 ≫ t) (Category.assoc _ _ _)
  obtain ⟨s, hs₀, hs₁, hsP⟩ := exists_triangle_of_isCartesianEdge P (e := t) hc hc₀ hcP
  let d := stdSimplex.δ 2 ≫ s
  have hev (a : (Δ[1] : SSet.{u}) ⟶ (ihom Y).obj O) (y : Y _⦋0⦌) :
      a ≫ evalAtVertex y O = IntervalCorrespondence.intervalEdge y ≫ uncurry a :=
    comp_evalAtVertex y a
  have hct := (isCartesianEdge_ihom_map_iff hp Y c).1 hc
  -- The three edges of the triangle at a vertex of the cone.
  have hy (y : Y _⦋0⦌) : IsCartesianEdge p (d ≫ evalAtVertex y O) ↔
      IsCartesianEdge p (IntervalCorrespondence.intervalEdge y ≫ T) := by
    have := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p (s ≫ evalAtVertex y O)
      (by rw [← Category.assoc, hs₀]; exact hct y)
    rw [← Category.assoc, ← Category.assoc, hs₁, hev t, uncurry_curry] at this
    exact this
  -- The first edge is vertical, so it is Cartesian exactly when it is an equivalence.
  have hvert (y : Y _⦋0⦌) : IsEquivalenceEdge ((d ≫ evalAtVertex y O) ≫ p) := by
    have hnat : evalAtVertex y O ≫ p = P ≫ evalAtVertex y X := (ihom_map_comp_evalAtVertex y p).symm
    have : (d ≫ evalAtVertex y O) ≫ p =
        stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ (t ≫ P) ≫ evalAtVertex y X := by
      rw [Category.assoc, hnat, ← Category.assoc, Category.assoc (stdSimplex.δ 2), hsP,
        ← Category.assoc (stdSimplex.δ 2), stdSimplex_δ_two_comp_σ_zero]
      simp only [Category.assoc]
    rw [this]
    exact isEquivalenceEdge_degenerate _
  have hd₀ : stdSimplex.δ 1 ≫ d = stdSimplex.δ 1 ≫ t := by
    rw [← hs₁]
    rw [← Category.assoc, ← Category.assoc, stdSimplex_δ_one_δ_two']
  have hd₁ : stdSimplex.δ 0 ≫ d = stdSimplex.δ 1 ≫ c := by
    rw [← hs₀]
    rw [← Category.assoc, ← Category.assoc, stdSimplex_δ_zero_δ_two']
  let α := SliceClassification.swapFamily (d ≫ (ihom Y).map (arrowEndpoint X 0))
  have hvertex (y : Y _⦋0⦌) : IsIso (homMk (arrowVertexEdge (α.app (op ⦋0⦌) y))) ↔
      IsEquivalenceEdge ((d ≫ evalAtVertex y O) ≫ arrowEndpoint X 0) := by
    refine edgeOfMap_isIso ?_
    rw [arrowVertexEdge_edge_eq, SliceClassification.swapFamily_app]
    refine congrArg SSet.yonedaEquiv
      ((SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) X).symm_apply_apply _ |>.trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) (ihom_map_comp_evalAtVertex y _)).trans
      (Category.assoc _ _ _).symm)
  have hsrc (a : (Δ[1] : SSet.{u}) ⟶ (ihom Y).obj O) (i : Fin 2) :
      SliceClassification.swapFamily (a ≫ (ihom Y).map (arrowEndpoint X 0)) ≫ arrowEndpoint X i =
        lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry a ≫ arrowEndpoint X 0 := by
    rw [swapFamily_arrowEndpoint, uncurry_natural_right]
  have hα₀ : IsColimitDiagram (α ≫ arrowEndpoint X 0) := by
    rw [hsrc, ← Category.assoc, lift_const_uncurry]
    refine (congrArg IsColimitDiagram ?_).mpr h₀
    change _ = lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ _
    rw [← uncurry_curry T, ← Category.assoc (lift _ (SSet.const _)), lift_const_uncurry (curry T)]
    exact congrArg (fun k ↦ (_ ≫ uncurry k) ≫ _) hd₀
  have hα₁ : IsColimitDiagram (α ≫ arrowEndpoint X 1) := by
    have hcT : uncurry c ≫ p = snd _ _ ≫ e := by
      rw [← uncurry_natural_right, hcP, uncurry_natural_right, uncurry_curry, hT]
    have := isColimitDiagram_source_of_pullbackFamily hU hColim (uncurry c) e hcT (fun y ↦ by
      rw [← hev]; exact hct y) ?_
    · refine (congrArg IsColimitDiagram ?_).mpr this
      change _ = lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ _
      rw [hsrc, ← Category.assoc, ← Category.assoc, lift_const_uncurry, lift_const_uncurry]
      exact congrArg (fun k ↦ (_ ≫ uncurry k) ≫ _) hd₁
    · refine (congrArg IsColimitDiagram ?_).mpr h₁
      change lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ _ =
        lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ _
      rw [← uncurry_curry T, ← Category.assoc, ← Category.assoc, lift_const_uncurry,
        lift_const_uncurry]
      exact congrArg (fun k ↦ (_ ≫ uncurry k) ≫ _) hc₀
  have hapex := isIso_apex_of_isColimitDiagram α hα₀ hα₁ fun k ↦ (hvertex _).2
    (isEquivalenceEdge_postcomp ((isCartesianEdge_iff_isEquivalenceEdge p (hvert _)).1
      ((hy _).2 (hK k))) _)
  have hv : SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ α) =
      α.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}))) :=
    SSet.yonedaEquiv_comp _ _
  rw [hv, hvertex] at hapex
  refine (hy _).1 ((isCartesianEdge_iff_isEquivalenceEdge p (hvert _)).2 ?_)
  exact isEquivalenceEdge_of_arrowEndpoint _ hapex (hvert _)

end Family

/-- **Pullbacks preserved by a functor are stable under colimits.** Let `F : C ⟶ X` be a functor
which preserves `K`-indexed colimits, where these exist and are universal in `C` and in `X`. Let
`e : t ⟶ z` be a morphism of `C`, and let `q` be a cone in the slice over `z` which is a colimit
diagram in `C`. If `F` carries the pullback square of `t ×_z q(k)` to a pullback square for each
vertex `k` of `K`, then it does so for the cone point. -/
theorem SlicePullback.isCartesianEdge_map_apex {K C X : SSet.{u}} [C.Quasicategory]
    [X.Quasicategory] {p₀ p₁ : (Δ[0] : SSet.{u}) ⟶ C} {e : (Δ[1] : SSet.{u}) ⟶ C}
    (P : SlicePullback p₀ p₁ e) {F : C ⟶ X}
    (hCU : HasUniversalColimitsOfShape K C) (hC : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (hXU : HasUniversalColimitsOfShape K X) (hX : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (hF : ∀ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      IsColimitDiagram c → IsColimitDiagram (c ≫ F))
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p₁)
    (hq : IsColimitDiagram (q ≫ simplicialOvercategoryProjection p₁))
    (hK : ∀ k : K _⦋0⦌, IsCartesianEdge (arrowEndpoint X 1) ((IntervalCorrespondence.intervalEdge
      (q.app (op ⦋0⦌) ((simplicialJoinInl K (Δ[0] : SSet.{u})).app (op ⦋0⦌) k)) ≫ P.square) ≫
        (ihom (Δ[1] : SSet.{u})).map F)) :
    IsCartesianEdge (arrowEndpoint X 1) ((IntervalCorrespondence.intervalEdge
      (q.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u})))) ≫ P.square) ≫
        (ihom (Δ[1] : SSet.{u})).map F) := by
  let T₀ := q ▷ (Δ[1] : SSet.{u}) ≫ P.square
  let T := T₀ ≫ (ihom (Δ[1] : SSet.{u})).map F
  have hT₀ : T₀ ≫ arrowEndpoint C 1 = snd _ _ ≫ e := by
    rw [Category.assoc, P.square_target, whiskerRight_snd_assoc]
  have hT : T ≫ arrowEndpoint X 1 = snd _ _ ≫ e ≫ F := by
    rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp,
      ← Category.assoc, hT₀, Category.assoc]
  have hT' : T ≫ arrowEndpoint X 0 = (T₀ ≫ arrowEndpoint C 0) ≫ F := by
    exact (Category.assoc _ _ _).trans ((congrArg (T₀ ≫ ·)
      (LeanFormalizations.Quasicategories.arrowEndpoint_postcomp 0 F)).trans
        (Category.assoc _ _ _).symm)
  have hy y : IntervalCorrespondence.intervalEdge y ≫ T₀ =
      IntervalCorrespondence.intervalEdge (q.app (op ⦋0⦌) y) ≫ P.square := by
    rw [← Category.assoc, intervalEdge_comp_whiskerRight]
  have h₁ : IsColimitDiagram (SSet.ι₁ ≫ T₀ ≫ arrowEndpoint C 0) := by
    refine (congrArg IsColimitDiagram ?_).mpr hq
    have hι : SSet.ι₁ ≫ q ▷ (Δ[1] : SSet.{u}) = q ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, ← Category.assoc, hι, Category.assoc q, P.square_one, Category.assoc,
      overcategoryArrow_source]
  have h₀ := isColimitDiagram_source_of_pullbackFamily hCU hC T₀ e hT₀
    (fun y ↦ by rw [hy]; exact P.isCartesianEdge_square _) h₁
  have := isCartesianEdge_apex_of_isColimitDiagram hXU hX T (e ≫ F) hT
    (by rw [hT', ← Category.assoc]; exact hF _ h₀) (by rw [hT', ← Category.assoc]; exact hF _ h₁)
    (fun k ↦ by rw [← Category.assoc, hy]; exact hK k)
  rwa [← Category.assoc, hy] at this

end

end HigherToposTheory
