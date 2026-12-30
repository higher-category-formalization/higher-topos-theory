module

public import HigherToposTheory.Chapter6.ArrowSquares
public import HigherToposTheory.Chapter6.PullbackSquaresOfColimits
public import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter6.ArrowSquares

/-!
# Preservation of the pullbacks of a cospan

Let `F : C ⟶ X` be a functor of ∞-categories, and `a ⟶ c ⟵ b` a cospan of `C`.
`PreservesPullbacksOver F ac bc` says that `F` carries the pullback squares over this cospan to
pullback squares. We show that this condition

- can be tested on one pullback square, and depends only on the cospan up to equivalence
  (`isPullbackSquare_comp_iff_of_cospan`, `PreservesPullbacksOver.of_isPullbackSquare`,
  `PreservesPullbacksOver.of_iso`);
- is symmetric (`PreservesPullbacksOver.symm`);
- is stable under colimits in `b`, if these are universal and preserved by `F`
  (`PreservesPullbacksOver.of_isColimitDiagram`);
- implies that `F` carries a monomorphism `f` to a monomorphism, for the cospan `f, f`
  (`PreservesPullbacksOver.isMonomorphism_map`).

These are tools for [HTT, §6.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=613). The
universal property of a pullback in the homotopy category does not determine the comparison of two
pullback squares, because a morphism of `Fun(Δ¹, C)` is not determined by its ends. So the
comparison is made with Cartesian morphisms of the target evaluation `Fun(Δ¹, C) ⟶ C`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
  (evaluatedEdge compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SliceClassification

/-- Let `g : b ⟶ c` be a `p`-Cartesian edge. A morphism `χ : a ⟶ c` of the homotopy category and a
factorization of `p(χ)` through `p(g)` give a factorization of `χ` through `g`. -/
theorem SliceClassification.IsCartesianHom.exists_factorization {E S : SSet.{u}}
    [E.Quasicategory] [S.Quasicategory] {p : E ⟶ S} [InnerFibration p] {a b c : E _⦋0⦌}
    {γ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c} (hγ : IsCartesianHom p γ)
    (χ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c)
    (ψ : HomotopyCategory.mk (p.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk (p.app (op ⦋0⦌) b))
    (h : ψ ≫ (mapHomotopyCategory p).map γ = (mapHomotopyCategory p).map χ) :
    ∃ φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b,
      φ ≫ γ = χ ∧ (mapHomotopyCategory p).map φ = ψ := by
  obtain ⟨g, rfl, hg⟩ := hγ
  obtain ⟨f, rfl⟩ := exists_homMk_eq χ
  obtain ⟨k, rfl⟩ := exists_homMk_eq ψ
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq h
  obtain ⟨σ, hσ₀, hσ₁, hσp⟩ := hg.exists_triangle (SSet.yonedaEquiv.symm f.edge)
    (by rw [f.δ_zero_yonedaEquiv_symm, g.δ_zero_yonedaEquiv_symm]) (SSet.yonedaEquiv.symm t.simplex)
    (by rw [t.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]; rfl)
    (by rw [t.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]; rfl)
  have hσ (i : Fin 3) {e : (Δ[1] : SSet.{u}) ⟶ E} (he : stdSimplex.δ i ≫ σ = e) :
      E.δ i (SSet.yonedaEquiv σ) = SSet.yonedaEquiv e := by
    rw [← he, stdSimplex.yonedaEquiv_δ_comp]
  let φ : Edge a b := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
      Category.assoc, hσ₁, f.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
      Category.assoc, hσ₀, g.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
  refine ⟨homMk φ, HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv σ)
    (hσ 2 rfl) ((hσ 0 hσ₀).trans (Equiv.apply_symm_apply _ _))
      ((hσ 1 hσ₁).trans (Equiv.apply_symm_apply _ _))), congrArg homMk (Edge.ext ?_)⟩
  change p.app _ (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ)) = k.edge
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hσp, t.δ_two_yonedaEquiv_symm,
    Equiv.apply_symm_apply]

/-- **Preservation of a pullback depends only on the cospan.** Let `s` and `s'` be pullback squares
of `C` over equivalent cospans. A functor `F` carries `s` to a pullback square exactly when it
carries `s'` to one. -/
theorem isPullbackSquare_comp_iff_of_cospan {C X : SSet.{u}} [C.Quasicategory] [X.Quasicategory]
    (F : C ⟶ X) {s s' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    (hs' : IsPullbackSquare s') {x a b c x' a' b' c' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {xa' : Edge x' a'} {xb' : Edge x' b'} {ac' : Edge a' c'} {bc' : Edge b' c'}
    (h : IsSquareWithSides s xa xb ac bc) (h' : IsSquareWithSides s' xa' xb' ac' bc')
    (α : HomotopyCategory.mk a ≅ HomotopyCategory.mk a')
    (β : HomotopyCategory.mk b ≅ HomotopyCategory.mk b')
    (γ : HomotopyCategory.mk c ≅ HomotopyCategory.mk c')
    (hac : homMk ac ≫ γ.hom = α.hom ≫ homMk ac') (hbc : homMk bc ≫ γ.hom = β.hom ≫ homMk bc') :
    IsPullbackSquare (s ≫ F) ↔ IsPullbackSquare (s' ≫ F) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  have : ((ihom (Δ[1] : SSet.{u})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ X
  let Φ := (ihom (Δ[1] : SSet.{u})).map F
  -- A square is an edge of `Fun(Δ¹, C)`.
  have key {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
      {E : Edge v w} (hE : SSet.yonedaEquiv.symm E.edge = curry s) :
      (IsPullbackSquare s ↔ IsCartesianHom (arrowEndpoint C 1) (homMk E)) ∧
      (IsPullbackSquare (s ≫ F) ↔
        IsCartesianHom (arrowEndpoint X 1) ((mapHomotopyCategory Φ).map (homMk E))) := by
    constructor
    · rw [isCartesianHom_homMk_iff, hE, isCartesianEdge_arrowTarget_iff_isPullbackSquare,
        uncurry_curry]
    · have hE' : SSet.yonedaEquiv.symm (E.map Φ).edge = curry (s ≫ F) := by
        rw [curry_natural_right, ← hE, SSet.yonedaEquiv_symm_comp]
        rfl
      refine Iff.trans ?_ (isCartesianHom_homMk_iff (E.map Φ)).symm
      rw [hE', isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
  obtain ⟨v, w, E, hE, h₁, h₂, h₃, h₄⟩ := exists_edge_of_square h.left h.top h.bottom h.right
  obtain ⟨v', w', E', hE', h₁', h₂', h₃', h₄'⟩ :=
    exists_edge_of_square h'.left h'.top h'.bottom h'.right
  obtain ⟨rfl, rfl, h₁⟩ := exists_eq_evaluatedEdge xa h₁
  obtain ⟨rfl, rfl, h₁'⟩ := exists_eq_evaluatedEdge xa' h₁'
  obtain ⟨rfl, rfl, h₄⟩ := exists_eq_evaluatedEdge bc h₄
  obtain ⟨rfl, rfl, h₄'⟩ := exists_eq_evaluatedEdge bc' h₄'
  obtain rfl := Edge.ext h₃
  obtain rfl := Edge.ext h₃'
  obtain rfl := Edge.ext h₄
  obtain rfl := Edge.ext h₄'
  rw [(key hE).2, (key hE').2]
  have hc : IsCartesianHom (arrowEndpoint C 1) (homMk E) := (key hE).1.1 hs
  have hc' : IsCartesianHom (arrowEndpoint C 1) (homMk E') := (key hE').1.1 hs'
  obtain ⟨θ, hθ₀, hθ₁⟩ := exists_arrowHom β.hom γ.hom hbc.symm
  have hθ : IsIso θ := isIso_arrowHom θ (by rw [hθ₀]; infer_instance) (by rw [hθ₁]; infer_instance)
  obtain ⟨φ, hφ, hφ₁⟩ := hc'.exists_factorization (homMk E ≫ θ) α.hom (by
    rw [Functor.map_comp]
    exact hac.symm.trans (congrArg (_ ≫ ·) hθ₁.symm))
  have hφc : IsCartesianHom (arrowEndpoint C 1) φ := by
    rw [← hc'.comp_iff, hφ]
    exact ((isCartesianHom_of_isIso hθ).comp_iff).2 hc
  have hφi : IsIso φ := hφc.isIso (by rw [hφ₁]; infer_instance)
  have e := congrArg (mapHomotopyCategory Φ).map hφ
  rw [Functor.map_comp, Functor.map_comp] at e
  have hΦθ : IsCartesianHom (arrowEndpoint X 1) ((mapHomotopyCategory Φ).map θ) :=
    isCartesianHom_of_isIso inferInstance
  rw [← hΦθ.comp_iff, ← e]
  refine ⟨fun k ↦ ?_, fun k ↦ k.comp_iff.2 (isCartesianHom_of_isIso inferInstance)⟩
  have := (k.comp_iff (φ := inv ((mapHomotopyCategory Φ).map φ))).2
    (isCartesianHom_of_isIso inferInstance)
  rwa [IsIso.inv_hom_id_assoc] at this

/-- The functor `F` preserves the pullbacks of the cospan `a ⟶ c ⟵ b`: it carries every pullback
square over this cospan to a pullback square. -/
@[expose] def PreservesPullbacksOver {C X : SSet.{u}} (F : C ⟶ X) {a b c : C _⦋0⦌} (ac : Edge a c)
    (bc : Edge b c) : Prop :=
  ∀ (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b),
    IsPullbackSquare s → IsSquareWithSides s xa xb ac bc → IsPullbackSquare (s ≫ F)

namespace PreservesPullbacksOver

variable {C X : SSet.{u}} {F : C ⟶ X} {a b c a' b' c' : C _⦋0⦌} {ac : Edge a c} {bc : Edge b c}
  {ac' : Edge a' c'} {bc' : Edge b' c'}

/-- It is enough to test one pullback square, over an equivalent cospan. -/
theorem of_isPullbackSquare [C.Quasicategory] [X.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} (hs : IsPullbackSquare s) (h : IsSquareWithSides s xa xb ac bc)
    (hF : IsPullbackSquare (s ≫ F))
    (α : HomotopyCategory.mk a ≅ HomotopyCategory.mk a')
    (β : HomotopyCategory.mk b ≅ HomotopyCategory.mk b')
    (γ : HomotopyCategory.mk c ≅ HomotopyCategory.mk c')
    (hac : homMk ac ≫ γ.hom = α.hom ≫ homMk ac') (hbc : homMk bc ≫ γ.hom = β.hom ≫ homMk bc') :
    PreservesPullbacksOver F ac' bc' :=
  fun _ _ _ _ hs' h' ↦
    (isPullbackSquare_comp_iff_of_cospan F hs hs' h h' α β γ hac hbc).1 hF

/-- It is enough to test one pullback square, over a cospan with homotopic legs. -/
theorem of_isPullbackSquare_of_homMk_eq [C.Quasicategory] [X.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b}
    (hs : IsPullbackSquare s) (h : IsSquareWithSides s xa xb ac bc) (hF : IsPullbackSquare (s ≫ F))
    {ac' : Edge a c} {bc' : Edge b c} (hac : homMk ac = homMk ac') (hbc : homMk bc = homMk bc') :
    PreservesPullbacksOver F ac' bc' :=
  of_isPullbackSquare hs h hF (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (hac.trans (Category.id_comp _).symm))
    ((Category.comp_id _).trans (hbc.trans (Category.id_comp _).symm))

/-- The condition depends only on the cospan up to equivalence. -/
theorem of_iso [C.Quasicategory] [X.Quasicategory] (hC : IsCartesianFibration (arrowEndpoint C 1))
    (h : PreservesPullbacksOver F ac bc)
    (α : HomotopyCategory.mk a ≅ HomotopyCategory.mk a')
    (β : HomotopyCategory.mk b ≅ HomotopyCategory.mk b')
    (γ : HomotopyCategory.mk c ≅ HomotopyCategory.mk c')
    (hac : homMk ac ≫ γ.hom = α.hom ≫ homMk ac') (hbc : homMk bc ≫ γ.hom = β.hom ≫ homMk bc') :
    PreservesPullbacksOver F ac' bc' := by
  obtain ⟨x, xa, xb, s, hs, hs'⟩ := exists_isPullbackSquare_isSquareWithSides hC ac bc
  exact of_isPullbackSquare hs hs' (h s x xa xb hs hs') α β γ hac hbc

/-- The condition is symmetric in the two legs of the cospan. -/
theorem symm (h : PreservesPullbacksOver F ac bc) : PreservesPullbacksOver F bc ac :=
  fun s x xb xa hs hs' ↦ by
    have := h _ x xa xb ((isPullbackSquare_swap s).2 hs) hs'.swapSelfProduct
    rwa [Category.assoc, isPullbackSquare_swap] at this

private theorem exists_lift_overcategory [C.Quasicategory] {K : SSet.{u}}
    (D : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hD : simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ D = SSet.const b) (bc : Edge b c) :
    ∃ q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const c),
      q ≫ simplicialOvercategoryProjection (SSet.const c) = D ∧
        simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ q = SSet.const (overcategoryVertex bc) := by
  have hr : IsRightAnodyne (simplicialJoinInr K (Δ[0] : SSet.{u})) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2
      (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point K)
  have := hr (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))
    (isRightFibration_simplicialOvercategoryProjection _)
  have sq : CommSq (SSet.const (overcategoryVertex bc)) (simplicialJoinInr K (Δ[0] : SSet.{u}))
      (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) D :=
    ⟨by rw [hD, SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex]⟩
  exact ⟨sq.lift, sq.fac_right, sq.fac_left⟩

/-- **Closure under colimits.** Let `D` be a colimit diagram of `C` with cone point `b`, of a shape
for which colimits exist and are universal in `C` and `X` and are preserved by `F`. If `F` preserves
the pullbacks of `a ⟶ c` along all morphisms `D(k) ⟶ c`, then it preserves the pullbacks of
`a ⟶ c` along `b ⟶ c`. -/
theorem of_isColimitDiagram [C.Quasicategory] [X.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {K : SSet.{u}}
    (hCU : HasUniversalColimitsOfShape K C) (hCc : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (hXU : HasUniversalColimitsOfShape K X) (hXc : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (hF : ∀ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      IsColimitDiagram c → IsColimitDiagram (c ≫ F))
    (D : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hD : IsColimitDiagram D)
    (hDb : simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ D = SSet.const b)
    (h : ∀ (k : K _⦋0⦌) (g : Edge ((simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ D).app (op ⦋0⦌) k) c),
      PreservesPullbacksOver F ac g) : PreservesPullbacksOver F ac bc := by
  obtain ⟨q, hq, hqb⟩ := exists_lift_overcategory D hDb bc
  obtain ⟨P⟩ := nonempty_slicePullback hC ac
  have key x : IsCartesianEdge (arrowEndpoint X 1) ((IntervalCorrespondence.intervalEdge x ≫
      P.square) ≫ (ihom (Δ[1] : SSet.{u})).map F) ↔ IsPullbackSquare (P.objectSquare x ≫ F) := by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_natural_right]
    rfl
  have hv : q.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}))) =
      overcategoryVertex bc := by
    rw [← SSet.yonedaEquiv_comp, hqb, SSet.yonedaEquiv_const]
  have hapex := P.isCartesianEdge_map_apex hCU hCc hXU hXc hF q (by rwa [hq]) fun k ↦ by
    let x := q.app (op ⦋0⦌) ((simplicialJoinInl K (Δ[0] : SSet.{u})).app (op ⦋0⦌) k)
    have hx : (simplicialOvercategoryProjection (SSet.const c)).app (op ⦋0⦌) x =
        (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ D).app (op ⦋0⦌) k := by
      rw [← hq]
      rfl
    refine (key x).2 (h k ((overVertexEdgeStruct c x).ofEq hx rfl) _ _
      (overVertexEdgeStruct a (P.functor.app (op ⦋0⦌) x)) ((P.edge x).ofEq rfl hx)
      (P.isPullbackSquare_objectSquare x) ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor x,
        (P.objectSquare_zero x).symm, (P.objectSquare_one x).symm,
        P.yonedaEquiv_symm_overVertexEdgeStruct x⟩)
  rw [hv, key] at hapex
  refine of_isPullbackSquare_of_homMk_eq (P.isPullbackSquare_objectSquare _)
    (xa := overVertexEdgeStruct a (P.functor.app (op ⦋0⦌) (overcategoryVertex bc)))
    (xb := (P.edge (overcategoryVertex bc)).ofEq rfl
      (simplicialOvercategoryProjection_overcategoryVertex bc)) (ac := ac) (bc := bc)
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor _, (P.objectSquare_zero _).symm,
      (P.objectSquare_one _).symm, ?_⟩ hapex rfl rfl
  rw [← P.yonedaEquiv_symm_overVertexEdgeStruct, overVertexEdgeStruct_overcategoryVertex]

open MonomorphismCriteria in
private theorem isSquareWithSides_squareMin {x y : C _⦋0⦌} (f : Edge x y) :
    IsSquareWithSides (squareMin ≫ SSet.yonedaEquiv.symm f.edge) (Edge.id x) (Edge.id x) f f := by
  have h₁ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ squareMin =
      𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have h₁' : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ squareMin =
      𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have h₀ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ squareMin =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 1 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have h₀' : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ squareMin =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 1 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have hx : SSet.yonedaEquiv.symm (Edge.id x).edge =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ stdSimplex.δ 1 ≫
        SSet.yonedaEquiv.symm f.edge := by
    rw [f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  constructor
  · rw [← Category.assoc, h₀, hx, Category.assoc]
  · rw [← Category.assoc, h₀', hx, Category.assoc]
  · rw [← Category.assoc, h₁', Category.id_comp]
  · rw [← Category.assoc, h₁, Category.id_comp]

/-- If `F` preserves the pullback of a monomorphism `f` with itself, then `F` carries `f` to a
monomorphism. -/
theorem isMonomorphism_map [C.Quasicategory] [X.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {x y : C _⦋0⦌} {f : Edge x y}
    (h : PreservesPullbacksOver F f f) (hf : IsMonomorphism f) : IsMonomorphism (f.map F) := by
  have hs := (isMonomorphism_iff_isCartesianEdge_minSquare hC f).1 hf
  rw [minSquare, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry] at hs
  have h' := h _ _ _ _ hs (isSquareWithSides_squareMin f)
  refine isMonomorphism_of_isCartesianEdge_minSquare _ ?_
  rw [minSquare, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp] at h'
  exact h'

end PreservesPullbacksOver

end

end HigherToposTheory
