module

public import HigherToposTheory.Chapter7.SpacesFibrePoints
public import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import all HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.SpacesFibrePoints
import all HigherToposTheory.Chapter7.SpacesSphereHomotopyGroups

/-!
# Equivalences over a space are detected on the fibres

Let `X` be a Kan complex. A morphism `φ : v ⟶ w` of the slice of the ∞-category `spaces` over `X` is
an equivalence if its pullback along every point `x : * ⟶ X` is an equivalence of spaces
(`isIso_homMk_of_fibres`). The proof uses the criterion for a map of spaces to have contractible
fibres, because every fibre of `φ` is a fibre of `x^* φ` for some `x`.

Two results are used in the proof or in the applications:

- `exists_isPullbackSquare_comp`: pasting of two pullback squares which are given by their sides.
- `isIso_of_bijective_spacesπ₀_map`: a map of discrete spaces which is bijective on path components
  is an equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The sides of the square given by an edge of `Fun(Δ¹, C)`. -/
private theorem isSquareWithSides_uncurry {C : SSet.{u}}
    {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) :
    IsSquareWithSides (uncurry (SSet.yonedaEquiv.symm F.edge)) (evaluatedEdge v)
      (F.map (arrowEndpoint C 0)) (F.map (arrowEndpoint C 1)) (evaluatedEdge w) := by
  have hside (i : Fin 2) : SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
        uncurry (SSet.yonedaEquiv.symm F.edge) := by
    refine (SSet.yonedaEquiv_symm_comp F.edge (arrowEndpoint C i)).symm.trans ?_
    nth_rw 1 [← curry_uncurry (SSet.yonedaEquiv.symm F.edge)]
    exact LeanFormalizations.Quasicategories.curry_arrowEndpoint _ _
  refine ⟨?_, hside 0, hside 1, ?_⟩
  · rw [evaluatedEdge_edge_eq, arrowVertexEdge_edge_of_eq (SSet.yonedaEquiv.symm F.edge)
      (stdSimplex.obj₀Equiv.symm 0), Equiv.symm_apply_apply]
    rw [← stdSimplex.δ_one_eq_const, F.δ_one_yonedaEquiv_symm]
  · rw [evaluatedEdge_edge_eq, arrowVertexEdge_edge_of_eq (SSet.yonedaEquiv.symm F.edge)
      (stdSimplex.obj₀Equiv.symm 1), Equiv.symm_apply_apply]
    rw [← stdSimplex.δ_zero_eq_const, F.δ_zero_yonedaEquiv_symm]

/-- **Pasting of pullback squares.** Let `s₁` and `s₂` be adjacent pullback squares
```
  x ⟶ b ⟶ y
  ↓    ↓    ↓
  a ⟶ c ⟶ d
```
Some square with left side `x ⟶ a` and right side `y ⟶ d`, whose upper and lower sides are
composites, is a pullback square. -/
theorem exists_isPullbackSquare_comp {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x a b c y d : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b}
    {ac : Edge a c} {bc : Edge b c} {b_y : Edge b y} {cd : Edge c d} {yd : Edge y d}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc b_y cd yd)
    (hs₁ : IsPullbackSquare s₁) (hs₂ : IsPullbackSquare s₂) :
    ∃ (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (x_y : Edge x y) (ad : Edge a d),
      homMk xb ≫ homMk b_y = homMk x_y ∧ homMk ac ≫ homMk cd = homMk ad ∧
        IsPullbackSquare s ∧ IsSquareWithSides s xa x_y ad yd := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v, w, F, hF, ⟨rfl, rfl, k₁⟩, ⟨rfl, rfl, h₂'⟩, h₃, h₄⟩ := exists_edge_of_sides h₁
  obtain ⟨_, z, G, hG, ⟨-, -, h₅⟩, ⟨rfl, rfl, h₆⟩, h₇, h₈⟩ := exists_edge_of_sides h₂
  obtain rfl := eq_of_evaluatedEdge (h₂'.symm.trans h₅)
  obtain rfl := Edge.ext h₃
  obtain rfl := Edge.ext h₇
  obtain rfl := Edge.ext h₄
  obtain rfl := Edge.ext h₈
  rw [hG, ← isCartesianHom_homMk_iff] at hs₂
  rw [hF, ← isCartesianHom_homMk_iff, ← hs₂.comp_iff] at hs₁
  obtain ⟨H, hH⟩ := exists_homMk_eq (homMk F ≫ homMk G)
  rw [← hH, isCartesianHom_homMk_iff, isCartesianEdge_arrowTarget_iff_isPullbackSquare] at hs₁
  refine ⟨_, H.map (arrowEndpoint C 0), H.map (arrowEndpoint C 1), ?_, ?_, hs₁, ?_⟩
  · exact ((mapHomotopyCategory (arrowEndpoint C 0)).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (arrowEndpoint C 0)).map hH.symm)
  · exact ((mapHomotopyCategory (arrowEndpoint C 1)).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (arrowEndpoint C 1)).map hH.symm)
  · obtain ⟨g₁, g₂, g₃, g₄⟩ := isSquareWithSides_uncurry H
    exact ⟨(congrArg _ k₁).trans g₁, g₂, g₃, (congrArg _ h₆).trans g₄⟩

/-- A map of discrete spaces which is bijective on path components is an equivalence. -/
theorem isIso_of_bijective_spacesπ₀_map {x y : spaces.{u} _⦋0⦌} (hx : IsTruncatedObject 0 x)
    (hy : IsTruncatedObject 0 y) (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (hf : Function.Bijective (spacesπ₀.map f)) : IsIso f := by
  have hi : IsIso (spacesπ₀.map f) := (isIso_iff_bijective _).2 hf
  obtain ⟨g, hg⟩ := (bijective_spacesπ₀_map_of_isTruncatedObject (x := y) hx).2
    (inv (spacesπ₀.map f))
  have hg' : spacesπ₀.map g = inv (spacesπ₀.map f) := hg
  refine ⟨g, (bijective_spacesπ₀_map_of_isTruncatedObject hx).1 ?_,
    (bijective_spacesπ₀_map_of_isTruncatedObject hy).1 ?_⟩
  · change spacesπ₀.map (f ≫ g) = spacesπ₀.map (𝟙 _)
    rw [Functor.map_comp, hg', IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  · change spacesπ₀.map (g ≫ f) = spacesπ₀.map (𝟙 _)
    rw [Functor.map_comp, hg', IsIso.inv_hom_id, CategoryTheory.Functor.map_id]

variable {X : KanCat.{u}}
  {v w : (simplicialOvercategory
    (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}

/-- **Equivalences over a space are detected on the fibres.** Let `φ` be a morphism of the slice
over a space `X`. If for every point `x` of `X` the pullback of `φ` along `x` is an equivalence of
spaces, then `φ` is an equivalence. -/
theorem isIso_homMk_of_fibres (φ : Edge v w)
    (h : ∀ x : X.obj _⦋0⦌, ∃ P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u}))
        (SSet.const (spaces.ofKan X)) (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge),
      IsIso (homMk ((φ.map P.functor).map (simplicialOvercategoryProjection _)))) :
    IsIso (homMk φ) := by
  have hS := isInfinityTopos_spaces.{u}
  refine isIso_homMk_of_isRightFibration _
    (isRightFibration_simplicialOvercategoryProjection _) φ ?_
  refine isIso_homMk_of_contractible_fibres _ fun y ↦ ?_
  let p := (spacesHom (overVertexEdgeStruct _ w)).hom.app (op ⦋0⦌) y
  obtain ⟨P, hP⟩ := h p
  obtain ⟨e, he⟩ := exists_edge_onePointSpace _ y
  have hy : spacesπ₀.map (homMk e) (π₀.mk (X := onePointSpace.{u}.obj) PUnit.unit) =
      π₀.mk (X := (spaces.vertexEquiv (sliceTotalSpace w)).obj) y :=
    (spacesπ₀_map_homMk e _).trans ((mapπ₀_mk _ _).trans (congrArg π₀.mk he))
  -- the point of the fibre
  obtain ⟨l, -, hl⟩ : ∃ l : HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶
      HomotopyCategory.mk (sliceTotalSpace (P.functor.app (op ⦋0⦌) w)),
      l ≫ homMk (overVertexEdgeStruct _ (P.functor.app (op ⦋0⦌) w)) = 𝟙 _ ∧
        l ≫ homMk (P.edge w) = homMk e := by
    refine (P.isPullbackSquare_objectSquare w).exists_hom
      (P.yonedaEquiv_symm_overVertexEdgeStruct_functor w) (P.objectSquare_zero w).symm
      (P.objectSquare_one w).symm (P.yonedaEquiv_symm_overVertexEdgeStruct w) _ _ ?_
    rw [Category.id_comp]
    apply spacesπ₀CorepresentableBy.homEquiv.injective
    refine (spacesπ₀_map_pointHom p).trans (Eq.trans ?_ (Functor.map_comp_apply spacesπ₀
      (homMk e) (homMk (overVertexEdgeStruct _ w))
        (π₀.mk (X := onePointSpace.{u}.obj) PUnit.unit)).symm)
    refine Eq.trans ?_ (congrArg (spacesπ₀.map (homMk (overVertexEdgeStruct _ w))) hy).symm
    exact (spacesπ₀_map_homMk (overVertexEdgeStruct _ w) (π₀.mk y)).symm
  obtain ⟨l, rfl⟩ := exists_homMk_eq l
  have hs : IsSquareWithSides (P.morphismSquare (SSet.yonedaEquiv.symm φ.edge)) (P.edge v)
      ((φ.map P.functor).map (simplicialOvercategoryProjection _))
      (φ.map (simplicialOvercategoryProjection _)) (P.edge w) :=
    ⟨P.yonedaEquiv_symm_edge_source φ, P.yonedaEquiv_symm_map_functor φ,
      P.yonedaEquiv_symm_map_projection φ, P.yonedaEquiv_symm_edge_target φ⟩
  obtain ⟨x, xa, xb, s, hsp, hss⟩ := exists_isPullbackSquare_isSquareWithSides
    hS.connectivityAmbient.isCartesianFibration l
      ((φ.map P.functor).map (simplicialOvercategoryProjection _))
  have hx : IsIso (homMk xa) := isIso_top_of_isPullbackSquare hss.swapSelfProduct
    ((isPullbackSquare_swap _).2 hsp) hP
  obtain ⟨s', x_y, ad, -, had, hs', hss'⟩ := exists_isPullbackSquare_comp hss hs.swapSelfProduct
    hsp ((isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare _))
  refine ⟨x, _, isFinal_of_nonempty_iso isFinal_onePointSpace ⟨(asIso (homMk xa)).symm⟩,
    isFinal_onePointSpace, s', xa, x_y, ad, hs', hss', fun m ↦ ?_⟩
  obtain ⟨m, rfl⟩ := π₀.mk_surjective (X := onePointSpace.{u}.obj) m
  refine (spacesπ₀_map_homMk ad _).symm.trans ?_
  rw [← had, hl]
  exact hy

end

end HigherToposTheory
