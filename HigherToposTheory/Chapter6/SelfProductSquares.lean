module

public import HigherToposTheory.Chapter6.ConnectivityBaseChange
public import HigherToposTheory.Chapter7.PullbackSquareFibres
import all HigherToposTheory.Chapter6.IteratedConstantCones
import all HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter7.ProductFiniteLimits
import all HigherToposTheory.Chapter7.PullbackSquareFibres

/-!
# Pullback squares with prescribed sides, and self-products

The diagonal of a morphism `p : w ⟶ y` enters the theory of connective morphisms through a limit
cone in the slice over `y` with constant diagram on two points. This module compares that cone with
an ordinary pullback square, and gives the pasting facts on pullback squares needed to compute with
the diagonal. All statements about squares hold in every quasicategory whose target evaluation
`Fun(Δ¹, C) ⟶ C` is a Cartesian fibration, that is, which has pullbacks.

## Main results

- `IsLimitDiagram.exists_isPullbackSquare_twoPoints`: a limit cone for the pair `(v, v)` in the
  slice over `y` gives a pullback square in `C` with both sides the structure map of `v`.
- `IsLimitDiagram.exists_isPullbackSquare_pair` and `IsPullbackSquare.exists_isLimitDiagram_pair`:
  products of two objects in the slice over `y` are the same as pullback squares over `y`.
- `isPullbackSquare_comp_iff_of_isRightFibration`: right fibrations detect pullback squares.
- `IsConstantConeMorphism.exists_isPullbackSquare_diagonal`: the constant pair is a section of both
  projections of this square.
- `exists_isPullbackSquare_isSquareWithSides`: every cospan has a pullback square.
- `IsPullbackSquare.isIso_homMk_comp`: pasting of two pullback squares, for equivalences.
- `IsPullbackSquare.areHomotopic_left`: two pullback squares over the same cospan have equivalent
  sides.
- `IsPullbackSquare.exists_section_eq_baseChange_diagonal`: a section `s` of `p` is a base change of
  the diagonal of `p`, along a base change of `s`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open MonoidalClosed (curry uncurry uncurry_curry)
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The shape of a self-product -/

/-- The square as the left cone on the right cone on two points. -/
private def pairConeIsoSquare :
    simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin twoPoints (Δ[0] : SSet.{u})) ≅
      (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod twoDiscreteJoinZeroIsoHorn22) ≪≫
    horn22LeftConeIsoSquare

private theorem square_vertex_ext {f g : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (h : prodStdSimplex.objEquiv (SSet.yonedaEquiv f) 0 =
      prodStdSimplex.objEquiv (SSet.yonedaEquiv g) 0) : f = g := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro i
  fin_cases i
  exact h

private theorem square_edge_ext {f g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (h₁ : stdSimplex.δ 1 ≫ f = stdSimplex.δ 1 ≫ g) (h₀ : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g) :
    f = g := by
  replace h₁ := congrArg (fun k ↦ prodStdSimplex.objEquiv (SSet.yonedaEquiv k) 0) h₁
  replace h₀ := congrArg (fun k ↦ prodStdSimplex.objEquiv (SSet.yonedaEquiv k) 0) h₀
  simp only [stdSimplex.yonedaEquiv_δ_comp] at h₁ h₀
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro i
  fin_cases i
  · exact h₁
  · exact h₀

private theorem inr_pairConeIsoSquare :
    simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin twoPoints (Δ[0] : SSet.{u})) ≫
      pairConeIsoSquare.hom = twoDiscreteJoinZeroIsoHorn22.hom ≫ productSquareCospan ≫
        (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
  dsimp only [pairConeIsoSquare, Iso.trans_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Iso.refl_hom, ← Category.assoc, simplicialJoinInr_naturality,
    horn22LeftConeIsoSquare_hom_eq]
  exact Category.assoc _ _ _

private theorem inl_pairConeIsoSquare :
    simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialJoin twoPoints (Δ[0] : SSet.{u})) ≫
      pairConeIsoSquare.hom = SSet.const (squareShapeVertex 0 0) := by
  dsimp only [pairConeIsoSquare, Iso.trans_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Iso.refl_hom, ← Category.assoc, simplicialJoinInl_naturality,
    Category.id_comp, horn22LeftConeIsoSquare_hom_eq]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) simplicialJoinInl_cospanConeProductIso).trans ?_)
  apply square_vertex_ext
  rfl

private theorem point_inl_pairConeIsoSquare :
    (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints) ≫ simplicialJoinInl twoPoints (Δ[0] : SSet.{u}) ≫
      simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ pairConeIsoSquare.hom =
        SSet.const (squareShapeVertex 1 0) := by
  rw [inr_pairConeIsoSquare, ← Category.assoc (simplicialJoinInl _ _),
    twoDiscreteJoinZeroIsoHorn22_inl, twoDiscreteToHorn22, coprod.inl_desc_assoc, Category.assoc,
    ← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
  apply square_vertex_ext
  rfl

private theorem point_inr_pairConeIsoSquare :
    (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints) ≫ simplicialJoinInl twoPoints (Δ[0] : SSet.{u}) ≫
      simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ pairConeIsoSquare.hom =
        SSet.const (squareShapeVertex 0 1) := by
  rw [inr_pairConeIsoSquare, ← Category.assoc (simplicialJoinInl _ _),
    twoDiscreteJoinZeroIsoHorn22_inl, twoDiscreteToHorn22, coprod.inr_desc_assoc, Category.assoc,
    ← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second]
  apply square_vertex_ext
  rfl

private theorem corner_pairConeIsoSquare :
    simplicialJoinInr twoPoints (Δ[0] : SSet.{u}) ≫
      simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ pairConeIsoSquare.hom =
        SSet.const (squareShapeVertex 1 1) := by
  have h : simplicialJoinInr twoPoints (Δ[0] : SSet.{u}) ≫ twoDiscreteJoinZeroIsoHorn22.hom =
      stdSimplex.δ 0 ≫ SSet.horn₂₂.ι₀₂ := by
    apply SSet.yonedaEquiv.injective
    refine (congrArg _ (show stdSimplex.objEquiv.symm (𝟙 _) = _ from ?_)).trans
      (twoDiscreteJoinZeroIsoHorn22_inr_app_zero.trans ?_)
    · apply stdSimplex.ext
      intro i
      exact Subsingleton.elim (α := Fin 1) _ _
    · apply Subtype.ext
      apply stdSimplex.ext
      intro i
      fin_cases i
      rfl
  rw [inr_pairConeIsoSquare, ← Category.assoc, h, Category.assoc,
    ← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
  apply square_vertex_ext
  rfl

/-- The leg of the cone over two points at the point `i`. -/
private def upperLeg (i : (Δ[0] : SSet.{u}) ⟶ twoPoints) :
    (Δ[1] : SSet.{u}) ⟶
      simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin twoPoints (Δ[0] : SSet.{u})) :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫
    simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl twoPoints (Δ[0] : SSet.{u}))

/-- The edge from the point `i` to the corner. -/
private def lowerLeg (i : (Δ[0] : SSet.{u}) ⟶ twoPoints) :
    (Δ[1] : SSet.{u}) ⟶
      simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin twoPoints (Δ[0] : SSet.{u})) :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    simplicialJoinInr (Δ[0] : SSet.{u}) _

private theorem upperLeg_pairConeIsoSquare {i : (Δ[0] : SSet.{u}) ⟶ twoPoints}
    {f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (h₁ : stdSimplex.δ 1 ≫ f = SSet.const (squareShapeVertex 0 0))
    (h₀ : stdSimplex.δ 0 ≫ f = i ≫ simplicialJoinInl twoPoints (Δ[0] : SSet.{u}) ≫
      simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ pairConeIsoSquare.hom) :
    upperLeg i ≫ pairConeIsoSquare.hom = f := by
  apply square_edge_ext
  · rw [h₁, ← inl_pairConeIsoSquare, upperLeg, Category.assoc, ← Category.assoc (stdSimplex.δ 1),
      CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, Category.assoc,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.id_comp,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.id_comp]
  · rw [h₀, upperLeg, Category.assoc, ← Category.assoc (stdSimplex.δ 0),
      CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.assoc]

private theorem lowerLeg_pairConeIsoSquare {i : (Δ[0] : SSet.{u}) ⟶ twoPoints}
    {f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (h₁ : stdSimplex.δ 1 ≫ f = i ≫ simplicialJoinInl twoPoints (Δ[0] : SSet.{u}) ≫
      simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ pairConeIsoSquare.hom)
    (h₀ : stdSimplex.δ 0 ≫ f = SSet.const (squareShapeVertex 1 1)) :
    lowerLeg i ≫ pairConeIsoSquare.hom = f := by
  apply square_edge_ext
  · rw [h₁, lowerLeg, Category.assoc, ← Category.assoc (stdSimplex.δ 1),
      CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, Category.assoc,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.assoc]
  · rw [h₀, ← corner_pairConeIsoSquare, lowerLeg, Category.assoc,
      ← Category.assoc (stdSimplex.δ 0),
      CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.id_comp]

private theorem upperLeg_inl : upperLeg (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints) ≫
    pairConeIsoSquare.hom = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  apply upperLeg_pairConeIsoSquare
  · apply square_vertex_ext; rfl
  · rw [point_inl_pairConeIsoSquare]; apply square_vertex_ext; rfl

private theorem upperLeg_inr : upperLeg (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints) ≫
    pairConeIsoSquare.hom = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
  apply upperLeg_pairConeIsoSquare
  · apply square_vertex_ext; rfl
  · rw [point_inr_pairConeIsoSquare]; apply square_vertex_ext; rfl

private theorem lowerLeg_inl : lowerLeg (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints) ≫
    pairConeIsoSquare.hom = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
  apply lowerLeg_pairConeIsoSquare
  · rw [point_inl_pairConeIsoSquare]; apply square_vertex_ext; rfl
  · apply square_vertex_ext; rfl

private theorem lowerLeg_inr : lowerLeg (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints) ≫
    pairConeIsoSquare.hom = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
  apply lowerLeg_pairConeIsoSquare
  · rw [point_inr_pairConeIsoSquare]; apply square_vertex_ext; rfl
  · apply square_vertex_ext; rfl

variable {C : SSet.{u}}

private theorem isPullbackSquare_iff_pairCone (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare σ ↔ IsLimitDiagram (pairConeIsoSquare.hom ≫ σ) := by
  rw [IsPullbackSquare, isLimitDiagram_precomp_iso_iff twoDiscreteJoinZeroIsoHorn22,
    ← Category.assoc]
  rfl

section SelfProduct

variable {y : C _⦋0⦌} {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
  {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶
    simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}

private theorem upperLeg_ambientCone (i : (Δ[0] : SSet.{u}) ⟶ twoPoints) :
    upperLeg i ≫ overcategoryAmbientCone (SSet.const y) q =
      ((simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫
        q) ≫ simplicialOvercategoryProjection _ := by
  rw [upperLeg, overcategoryAmbientCone, Category.assoc, Category.assoc,
    ← Category.assoc _ (joinAssoc _ _ _).inv, mapInl_joinAssoc_inv,
    simplicialJoinInl_overcategoryJoinDiagram]
  simp only [Category.assoc]

private theorem lowerLeg_ambientCone (hq : simplicialJoinInr _ _ ≫ q = SSet.const v)
    (i : (Δ[0] : SSet.{u}) ⟶ twoPoints) :
    lowerLeg i ≫ overcategoryAmbientCone (SSet.const y) q = overVertexEdge y v := by
  rw [lowerLeg, Category.assoc, Category.assoc, simplicialJoinInr_overcategoryAmbientCone, hq,
    ← overcategoryJoinDiagram_comp, SSet.comp_const, overVertexEdge,
    simplicialOvercategoryVertexEquiv_apply_val]
  exact congrArg (fun k ↦ _ ≫ overcategoryJoinDiagram _ k) (SSet.yonedaEquiv_symm_zero v).symm

/-- **The self-product square.** Let `q` be a product cone `v × v` in the slice of `C` over `y`,
with projections `ev₁` and `ev₂`. Then the square in `C`
```
v × v ⟶ v
  |      |
  v  ⟶  y
```
is a pullback square. -/
theorem IsLimitDiagram.exists_isPullbackSquare_twoPoints (hlim : IsLimitDiagram q)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const v)
    {ev₁ ev₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) v}
    (h₁ : SSet.yonedaEquiv.symm ev₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ q)
    (h₂ : SSet.yonedaEquiv.symm ev₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ q) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ ∧
      IsSquareWithSides σ (ev₁.map (simplicialOvercategoryProjection _))
        (ev₂.map (simplicialOvercategoryProjection _)) (overVertexEdgeStruct y v)
        (overVertexEdgeStruct y v) := by
  have hs : SSet.yonedaEquiv.symm (overVertexEdgeStruct y v).edge = overVertexEdge y v :=
    Equiv.symm_apply_apply _ _
  have key {e : (Δ[1] : SSet.{u}) ⟶ _} {f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
      (h : e ≫ pairConeIsoSquare.hom = f) :
      f ≫ pairConeIsoSquare.inv ≫ overcategoryAmbientCone (SSet.const y) q =
        e ≫ overcategoryAmbientCone (SSet.const y) q := by
    rw [← h, Category.assoc, Iso.hom_inv_id_assoc]
  refine ⟨pairConeIsoSquare.inv ≫ overcategoryAmbientCone (SSet.const y) q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsPullbackSquare, isLimitDiagram_precomp_iso_iff twoDiscreteJoinZeroIsoHorn22]
    have h : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        twoDiscreteJoinZeroIsoHorn22.hom) ≫ horn22LeftConeIsoSquare.hom =
          pairConeIsoSquare.hom := rfl
    rw [← Category.assoc, h, Iso.hom_inv_id_assoc]
    exact (isLimitDiagram_overcategory_iff _ q).1 hlim
  · rw [key upperLeg_inl, upperLeg_ambientCone, ← h₁, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [key upperLeg_inr, upperLeg_ambientCone, ← h₂, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [key lowerLeg_inl, lowerLeg_ambientCone hq, hs]
  · rw [key lowerLeg_inr, lowerLeg_ambientCone hq, hs]

/-- **The self-product square with its diagonal.** Let `v` be an object `p : w ⟶ y` of the slice
over `y`, and let `q` be a limit cone for the pair `(v, v)`, with cone point `Q`. Then the image of
`Q` in `C` is the self-product of `w` over `y`, by a pullback square with both sides `p`, and the
constant pair `w ⟶ Q` is a section of both projections. -/
theorem IsConstantConeMorphism.exists_isPullbackSquare_diagonal
    {κ : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    (hκ : IsConstantConeMorphism v q κ) (hlim : IsLimitDiagram q)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const v) :
    ∃ (q₁ q₂ : Edge ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)))
          ((simplicialOvercategoryProjection _).app (op ⦋0⦌) v))
      (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C), IsPullbackSquare S ∧
        IsSquareWithSides S q₁ q₂ (overVertexEdgeStruct y v) (overVertexEdgeStruct y v) ∧
          homMk (hκ.apexEdge.map (simplicialOvercategoryProjection _)) ≫ homMk q₁ = 𝟙 _ ∧
            homMk (hκ.apexEdge.map (simplicialOvercategoryProjection _)) ≫ homMk q₂ = 𝟙 _ := by
  have hev (i : (Δ[0] : SSet.{u}) ⟶ twoPoints) :
      ∃ ev : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) v,
        SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫ q := by
    refine ⟨Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫ q)) ?_ ?_,
        Equiv.symm_apply_apply _ _⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, ← Category.assoc,
        simplicialJoinInl_naturality, Category.id_comp]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, ← Category.assoc,
        simplicialJoinInr_naturality, Category.assoc, hq, SSet.comp_const, SSet.yonedaEquiv_const]
  have hid {i : (Δ[0] : SSet.{u}) ⟶ twoPoints}
      {ev : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) v}
      (h : SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫ q) :
      homMk (hκ.apexEdge.map (simplicialOvercategoryProjection _)) ≫
        homMk (ev.map (simplicialOvercategoryProjection _)) = 𝟙 _ := by
    have h' := congrArg (mapHomotopyCategory (simplicialOvercategoryProjection _)).map
      (hκ.homMk_apexEdge_comp (SSet.yonedaEquiv i) (ev := ev) (by
        rw [← SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv i), Equiv.symm_apply_apply]
        exact h))
    simp only [Functor.map_comp, mapHomotopyCategory_map_homMk, CategoryTheory.Functor.map_id] at h'
    exact h'
  obtain ⟨ev₁, h₁⟩ := hev coprod.inl
  obtain ⟨ev₂, h₂⟩ := hev coprod.inr
  obtain ⟨S, hS, h⟩ := hlim.exists_isPullbackSquare_twoPoints hq h₁ h₂
  exact ⟨_, _, S, hS, h, hid h₁, hid h₂⟩

/-- **Products in a slice are fibre products.** Let `q` be a limit cone for a pair `(v, w)` of
objects of the slice of `C` over `y`, with projections `ev₁` and `ev₂`. Then the square in `C` with
sides `ev₁`, `ev₂` and the structure maps of `v` and `w` is a pullback square. -/
theorem IsLimitDiagram.exists_isPullbackSquare_pair
    {w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hlim : IsLimitDiagram q)
    (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const v) (SSet.const w))
    {ev₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) v}
    {ev₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) w}
    (h₁ : SSet.yonedaEquiv.symm ev₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ q)
    (h₂ : SSet.yonedaEquiv.symm ev₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ q) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ ∧
      IsSquareWithSides σ (ev₁.map (simplicialOvercategoryProjection _))
        (ev₂.map (simplicialOvercategoryProjection _)) (overVertexEdgeStruct y v)
        (overVertexEdgeStruct y w) := by
  have hs (u) : SSet.yonedaEquiv.symm (overVertexEdgeStruct y u).edge = overVertexEdge y u :=
    Equiv.symm_apply_apply _ _
  have hl {i : (Δ[0] : SSet.{u}) ⟶ twoPoints} {u} (hi : i ≫ simplicialJoinInr _ _ ≫ q =
      SSet.const u) : lowerLeg i ≫ overcategoryAmbientCone (SSet.const y) q =
        overVertexEdge y u := by
    rw [lowerLeg, Category.assoc, Category.assoc, simplicialJoinInr_overcategoryAmbientCone,
      ← overcategoryJoinDiagram_comp, hi, overVertexEdge,
      simplicialOvercategoryVertexEquiv_apply_val]
    exact congrArg (fun k ↦ _ ≫ overcategoryJoinDiagram _ k) (SSet.yonedaEquiv_symm_zero u).symm
  have key {e : (Δ[1] : SSet.{u}) ⟶ _} {f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
      (h : e ≫ pairConeIsoSquare.hom = f) :
      f ≫ pairConeIsoSquare.inv ≫ overcategoryAmbientCone (SSet.const y) q =
        e ≫ overcategoryAmbientCone (SSet.const y) q := by
    rw [← h, Category.assoc, Iso.hom_inv_id_assoc]
  refine ⟨pairConeIsoSquare.inv ≫ overcategoryAmbientCone (SSet.const y) q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isPullbackSquare_iff_pairCone, Iso.hom_inv_id_assoc]
    exact (isLimitDiagram_overcategory_iff _ q).1 hlim
  · rw [key upperLeg_inl, upperLeg_ambientCone, ← h₁, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [key upperLeg_inr, upperLeg_ambientCone, ← h₂, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [key lowerLeg_inl, hl (by rw [hq, coprod.inl_desc]), hs]
  · rw [key lowerLeg_inr, hl (by rw [hq, coprod.inr_desc]), hs]

private theorem exists_edge_leg {S E : SSet.{u}} {d : S ⟶ E}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ E} (hq : simplicialJoinInr _ _ ≫ q = d)
    (i : (Δ[0] : SSet.{u}) ⟶ S) {x : E _⦋0⦌} (hi : i ≫ d = SSet.const x) :
    ∃ ev : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q)) x,
      SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫ q := by
  refine ⟨Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫ q)) ?_ ?_,
      Equiv.symm_apply_apply _ _⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, ← Category.assoc,
      simplicialJoinInr_naturality, Category.assoc, hq, hi, SSet.yonedaEquiv_const]

/-- **Fibre products are products in a slice.** Conversely, every pullback square in `C`
```
z ⟶ b
|   |
a ⟶ y
```
is the image of a limit cone in the slice over `y` for the pair of objects `a ⟶ y` and `b ⟶ y`. -/
theorem IsPullbackSquare.exists_isLimitDiagram_pair {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsPullbackSquare σ) {z a b : C _⦋0⦌} {f' : Edge z a} {g' : Edge z b} {f : Edge a y}
    {g : Edge b y} (h : IsSquareWithSides σ f' g' f g) :
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶
          simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))
      (ev₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q))
        (overcategoryVertex f))
      (ev₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q))
        (overcategoryVertex g)),
      IsLimitDiagram q ∧ simplicialJoinInr _ _ ≫ q =
          coprod.desc (SSet.const (overcategoryVertex f)) (SSet.const (overcategoryVertex g)) ∧
        SSet.yonedaEquiv.symm ev₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ q ∧
        SSet.yonedaEquiv.symm ev₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ q ∧
        (ev₁.map (simplicialOvercategoryProjection _)).edge = f'.edge ∧
        (ev₂.map (simplicialOvercategoryProjection _)).edge = g'.edge := by
  let P : SSet.{u} := Δ[0]
  let c : simplicialJoin P (simplicialJoin twoPoints P) ⟶ C := pairConeIsoSquare.hom ≫ σ
  have hy : simplicialJoinInr twoPoints P ≫ simplicialJoinInr P _ ≫ c = SSet.const y := by
    have h₀ := congrArg (stdSimplex.δ 0 ≫ ·) h.bottom
    rw [Edge.δ_zero_yonedaEquiv_symm, ← Category.assoc] at h₀
    dsimp only [c, P]
    rw [← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u}) _), ← Category.assoc,
      corner_pairConeIsoSquare, ← SSet.yonedaEquiv_symm_zero y, h₀]
    congr 1
    apply square_vertex_ext
    rfl
  have hinr : simplicialJoinInr (simplicialJoin P twoPoints) P ≫ (joinAssoc P twoPoints P).hom =
      simplicialJoinInr twoPoints P ≫ simplicialJoinInr P _ := by
    rw [← Iso.eq_comp_inv, Category.assoc, inr_joinAssoc_inv, simplicialJoinInr_naturality,
      Category.id_comp]
  let q : simplicialJoin P twoPoints ⟶ simplicialOvercategory (SSet.const y : P ⟶ C) :=
    (simplicialOvercategoryHomEquiv _ _).symm ⟨(joinAssoc P twoPoints P).hom ≫ c, by
      rw [← Category.assoc, hinr, Category.assoc, hy]⟩
  have hqc : overcategoryAmbientCone (SSet.const y) q = pairConeIsoSquare.hom ≫ σ := by
    rw [overcategoryAmbientCone, overcategoryJoinDiagram, Equiv.apply_symm_apply,
      Iso.inv_hom_id_assoc]
  have hpt {i : (Δ[0] : SSet.{u}) ⟶ twoPoints} {d : C _⦋0⦌} {e : Edge d y}
      (he : lowerLeg i ≫ pairConeIsoSquare.hom ≫ σ = SSet.yonedaEquiv.symm e.edge) :
      i ≫ simplicialJoinInr _ _ ≫ q = SSet.const (overcategoryVertex e) := by
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    change overcategoryJoinDiagram _ _ = overcategoryJoinDiagram _ _
    have hv : overcategoryJoinDiagram (SSet.const y) (SSet.const (overcategoryVertex e)) =
        (simplicialJoinStdIso.{u} 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge := by
      rw [← SSet.yonedaEquiv_symm_zero (overcategoryVertex e)]
      exact (simplicialOvercategoryVertexEquiv_apply_val _ _).symm.trans
        (simplicialOvercategoryVertexEquiv_overcategoryVertex e)
    rw [overcategoryJoinDiagram_comp, ← simplicialJoinInr_overcategoryAmbientCone, hqc, hv, ← he,
      lowerLeg]
    simp only [Category.assoc]
    exact (Iso.hom_inv_id_assoc (simplicialJoinStdIso.{u} 0 0) _).symm
  have hi₁ : coprod.inl ≫ simplicialJoinInr _ _ ≫ q = SSet.const (overcategoryVertex f) :=
    hpt (by rw [← Category.assoc, lowerLeg_inl, h.bottom])
  have hi₂ : coprod.inr ≫ simplicialJoinInr _ _ ≫ q = SSet.const (overcategoryVertex g) :=
    hpt (by rw [← Category.assoc, lowerLeg_inr, h.right])
  obtain ⟨ev₁, h₁⟩ := exists_edge_leg (q := q) rfl coprod.inl hi₁
  obtain ⟨ev₂, h₂⟩ := exists_edge_leg (q := q) rfl coprod.inr hi₂
  have hleg {i : (Δ[0] : SSet.{u}) ⟶ twoPoints} {d : _} {ev : Edge (SSet.yonedaEquiv
      (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) d}
      (h : SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫ q) :
      SSet.yonedaEquiv.symm (ev.map (simplicialOvercategoryProjection _)).edge =
        upperLeg i ≫ pairConeIsoSquare.hom ≫ σ := by
    rw [← hqc, upperLeg_ambientCone, ← h, SSet.yonedaEquiv_symm_comp]
    rfl
  refine ⟨q, ev₁, ev₂, ?_, coprod.hom_ext ?_ ?_, h₁, h₂, ?_, ?_⟩
  · rw [isLimitDiagram_overcategory_iff, hqc]
    exact (isPullbackSquare_iff_pairCone σ).1 hσ
  · rw [hi₁, coprod.inl_desc]
  · rw [hi₂, coprod.inr_desc]
  · apply SSet.yonedaEquiv.symm.injective
    rw [hleg h₁, ← Category.assoc, upperLeg_inl, h.left]
  · apply SSet.yonedaEquiv.symm.injective
    rw [hleg h₂, ← Category.assoc, upperLeg_inr, h.top]

end SelfProduct

/-- Right fibrations, for example projections of slices, preserve and detect pullback squares. The
target is not assumed to have pullbacks. -/
theorem isPullbackSquare_comp_iff_of_isRightFibration {D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {F : C ⟶ D} (hF : IsRightFibration F)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : IsPullbackSquare (σ ≫ F) ↔ IsPullbackSquare σ := by
  rw [isPullbackSquare_iff_pairCone, isPullbackSquare_iff_pairCone, ← Category.assoc]
  exact (hF.isLimitDiagram_iff_comp_rightCone _).symm

/-! ### Squares with prescribed sides -/

/-- Swapping the two directions of a pullback square. -/
theorem IsSquareWithSides.swapSelfProduct {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) :
    IsSquareWithSides ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ s) xb xa bc ac := by
  constructor
  · rw [h.top, ← Category.assoc]; rfl
  · rw [h.left, ← Category.assoc]; rfl
  · rw [h.right, ← Category.assoc]; rfl
  · rw [h.bottom, ← Category.assoc]; rfl

/-- A square with prescribed sides commutes in the homotopy category. -/
theorem IsSquareWithSides.homMk_comp_eq {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) : homMk xa ≫ homMk ac = homMk xb ≫ homMk bc :=
  homMk_comp_eq_of_square h.left h.top h.bottom h.right

/-- Every cospan has a pullback square. Compare `exists_pullbackSquare_two_legs`, which gives the
square with its two legs in another form. -/
theorem exists_isPullbackSquare_isSquareWithSides [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {a b c : C _⦋0⦌} (ac : Edge a c)
    (bc : Edge b c) : ∃ (x : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b)
      (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C), IsPullbackSquare s ∧
        IsSquareWithSides s xa xb ac bc := by
  obtain ⟨P⟩ := nonempty_slicePullback hC ac
  let v := overcategoryVertex bc
  refine ⟨_, overVertexEdgeStruct a (P.functor.app (op ⦋0⦌) v),
    Edge.mk (P.edge v).edge (P.edge v).src_eq ((P.edge v).tgt_eq.trans
      (simplicialOvercategoryProjection_overcategoryVertex bc)), P.objectSquare v,
    P.isPullbackSquare_objectSquare v, P.yonedaEquiv_symm_overVertexEdgeStruct_functor v,
    (P.objectSquare_zero v).symm, (P.objectSquare_one v).symm, ?_⟩
  rw [← P.yonedaEquiv_symm_overVertexEdgeStruct v, overVertexEdgeStruct_overcategoryVertex]

private theorem isCartesianEdge_of_square [C.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    {v₀ v₁ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {F : Edge v₀ v₁}
    (hF : SSet.yonedaEquiv.symm F.edge = curry s) :
    IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F.edge) := by
  rw [hF, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
  exact hs

private theorem isIso_comp_congr {x y z x' y' z' : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {f' : Edge x' y'} {g' : Edge y' z'} (hf : f.edge = f'.edge) (hg : g.edge = g'.edge)
    (h : IsIso (homMk f ≫ homMk g)) : IsIso (homMk f' ≫ homMk g') := by
  obtain rfl : x = x' := by rw [← f.src_eq, hf, f'.src_eq]
  obtain rfl : y = y' := by rw [← f.tgt_eq, hf, f'.tgt_eq]
  obtain rfl : z = z' := by rw [← g.tgt_eq, hg, g'.tgt_eq]
  rwa [← Edge.ext hf, ← Edge.ext hg]

/-- **Pasting.** Let `s₁` and `s₂` be pullback squares with a common side `b ⟶ c`:
```
x ⟶ b ⟶ b'
|    |    |
a ⟶ c ⟶ c'
```
If the composite `a ⟶ c'` is an equivalence, then so is the composite `x ⟶ b'`. -/
theorem IsPullbackSquare.isIso_homMk_comp [C.Quasicategory]
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁)
    (hs₂ : IsPullbackSquare s₂) {x a b c b' c' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {bb : Edge b b'} {cc : Edge c c'} {bc' : Edge b' c'}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc bb cc bc')
    (h : IsIso (homMk ac ≫ homMk cc)) : IsIso (homMk xb ≫ homMk bb) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨w₀, w₁, F₂, hF₂, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain rfl : v₁ = w₀ := arrowVertex_ext (h₁₃.symm.trans h₂₀)
  obtain ⟨G, hG⟩ := exists_edge_of_homotopyCategory_hom (homMk F₁ ≫ homMk F₂)
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hG.symm
  have hG' : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm G.edge) := by
    have key := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1)
      (SSet.yonedaEquiv.symm t.simplex) (by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]; exact isCartesianEdge_of_square hs₂ hF₂)
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, t.d₂] at key
    exact key.1 (isCartesianEdge_of_square hs₁ hF₁)
  have hmap (i : Fin 2) : homMk (F₁.map (arrowEndpoint C i)) ≫ homMk (F₂.map (arrowEndpoint C i)) =
      homMk (G.map (arrowEndpoint C i)) := HomotopyCategory.homMk_comp_homMk (t.map _)
  have hiso : IsIso (homMk G) := (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map _ G).2
    ⟨hG', by rw [← hmap]; exact isIso_comp_congr h₁₂ h₂₂ h⟩
  refine isIso_comp_congr h₁₁.symm h₂₁.symm ?_
  rw [hmap]
  exact Functor.map_isIso (SSet.hoFunctor.map (arrowEndpoint C 0)).toFunctor (homMk G)

/-- **Uniqueness of pullbacks.** Two pullback squares over the same cospan have equivalent left
sides. -/
theorem IsPullbackSquare.areHomotopic_left [C.Quasicategory]
    {s s' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    (hs' : IsPullbackSquare s') {x x' a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {xa' : Edge x' a} {xb' : Edge x' b} {ac : Edge a c}
    {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc)
    (h' : IsSquareWithSides s' xa' xb' ac bc) :
    AreHomotopic (SSet.yonedaEquiv.symm xa.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm xa'.edge) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  obtain ⟨v₀, v₁, F, hF, h₀, -, h₂, h₃⟩ := exists_edge_of_square h.left h.top h.bottom h.right
  obtain ⟨w₀, w₁, F', hF', h₀', -, h₂', h₃'⟩ :=
    exists_edge_of_square h'.left h'.top h'.bottom h'.right
  obtain rfl : v₁ = w₁ := arrowVertex_ext (h₃.symm.trans h₃')
  have hc := isCartesianEdge_of_square hs hF
  have hc' := isCartesianEdge_of_square hs' hF'
  obtain ⟨τ, hτ₀, hτ₁, hτ⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint C 1) hc'
    (e := SSet.yonedaEquiv.symm F.edge)
    (by rw [F.δ_zero_yonedaEquiv_symm, F'.δ_zero_yonedaEquiv_symm])
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
        exact congrArg _ (h₂'.symm.trans h₂))
  let D : Edge v₀ w₀ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
      Category.assoc, hτ₁, F.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
      Category.assoc, hτ₀, F'.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hD : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm D.edge) := by
    refine (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact hc')).2 (by rw [hτ₁]; exact hc) |> fun k ↦ ?_
    exact (Equiv.symm_apply_apply _ _).symm ▸ k
  have hD' : IsIso (homMk D) := by
    refine (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map _ D).2 ⟨hD, ?_⟩
    refine isIso_homMk_of_edge_eq _ _ ?_ (isEquivalenceEdge_comp_const (stdSimplex.σ 0)
      (stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C 1))
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp (stdSimplex.δ 2 ≫ τ) (arrowEndpoint C 1))
    rw [Edge.mk'_edge, Category.assoc, hτ, ← Category.assoc (stdSimplex.δ 2),
      stdSimplex_δ_two_comp_σ_zero, Category.assoc]
  have hi (i : Fin 2) : IsIso (homMk (D.map (arrowEndpoint C i))) :=
    Functor.map_isIso (SSet.hoFunctor.map (arrowEndpoint C i)).toFunctor (homMk D)
  have := hi 0
  have := hi 1
  rw [h₀, h₀']
  exact areHomotopic_of_commSq (asIso (homMk (D.map (arrowEndpoint C 0))))
    (asIso (homMk (D.map (arrowEndpoint C 1)))) (by
      rw [arrowVertexEdge_eq_evaluatedEdge, arrowVertexEdge_eq_evaluatedEdge]
      exact (arr_square D).symm)

/-- **Sections and diagonals.** Let
```
Q ⟶ w
|     |
w ⟶ y
```
be a pullback square with both sides `p`, so that `Q` is the self-product of `w` over `y`, and let
`δ : w ⟶ Q` be the diagonal. Let `s : y ⟶ w` be a section of `p` and let `b : a ⟶ Q` be the base
change of `s` along the first projection `Q ⟶ w`. In formulas, `b` is `t ↦ (s (p t), t)`. Then the
base change of `δ` along `b` is equivalent to `s`. -/
theorem IsPullbackSquare.exists_section_eq_baseChange_diagonal [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hS : IsPullbackSquare S) {y w Q : C _⦋0⦌} {q₁ q₂ : Edge Q w} {p : Edge w y}
    (h : IsSquareWithSides S q₁ q₂ p p) {δ : Edge w Q} (hδ₁ : homMk δ ≫ homMk q₁ = 𝟙 _)
    (hδ₂ : homMk δ ≫ homMk q₂ = 𝟙 _) {s : Edge y w} (hs : homMk s ≫ homMk p = 𝟙 _) :
    ∃ (a r : C _⦋0⦌) (b : Edge a Q) (f : Edge a y) (ρ : Edge r a) (d : Edge r w)
      (S₁ S₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      (IsPullbackSquare S₁ ∧ IsSquareWithSides S₁ b f q₁ s) ∧
      (IsPullbackSquare S₂ ∧ IsSquareWithSides S₂ ρ d b δ) ∧
      AreHomotopic (SSet.yonedaEquiv.symm ρ.edge : (Δ[1] : SSet.{u}) ⟶ C)
        (SSet.yonedaEquiv.symm s.edge) := by
  obtain ⟨a, b, f, S₁, hS₁, h₁⟩ := exists_isPullbackSquare_isSquareWithSides hC q₁ s
  obtain ⟨r, ρ, d, S₂, hS₂, h₂⟩ := exists_isPullbackSquare_isSquareWithSides hC b δ
  have i₁ : IsIso (homMk b ≫ homMk q₂) :=
    ((isPullbackSquare_swap S₁).2 hS₁).isIso_homMk_comp hS h₁.swapSelfProduct h
      (by rw [hs]; infer_instance)
  have i₂ : IsIso (homMk ρ ≫ homMk f) :=
    ((isPullbackSquare_swap S₂).2 hS₂).isIso_homMk_comp hS₁ h₂.swapSelfProduct h₁
      (by rw [hδ₁]; infer_instance)
  refine ⟨a, r, b, f, ρ, d, S₁, S₂, ⟨hS₁, h₁⟩, ⟨hS₂, h₂⟩,
    areHomotopic_of_commSq (asIso (homMk ρ ≫ homMk f)) (asIso (homMk b ≫ homMk q₂)) ?_⟩
  dsimp only [asIso_hom]
  rw [← Category.assoc, h₂.homMk_comp_eq, Category.assoc, hδ₂, Category.assoc,
    ← h₁.homMk_comp_eq, ← Category.assoc, h₂.homMk_comp_eq, Category.assoc, hδ₁]

end

end HigherToposTheory
