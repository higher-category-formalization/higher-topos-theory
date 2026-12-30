module

public import HigherToposTheory.Chapter7.ToposSquareCoherence
public import HigherToposTheory.Chapter6.RTopPullbacks.UnconditionalRTopPullbacks
public import HigherToposTheory.Chapter6.LeftExactLocalizations.VerticalPullbackPrism
public import HigherToposTheory.Chapter6.LeftExactLocalizations.ExactCospanPullback
public import HigherToposTheory.Chapter6.LeftExactLocalizations.RelativePrismComposition
import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison

/-!
# Composites of Proper Geometric Morphisms (HTT Proposition 7.3.1.6(4))

This module completes the proof of
[HTT Proposition 7.3.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=770)
(April 9, 2017, printed p. 752), clause (4): a composite of proper geometric morphisms of
∞-topoi is proper.

`HigherToposTheory.ProperGeometricMorphisms.isProperGeometricMorphism_comp` reduces clause (4) to
two inputs. The prism coherence is `ToposSquareCoherence.toposPrismCoherence`. The remaining grid
input `HasCompositionGrids p q` is proved here from the existence of pullbacks in `RTop`
(HTT Proposition 6.3.4.6, `HigherToposTheory.admitsPullbacks_rTop`):

* `hasCompositionGrids`: given a Cartesian rectangle `R` whose right edge is `q_* ∘ p_*`, we choose
  a 2-simplex of `RTop` exhibiting the composite, pull back `q_*` along the bottom row of `R` one
  square at a time, and complete each column to a prism whose upper square is a pullback by the
  pasting law. The two prisms and `R` glue to a grid `Δ[2] × Δ[2] ⟶ RTop`.
* `isProperGeometricMorphism_comp`: **HTT Proposition 7.3.1.6(4)** with no hypotheses.
-/

public section

open CategoryTheory MonoidalCategory SSet
open LeanFormalizations.Quasicategories
  (leftCylinderEndpoint ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.ProperGeometricMorphismComposition

local notation "I" => Δ[1]
local notation "J" => Δ[2]

/-- Every cospan in `rTop.{u}` admits an ∞-limit (HTT Proposition 6.3.4.6). -/
private theorem rTop_cospan_limits :
    ∀ p : (Λ[2, 2] : SSet.{u + 2}) ⟶ rTop.{u}, ∃ c, IsInfinityLimit p c := by
  intro p
  obtain ⟨q, hq, hlim⟩ := admitsPullbacks_rTop.{u} p
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩
  have hc : (simplicialOvercategoryVertexEquiv p c).val = q :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
  exact ⟨c, (isInfinityLimit_iff_isLimitDiagram p c).2 (hc.symm ▸ hlim)⟩

/-- A 2-simplex of `rTop.{u}` with edges `p_*`, `q_*` and `q_* ∘ p_*`. -/
private theorem exists_compTriangle {X Y Z : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) (q : GeometricMorphism.{u, u + 1} Y Z) :
    ∃ T : (J : SSet.{u + 2}) ⟶ rTop.{u},
      stdSimplex.δ (2 : Fin 3) ≫ T = geometricMorphismEdge p ∧
      stdSimplex.δ (0 : Fin 3) ≫ T = geometricMorphismEdge q ∧
      stdSimplex.δ (1 : Fin 3) ≫ T = geometricMorphismEdge (p.comp q) := by
  have hfac := RTopPullbacks.homMk_rTopSide_comp p q (p.comp q) (AreHomotopic.refl _)
  have hm := congrArg (homotopyCategoryIsoEdgeHomotopyCategory _).hom.toFunctor.map hfac
  rw [Functor.map_comp, homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
    homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
    homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at hm
  let c : Edge.CompStruct (RTopPullbacks.rTopSide p) (RTopPullbacks.rTopSide q)
      (RTopPullbacks.rTopSide (p.comp q)) :=
    Edge.CompStruct.ofTruncated (Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hm)
  refine ⟨yonedaEquiv.symm c.simplex, ?_, ?_, ?_⟩
  · rw [c.δ_two_yonedaEquiv_symm, RTopPullbacks.rTopSide_edge]
  · rw [c.δ_zero_yonedaEquiv_symm, RTopPullbacks.rTopSide_edge]
  · rw [c.δ_one_yonedaEquiv_symm, RTopPullbacks.rTopSide_edge]

/-! ### Vertex and edge bookkeeping -/

/-- Equality of maps between products of standard simplices, checked on vertices. -/
local macro "grid_tac" : tactic =>
  `(tactic| (apply CartesianMonoidalCategory.hom_ext <;>
    (simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd, leftCylinderEndpoint, leftSquareInclusion,
      rightSquareInclusion, CartesianMonoidalCategory.tensorHom_fst,
      CartesianMonoidalCategory.tensorHom_snd, Category.id_comp, Category.comp_id]) <;>
     (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t <;> rfl)))

private theorem endpoint_natural (i : Fin 2) {T U : SSet.{u + 2}} (f : T ⟶ U) :
    f ≫ leftCylinderEndpoint i U = leftCylinderEndpoint i T ≫ ((I : SSet.{u + 2}) ◁ f) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]

private theorem vertex_bottom_right :
    stdSimplex.δ (0 : Fin 2) ≫ (SSet.ι₁ : (I : SSet.{u + 2}) ⟶ I ⊗ I) =
      stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 (I : SSet.{u + 2}) := by
  grid_tac

private theorem vertex_bottom_left :
    stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 0 (I : SSet.{u + 2}) =
      stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₁ : (I : SSet.{u + 2}) ⟶ I ⊗ I) := by
  grid_tac

private theorem vertex_middle :
    stdSimplex.δ (0 : Fin 2) ≫ (SSet.ι₁ : (I : SSet.{u + 2}) ⟶ I ⊗ I) ≫ leftSquareInclusion =
      stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₁ : (I : SSet.{u + 2}) ⟶ I ⊗ I) ≫
        rightSquareInclusion := by
  grid_tac

private theorem middle_column :
    leftCylinderEndpoint 0 (I : SSet.{u + 2}) ≫ rightSquareInclusion =
      leftCylinderEndpoint 1 (I : SSet.{u + 2}) ≫ leftSquareInclusion := by
  grid_tac

private theorem last_vertex :
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) : (Δ[0] : SSet.{u + 2}) ⟶ J) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl

/-- The square of a grid in columns `a` and rows `k`. -/
private theorem square_comp_grid {a k : Fin 3} {incl : (I : SSet.{u + 2}) ⊗ I ⟶ J ⊗ I}
    (hincl : incl = stdSimplex.δ a ▷ (I : SSet.{u + 2}))
    (G : (J : SSet.{u + 2}) ⊗ J ⟶ rTop.{u}) :
    incl ≫ (((J : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ G) =
      ((I : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ ((stdSimplex.δ a ▷ (J : SSet.{u + 2})) ≫ G) := by
  subst hincl
  rw [← Category.assoc, ← Category.assoc, ← whisker_exchange]

/-! ### The grid input -/

/-- **Grid input to HTT Proposition 7.3.1.6(4).** For all geometric morphisms `p_* : X ⟶ Y` and
`q_* : Y ⟶ Z`, every Cartesian rectangle in `RTop` with right edge `q_* ∘ p_*` is the outer
rectangle of a grid whose upper and lower rectangles are Cartesian with right edges `p_*` and
`q_*`. The grid is built from pullbacks in `RTop` (HTT Proposition 6.3.4.6). -/
theorem hasCompositionGrids {X Y Z : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) (q : GeometricMorphism.{u, u + 1} Y Z) :
    HasCompositionGrids p q := by
  intro R ⟨hL, hRt⟩ hEdge
  obtain ⟨Tr, hTr₂, hTr₀, hTr₁⟩ := exists_compTriangle p q
  have hSRcol : leftCylinderEndpoint 1 I ≫ rightSquareInclusion ≫ R =
      geometricMorphismEdge (p.comp q) := hEdge
  -- The lower right square: the pullback of `q_*` along the bottom row of the right square.
  obtain ⟨BR, hBR, hBRrow, hBRcol⟩ := exists_pullbackSquare_two_legs rTop_cospan_limits
    (SSet.ι₁ ≫ rightSquareInclusion ≫ R) (geometricMorphismEdge q) (by
      rw [← Category.assoc, vertex_bottom_right, Category.assoc, hSRcol, ← hTr₁, ← hTr₀,
        ← Category.assoc, ← Category.assoc, last_vertex])
  obtain ⟨QR, hQR₀, hQR₁, hQRcol, hQR₂⟩ :=
    exists_verticalPullbackPrism_of_triangle (rightSquareInclusion ≫ R) BR Tr hRt hBR
      hBRrow.symm (hTr₀.trans hBRcol.symm) (hTr₁.trans hSRcol.symm)
  -- The lower left square: the pullback of the left edge of `BR` along the bottom row.
  obtain ⟨BL, hBL, hBLrow, hBLcol⟩ := exists_pullbackSquare_two_legs rTop_cospan_limits
    (SSet.ι₁ ≫ leftSquareInclusion ≫ R) (leftCylinderEndpoint 0 I ≫ BR) (by
      rw [← Category.assoc (stdSimplex.δ 0) (leftCylinderEndpoint 0 _), vertex_bottom_left,
        Category.assoc, hBRrow, reassoc_of% vertex_middle])
  have hTL₀ : stdSimplex.δ (0 : Fin 3) ≫ leftCylinderEndpoint 0 J ≫ QR =
      leftCylinderEndpoint 1 I ≫ BL := by
    rw [hBLcol, ← hQR₀, ← Category.assoc, endpoint_natural, Category.assoc]
  have hTL₁ : stdSimplex.δ (1 : Fin 3) ≫ leftCylinderEndpoint 0 J ≫ QR =
      leftCylinderEndpoint 1 I ≫ leftSquareInclusion ≫ R := by
    rw [← Category.assoc, endpoint_natural, Category.assoc, hQR₁, ← Category.assoc,
      middle_column, Category.assoc]
  obtain ⟨QL, hQL₀, hQL₁, hQLcol, hQL₂⟩ :=
    exists_verticalPullbackPrism_of_triangle (leftSquareInclusion ≫ R) BL
      (leftCylinderEndpoint 0 J ≫ QR) hL hBL hBLrow.symm hTL₀ hTL₁
  -- Glue the two prisms along their common column, over the outer rectangle `R`.
  obtain ⟨T, hT₂, hT₀, hT₁⟩ := exists_cylinderTriangle_relative (stdSimplex.δ (1 : Fin 3))
    ((β_ (J : SSet.{u + 2}) I).hom ≫ QL) ((β_ (J : SSet.{u + 2}) I).hom ≫ QR)
    (by
      rw [← Category.assoc, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint,
        ι₀_braiding_eq_leftCylinderEndpoint, hQLcol])
    ((β_ (I : SSet.{u + 2}) J).hom ≫ R)
    (by
      rw [← Category.assoc, BraidedCategory.braiding_naturality_right, ← Category.assoc,
        BraidedCategory.braiding_naturality_left, Category.assoc, Category.assoc, hQL₁,
        leftSquareInclusion, tensorHom_id])
    (by
      rw [← Category.assoc, BraidedCategory.braiding_naturality_right, ← Category.assoc,
        BraidedCategory.braiding_naturality_left, Category.assoc, Category.assoc, hQR₁,
        rightSquareInclusion, tensorHom_id])
  let G : (J : SSet.{u + 2}) ⊗ J ⟶ rTop.{u} := (β_ (J : SSet.{u + 2}) J).hom ≫ T
  have hRow (k : Fin 3) : ((J : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ G =
      (β_ (J : SSet.{u + 2}) I).hom ≫ (stdSimplex.δ k ▷ (J : SSet.{u + 2})) ≫ T := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc]
  have hColL : (stdSimplex.δ (2 : Fin 3) ▷ (J : SSet.{u + 2})) ≫ G = QL := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc, hT₂,
      SymmetricCategory.symmetry_assoc]
  have hColR : (stdSimplex.δ (0 : Fin 3) ▷ (J : SSet.{u + 2})) ≫ G = QR := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc, hT₀,
      SymmetricCategory.symmetry_assoc]
  have hLeft (k : Fin 3) : leftSquareInclusion ≫ (((J : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ G) =
      ((I : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ QL := by
    rw [square_comp_grid (a := 2) (by rw [leftSquareInclusion, tensorHom_id]), hColL]
  have hRight (k : Fin 3) : rightSquareInclusion ≫ (((J : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ G) =
      ((I : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ QR := by
    rw [square_comp_grid (a := 0) (by rw [rightSquareInclusion, tensorHom_id]), hColR]
  refine ⟨G, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [gridOuterRectangle, hRow, hT₁, SymmetricCategory.symmetry_assoc]
  · rw [gridTopRectangle, hLeft]; exact hQL₂
  · rw [gridTopRectangle, hRight]; exact hQR₂
  · rw [rectangleRightEdge, gridTopRectangle, hRight, squareRightEdge, ← Category.assoc,
      ← endpoint_natural, Category.assoc, hQRcol, hTr₂]
  · rw [gridBottomRectangle, hLeft, hQL₀]; exact hBL
  · rw [gridBottomRectangle, hRight, hQR₀]; exact hBR
  · rw [rectangleRightEdge, gridBottomRectangle, hRight, hQR₀, squareRightEdge, hBRcol]

/-- **HTT Proposition 7.3.1.6(4).** If `p_* : X ⟶ Y` and `q_* : Y ⟶ Z` are proper geometric
morphisms of ∞-topoi, then so is the composite `q_* ∘ p_*`. -/
theorem isProperGeometricMorphism_comp {X Y Z : SSet.{u + 1}}
    {p : GeometricMorphism.{u, u + 1} X Y} {q : GeometricMorphism.{u, u + 1} Y Z}
    (hp : IsProperGeometricMorphism p) (hq : IsProperGeometricMorphism q) :
    IsProperGeometricMorphism (p.comp q) :=
  ToposSquareCoherence.isProperGeometricMorphism_comp_of_hasCompositionGrids hp hq
    (hasCompositionGrids p q)

end HigherToposTheory.ProperGeometricMorphismComposition
