module

public import HigherToposTheory.Chapter4.DiagramDecompositionExtension
import all HigherToposTheory.Chapter4.DiagramDecompositionExtension

/-!
# Vertices of the cells of the decomposition simplicial set

The restriction of a join cell of `K_F` (HTT Proposition 4.2.3.4) to a vertex of its
suffix is the cone at that vertex, with base transported along the chain
(`cellMap_vertex`), and the suffix of a cell is the simplex of `N(I)` represented by its
chain (`concreteJoinInr_cellMap`). These lemmas are used for directed poset covers.
-/

@[expose] public section

universe u

open CategoryTheory Opposite SimplexCategory Limits
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape BlockOperator reindex)
open LeanFormalizations.Quasicategories (UniqueMixedSimplices isInitial_iff_boundary
  boundaryFirstVertex)

namespace HigherToposTheory.DiagramDecomposition

noncomputable section

section Cells

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)

/-- The map of point diagrams induced by a map of their bases. -/
private def pointMap {B D : SSet.{u}} (f : B ⟶ D) : DiagramHom (pointDiagram B) (pointDiagram D) where
  base := f
  index := 𝟭 _
  lift _ := f
  lift_hom _ := by
    change f ≫ 𝟙 D = 𝟙 B ≫ f
    rw [Category.id_comp, Category.comp_id]
  lift_naturality _ := by
    change 𝟙 B ≫ f = f ≫ 𝟙 D
    rw [Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The point diagram comparison with the right cone is natural in its base. -/
private theorem pointMap_coneComparison {B D : SSet.{u}} (f : B ⟶ D) :
    coneComparison B ≫ (pointMap f).map =
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneComparison D := by
  have hu : LeanFormalizations.Quasicategories.UniqueMixedSimplices
      (f ≫ prefixInclusion (pointDiagram D)) (conePoint D) := by
    intro p q x y
    simpa only [Category.assoc] using uniqueMixedSimplices_pointDiagram (x ≫ f) y
  have hl₁ : simplicialJoinInl B Δ[0] ≫ coneComparison B ≫ (pointMap f).map =
      f ≫ prefixInclusion (pointDiagram D) := by
    rw [← Category.assoc, simplicialJoinInl_coneComparison]
    exact (pointMap f).prefixInclusion_comp_map
  have hl₂ : simplicialJoinInl B Δ[0] ≫
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneComparison D =
      f ≫ prefixInclusion (pointDiagram D) := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      simplicialJoinInl_coneComparison]
  have hr₁ : simplicialJoinInr B Δ[0] ≫ coneComparison B ≫ (pointMap f).map = conePoint D := by
    rw [← Category.assoc, simplicialJoinInr_coneComparison, SSet.const_comp]
    exact congrArg SSet.const ((pointMap f).map_vertex _)
  have hr₂ : simplicialJoinInr B Δ[0] ≫
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneComparison D = conePoint D := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      simplicialJoinInr_coneComparison]
  exact hu.existsUnique.unique ⟨hl₁, hr₁⟩ ⟨hl₂, hr₂⟩

private theorem reindex_vertex {n l : ℕ} (σ : ComposableArrows I n) (j : Fin (n + 1))
    (d : (Δ[0] : SSet.{u}) _⦋l⦌) :
    reindex σ (SSet.stdSimplex.asOrderHom
        ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)).app _ d)) =
      (Functor.const _).obj (σ.obj j) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    change σ.map (𝟙 _) = eqToHom rfl ≫ 𝟙 (σ.obj j) ≫ eqToHom rfl
    simp

private theorem concreteJoinMapRight_vertex_cellMap {n : ℕ} (σ : ComposableArrows I n)
    (j : Fin (n + 1)) :
    concreteJoinMapRight (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)) ≫ cellMap F σ =
      cellMap (pointDiagram (F.obj (σ.obj 0)).left) (ComposableArrows.mk₀ ⟨⟨⟩⟩) ≫
        (pointMap (chainMap F σ (Fin.zero_le j))).map ≫ (pointHom F (σ.obj j)).map := by
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  rintro ⟨s, hs, d⟩
  cases s with
  | leftOnly k =>
    exact congrArg (CutFamily.Simplex.mk (D := cutFamily F) _ hs)
      (chainMap_hom_app (F := F) σ _ d).symm
  | rightOnly l =>
    exact congrArg (CutFamily.Simplex.mk (D := cutFamily F) _ hs) (reindex_vertex σ j d)
  | mixed k l =>
    refine congrArg (CutFamily.Simplex.mk (D := cutFamily F) _ hs)
      (MixedData.ext_of_heq F (reindex_vertex σ j d.2) (heq_of_eq ?_))
    let L := (F.obj (σ.obj 0)).left
    change (chainMap F σ (Fin.zero_le j)).app _ d.1 =
      (chainMap F σ (Fin.zero_le j)).app _ ((chainMap (pointDiagram L)
        (ComposableArrows.mk₀ ⟨⟨⟩⟩) (le_refl 0)).app _ d.1)
    rw [chainMap_self]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of a join cell to a vertex of its suffix is the cone at that vertex,
with its base transported by the corresponding arrow of the chain. -/
theorem cellMap_vertex {n : ℕ} (σ : ComposableArrows I n) (j : Fin (n + 1)) :
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)) ≫
      concreteJoinComparison (F.obj (σ.obj 0)).left Δ[n] ≫ cellMap F σ =
      simplicialJoinBifunctor.map (chainMap F σ (Fin.zero_le j) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        coneMap F (σ.obj j) := by
  rw [← Category.assoc, concreteJoinComparison_naturality, Category.assoc,
    concreteJoinMapRight_vertex_cellMap, ← Category.assoc]
  let L := (F.obj (σ.obj 0)).left
  have hc : concreteJoinComparison L Δ[0] ≫
      cellMap (pointDiagram L) (ComposableArrows.mk₀ ⟨⟨⟩⟩) = coneComparison L :=
    (concreteJoinComparison_cellMap (pointDiagram L) ⟨⟨⟩⟩).trans (coneMap_pointDiagram L)
  rw [hc, ← Category.assoc, pointMap_coneComparison, Category.assoc]
  rfl

/-- The suffix of a join cell is the simplex of the indexing nerve represented by its chain. -/
theorem concreteJoinInr_cellMap {n : ℕ} (σ : ComposableArrows I n) :
    concreteJoinInr ≫ cellMap F σ = SSet.yonedaEquiv.symm σ ≫ nerveInclusion F := by
  apply SSet.hom_ext
  rintro ⟨m⟩
  apply ConcreteCategory.hom_ext
  intro y
  change _ = (nerveInclusion F).app (op m) ((SSet.yonedaEquiv.symm σ).app (op m) y)
  rfl


end Cells

end

end HigherToposTheory.DiagramDecomposition
