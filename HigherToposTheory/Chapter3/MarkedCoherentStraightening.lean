module

public import HigherToposTheory.Chapter3.StraighteningJoinedSimplices
public import HigherToposTheory.Chapter3.MarkedInternalHom
public import HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
public import HigherToposTheory.Chapter1.CoherentTriangleHom
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over

/-!
# Marked coherent straightening

In [HTT Definition 3.2.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=189),
the long Hom edge of the joined triangle specifies a mark. The actual enriched
action transports this edge to each value of the straightened diagram.

To verify that these translates contain every degenerate edge, we first split
each degree-zero path to the apex of a joined ordinal at its last old vertex.
The colimit of the joined simplices in the category under the apex, followed
by the relative-cone pushout, extends this factorization to the original
straightening values. The collapsed triangle of a degenerate input edge then
gives the degenerate edge at the corresponding joined vertex.
-/

open CategoryTheory Limits Opposite SSet
open CategoryTheory.EnrichedCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial MonoidalCategory

public section

universe u

noncomputable section

namespace HigherToposTheory

variable {X Y S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

private abbrev straighteningRealizedVertex {Z : SSet.{u}} (x : Z _⦋0⦌) : coherentRealization.obj Z :=
  vertex coherentRealization coherentRealizationObjectsIso x

private abbrev standardVertex (n : ℕ) (i : Fin (n + 1)) :
    coherentRealization.{u}.obj (Δ[n] : SSet.{u}) :=
  straighteningRealizedVertex (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))

set_option backward.isDefEq.respectTransparency false in
private theorem standardVertex_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (coherentRealization.map (stdSimplex.map f)).obj (standardVertex m i) =
      standardVertex n (f.toOrderHom i) := by
  unfold standardVertex
  rw [vertex_map, ← stdSimplex.objEquiv_symm_comp]
  rfl

private theorem triangleVertex_eq (i : Fin 3) :
    coherentTriangleVertex.{u} i = standardVertex 2 i := by
  have h := congrArg (coherentRealizationObjectsIso.inv.app (Δ[2] : SSet.{u}))
    (coherentTriangleVertex_label i)
  exact (ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app _)
    (coherentTriangleVertex i)).symm.trans h

/-- The old label of a vertex of the original simplicial set. -/
def straighteningLabel (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (x : X _⦋0⦌) : B :=
  φ.obj (straighteningRealizedVertex (p.app (op ⦋0⦌) x))

/-- The label is computed by realizing the image of the original vertex. -/
theorem straighteningLabel_eq (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (x : X _⦋0⦌) :
    straighteningLabel p φ x =
      φ.obj (vertex coherentRealization coherentRealizationObjectsIso (p.app (op ⦋0⦌) x)) := by
  unfold straighteningLabel
  rfl

/-- The source label of the marked edge in the actual straightened presheaf. -/
abbrev straighteningEdgeLabel (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) : B :=
  straighteningLabel p φ (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f))

set_option backward.isDefEq.respectTransparency false in
/-- The first triangle object is the original source label included in the relative cone. -/
theorem straighteningJoinedEdge_obj_source (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (straighteningJoinedSimplex p φ f).obj (coherentTriangleVertex 0) =
      (coherentRelativeConeBase p φ).obj (straighteningEdgeLabel p φ f) := by
  let j := AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌
  have hv : (coherentRealization.map (stdSimplex.map j)).obj (standardVertex 1 0) =
      coherentTriangleVertex 0 := by
    rw [triangleVertex_eq, standardVertex_map]
    rfl
  rw [← hv]
  change (coherentRealization.map (stdSimplex.map j) ≫
    straighteningJoinedSimplex p φ f).obj (standardVertex 1 0) = _
  rw [straighteningJoinedSimplex_oldFace]
  change (coherentRelativeConeBase p φ).obj
    (φ.obj ((coherentRealization.map (f ≫ p)).obj (standardVertex 1 0))) = _
  congr 2
  rw [vertex_map, ← SSet.yonedaEquiv_map, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
    ext i
    fin_cases i
    rfl
  rw [h, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The last triangle object is the apex of the relative cone. -/
theorem straighteningJoinedEdge_obj_target (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (straighteningJoinedSimplex p φ f).obj (coherentTriangleVertex 2) =
      coherentRelativeConeApex p φ := by
  rw [triangleVertex_eq]
  have h : AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ =
      SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 := by
    ext i
    fin_cases i
    rfl
  simpa only [h, SSet.yonedaEquiv_map, standardVertex] using
    straighteningJoinedSimplex_apex p φ f

/-- The actual edge of the straightened value coming from the long Hom of the joined triangle. -/
def straighteningJoinedEdge (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value
      (straighteningEdgeLabel p φ f) :=
  coherentTriangleHomEdge ≫ homMap (straighteningJoinedSimplex p φ f)
    (straighteningJoinedEdge_obj_source p φ f) (straighteningJoinedEdge_obj_target p φ f)

/-- The joined edge is the image of the long triangle Hom edge with its endpoints
identified in the relative cone. -/
theorem straighteningJoinedEdge_eq (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    straighteningJoinedEdge p φ f =
      coherentTriangleHomEdge ≫ homMap (straighteningJoinedSimplex p φ f)
        (straighteningJoinedEdge_obj_source p φ f) (straighteningJoinedEdge_obj_target p φ f) := by
  unfold straighteningJoinedEdge
  rfl

/-- A map over the base leaves the source label of an input edge unchanged. -/
theorem straighteningEdgeLabel_map {p : X ⟶ S} {q : Y ⟶ S}
    (φ : coherentRealization.obj S ⟶ B) (m : Over.mk p ⟶ Over.mk q)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    straighteningEdgeLabel q φ (f ≫ m.left) = straighteningEdgeLabel p φ f := by
  have h : m.left ≫ q = p := Over.w m
  have hh : (stdSimplex.δ 1 ≫ f ≫ m.left) ≫ q = (stdSimplex.δ 1 ≫ f) ≫ p := by
    simp only [Category.assoc, h]
  unfold straighteningEdgeLabel straighteningLabel
  simp only [← SSet.yonedaEquiv_comp, hh]

set_option backward.isDefEq.respectTransparency false in
/-- A probe map over the base transports the actual long Hom edge into the edge
defined by the image of the original marked edge. -/
theorem straighteningJoinedEdge_naturality {p : X ⟶ S} {q : Y ⟶ S}
    (φ : coherentRealization.obj S ⟶ B) (m : Over.mk p ⟶ Over.mk q)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    straighteningJoinedEdge p φ f ≫ SimplicialPresheafDiagram.component
      ((coherentStraighteningFunctor φ).map m) (straighteningEdgeLabel p φ f) =
      straighteningJoinedEdge q φ (f ≫ m.left) ≫
        eqToHom (congrArg (coherentStraighteningPresheaf q φ).value
          (straighteningEdgeLabel_map φ m f)) := by
  have h : m.left ≫ q = p := Over.w m
  let T := coherentRelativeConeMap m.left h φ
  have hc : T.obj ((coherentRelativeConeBase p φ).obj (straighteningEdgeLabel p φ f)) =
      (coherentRelativeConeBase q φ).obj (straighteningEdgeLabel p φ f) :=
    congrArg (fun k : B ⟶ coherentRelativeCone q φ ↦ k.obj (straighteningEdgeLabel p φ f))
      (coherentRelativeConeMap_base m.left h φ)
  have hd := coherentRelativeConeMap_apex φ m.left h
  have hn := homMap_comp (straighteningJoinedSimplex_naturality φ f m.left h)
    (straighteningJoinedEdge_obj_source p φ f) (straighteningJoinedEdge_obj_target p φ f) hc hd
    ((straighteningJoinedEdge_obj_source q φ (f ≫ m.left)).trans
      (congrArg (coherentRelativeConeBase q φ).obj (straighteningEdgeLabel_map φ m f)))
    (straighteningJoinedEdge_obj_target q φ (f ≫ m.left))
  rw [coherentStraighteningFunctor_map_component]
  change straighteningJoinedEdge p φ f ≫ homMap T hc hd = _
  unfold straighteningJoinedEdge
  rw [Category.assoc, hn, Category.assoc]
  simp [homMap, Category.assoc, eqToHom_trans]

section JoinedVertices

open SimplicialThickening
open AugmentedSimplexCategory (tensorHomOf)

/-- The joined diagram in the ordinal thickening of its indexing simplex. -/
abbrev straighteningJoinedOrdinalSimplex {n : ℕ} (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[n] : SSet.{u}) ⟶ X) :
    cosimplicialThickening.obj ⦋n + 1⦌ ⟶ coherentRelativeCone p φ :=
  coherentRealizationStdSimplexIso.inv.app ⦋n + 1⦌ ≫ straighteningJoinedSimplex p φ f

private theorem joinedOrdinal_restrict {m n : ℕ} (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ B)
    (a : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{u}) ⟶ X) :
    cosimplicialThickening.map (tensorHomOf a (𝟙 ⦋0⦌)) ≫ straighteningJoinedOrdinalSimplex p φ f =
      straighteningJoinedOrdinalSimplex p φ (stdSimplex.map a ≫ f) := by
  unfold straighteningJoinedOrdinalSimplex
  rw [← Category.assoc, coherentRealizationStdSimplexIso.inv.naturality,
    Category.assoc]
  change _ ≫ coherentRealization.map (stdSimplex.map (tensorHomOf a (𝟙 ⦋0⦌))) ≫ _ = _
  rw [straighteningJoinedSimplex_restrict]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem straighteningEdgeLabel_degenerate (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (s : (Δ[0] : SSet.{u}) ⟶ X) :
    straighteningEdgeLabel p φ (stdSimplex.σ 0 ≫ s) = straighteningLabel p φ (SSet.yonedaEquiv s) := by
  have h : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) =
      𝟙 (Δ[0] : SSet.{u}) := by
    change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.σ 0) = _
    rw [← Functor.map_comp]
    have h' : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
      ext i
      fin_cases i
      rfl
    exact (congrArg (stdSimplex.{u}.map) h').trans (stdSimplex.map_id _)
  rw [straighteningEdgeLabel, ← Category.assoc, h, Category.id_comp]

private abbrev intervalOrdinalVertex (i : Fin 2) : SimplicialThickening (ULift.{u} (Fin 2)) :=
  ⟨⟨i⟩⟩

private abbrev intervalDirectPath : intervalOrdinalVertex.{u} 0 ⟶ intervalOrdinalVertex.{u} 1 :=
  thickeningEndpointPath _ _ (by decide)

private abbrev collapseJoinedEdge : ⦋2⦌ ⟶ ⦋1⦌ :=
  tensorHomOf (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)

private theorem collapseJoinedEdge_obj_zero :
    (cosimplicialThickening.map collapseJoinedEdge).obj (triangleOrdinalVertex.{u} 0) =
      intervalOrdinalVertex 0 := rfl

private theorem collapseJoinedEdge_obj_one :
    (cosimplicialThickening.map collapseJoinedEdge).obj (triangleOrdinalVertex.{u} 1) =
      intervalOrdinalVertex 0 := rfl

private theorem collapseJoinedEdge_obj_last :
    (cosimplicialThickening.map collapseJoinedEdge).obj (triangleOrdinalVertex.{u} 2) =
      intervalOrdinalVertex 1 := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem joinedOrdinal_vertex_zero (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (s : (Δ[0] : SSet.{u}) ⟶ X) :
    (straighteningJoinedOrdinalSimplex p φ s).obj (intervalOrdinalVertex 0) =
      (coherentRelativeConeBase p φ).obj (straighteningLabel p φ (SSet.yonedaEquiv s)) := by
  have h := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ coherentRelativeCone p φ ↦
      F.obj (triangleOrdinalVertex 0)) (joinedOrdinal_restrict p φ (SimplexCategory.σ 0) s)
  change (straighteningJoinedOrdinalSimplex p φ s).obj (intervalOrdinalVertex 0) =
    (straighteningJoinedSimplex p φ (stdSimplex.σ 0 ≫ s)).obj (coherentTriangleVertex 0) at h
  rw [h, straighteningJoinedEdge_obj_source, straighteningEdgeLabel_degenerate]

set_option backward.isDefEq.respectTransparency false in
private theorem joinedOrdinal_vertex_last (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (s : (Δ[0] : SSet.{u}) ⟶ X) :
    (straighteningJoinedOrdinalSimplex p φ s).obj (intervalOrdinalVertex 1) = coherentRelativeConeApex p φ := by
  have h := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ coherentRelativeCone p φ ↦
      F.obj (triangleOrdinalVertex 2)) (joinedOrdinal_restrict p φ (SimplexCategory.σ 0) s)
  change (straighteningJoinedOrdinalSimplex p φ s).obj (intervalOrdinalVertex 1) =
    (straighteningJoinedSimplex p φ (stdSimplex.σ 0 ≫ s)).obj (coherentTriangleVertex 2) at h
  rw [h, straighteningJoinedEdge_obj_target]

set_option backward.isDefEq.respectTransparency false in
/-- The first endpoint of the actual joined edge is the image of the direct triangle path. -/
theorem straighteningJoinedEdge_source (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    stdSimplex.δ (1 : Fin 2) ≫ straighteningJoinedEdge p φ f =
      thickeningVertexOfPath (thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide) :
        triangleOrdinalVertex 0 ⟶ triangleOrdinalVertex 2) ≫
      homMap (straighteningJoinedOrdinalSimplex p φ f) (straighteningJoinedEdge_obj_source p φ f) (straighteningJoinedEdge_obj_target p φ f) := by
  unfold straighteningJoinedEdge
  rw [coherentTriangleHomEdge_source_assoc]
  exact congrArg (thickeningVertexOfPath _ ≫ ·)
    (homMap_comp rfl rfl rfl (straighteningJoinedEdge_obj_source p φ f) (straighteningJoinedEdge_obj_target p φ f)
      (straighteningJoinedEdge_obj_source p φ f) (straighteningJoinedEdge_obj_target p φ f))

set_option backward.isDefEq.respectTransparency false in
/-- The last endpoint of the actual joined edge is the image of the composite triangle path. -/
theorem straighteningJoinedEdge_target (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    stdSimplex.δ (0 : Fin 2) ≫ straighteningJoinedEdge p φ f =
      thickeningVertexOfPath
        ((thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ (by decide) :
            triangleOrdinalVertex 0 ⟶ triangleOrdinalVertex 1) ≫
          (thickeningEndpointPath (⟨1⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide) :
            triangleOrdinalVertex 1 ⟶ triangleOrdinalVertex 2)) ≫
      homMap (straighteningJoinedOrdinalSimplex p φ f) (straighteningJoinedEdge_obj_source p φ f) (straighteningJoinedEdge_obj_target p φ f) := by
  unfold straighteningJoinedEdge
  rw [coherentTriangleHomEdge_target_assoc]
  exact congrArg (thickeningVertexOfPath _ ≫ ·)
    (homMap_comp rfl rfl rfl (straighteningJoinedEdge_obj_source p φ f) (straighteningJoinedEdge_obj_target p φ f)
      (straighteningJoinedEdge_obj_source p φ f) (straighteningJoinedEdge_obj_target p φ f))

/-- The generator of the value at an input vertex, from the interval joining it to the apex. -/
def straighteningJoinedVertex (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (s : (Δ[0] : SSet.{u}) ⟶ X) :
    (Δ[0] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value
      (straighteningLabel p φ (SSet.yonedaEquiv s)) :=
  thickeningVertexOfPath intervalDirectPath ≫
    homMap (straighteningJoinedOrdinalSimplex p φ s) (joinedOrdinal_vertex_zero p φ s) (joinedOrdinal_vertex_last p φ s)

set_option backward.isDefEq.respectTransparency false in
private theorem joinedCollapsedTriangleEdge :
    thickeningTriangleEdge (x := triangleOrdinalVertex.{u} 0) (y := triangleOrdinalVertex 1)
        (z := triangleOrdinalVertex 2) (by decide) (by decide) ≫
      homMap (cosimplicialThickening.map collapseJoinedEdge)
        collapseJoinedEdge_obj_zero collapseJoinedEdge_obj_last =
      stdSimplex.σ (0 : Fin 1) ≫ thickeningVertexOfPath intervalDirectPath := by
  simp only [homMap, eqToHom_refl, Category.comp_id]
  change thickeningTriangleEdge (x := triangleOrdinalVertex.{u} 0) (y := triangleOrdinalVertex 1)
      (z := triangleOrdinalVertex 2) (by decide) (by decide) ≫
      (SimplicialThickening.functor collapseJoinedEdge.toOrderHom.uliftMap).map _ _ = _
  rw [thickeningTriangleEdge_naturality]
  exact thickeningTriangleEdge_degenerate _ _ (Or.inl rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Collapsing an input edge to a vertex gives the degenerate edge at the joined vertex. -/
theorem straighteningJoinedEdge_degenerate (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (s : (Δ[0] : SSet.{u}) ⟶ X) :
    straighteningJoinedEdge p φ (stdSimplex.σ 0 ≫ s) =
      stdSimplex.σ 0 ≫ straighteningJoinedVertex p φ s ≫
        eqToHom (congrArg (coherentStraighteningPresheaf p φ).value
          (straighteningEdgeLabel_degenerate p φ s).symm) := by
  let f := stdSimplex.σ (0 : Fin 1) ≫ s
  let h := straighteningEdgeLabel_degenerate p φ s
  let hz := straighteningJoinedEdge_obj_source p φ f
  let ht := straighteningJoinedEdge_obj_target p φ f
  have hcomp := homMap_comp
    (F := coherentRealizationStdSimplexIso.inv.app ⦋2⦌)
    (G := straighteningJoinedSimplex p φ f) (H := straighteningJoinedOrdinalSimplex p φ f)
    rfl (a := triangleOrdinalVertex 0) (b := triangleOrdinalVertex 2)
    rfl rfl hz ht hz ht
  have hrestrict := homMap_comp (joinedOrdinal_restrict p φ (SimplexCategory.σ 0) s)
    collapseJoinedEdge_obj_zero collapseJoinedEdge_obj_last
    ((joinedOrdinal_vertex_zero p φ s).trans (congrArg (coherentRelativeConeBase p φ).obj h.symm))
    (joinedOrdinal_vertex_last p φ s) hz ht
  unfold straighteningJoinedEdge coherentTriangleHomEdge straighteningJoinedVertex
  rw [Category.assoc]
  change thickeningTriangleEdge _ _ ≫
      (homMap (coherentRealizationStdSimplexIso.inv.app ⦋2⦌) rfl rfl ≫ _) = _
  rw [hcomp]
  refine (congrArg (thickeningTriangleEdge _ _ ≫ ·) hrestrict.symm).trans ?_
  change thickeningTriangleEdge _ _ ≫ (homMap (cosimplicialThickening.map collapseJoinedEdge)
    collapseJoinedEdge_obj_zero collapseJoinedEdge_obj_last ≫ _) = _
  rw [← Category.assoc, joinedCollapsedTriangleEdge]
  simp only [homMap, Category.assoc, eqToHom_trans]

private abbrev joinedOldOrdinalVertex {n : ℕ} (i : Fin (n + 1)) :
    SimplicialThickening (ULift.{u} (Fin (n + 2))) := ⟨⟨i.castSucc⟩⟩

private abbrev joinedLastOrdinalVertex (n : ℕ) :
    SimplicialThickening (ULift.{u} (Fin (n + 2))) := ⟨⟨Fin.last (n + 1)⟩⟩

private abbrev joinedVertexMap {n : ℕ} (i : Fin (n + 1)) : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
  tensorHomOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) (𝟙 ⦋0⦌)

private theorem joinedVertexMap_zero {n : ℕ} (i : Fin (n + 1)) :
    (cosimplicialThickening.map (joinedVertexMap i)).obj (intervalOrdinalVertex.{u} 0) =
      joinedOldOrdinalVertex i := by
  have h := congrArg WithInitial.down (AugmentedSimplexCategory.inl_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
    (𝟙 (WithInitial.of ⦋0⦌)))
  change AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ ≫ joinedVertexMap i =
    SimplexCategory.const ⦋0⦌ ⦋n⦌ i ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌ at h
  exact congrArg (fun t ↦ SimplicialThickening.mk (ULift.up.{u} (t.toOrderHom (0 : Fin 1)))) h

private theorem joinedVertexMap_last {n : ℕ} (i : Fin (n + 1)) :
    (cosimplicialThickening.map (joinedVertexMap i)).obj (intervalOrdinalVertex.{u} 1) =
      joinedLastOrdinalVertex n := by
  have h := congrArg WithInitial.down (AugmentedSimplexCategory.inr_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
    (𝟙 (WithInitial.of ⦋0⦌)))
  change AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ ≫ joinedVertexMap i =
    𝟙 _ ≫ AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌ at h
  rw [Category.id_comp] at h
  exact congrArg (fun t ↦ SimplicialThickening.mk (ULift.up.{u} (t.toOrderHom (0 : Fin 1)))) h

private abbrev simplexVertexAt {n : ℕ} (f : (Δ[n] : SSet.{u}) ⟶ X) (i : Fin (n + 1)) :
    (Δ[0] : SSet.{u}) ⟶ X :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ f

set_option backward.isDefEq.respectTransparency false in
private theorem joinedOrdinal_old {n : ℕ} (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[n] : SSet.{u}) ⟶ X) (i : Fin (n + 1)) :
    (straighteningJoinedOrdinalSimplex p φ f).obj (joinedOldOrdinalVertex i) =
      (coherentRelativeConeBase p φ).obj (straighteningLabel p φ (SSet.yonedaEquiv (simplexVertexAt f i))) := by
  have h := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ coherentRelativeCone p φ ↦
    F.obj (intervalOrdinalVertex 0))
    (joinedOrdinal_restrict p φ (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) f)
  change (straighteningJoinedOrdinalSimplex p φ f).obj
      ((cosimplicialThickening.map (joinedVertexMap i)).obj (intervalOrdinalVertex 0)) =
    (straighteningJoinedOrdinalSimplex p φ (simplexVertexAt f i)).obj (intervalOrdinalVertex 0) at h
  rw [joinedVertexMap_zero, joinedOrdinal_vertex_zero] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem joinedOrdinal_last {n : ℕ} (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[n] : SSet.{u}) ⟶ X) :
    (straighteningJoinedOrdinalSimplex p φ f).obj (joinedLastOrdinalVertex n) =
      coherentRelativeConeApex p φ := by
  have h := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ coherentRelativeCone p φ ↦
    F.obj (intervalOrdinalVertex 1))
    (joinedOrdinal_restrict p φ (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) f)
  change (straighteningJoinedOrdinalSimplex p φ f).obj
      ((cosimplicialThickening.map (joinedVertexMap 0)).obj (intervalOrdinalVertex 1)) =
    (straighteningJoinedOrdinalSimplex p φ (simplexVertexAt f 0)).obj (intervalOrdinalVertex 1) at h
  rw [joinedVertexMap_last, joinedOrdinal_vertex_last] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem endpointPath_homMap {n m : ℕ} (t : ⦋n⦌ ⟶ ⦋m⦌)
    {x y : SimplicialThickening (ULift.{u} (Fin (n + 1)))}
    {x' y' : SimplicialThickening (ULift.{u} (Fin (m + 1)))}
    (hx : (cosimplicialThickening.map t).obj x = x')
    (hy : (cosimplicialThickening.map t).obj y = y') (hxy : x.as ≤ y.as) (hxy' : x'.as ≤ y'.as) :
    thickeningVertexOfPath (thickeningEndpointPath x.as y.as hxy : x ⟶ y) ≫
      homMap (cosimplicialThickening.map t) hx hy =
      thickeningVertexOfPath (thickeningEndpointPath x'.as y'.as hxy' : x' ⟶ y') := by
  subst x' y'
  simp only [homMap, eqToHom_refl, Category.comp_id]
  apply SSet.yonedaEquiv.injective
  simp only [thickeningVertexOfPath, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  apply ComposableArrows.ext₀
  apply SimplicialThickening.Path.ext
  change t.toOrderHom.uliftMap '' ({x.as, y.as} : Set (ULift.{u} (Fin (n + 1)))) =
    {t.toOrderHom.uliftMap x.as, t.toOrderHom.uliftMap y.as}
  simp [Set.image_insert_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem joinedOrdinal_direct_step {n : ℕ} (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (f : (Δ[n] : SSet.{u}) ⟶ X) (i : Fin (n + 1)) :
    thickeningVertexOfPath (thickeningEndpointPath _ _
      (show (joinedOldOrdinalVertex.{u} i).as ≤ (joinedLastOrdinalVertex.{u} n).as from
        (Fin.castSucc_lt_last i).le) : joinedOldOrdinalVertex i ⟶ joinedLastOrdinalVertex n) ≫
      homMap (straighteningJoinedOrdinalSimplex p φ f) (joinedOrdinal_old p φ f i)
        (joinedOrdinal_last p φ f) = straighteningJoinedVertex p φ (simplexVertexAt f i) := by
  have hc := homMap_comp (joinedOrdinal_restrict p φ (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) f)
    (joinedVertexMap_zero i) (joinedVertexMap_last i) (joinedOrdinal_old p φ f i)
    (joinedOrdinal_last p φ f) (joinedOrdinal_vertex_zero p φ (simplexVertexAt f i))
    (joinedOrdinal_vertex_last p φ (simplexVertexAt f i))
  unfold straighteningJoinedVertex
  refine (congrArg (· ≫ homMap (straighteningJoinedOrdinalSimplex p φ f)
    (joinedOrdinal_old p φ f i) (joinedOrdinal_last p φ f))
    (endpointPath_homMap (joinedVertexMap i) (joinedVertexMap_zero i) (joinedVertexMap_last i)
      (by decide) _).symm).trans ?_
  rw [Category.assoc]
  exact congrArg (thickeningVertexOfPath intervalDirectPath ≫ ·) hc

/-- A path with distinct endpoints factors through a direct last step. -/
private theorem path_factor_last {J : Type u} [LinearOrder J] [Finite J]
    {i t : SimplicialThickening J} (p : i ⟶ t) (hit : i.as < t.as) :
    ∃ (j : SimplicialThickening J) (hjt : j.as < t.as) (q : i ⟶ j),
      p = q ≫ (thickeningEndpointPath j.as t.as hjt.le : j ⟶ t) := by
  classical
  let s : Finset J := (Set.toFinite (p.I ∩ Set.Iio t.as)).toFinset
  have hs (x : J) : x ∈ s ↔ x ∈ p.I ∧ x < t.as := by simp [s]
  have hsne : s.Nonempty := ⟨i.as, (hs _).2 ⟨p.left, hit⟩⟩
  let j : SimplicialThickening J := ⟨s.max' hsne⟩
  have hj := (hs j.as).1 (Finset.max'_mem s hsne)
  let q : i ⟶ j :=
    { I := p.I ∩ Set.Iic j.as
      left := ⟨p.left, p.left_le j.as hj.1⟩
      right := ⟨hj.1, le_rfl⟩
      left_le := fun x hx ↦ p.left_le x hx.1
      le_right := fun _ hx ↦ hx.2 }
  refine ⟨j, hj.2, q, ?_⟩
  apply SimplicialThickening.Path.ext
  change p.I = q.I ∪ {j.as, t.as}
  ext x
  constructor
  · intro hx
    rcases (p.le_right x hx).eq_or_lt with h | h
    · exact Or.inr (by simp [h])
    · exact Or.inl ⟨hx, Finset.le_max' s x ((hs x).2 ⟨hx, h⟩)⟩
  · rintro (hx | hx)
    · exact hx.1
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hj.1
      · exact p.right

end JoinedVertices

namespace SimplicialPresheaf

variable {F G : SimplicialPresheaf B}

/-- Translate two simplices of the same dimension by the enriched action. -/
def translateSimplex (F : SimplicialPresheaf B) {n : ℕ} {x y : B}
    (g : (Δ[n] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
    (a : (Δ[n] : SSet.{u}) ⟶ F.value y) : (Δ[n] : SSet.{u}) ⟶ F.value x :=
  lift g a ≫ F.action x y

/-- Translation pairs the two simplices before applying the original enriched action. -/
theorem translateSimplex_eq (F : SimplicialPresheaf B) {n : ℕ} {x y : B}
    (g : (Δ[n] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
    (a : (Δ[n] : SSet.{u}) ⟶ F.value y) :
    F.translateSimplex g a = lift g a ≫ F.action x y := by
  unfold translateSimplex
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem translateSimplex_comp {n : ℕ} {x y z : B}
    (g : (Δ[n] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
    (h : (Δ[n] : SSet.{u}) ⟶ (y ⟶[SSet.{u}] z)) (a : (Δ[n] : SSet.{u}) ⟶ F.value z) :
    F.translateSimplex g (F.translateSimplex h a) =
      F.translateSimplex (lift g h ≫ eComp SSet.{u} x y z) a := by
  have hcomp := congrArg (lift g (lift h a) ≫ ·) (F.action_comp x y z)
  simp only [← Category.assoc, lift_lift_associator_inv, lift_whiskerLeft, lift_whiskerRight] at hcomp
  exact hcomp.symm

set_option backward.isDefEq.respectTransparency false in
theorem translateSimplex_identity {n : ℕ} {x : B} (a : (Δ[n] : SSet.{u}) ⟶ F.value x) :
    F.translateSimplex (toUnit _ ≫ eId SSet.{u} x) a = a := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro t
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.action_id x) d) (a.app d t)

set_option backward.isDefEq.respectTransparency false in
theorem translateSimplex_mapValue (α : F.Transformation G) {n : ℕ} {x y : B}
    (g : (Δ[n] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
    (a : (Δ[n] : SSet.{u}) ⟶ F.value y) :
    F.translateSimplex g a ≫ α.mapValue x = G.translateSimplex g (a ≫ α.mapValue y) := by
  unfold translateSimplex
  rw [Category.assoc, α.action_naturality, ← Category.assoc, lift_whiskerLeft]

set_option backward.isDefEq.respectTransparency false in
theorem translateSimplex_cast {n : ℕ} {x y z : B} (h : z = y)
    (g : (Δ[n] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
    (a : (Δ[n] : SSet.{u}) ⟶ F.value z) :
    F.translateSimplex g (a ≫ eqToHom (congrArg F.value h)) =
      F.translateSimplex (g ≫ eqToHom (congrArg (fun w : B ↦ x ⟶[SSet.{u}] w) h.symm)) a := by
  subst z
  simp

set_option backward.isDefEq.respectTransparency false in
theorem precomp_translateSimplex {m n : ℕ} {x y : B}
    (k : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (g : (Δ[n] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
    (a : (Δ[n] : SSet.{u}) ⟶ F.value y) :
    k ≫ F.translateSimplex g a = F.translateSimplex (k ≫ g) (k ≫ a) := by
  unfold translateSimplex
  rw [← Category.assoc, comp_lift]

end SimplicialPresheaf

/-- The edges specified by the translate formula of HTT Definition 3.2.1.2. -/
@[expose] def straighteningTranslatedEdges (X : MarkedSSet.{u}) (p : X.obj ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (x : B) :
    Set ((Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value x) :=
  { a | ∃ f : (Δ[1] : SSet.{u}) ⟶ X.obj, f ∈ X.marked ∧
    ∃ g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] straighteningEdgeLabel p φ f),
      a = (coherentStraighteningPresheaf p φ).translateSimplex g (straighteningJoinedEdge p φ f) }

theorem straighteningJoinedEdge_mem (X : MarkedSSet.{u}) (p : X.obj ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) {f : (Δ[1] : SSet.{u}) ⟶ X.obj} (hf : f ∈ X.marked) :
    straighteningJoinedEdge p φ f ∈ straighteningTranslatedEdges X p φ (straighteningEdgeLabel p φ f) :=
  ⟨f, hf, _, (SimplicialPresheaf.translateSimplex_identity _).symm⟩

theorem straighteningTranslatedEdges_action (X : MarkedSSet.{u}) (p : X.obj ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) {x y : B}
    (g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
    {a : (Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value y}
    (ha : a ∈ straighteningTranslatedEdges X p φ y) :
    (coherentStraighteningPresheaf p φ).translateSimplex g a ∈ straighteningTranslatedEdges X p φ x := by
  obtain ⟨f, hf, h, rfl⟩ := ha
  exact ⟨f, hf, _, SimplicialPresheaf.translateSimplex_comp _ _ _⟩

/-- Any family closed under the enriched action and containing the joined marked edges
contains the straightening marking. -/
theorem straighteningTranslatedEdges_le (X : MarkedSSet.{u}) (p : X.obj ⟶ S)
    (φ : coherentRealization.obj S ⟶ B)
    (T : ∀ x : B, Set ((Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value x))
    (hjoined : ∀ ⦃f : (Δ[1] : SSet.{u}) ⟶ X.obj⦄, f ∈ X.marked →
      straighteningJoinedEdge p φ f ∈ T (straighteningEdgeLabel p φ f))
    (haction : ∀ ⦃x y : B⦄ (g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
      ⦃a : (Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value y⦄, a ∈ T y →
        (coherentStraighteningPresheaf p φ).translateSimplex g a ∈ T x) :
    ∀ x, straighteningTranslatedEdges X p φ x ⊆ T x := by
  rintro x _ ⟨f, hf, g, rfl⟩
  exact haction g (hjoined hf)

set_option backward.isDefEq.respectTransparency false in
/-- The actual map induced by a marked probe sends translates to translates. -/
theorem straighteningTranslatedEdges_map {M N : MarkedSSet.{u}} (p : M.obj ⟶ S)
    (q : N.obj ⟶ S) (φ : coherentRealization.obj S ⟶ B) (m : M ⟶ N)
    (hm : m.hom ≫ q = p) {x : B}
    {a : (Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value x}
    (ha : a ∈ straighteningTranslatedEdges M p φ x) :
    a ≫ SimplicialPresheafDiagram.component
      ((coherentStraighteningFunctor φ).map
        (Over.homMk m.hom hm : Over.mk p ⟶ Over.mk q)) x ∈
        straighteningTranslatedEdges N q φ x := by
  let m' : Over.mk p ⟶ Over.mk q := Over.homMk m.hom hm
  obtain ⟨f, hf, g, rfl⟩ := ha
  refine ⟨f ≫ m.hom, m.map_mem hf, g ≫ eqToHom (congrArg
    (fun y : B ↦ x ⟶[SSet.{u}] y) (straighteningEdgeLabel_map φ m' f).symm), ?_⟩
  change _ ≫ (coherentStraighteningMap φ m.hom hm).mapValue x = _
  rw [SimplicialPresheaf.translateSimplex_mapValue]
  change (coherentStraighteningPresheaf q φ).translateSimplex g
      (straighteningJoinedEdge p φ f ≫
        SimplicialPresheafDiagram.component ((coherentStraighteningFunctor φ).map m')
          (straighteningEdgeLabel p φ f)) = _
  rw [straighteningJoinedEdge_naturality φ m' f]
  exact SimplicialPresheaf.translateSimplex_cast (straighteningEdgeLabel_map φ m' f) g _

/-- The degree-zero translates of the actual joined vertices. -/
def IsStraighteningVertexTranslate (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) (x : B)
    (v : (Δ[0] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value x) : Prop :=
  ∃ (s : (Δ[0] : SSet.{u}) ⟶ X)
    (g : (Δ[0] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] straighteningLabel p φ (SSet.yonedaEquiv s))),
      v = (coherentStraighteningPresheaf p φ).translateSimplex g (straighteningJoinedVertex p φ s)

set_option backward.isDefEq.respectTransparency false in
/-- Degenerating any vertex translate gives the translate of a marked degenerate input edge. -/
theorem straighteningTranslatedEdges_const_of_vertexTranslate
    (M : MarkedSSet.{u}) (p : M.obj ⟶ S) (φ : coherentRealization.obj S ⟶ B) {x : B}
    {v : (Δ[0] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value x}
    (hv : IsStraighteningVertexTranslate p φ x v) :
    stdSimplex.σ 0 ≫ v ∈ straighteningTranslatedEdges M p φ x := by
  obtain ⟨s, g, rfl⟩ := hv
  let h := straighteningEdgeLabel_degenerate p φ s
  refine ⟨stdSimplex.σ 0 ≫ s, ?_, (stdSimplex.σ 0 ≫ g) ≫ eqToHom
    (congrArg (fun y : B ↦ x ⟶[SSet.{u}] y) h.symm), ?_⟩
  · rw [← SSet.yonedaEquiv.symm_apply_apply s, SSet.yonedaEquiv_symm_zero]
    have he : (stdSimplex.σ (0 : Fin 1) : (Δ[1] : SSet.{u}) ⟶ Δ[0]) ≫
        SSet.const (SSet.yonedaEquiv s) = SSet.const (SSet.yonedaEquiv s) := by
      rw [SSet.comp_const]
    rw [he]
    exact M.const_mem _
  · rw [SimplicialPresheaf.precomp_translateSimplex, straighteningJoinedEdge_degenerate,
      ← Category.assoc (stdSimplex.σ 0), SimplicialPresheaf.translateSimplex_cast h.symm]
    simp [Category.assoc, eqToHom_trans]

section VertexGeneration

open SimplicialPresheaf.Correspondence (apex asSCat inclusion old)

private abbrev joinedSection {n : ℕ} (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[n] : SSet.{u}) ⟶ X) :=
  straighteningJoinedOrdinalSimplex p φ f ≫ coherentStraighteningSection p φ

private theorem joinedSection_old {n : ℕ} (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[n] : SSet.{u}) ⟶ X) (i : Fin (n + 1)) :
    (joinedSection p φ f).obj (joinedOldOrdinalVertex i) =
      old (coherentStraighteningPresheaf p φ) (straighteningLabel p φ (SSet.yonedaEquiv (simplexVertexAt f i))) :=
  (congrArg (coherentStraighteningSection p φ).obj (joinedOrdinal_old p φ f i)).trans
    (congrArg (fun K : B ⟶ asSCat (coherentStraighteningPresheaf p φ) ↦
      K.obj (straighteningLabel p φ (SSet.yonedaEquiv (simplexVertexAt f i))))
      (coherentStraighteningSection_base p φ))

private theorem joinedSection_apex {n : ℕ} (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[n] : SSet.{u}) ⟶ X) :
    (joinedSection p φ f).obj (joinedLastOrdinalVertex n) = apex (coherentStraighteningPresheaf p φ) :=
  (congrArg (coherentStraighteningSection p φ).obj (joinedOrdinal_last p φ f)).trans
    (coherentStraighteningSection_apex p φ)

set_option backward.isDefEq.respectTransparency false in
private theorem joinedSection_direct_step {n : ℕ} (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (f : (Δ[n] : SSet.{u}) ⟶ X) (i : Fin (n + 1)) :
    thickeningVertexOfPath (thickeningEndpointPath _ _
      (show (joinedOldOrdinalVertex.{u} i).as ≤ (joinedLastOrdinalVertex.{u} n).as from
        (Fin.castSucc_lt_last i).le) : joinedOldOrdinalVertex i ⟶ joinedLastOrdinalVertex n) ≫
      homMap (joinedSection p φ f) (joinedSection_old p φ f i)
        (joinedSection_apex p φ f) = straighteningJoinedVertex p φ (simplexVertexAt f i) := by
  let x := straighteningLabel p φ (SSet.yonedaEquiv (simplexVertexAt f i))
  have hs := congrArg (fun K : B ⟶ asSCat (coherentStraighteningPresheaf p φ) ↦ K.obj x)
    (coherentStraighteningSection_base p φ)
  have hc := homMap_comp rfl (joinedOrdinal_old p φ f i) (joinedOrdinal_last p φ f)
    hs (coherentStraighteningSection_apex p φ) (joinedSection_old p φ f i)
    (joinedSection_apex p φ f)
  refine (congrArg (thickeningVertexOfPath _ ≫ ·) hc.symm).trans ?_
  rw [coherentStraighteningSection_forward p φ x, Category.comp_id]
  exact joinedOrdinal_direct_step p φ f i

private theorem transported_homMap_comp {A D : SmallSimplicialCategory.{u}}
    (F : A ⟶ D) {a b c : A} {x y z : D} (hx : F.obj a = x) (hy : F.obj b = y) (hz : F.obj c = z) :
    eComp SSet.{u} a b c ≫ homMap F hx hz =
      (homMap F hx hy ⊗ₘ homMap F hy hz) ≫ eComp SSet.{u} x y z := by
  subst x y z
  simpa only [homMap, eqToHom_refl, Category.comp_id] using F.map_comp a b c

set_option backward.isDefEq.respectTransparency false in
private theorem joinedSection_generates_forward {n : ℕ} (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[n] : SSet.{u}) ⟶ X) (i : Fin (n + 1)) (a : joinedOldOrdinalVertex.{u} i ⟶ joinedLastOrdinalVertex n) :
    IsStraighteningVertexTranslate p φ (straighteningLabel p φ (SSet.yonedaEquiv (simplexVertexAt f i)))
      (thickeningVertexOfPath a ≫ homMap (joinedSection p φ f)
        (joinedSection_old p φ f i) (joinedSection_apex p φ f)) := by
  obtain ⟨⟨⟨j⟩⟩, hj, q, ha⟩ := path_factor_last a (Fin.castSucc_lt_last i)
  rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
  · let g := thickeningVertexOfPath q ≫
      homMap (joinedSection p φ f) (joinedSection_old p φ f i) (joinedSection_old p φ f k)
    refine ⟨simplexVertexAt f k, g, ?_⟩
    rw [ha, ← thickeningVertexOfPath_comp, Category.assoc,
      transported_homMap_comp (joinedSection p φ f) (joinedSection_old p φ f i)
        (joinedSection_old p φ f k) (joinedSection_apex p φ f),
      lift_map_assoc]
    rw [joinedSection_direct_step p φ f k]
    rfl
  · exact (lt_irrefl _ hj).elim

private abbrev degreeZero : SmallSimplicialCategory.{u} ⥤ Cat.{u, u} :=
  degreewiseCategories ⋙ (evaluation SimplexCategoryᵒᵖ Cat.{u, u}).obj (op ⦋0⦌)

private abbrev vertexDegree (A : SmallSimplicialCategory.{u}) := degreeZero.obj A

private abbrev straighteningCorrespondence (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :=
  asSCat (coherentStraighteningPresheaf p φ)

/-- The wide subcategory on all old paths and on the forward paths generated by input vertices. -/
private def generatedForward (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    MorphismProperty (vertexDegree (straighteningCorrespondence p φ)) :=
  fun {a b} f ↦
    match a, b with
    | .some a, .none => IsStraighteningVertexTranslate p φ a (SSet.yonedaEquiv.symm f)
    | _, _ => True

set_option backward.isDefEq.respectTransparency false in
private theorem generatedForward_comp (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    {x y z : vertexDegree (straighteningCorrespondence p φ)} (g : x ⟶ y) (f : y ⟶ z)
    (hg : generatedForward p φ g) (hf : generatedForward p φ f) :
    generatedForward p φ (g ≫ f) := by
  cases x <;> cases y <;> cases z
  all_goals try exact True.intro
  case some.none.none x => exact hg
  case some.some.none x y =>
    let P := coherentStraighteningPresheaf p φ
    let vg : (x ⟶[SSet.{u}] y) _⦋0⦌ := g
    let vf : (P.value y) _⦋0⦌ := f
    change IsStraighteningVertexTranslate p φ y (SSet.yonedaEquiv.symm vf) at hf
    obtain ⟨s, k, hk⟩ := hf
    change IsStraighteningVertexTranslate p φ x
      (SSet.yonedaEquiv.symm ((P.action x y).app (op ⦋0⦌) ⟨vg, vf⟩))
    have h : SSet.yonedaEquiv.symm ((P.action x y).app (op ⦋0⦌) ⟨vg, vf⟩) =
        P.translateSimplex (SSet.yonedaEquiv.symm vg) (SSet.yonedaEquiv.symm vf) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SimplicialPresheaf.translateSimplex, SSet.yonedaEquiv_comp]
      apply congrArg ((P.action x y).app (op ⦋0⦌))
      change (vg, vf) = (SSet.yonedaEquiv (SSet.yonedaEquiv.symm vg),
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm vf))
      simp only [Equiv.apply_symm_apply]
    rw [h, hk, SimplicialPresheaf.translateSimplex_comp]
    exact ⟨s, _, rfl⟩

private instance generatedForward_multiplicative (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    (generatedForward p φ).IsMultiplicative where
  id_mem x := by cases x <;> exact True.intro
  comp_mem g f := generatedForward_comp p φ g f

private theorem degreeZero_homMap {A D : SmallSimplicialCategory.{u}}
    (F : A ⟶ D) {a b : A} {x y : D} (hx : F.obj a = x) (hy : F.obj b = y)
    (f : (a ⟶[SSet.{u}] b) _⦋0⦌) :
    (show @Quiver.Hom (vertexDegree D) _ x y from (homMap F hx hy).app (op ⦋0⦌) f) =
      @eqToHom (vertexDegree D) _ x (F.obj a) hx.symm ≫
        (degreeZero.map F).toFunctor.map (show @Quiver.Hom (vertexDegree A) _ a b from f) ≫
        @eqToHom (vertexDegree D) _ (F.obj b) y hy := by
  subst x y
  change (F.map a b ≫ 𝟙 _).app (op ⦋0⦌) f =
    𝟙 (show vertexDegree D from F.obj a) ≫ (degreeZero.map F).toFunctor.map f ≫
      𝟙 (show vertexDegree D from F.obj b)
  exact (Eq.trans (@Category.id_comp (vertexDegree D) _ _ _
    (_ ≫ (𝟙 (show vertexDegree D from F.obj b))))
    (@Category.comp_id (vertexDegree D) _ _ _ ((degreeZero.map F).toFunctor.map f))).symm

private theorem generatedForward_cast (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    {x y x' y' : vertexDegree (straighteningCorrespondence p φ)} (hx : x = x') (hy : y = y')
    (f : x ⟶ y) : generatedForward p φ (eqToHom hx.symm ≫ f ≫ eqToHom hy) ↔ generatedForward p φ f := by
  subst x' y'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem joinedSection_generated {n : ℕ} (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (s : (Δ[n] : SSet.{u}) ⟶ X)
    {x y : vertexDegree (cosimplicialThickening.{u}.obj ⦋n + 1⦌)} (f : x ⟶ y) :
    generatedForward p φ ((degreeZero.map (joinedSection p φ s)).toFunctor.map f) := by
  rcases x with ⟨⟨x⟩⟩
  rcases y with ⟨⟨y⟩⟩
  rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last y with ⟨j, rfl⟩ | rfl
    · refine (generatedForward_cast p φ (joinedSection_old p φ s i)
        (joinedSection_old p φ s j) _).mp ?_
      exact True.intro
    · refine (generatedForward_cast p φ (joinedSection_old p φ s i)
        (joinedSection_apex p φ s) _).mp ?_
      let ff : (joinedOldOrdinalVertex.{u} i ⟶[SSet.{u}] joinedLastOrdinalVertex n) _⦋0⦌ := f
      refine (congrArg (fun t ↦ generatedForward p φ t)
        (degreeZero_homMap (joinedSection p φ s) (joinedSection_old p φ s i)
          (joinedSection_apex p φ s) ff)).mp ?_
      let a := ff.obj 0
      have hf : (ComposableArrows.mk₀ a : (nerve (joinedOldOrdinalVertex.{u} i ⟶
          joinedLastOrdinalVertex n)) _⦋0⦌) = f := ComposableArrows.ext₀ rfl
      change IsStraighteningVertexTranslate p φ
        (straighteningLabel p φ (SSet.yonedaEquiv (simplexVertexAt s i)))
        (SSet.yonedaEquiv.symm ((homMap (joinedSection p φ s) (joinedSection_old p φ s i)
          (joinedSection_apex p φ s)).app (op ⦋0⦌) f))
      have hcmp := SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₀ a)
        (homMap (joinedSection p φ s) (joinedSection_old p φ s i) (joinedSection_apex p φ s))
      exact (congrArg (IsStraighteningVertexTranslate p φ
          (straighteningLabel p φ (SSet.yonedaEquiv (simplexVertexAt s i))))
        (hcmp.trans (congrArg (fun t ↦ SSet.yonedaEquiv.symm
          ((homMap (joinedSection p φ s) (joinedSection_old p φ s i)
            (joinedSection_apex p φ s)).app (op ⦋0⦌) t)) hf))).mp
        (joinedSection_generates_forward p φ s i a)
  · refine (generatedForward_cast p φ (joinedSection_apex p φ s) rfl _).mp ?_
    exact True.intro

private abbrev wideInclusion {D : Cat.{u, u}} (P : MorphismProperty D) [P.IsMultiplicative] :
    Cat.of (WideSubcategory P) ⟶ D :=
  (wideSubcategoryInclusion P).toCatHom

private def liftWide {C D : Cat.{u, u}} (P : MorphismProperty D) [P.IsMultiplicative]
    (F : C ⟶ D) (h : ∀ ⦃x y : C⦄ (f : x ⟶ y), P (F.toFunctor.map f)) :
    C ⟶ Cat.of (WideSubcategory P) :=
  (show C ⥤ WideSubcategory P from
    { obj := fun x ↦ ⟨F.toFunctor.obj x⟩
      map := fun f ↦ ⟨F.toFunctor.map f, h f⟩
      map_id := fun x ↦ WideSubcategory.hom_ext P (F.toFunctor.map_id x)
      map_comp := fun f g ↦ WideSubcategory.hom_ext P (F.toFunctor.map_comp f g) }).toCatHom

private theorem wide_cancel {C D : Cat.{u, u}} (P : MorphismProperty D) [P.IsMultiplicative]
    (F G : C ⟶ Cat.of (WideSubcategory P)) (h : F ≫ wideInclusion P = G ≫ wideInclusion P) :
    F = G := by
  apply Cat.Hom.ext
  have he : F.toFunctor ⋙ wideSubcategoryInclusion P = G.toFunctor ⋙ wideSubcategoryInclusion P :=
    congrArg Cat.Hom.toFunctor h
  let e (x : C) : F.toFunctor.obj x = G.toFunctor.obj x :=
    WideSubcategory.ext (congrArg (fun K : C ⥤ D ↦ K.obj x) he)
  refine CategoryTheory.Functor.ext e ?_
  intro x y f
  apply (wideSubcategoryInclusion P).map_injective
  simp only [Functor.map_comp, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom he f

private theorem under_colimit_wide_factor {J : Type*} [Category* J] {K D : Cat.{u, u}}
    {F : J ⥤ Under K} {c : Cocone F} (hc : IsColimit c)
    (P : MorphismProperty D) [P.IsMultiplicative] (g : c.pt.right ⟶ D)
    (g₀ : K ⟶ Cat.of (WideSubcategory P)) (hg₀ : g₀ ≫ wideInclusion P = c.pt.hom ≫ g)
    (h : ∀ (j : J) ⦃x y : (F.obj j).right⦄ (f : x ⟶ y),
      P (((c.ι.app j).right ≫ g).toFunctor.map f)) :
    ∃ g' : c.pt.right ⟶ Cat.of (WideSubcategory P), g' ≫ wideInclusion P = g := by
  let leg (j : J) := liftWide P ((c.ι.app j).right ≫ g) (h j)
  have leg_factor (j : J) : leg j ≫ wideInclusion P = (c.ι.app j).right ≫ g := rfl
  let c' : Cocone F :=
    { pt := Under.mk g₀
      ι :=
        { app := fun j ↦ Under.homMk (leg j) (by
            apply wide_cancel P
            change ((F.obj j).hom ≫ leg j) ≫ wideInclusion P = g₀ ≫ wideInclusion P
            rw [Category.assoc, leg_factor, hg₀, Under.w_assoc]
            rfl)
          naturality := by
            intro j k m
            apply Under.UnderMorphism.ext
            change (F.map m).right ≫ leg k = leg j ≫ 𝟙 _
            apply wide_cancel P
            rw [Category.comp_id, Category.assoc, leg_factor, leg_factor, ← Category.assoc]
            exact congrArg (fun t : F.obj j ⟶ c.pt ↦ t.right ≫ g) (c.w m) } }
  let d := hc.desc c'
  let d' : c.pt ⟶ Under.mk (c.pt.hom ≫ g) :=
    Under.homMk (d.right ≫ wideInclusion P) (by
      rw [← Category.assoc, Under.w]
      exact hg₀)
  let g'' : c.pt ⟶ Under.mk (c.pt.hom ≫ g) := Under.homMk g rfl
  have hd : d' = g'' := by
    apply hc.hom_ext
    intro j
    apply Under.UnderMorphism.ext
    change (c.ι.app j).right ≫ d.right ≫ wideInclusion P = (c.ι.app j).right ≫ g
    rw [← Category.assoc]
    exact (congrArg (fun t : F.obj j ⟶ c'.pt ↦ t.right ≫ wideInclusion P) (hc.fac c' j)).trans
      (leg_factor j)
  exact ⟨d.right, congrArg Under.Hom.right hd⟩

open scoped CategoryTheory.Prod

private abbrev coneInl (X : SSet.{u}) :=
  coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u}))

private abbrev coneJoinLeg (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :=
  pushout.inl (coneInl X) (coherentRealization.map p ≫ φ)

private abbrev joinDegreeZero :
    SSet.{u} ⥤ Under ((coherentRealization ⋙ degreeZero).obj (Δ[0] : SSet.{u})) :=
  simplicialJoinUnderRight (Δ[0] : SSet.{u}) ⋙ Under.post (coherentRealization ⋙ degreeZero)

set_option backward.isDefEq.respectTransparency false in
private theorem joinSection_point_obj (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (z : coherentRealization.obj (Δ[0] : SSet.{u})) :
    ((coherentRealization.map (simplicialJoinInr X (Δ[0] : SSet.{u}))) ≫
        coneJoinLeg p φ ≫ coherentStraighteningSection p φ).obj z =
      apex (coherentStraighteningPresheaf p φ) := by
  let v := straighteningRealizedVertex (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  have hz : z = v := by
    apply (coherentRealizationObjectsIso.app (Δ[0] : SSet.{u})).toEquiv.injective
    change (coherentRealizationObjectsIso.hom.app (Δ[0] : SSet.{u})) z =
      (coherentRealizationObjectsIso.hom.app (Δ[0] : SSet.{u})) v
    exact SSet.yonedaEquiv.symm.injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [hz]
  have hv : (coherentRealization.map (simplicialJoinInr X (Δ[0] : SSet.{u}))).obj v =
      coherentConeVertex X := by
    unfold v
    rw [vertex_map, ← SSet.yonedaEquiv_comp, Category.id_comp]
  change (coherentStraighteningSection p φ).obj ((coneJoinLeg p φ).obj
    ((coherentRealization.map (simplicialJoinInr X (Δ[0] : SSet.{u}))).obj v)) = _
  rw [hv]
  exact coherentStraighteningSection_apex p φ

set_option backward.isDefEq.respectTransparency false in
private theorem joinSection_wide_factor (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    ∃ L : (joinDegreeZero.obj X).right ⟶ Cat.of (WideSubcategory (generatedForward p φ)),
      L ≫ wideInclusion (generatedForward p φ) =
        degreeZero.map (coneJoinLeg p φ ≫ coherentStraighteningSection p φ) := by
  let I := CostructuredArrow (stdSimplex.{u}) X
  let L0 := (Functor.denseAtEquiv stdSimplex X) (denseAtUliftYoneda X)
  let J0 := joinDegreeZero.{u}
  let := simplicialJoinUnderRight_preservesColimitsOfShape I (Δ[0] : SSet.{u})
  let : PreservesColimits (coherentRealization.{u} ⋙ degreeZero) := by
    unfold degreeZero
    infer_instance
  let : PreservesColimitsOfShape (WithInitial I) (coherentRealization.{u} ⋙ degreeZero) :=
    preservesColimitsOfShape_of_equiv
      (show WithInitial I ≌ ULiftHom.{u} (WithInitial I) from ULiftHom.equiv).symm _
  let : PreservesColimitsOfShape I (Under.post (X := (Δ[0] : SSet.{u}))
      (coherentRealization.{u} ⋙ degreeZero)) := PreservesColimitsOfShape.underPost
  let : PreservesColimitsOfShape I J0 := by
    unfold J0 joinDegreeZero
    infer_instance
  let C0 := isColimitOfPreserves J0 L0
  let g := degreeZero.map (coneJoinLeg p φ ≫ coherentStraighteningSection p φ)
  let Q := generatedForward p φ
  let g₀ := (J0.obj X).hom ≫ g
  have gen₀ {x y : vertexDegree (coherentRealization.obj (Δ[0] : SSet.{u}))} (f : x ⟶ y) :
      Q (g₀.toFunctor.map f) := by
    have hx : g₀.toFunctor.obj x = apex (coherentStraighteningPresheaf p φ) :=
      joinSection_point_obj p φ x
    exact (generatedForward_cast p φ hx rfl _).mp True.intro
  refine under_colimit_wide_factor C0 Q g (liftWide Q g₀ (fun {_ _} f ↦ gen₀ f)) rfl ?_
  intro j x y f
  let e := degreeZero.mapIso ((coherentRealizationStdSimplexIso.app ⦋j.left.len + 1⦌).symm ≪≫
    coherentRealization.mapIso (simplicialJoinStdIso j.left.len 0).symm)
  have hleg :
      e.hom ≫ ((J0.map j.hom).right ≫ g) = degreeZero.map (joinedSection p φ j.hom) := by
    change degreeZero.map (coherentRealizationStdSimplexIso.inv.app ⦋j.left.len + 1⦌ ≫
        coherentRealization.map (simplicialJoinStdIso j.left.len 0).inv) ≫
      (degreeZero.map (coherentRealization.map
        (simplicialJoinBifunctor.map (j.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})))) ≫ g) = _
    unfold g joinedSection straighteningJoinedOrdinalSimplex straighteningJoinedSimplex
    simp only [Functor.map_comp, Category.assoc]
  change Q (((J0.map j.hom).right ≫ g).toFunctor.map f)
  let f' := e.inv.toFunctor.map f
  have he : e.hom.toFunctor.map f' =
      eqToHom (congrArg (fun H : (J0.obj (stdSimplex.obj j.left)).right ⟶
        (J0.obj (stdSimplex.obj j.left)).right ↦ H.toFunctor.obj x) e.inv_hom_id) ≫ f ≫
        eqToHom (congrArg (fun H : (J0.obj (stdSimplex.obj j.left)).right ⟶
        (J0.obj (stdSimplex.obj j.left)).right ↦ H.toFunctor.obj y) e.inv_hom_id).symm := by
    exact CategoryTheory.Functor.congr_hom (congrArg Cat.Hom.toFunctor e.inv_hom_id) f
  have hgen := joinedSection_generated p φ j.hom f'
  -- Transfer the established property across the isomorphism of the joined ordinal model.
  let g' := (J0.map j.hom).right ≫ g
  have hw : Q ((e.hom ≫ g').toFunctor.map f') :=
    (congrArg (fun H : vertexDegree (cosimplicialThickening.obj ⦋j.left.len + 1⦌) ⟶
      vertexDegree (straighteningCorrespondence p φ) ↦ Q (H.toFunctor.map f')) hleg).mpr hgen
  change Q (g'.toFunctor.map (e.hom.toFunctor.map f')) at hw
  rw [he] at hw
  simp only [Functor.map_comp, eqToHom_map] at hw
  change generatedForward p φ (g'.toFunctor.map f)
  let hi := congrArg Cat.Hom.toFunctor e.inv_hom_id
  exact (generatedForward_cast p φ
    (congrArg g'.toFunctor.obj (CategoryTheory.Functor.congr_obj hi x).symm)
    (congrArg g'.toFunctor.obj (CategoryTheory.Functor.congr_obj hi y).symm)
    (g'.toFunctor.map f)).mp hw

set_option backward.isDefEq.respectTransparency false in
private theorem section_wide_factor (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    ∃ L : vertexDegree (coherentRelativeCone p φ) ⟶ Cat.of (WideSubcategory (generatedForward p φ)),
      L ≫ wideInclusion (generatedForward p φ) = degreeZero.map (coherentStraighteningSection p φ) := by
  let Q := generatedForward p φ
  let v := wideInclusion Q
  obtain ⟨L, hL⟩ := joinSection_wide_factor p φ
  let F := degreeZero.map (inclusion (coherentStraighteningPresheaf p φ))
  let R := liftWide Q F (fun {_ _} _ ↦ True.intro)
  have hR : R ≫ v = F := rfl
  let a := coneInl X
  let b := coherentRealization.map p ≫ φ
  let t : PushoutCocone a b := PushoutCocone.mk (pushout.inl a b) (pushout.inr a b) pushout.condition
  let ht := (PushoutCocone.isColimitMapCoconeEquiv t degreeZero).1
    (isColimitOfPreserves degreeZero (pushoutIsPushout a b))
  let K := coherentStraighteningSection p φ
  have h : degreeZero.map a ≫ L = degreeZero.map b ≫ R := by
    apply wide_cancel Q
    have hL' : L ≫ wideInclusion Q = degreeZero.map (pushout.inl a b ≫ K) := hL
    have hb : F = degreeZero.map (pushout.inr a b ≫ K) :=
      congrArg degreeZero.map (coherentStraighteningSection_base p φ).symm
    calc
      _ = degreeZero.map a ≫ (L ≫ wideInclusion Q) := Category.assoc _ _ _
      _ = degreeZero.map (a ≫ (pushout.inl a b ≫ K)) :=
        (congrArg (degreeZero.map a ≫ ·) hL').trans (degreeZero.map_comp _ _).symm
      _ = degreeZero.map (b ≫ (pushout.inr a b ≫ K)) :=
        congrArg degreeZero.map (by rw [← Category.assoc, ← Category.assoc, pushout.condition])
      _ = degreeZero.map b ≫ F :=
        (degreeZero.map_comp _ _).trans (congrArg (degreeZero.map b ≫ ·) hb.symm)
      _ = _ := (congrArg (degreeZero.map b ≫ ·) hR.symm).trans (Category.assoc _ _ _).symm
  let T := PushoutCocone.IsColimit.desc ht L R h
  refine ⟨T, PushoutCocone.IsColimit.hom_ext ht ?_ ?_⟩
  · change degreeZero.map (pushout.inl a b) ≫ T ≫ v =
      degreeZero.map (pushout.inl a b) ≫ degreeZero.map K
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v)
      (PushoutCocone.IsColimit.inl_desc ht L R h)).trans (hL.trans (degreeZero.map_comp _ _)))
  · change degreeZero.map (pushout.inr a b) ≫ T ≫ v =
      degreeZero.map (pushout.inr a b) ≫ degreeZero.map K
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v)
      (PushoutCocone.IsColimit.inr_desc ht L R h)).trans (hR.trans
        ((congrArg degreeZero.map (coherentStraighteningSection_base p φ).symm).trans
          (degreeZero.map_comp _ _))))

set_option backward.isDefEq.respectTransparency false in
/-- Every vertex of the actual straightened value is a translate of a joined input vertex. -/
theorem straighteningVertex_translate (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (x : B) (v : (Δ[0] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value x) :
    IsStraighteningVertexTranslate p φ x v := by
  obtain ⟨L, hL⟩ := section_wide_factor p φ
  let f := SSet.yonedaEquiv v
  let F := coherentStraighteningSection p φ
  let Q := generatedForward p φ
  have hmap : Q ((degreeZero.map F).toFunctor.map f) := by
    let h' := congrArg Cat.Hom.toFunctor hL
    change L.toFunctor ⋙ wideSubcategoryInclusion Q = (degreeZero.map F).toFunctor at h'
    have hf := (L.toFunctor.map f).2
    change Q ((L.toFunctor ⋙ wideSubcategoryInclusion Q).map f) at hf
    rwa [h'] at hf
  let hx := congrArg (fun K : B ⟶ straighteningCorrespondence p φ ↦ K.obj x)
    (coherentStraighteningSection_base p φ)
  let hy := coherentStraighteningSection_apex p φ
  have ht := (generatedForward_cast p φ hx hy _).mpr hmap
  have hz := (congrArg (fun t ↦ Q t) (degreeZero_homMap F hx hy f)).mpr ht
  change IsStraighteningVertexTranslate p φ x
    (SSet.yonedaEquiv.symm ((homMap F hx hy).app (op ⦋0⦌) f)) at hz
  rw [coherentStraighteningSection_forward p φ x] at hz
  change IsStraighteningVertexTranslate p φ x (SSet.yonedaEquiv.symm (SSet.yonedaEquiv v)) at hz
  exact (congrArg (IsStraighteningVertexTranslate p φ x) (Equiv.symm_apply_apply _ _)).mp hz

end VertexGeneration

/-- An enriched simplicial presheaf with marked values and marking-preserving actions.
The Hom simplicial sets of the base are given their maximal markings. -/
structure MarkedSimplicialPresheafDiagram (B : SmallSimplicialCategory.{u}) where
  /-- The original simplicial diagram. -/
  diagram : SimplicialPresheafDiagram B
  /-- The specified edges of each original value. -/
  marked (x : B) : Set ((Δ[1] : SSet.{u}) ⟶ diagram.presheaf.value x)
  /-- The markings contain the degenerate edges. -/
  const_mem (x : B) (v : (diagram.presheaf.value x) _⦋0⦌) : SSet.const v ∈ marked x
  /-- Every base Hom edge acts by taking a marked edge to a marked edge. -/
  action_mem {x y : B} (g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
    {e : (Δ[1] : SSet.{u}) ⟶ diagram.presheaf.value y} (he : e ∈ marked y) :
    diagram.presheaf.translateSimplex g e ∈ marked x

namespace MarkedSimplicialPresheafDiagram

/-- Each value is the original simplicial set with the specified markings. -/
@[expose] def value (F : MarkedSimplicialPresheafDiagram B) (x : B) : MarkedSSet.{u} :=
  ⟨F.diagram.presheaf.value x, F.marked x, F.const_mem x⟩

/-- The actual enriched action on marked values. -/
@[expose] def action (F : MarkedSimplicialPresheafDiagram B) (x y : B) :
    MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ F.value y ⟶ F.value x :=
  MarkedSSet.tensorHomOfIsMarked (F.diagram.presheaf.action x y) (fun {a} _ ha ↦ by
    have h := F.action_mem (a ≫ fst _ _) ha
    change lift (a ≫ fst _ _) (a ≫ snd _ _) ≫ F.diagram.presheaf.action x y ∈ F.marked x at h
    rwa [← comp_lift, lift_fst_snd, Category.comp_id] at h)

/-- Forgetting the marked action gives the original enriched action. -/
@[simp] theorem action_hom (F : MarkedSimplicialPresheafDiagram B) (x y : B) :
    (F.action x y).hom = F.diagram.presheaf.action x y :=
  rfl

/-- A simplicial enriched transformation whose components preserve the markings. -/
@[ext]
structure Hom (F G : MarkedSimplicialPresheafDiagram B) where
  /-- The underlying enriched transformation. -/
  hom : F.diagram ⟶ G.diagram
  /-- Each component preserves the markings. -/
  map_mem (x : B) ⦃e : (Δ[1] : SSet.{u}) ⟶ F.diagram.presheaf.value x⦄
    (he : e ∈ F.marked x) : e ≫ SimplicialPresheafDiagram.component hom x ∈ G.marked x

instance : Category (MarkedSimplicialPresheafDiagram B) where
  Hom := Hom
  id F := ⟨𝟙 F.diagram, fun x _ h ↦ by
    simpa only [SimplicialPresheafDiagram.component_id, Category.comp_id] using h⟩
  comp a b := ⟨a.hom ≫ b.hom, fun x _ h ↦ by
    rw [SimplicialPresheafDiagram.component_comp, ← Category.assoc]
    exact b.map_mem x (a.map_mem x h)⟩

/-- Forgetting the marked edges retains the original enriched diagram and transformations. -/
def forget : MarkedSimplicialPresheafDiagram B ⥤ SimplicialPresheafDiagram B where
  obj F := F.diagram
  map a := a.hom

/-- An enriched transformation of marked presheaves acts by marked simplicial maps. -/
def component {F G : MarkedSimplicialPresheafDiagram B} (a : F ⟶ G) (x : B) :
    F.value x ⟶ G.value x :=
  ⟨SimplicialPresheafDiagram.component ((forget (B := B)).map a) x, fun h ↦ a.map_mem x h⟩

/-- Forgetting the marked component gives the original simplicial component. -/
@[simp] theorem component_hom {F G : MarkedSimplicialPresheafDiagram B} (a : F ⟶ G) (x : B) :
    (component a x).hom = SimplicialPresheafDiagram.component a.hom x := by
  unfold component forget
  rfl

end MarkedSimplicialPresheafDiagram

/-- HTT Definition 3.2.1.2. Give each actual straightened value exactly the translated
marks specified by the joined triangles of marked input edges. -/
@[expose] def coherentMarkedStraightening (M : MarkedSSet.{u}) (p : M.obj ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) : MarkedSimplicialPresheafDiagram B where
  diagram := ⟨coherentStraighteningPresheaf p φ⟩
  marked := straighteningTranslatedEdges M p φ
  const_mem x v := by
    change (SSet.const v : (Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value x) ∈
      straighteningTranslatedEdges M p φ x
    have h := straighteningTranslatedEdges_const_of_vertexTranslate M p φ
      (straighteningVertex_translate p φ x (SSet.yonedaEquiv.symm v))
    have hv : stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm v =
        (SSet.const v : (Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value x) := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    exact (congrArg (· ∈ straighteningTranslatedEdges M p φ x) hv).mp h
  action_mem := straighteningTranslatedEdges_action M p φ

/-- The map of marked straightened diagrams uses the actual map of relative cones. -/
def coherentMarkedStraighteningMap {M N : MarkedSSet.{u}} {p : M.obj ⟶ S} {q : N.obj ⟶ S}
    (φ : coherentRealization.obj S ⟶ B) (m : M ⟶ N) (hm : m.hom ≫ q = p) :
    coherentMarkedStraightening M p φ ⟶ coherentMarkedStraightening N q φ :=
  ⟨(coherentStraighteningFunctor φ).map (Over.homMk m.hom hm : Over.mk p ⟶ Over.mk q),
    fun _ _ h ↦ straighteningTranslatedEdges_map p q φ m hm h⟩

/-- Marked straightening is functorial over the maximally marked base. -/
@[expose] def coherentMarkedStraighteningFunctor (φ : coherentRealization.obj S ⟶ B) :
    Over (MarkedSSet.sharp.obj S) ⥤ MarkedSimplicialPresheafDiagram B where
  obj M := coherentMarkedStraightening M.left M.hom.hom φ
  map m := coherentMarkedStraighteningMap φ m.left
    (congrArg MarkedSSet.Hom.hom (Over.w m))
  map_id M := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    exact (coherentStraighteningFunctor φ).map_id (Over.mk M.hom.hom)
  map_comp {M N P} m n := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    exact (coherentStraighteningFunctor φ).map_comp
      (Over.homMk m.left.hom (congrArg MarkedSSet.Hom.hom (Over.w m)) :
        Over.mk M.hom.hom ⟶ Over.mk N.hom.hom)
      (Over.homMk n.left.hom (congrArg MarkedSSet.Hom.hom (Over.w n)) :
        Over.mk N.hom.hom ⟶ Over.mk P.hom.hom)

/-- The marked straightening functor takes a probe to its marked straightening diagram. -/
@[simp] theorem coherentMarkedStraighteningFunctor_obj (φ : coherentRealization.obj S ⟶ B)
    (M : Over (MarkedSSet.sharp.obj S)) :
    (coherentMarkedStraighteningFunctor φ).obj M =
      coherentMarkedStraightening M.left M.hom.hom φ :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the markings recovers the actual unmarked straightening functor. -/
theorem coherentMarkedStraighteningFunctor_forget (φ : coherentRealization.obj S ⟶ B) :
    coherentMarkedStraighteningFunctor φ ⋙ MarkedSimplicialPresheafDiagram.forget =
      Over.post (X := MarkedSSet.sharp.obj S) MarkedSSet.forget ⋙ coherentStraighteningFunctor φ := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro M N m
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end HigherToposTheory
