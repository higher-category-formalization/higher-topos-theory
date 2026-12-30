module

public import HigherToposTheory.Chapter2.CartesianFiberSequences
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter2.CoherentNerveRightMapping
public import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import HigherToposTheory.Chapter2.RightMappingQuillenEquivalence
import all HigherToposTheory.Chapter1.SimplicialJoin

/-!
# The comparison of enriched Homs with right mapping spaces, on vertices

[HTT Proposition 2.2.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=96) identifies the
right mapping space `Hom^R(x, y)` of a coherent nerve with a singular complex of the enriched Hom.
We compose this with the canonical map from the Hom to its singular complex, and compute the
composite on vertices.

- `rightMappingSpaceEdgeEquiv x y`: the vertices of `Hom^R(x, y)`, for any simplicial set, are the
  edges from `x` to `y`.
- `homToRightMappingSpace x y`: the canonical map from the enriched Hom to `Hom^R(x, y)`. It is
  natural in the simplicial category (`homToRightMappingSpace_naturality`), and a homotopy
  equivalence if the Hom is a Kan complex and the nerve is an ∞-category
  (`hasSimplicialHomotopyInverse_homToRightMappingSpace`).
- `rightMappingSpaceEdgeEquiv_homToRightMappingSpace`: the canonical map sends an enriched arrow to
  the edge which it defines. By naturality it suffices to treat the arrow of the simplicial category
  of `Δ¹`, where there is only one edge from `0` to `1`.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (rightMappingSingular projectionMate toKanHomotopyCategory
  HasSimplicialHomotopyInverse isIso_map_projectionMate isIso_toKanHomotopyCategory_map_iff_of_kan)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X Y : SSet.{u}}

/-- The vertices of `Hom^R(x, y)` are the edges from `x` to `y`. -/
def rightMappingSpaceEdgeEquiv (x y : X _⦋0⦌) : (rightMappingSpace x y) _⦋0⦌ ≃ Edge x y :=
  ((rightMappingSpaceIso x y).app (op ⦋0⦌)).toEquiv.trans
    (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y)

/-- The map `Δ⁰ ⋆ Δ⁰ ⟶ X` given by a vertex of `Hom^R(x, y)` is the corresponding edge. -/
theorem rightMappingSpaceHomEquiv_vertex {x y : X _⦋0⦌} (v : (rightMappingSpace x y) _⦋0⦌) :
    (rightMappingSpaceHomEquiv Δ[0] x y (SSet.yonedaEquiv.symm v)).val =
      (simplicialJoinStdIso 0 0).hom ≫
        SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv x y v).edge := by
  rw [← rightMappingSpaceIso_probe]
  have h : SSet.yonedaEquiv.symm v ≫ (rightMappingSpaceIso x y).hom =
      SSet.yonedaEquiv.symm ((rightMappingSpaceIso x y).hom.app (op ⦋0⦌) v) :=
    SSet.yonedaEquiv.injective (by simp)
  rw [h]
  exact LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_vertex_val _ _ _

/-- A map of simplicial sets acts on the vertices of right mapping spaces as it does on edges. -/
theorem rightMappingSpaceEdgeEquiv_map (f : X ⟶ Y) (x y : X _⦋0⦌)
    (v : (rightMappingSpace x y) _⦋0⦌) :
    (rightMappingSpaceEdgeEquiv _ _ ((rightMappingSpaceMap f x y).app (op ⦋0⦌) v)).edge =
      f.app (op ⦋1⦌) (rightMappingSpaceEdgeEquiv x y v).edge := by
  have h := rightMappingSpaceMap_homEquiv f x y (SSet.yonedaEquiv.symm v)
  have h' : SSet.yonedaEquiv.symm v ≫ rightMappingSpaceMap f x y =
      SSet.yonedaEquiv.symm ((rightMappingSpaceMap f x y).app (op ⦋0⦌) v) :=
    SSet.yonedaEquiv.injective (by simp)
  rw [h', rightMappingSpaceHomEquiv_vertex, rightMappingSpaceHomEquiv_vertex, Category.assoc,
    cancel_epi] at h
  simpa [SSet.yonedaEquiv_comp] using congrArg SSet.yonedaEquiv h

variable {C D : SmallSimplicialCategory.{u}}

/-- The canonical map from the enriched Hom to the right mapping space of the coherent nerve. -/
def homToRightMappingSpace (x y : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y) ⟶
      rightMappingSpace x y :=
  (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app _ ≫
    (coherentNerveRightMappingIso x y).inv

/-- The canonical map is natural under simplicial functors. -/
theorem homToRightMappingSpace_naturality (F : C ⟶ D)
    (x y : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    homToRightMappingSpace x y ≫ rightMappingSpaceMap (simplicialNerveFunctor.map F) x y =
      homMap F (coherentNerveVertexEquiv_naturality F x).symm
        (coherentNerveVertexEquiv_naturality F y).symm ≫
      homToRightMappingSpace ((simplicialNerveFunctor.map F).app (op ⦋0⦌) x)
        ((simplicialNerveFunctor.map F).app (op ⦋0⦌) y) := by
  rw [homToRightMappingSpace, homToRightMappingSpace, Category.assoc, ← Category.assoc,
    ← Category.assoc, Iso.eq_comp_inv]
  simp only [Category.assoc]
  rw [coherentNerveRightMappingIso_naturality, Iso.inv_hom_id_assoc]
  exact ((projectionMate coherentRightMappingAdjunction
    coherentRightMappingProjection).naturality _).symm

/-- Between vertices with Kan Hom the canonical map is a homotopy equivalence. -/
theorem hasSimplicialHomotopyInverse_homToRightMappingSpace
    [(simplicialNerveFunctor.obj C).Quasicategory] (x y : (simplicialNerveFunctor.obj C) _⦋0⦌)
    [(coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y).KanComplex] :
    HasSimplicialHomotopyInverse (homToRightMappingSpace x y) := by
  have := isIso_map_projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
    isIso_map_coherentRightMappingProjection
    (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y)
  have : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).mp
  rw [homToRightMappingSpace, Functor.map_comp]
  infer_instance

/-- An edge of the nerve with its endpoints read as enriched objects. -/
@[expose] def _root_.SSet.Edge.toCoherentNerveEdge {x y : (simplicialNerveFunctor.obj C) _⦋0⦌}
    (e : Edge x y) :
    CoherentNerveEdge (coherentNerveVertexEquiv C x) (coherentNerveVertexEquiv C y) :=
  ⟨SSet.yonedaEquiv.symm e.edge, by
    rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact ⟨congrArg _ e.src_eq, congrArg _ e.tgt_eq⟩⟩

theorem _root_.SSet.Edge.toCoherentNerveEdge_injective
    {x y : (simplicialNerveFunctor.obj C) _⦋0⦌} :
    Function.Injective (Edge.toCoherentNerveEdge : Edge x y → _) := fun _ _ h ↦
  Edge.ext (SSet.yonedaEquiv.symm.injective (congrArg Subtype.val h))

theorem _root_.SSet.Edge.toCoherentNerveEdge_surjective
    {x y : (simplicialNerveFunctor.obj C) _⦋0⦌} :
    Function.Surjective (Edge.toCoherentNerveEdge : Edge x y → _) := by
  intro f
  refine ⟨Edge.mk (SSet.yonedaEquiv f.val) ?_ ?_, Subtype.ext (Equiv.symm_apply_apply _ _)⟩
  · exact (coherentNerveVertexEquiv C).injective
      ((congrArg _ (SSet.yonedaEquiv_naturality _ _)).trans f.property.1)
  · exact (coherentNerveVertexEquiv C).injective
      ((congrArg _ (SSet.yonedaEquiv_naturality _ _)).trans f.property.2)

private theorem coherentNerveEdgeEquiv_map (F : C ⟶ D) {x y : (simplicialNerveFunctor.obj C) _⦋0⦌}
    (e : Edge x y) :
    coherentNerveEdgeEquiv _ _ (e.map (simplicialNerveFunctor.map F)).toCoherentNerveEdge =
      (homMap F (coherentNerveVertexEquiv_naturality F x).symm
        (coherentNerveVertexEquiv_naturality F y).symm).app (op ⦋0⦌)
        (coherentNerveEdgeEquiv _ _ e.toCoherentNerveEdge) := by
  rw [coherentNerveEdgeEquiv_apply, coherentNerveEdgeEquiv_apply]
  have h := homMap_comp (F := SSet.yonedaEquiv e.toCoherentNerveEdge.val) (G := F)
    (H := SSet.yonedaEquiv (e.map (simplicialNerveFunctor.map F)).toCoherentNerveEdge.val) (by
      exact ((Equiv.apply_symm_apply _ _).trans
        (congrArg ((simplicialNerveFunctor.map F).app (op ⦋1⦌))
          (Equiv.apply_symm_apply SSet.yonedaEquiv e.edge).symm)).symm)
    ((coherentNerveEdge_source _).symm.trans e.toCoherentNerveEdge.property.1)
    ((coherentNerveEdge_target _).symm.trans e.toCoherentNerveEdge.property.2)
    (coherentNerveVertexEquiv_naturality F x).symm (coherentNerveVertexEquiv_naturality F y).symm
    ((coherentNerveEdge_source _).symm.trans
      (e.map (simplicialNerveFunctor.map F)).toCoherentNerveEdge.property.1)
    ((coherentNerveEdge_target _).symm.trans
      (e.map (simplicialNerveFunctor.map F)).toCoherentNerveEdge.property.2)
  rw [← h, ← Category.assoc]
  rfl

private theorem δ_one_eq_yonedaEquiv (i : X _⦋1⦌) : X.δ 1 i =
    SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.yonedaEquiv.symm i) := by
  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  rfl

private theorem δ_zero_eq_yonedaEquiv (i : X _⦋1⦌) : X.δ 0 i =
    SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ SSet.yonedaEquiv.symm i) := by
  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  rfl

private theorem subsingleton_edge_interval
    {x y : (simplicialNerveFunctor.obj (cosimplicialThickening.{u}.obj ⦋1⦌)) _⦋0⦌}
    (hx : coherentNerveVertexEquiv _ x = coherentIntervalSource)
    (hy : coherentNerveVertexEquiv _ y = coherentIntervalTarget) : Subsingleton (Edge x y) := by
  have h : Subsingleton ((coherentNerveVertexEquiv _ x ⟶[SSet.{u}]
      coherentNerveVertexEquiv _ y) _⦋0⦌) := by
    rw [hx, hy]
    exact ((coherentIntervalPathIso.{u}.app (op ⦋0⦌)).toEquiv.symm).injective.subsingleton
      (β := PUnit)
  exact ((coherentNerveEdgeEquiv _ _).injective.comp
    Edge.toCoherentNerveEdge_injective).subsingleton

/-- **The canonical map sends an enriched arrow to the edge it defines.** -/
theorem rightMappingSpaceEdgeEquiv_homToRightMappingSpace
    {x y : (simplicialNerveFunctor.obj C) _⦋0⦌} (e : Edge x y) :
    rightMappingSpaceEdgeEquiv x y ((homToRightMappingSpace x y).app (op ⦋0⦌)
      (coherentNerveEdgeEquiv _ _ e.toCoherentNerveEdge)) = e := by
  let P := cosimplicialThickening.{u}.obj ⦋1⦌
  let i : (simplicialNerveFunctor.obj P) _⦋1⦌ := EnrichedFunctor.id SSet.{u} P
  let F : P ⟶ C := e.edge
  let e₀ : Edge _ _ := Edge.mk' i
  have hF : (simplicialNerveFunctor.map F).app (op ⦋1⦌) i = e.edge := rfl
  obtain ⟨e, rfl, rfl⟩ := e
  have key : rightMappingSpaceEdgeEquiv _ _ ((homToRightMappingSpace _ _).app (op ⦋0⦌)
      (coherentNerveEdgeEquiv _ _ e₀.toCoherentNerveEdge)) = e₀ := by
    have := subsingleton_edge_interval.{u} (x := (simplicialNerveFunctor.obj P).δ 1 i)
      (y := (simplicialNerveFunctor.obj P).δ 0 i)
      ((congrArg _ (δ_one_eq_yonedaEquiv i)).trans
        (coherentNerveEdge_source (SSet.yonedaEquiv.symm i)))
      ((congrArg _ (δ_zero_eq_yonedaEquiv i)).trans
        (coherentNerveEdge_target (SSet.yonedaEquiv.symm i)))
    exact Subsingleton.elim _ _
  apply Edge.ext
  have h := rightMappingSpaceEdgeEquiv_map (simplicialNerveFunctor.map F) _ _
    ((homToRightMappingSpace _ _).app (op ⦋0⦌) (coherentNerveEdgeEquiv _ _ e₀.toCoherentNerveEdge))
  rw [key] at h
  refine Eq.trans ?_ h
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (homToRightMappingSpace_naturality F _ _) (op ⦋0⦌))
    (coherentNerveEdgeEquiv _ _ e₀.toCoherentNerveEdge)
  have h3 := coherentNerveEdgeEquiv_map F e₀
  refine congrArg (fun v ↦ (rightMappingSpaceEdgeEquiv _ _ v).edge) (Eq.trans ?_ h2.symm)
  exact congrArg ((homToRightMappingSpace _ _).app (op ⦋0⦌)) h3

end

end HigherToposTheory
