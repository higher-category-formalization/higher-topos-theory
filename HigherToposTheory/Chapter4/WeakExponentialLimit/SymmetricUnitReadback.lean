module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricUnitCounit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CofinalSymmetricUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralSymmetricUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction
import all HigherToposTheory.Chapter4.WeakExponentialLimit.Comparison
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies

/-!
# Reading a unit from the actual transformation-to-end comparison

It suffices to hit the component of the descended end point. The homotopy
in the end supplies triangles comparing the actual unit edges, and hence
equalities of their comparison maps in the Kan homotopy category.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C D : SSet.{u}} {L : C ⟶ D} {R : D ⟶ C}

private theorem diagram_app {B : SSet.{u}} {F : B ⟶ C} {G : B ⟶ C.op}
    (s : Δ[0] ⟶ MappingEnd F G) (b : B _⦋0⦌) :
    (mappingEndDiagram s).app (op ⦋0⦌) b = MappingEnd.edgeAt s b := by
  unfold mappingEndDiagram MappingEnd.edgeAt
  congr 1

variable [C.Quasicategory]

private theorem end_triangle {s t : Δ[0] ⟶ comparisonEnd (𝟙 C) (L ≫ R)}
    (h : SSet.Homotopy s t) (a : C _⦋0⦌)
    (e f : C.Edge a ((L ≫ R).app (op ⦋0⦌) a))
    (he : e.edge = MappingEnd.edgeAt s (Edge.id a).edge)
    (hf : f.edge = MappingEnd.edgeAt t (Edge.id a).edge) :
    Nonempty ((Edge.id a).CompStruct f e) := by
  obtain ⟨H, hp⟩ := mappingEndDiagram_homotopy h
  let b : (twistedArrow C) _⦋0⦌ := (Edge.id a).edge
  let k : Δ[0] ⟶ twistedArrow C := SSet.const b
  let J := (k ▷ Δ[1]) ≫ H.h
  apply twistedPointCylinder_compStruct J
  · refine (congrArg (J ≫ ·) (twistedArrowProjection_fst C).symm).trans ?_
    dsimp only [J, k, b]
    rw [Category.assoc, ← Category.assoc H.h, hp,
      Category.assoc, prod.lift_fst, whiskerRight_fst_assoc, Category.comp_id,
      SSet.const_comp, (twistedArrow_endpoints (Edge.id a)).1, SSet.comp_const,
      ← const_yonedaEquiv_edge, Equiv.symm_apply_apply, SSet.comp_const]
  · refine (congrArg (J ≫ ·) (twistedArrowProjection_snd C).symm).trans ?_
    dsimp only [J, k, b]
    rw [Category.assoc, ← Category.assoc H.h, hp,
      Category.assoc, prod.lift_snd, whiskerRight_fst_assoc, SSet.const_comp, SSet.comp_const]
    congr 1
    change opObjEquiv.symm ((L ≫ R).app (op ⦋0⦌)
      (opObjEquiv ((twistedArrowTarget C).app (op ⦋0⦌) (Edge.id a).edge))) = _
    rw [(twistedArrow_endpoints (Edge.id a)).2]
  · dsimp only [J, k]
    rw [SSet.ι₁_comp_assoc, H.h₁, SSet.const_comp, diagram_app, hf]
  · dsimp only [J, k]
    rw [SSet.ι₀_comp_assoc, H.h₀, SSet.const_comp, diagram_app, he]

local instance : C.op.Quasicategory := quasicategory_op

private theorem unit_of_triangle {a : C _⦋0⦌} {b : D _⦋0⦌}
    {e f : C.Edge a (R.app (op ⦋0⦌) b)} (t : (Edge.id a).CompStruct f e)
    (hf : IsPointwiseUnit R f) : IsPointwiseUnit R e := by
  intro z
  have eq := rightMappingSpacePostcompose_comp_in_homotopyCategory
    (opObjEquiv.symm (R.app (op ⦋0⦌) z)) (opCompStruct t)
  rw [opEdge_id, rightMappingSpacePostcompose_id_in_homotopyCategory, Category.comp_id] at eq
  have h := hf z
  unfold pointwiseUnitComparison at h ⊢
  rw [Functor.map_comp, eq] at h
  rwa [Functor.map_comp]

omit [C.Quasicategory] in
private theorem unit_component (p : Δ[0] ⟶ RightTransformations (𝟙 C) (L ≫ R))
    (a : C _⦋0⦌) :
    let e := rightMappingSpaceVertexEquiv (diagramVertex (𝟙 C)) (diagramVertex (L ≫ R))
      (SSet.yonedaEquiv p)
    let η : AdjunctionUnitTransformation L R := homotopyOfDiagramEdge e
    (η.component a).edge = MappingEnd.edgeAt
      (p ≫ rightTransformationsToEnd (𝟙 C) (L ≫ R)) (Edge.id a).edge := by
  intro e η
  rw [rightTransformationsToEnd_atIdentity]
  apply SSet.yonedaEquiv.symm.injective
  rw [AdjunctionUnitTransformation.component_yoneda]
  change IntervalCorrespondence.intervalEdge a ≫ uncurry (SSet.yonedaEquiv.symm e.edge) =
    SSet.yonedaEquiv.symm ((PointwiseIsomorphisms.evaluation C C a).app (op ⦋1⦌) e.edge)
  rw [← SSet.yonedaEquiv_symm_comp]
  simp only [uncurry_eq, PointwiseIsomorphisms.evaluation, IntervalCorrespondence.intervalEdge,
    ← Category.assoc, lift_whiskerLeft, SSet.comp_const, Category.id_comp, comp_lift, Category.comp_id]

/-- A transformation hitting the specified end component is a unit if the
identity labels are pointwise units. Retain the comparison triangle at each
identity, not just the existence of an adjunction. -/
theorem exists_unit_of_end_homotopy
    (s : Δ[0] ⟶ comparisonEnd (𝟙 C) (L ≫ R))
    (hs : ∀ a : C _⦋0⦌, ∃ e : C.Edge a ((L ≫ R).app (op ⦋0⦌) a),
      e.edge = MappingEnd.edgeAt s (Edge.id a).edge ∧
      IsPointwiseUnit R (y := L.app (op ⦋0⦌) a) e)
    (p : Δ[0] ⟶ RightTransformations (𝟙 C) (L ≫ R))
    (h : SSet.Homotopy (p ≫ rightTransformationsToEnd (𝟙 C) (L ≫ R)) s) :
    ∃ η : AdjunctionUnitTransformation L R, η.IsUnit ∧
      ∀ a : C _⦋0⦌, ∃ e : C.Edge a ((L ≫ R).app (op ⦋0⦌) a),
        e.edge = MappingEnd.edgeAt s (Edge.id a).edge ∧
        Nonempty ((Edge.id a).CompStruct e (η.component a)) := by
  let η : AdjunctionUnitTransformation L R := homotopyOfDiagramEdge
    (rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv p))
  refine ⟨η, ?_, ?_⟩
  · intro a
    obtain ⟨e, he, hu⟩ := hs a
    obtain ⟨t⟩ := end_triangle h a (η.component a) e (unit_component p a) he
    exact unit_of_triangle t hu
  · intro a
    obtain ⟨e, he, _⟩ := hs a
    exact ⟨e, he, end_triangle h a (η.component a) e (unit_component p a) he⟩

omit [C.Quasicategory] in
/-- Only surjectivity on components of the original comparison is needed.
A homotopy inverse supplies it by restriction along the given end point. -/
theorem exists_rightTransformation_of_end_inverse {K : SSet.{u}} {Z E : K ⟶ C}
    (h : HasSimplicialHomotopyInverse (rightTransformationsToEnd Z E))
    (s : Δ[0] ⟶ comparisonEnd Z E) :
    ∃ p : Δ[0] ⟶ RightTransformations Z E,
      Nonempty (SSet.Homotopy (p ≫ rightTransformationsToEnd Z E) s) := by
  obtain ⟨r, _, ⟨H⟩⟩ := h
  refine ⟨s ≫ r, ⟨simplicialHomotopyOfCylinder ((s ▷ Δ[1]) ≫ H.h) ?_ ?_⟩⟩
  · rw [SSet.ι₀_comp_assoc, H.h₀, ← Category.assoc]
  · rw [SSet.ι₁_comp_assoc, H.h₁, Category.comp_id]

namespace ProductAdjointFamily

variable {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul) (x : C _⦋0⦌)
  (c : CartesianProductInterchange mul)

private theorem transport_triangles {a b : C _⦋0⦌} {e f : C.Edge a b}
    (t : (Edge.id a).CompStruct e f) (h : F.SymmetricUnitTriangles x c a e.edge) :
    F.SymmetricUnitTriangles x c a f.edge := by
  obtain ⟨H, hS, hT, h₀, h₁⟩ := h
  refine ⟨H, hS, hT, h₀, ?_⟩
  have ht := h₁
  obtain ⟨_, _, _, _, k, _, hk, _⟩ := h₁
  let g := f.ofEq rfl (e.tgt_eq.symm.trans ((congrArg (C.δ 0) hk.symm).trans k.tgt_eq))
  have u : (Edge.id a).CompStruct k g := t.ofEq rfl hk.symm rfl
  rw [← hk] at ht
  exact transposes_congr (f := k) (g := g)
    (by simpa using HomotopyCategory.homMk_comp_homMk u) ht

/-- Lift the descended symmetric end to a global unit on the prescribed
opposite exponential. The actual unit components are transposes of the
swapped evaluations, not just equivalent choices of representing objects. -/
theorem exists_symmetricUnit_of_end_surjective
    (h : ∀ s : Δ[0] ⟶ comparisonEnd (𝟙 C)
          (oppositeExponential (F.exponential x) ≫ F.exponential x),
      ∃ p : Δ[0] ⟶ RightTransformations (𝟙 C)
          (oppositeExponential (F.exponential x) ≫ F.exponential x),
        Nonempty (SSet.Homotopy (p ≫ rightTransformationsToEnd _ _) s)) :
    ∃ η : AdjunctionUnitTransformation (oppositeExponential (F.exponential x)) (F.exponential x),
      η.IsUnit ∧ ∀ a, F.SymmetricUnitTriangles x c a (η.component a).edge := by
  obtain ⟨s, hs⟩ := F.exists_symmetricUnitEnd_triangles x c
  obtain ⟨p, ⟨H⟩⟩ := h s
  obtain ⟨η, hu, ht⟩ := exists_unit_of_end_homotopy
    (L := oppositeExponential (F.exponential x)) (R := F.exponential x) s
    (fun a ↦ F.pointwise_of_symmetricUnitTriangles x c a _ (hs a)) p H
  refine ⟨η, hu, fun a ↦ ?_⟩
  obtain ⟨e, he, ⟨t⟩⟩ := ht a
  exact F.transport_triangles x c t (by rw [he]; exact hs a)

include c in
/-- The named end comparison is needed only at this pair of diagrams. -/
theorem symmetricAdjunction_of_end_inverse
    (h : HasSimplicialHomotopyInverse (rightTransformationsToEnd (𝟙 C)
      (oppositeExponential (F.exponential x) ≫ F.exponential x))) :
    IsQuasicategoryLeftAdjoint (oppositeExponential (F.exponential x)) (F.exponential x) := by
  obtain ⟨η, hη, _⟩ := F.exists_symmetricUnit_of_end_surjective x c
    (exists_rightTransformation_of_end_inverse h)
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩

end ProductAdjointFamily

end

end HigherToposTheory.WeakExponentialLimit
