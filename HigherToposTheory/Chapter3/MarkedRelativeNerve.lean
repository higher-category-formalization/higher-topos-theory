module

public import HigherToposTheory.Chapter3.MarkedSimplicialSets
public import HigherToposTheory.Chapter3.RelativeNerveCocartesian

/-!
# Marked relative nerves

For a diagram of marked simplicial sets, the marking on the relative nerve is
the marking of each edge's value in the diagram object at its target. This is
[HTT Definition 3.2.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=217)
(April 2017, printed p. 199).
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : Type u} [SmallCategory C]

/-- The target value of a degenerate relative edge factors through a vertex and is marked. -/
theorem markedRelativeNerve_edgeTargetValue_const_mem (F : C ⥤ MarkedSSet.{u})
    (x : (relativeNerve (F ⋙ MarkedSSet.forget)) _⦋0⦌) :
    RelativeNerve.edgeTargetValue (SSet.const x) ∈
      (F.obj ((SSet.yonedaEquiv (SSet.const x : Δ[1] ⟶ _)).base.obj 1)).marked := by
  have h : SSet.yonedaEquiv (SSet.const x : Δ[1] ⟶ _) =
      x.restrict (SimplexCategory.σ (0 : Fin 1)) := by
    rw [← SSet.comp_const (SSet.stdSimplex.σ (0 : Fin 1)),
      SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rfl
  unfold RelativeNerve.edgeTargetValue
  rw [h]
  exact (F.obj (x.base.obj 0)).comp_vertex_mem _ _

/-- The marked relative nerve of a diagram on a small category. -/
def markedRelativeNerve (F : C ⥤ MarkedSSet.{u}) : MarkedSSet.{u} where
  obj := relativeNerve (F ⋙ MarkedSSet.forget)
  marked := {e | RelativeNerve.edgeTargetValue e ∈ (F.obj ((SSet.yonedaEquiv e).base.obj 1)).marked}
  const_mem := markedRelativeNerve_edgeTargetValue_const_mem F

@[simp]
theorem markedRelativeNerve_obj (F : C ⥤ MarkedSSet.{u}) :
    (markedRelativeNerve F).obj = relativeNerve (F ⋙ MarkedSSet.forget) :=
  rfl

/-- The marking is tested on the full edge in the target diagram value. -/
theorem mem_markedRelativeNerve_iff (F : C ⥤ MarkedSSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ relativeNerve (F ⋙ MarkedSSet.forget)) :
    e ∈ (markedRelativeNerve F).marked ↔
      RelativeNerve.edgeTargetValue e ∈ (F.obj ((SSet.yonedaEquiv e).base.obj 1)).marked :=
  Iff.rfl

/-- The original relative nerve projection, with every edge of the base marked. -/
def markedRelativeNerveProjection (F : C ⥤ MarkedSSet.{u}) :
    markedRelativeNerve F ⟶ MarkedSSet.sharp.obj (nerve C) :=
  (MarkedSSet.sharpHomEquiv _ _).symm (relativeNerveProjection (F ⋙ MarkedSSet.forget))

@[simp]
theorem markedRelativeNerveProjection_hom (F : C ⥤ MarkedSSet.{u}) :
    (markedRelativeNerveProjection F).hom = relativeNerveProjection (F ⋙ MarkedSSet.forget) :=
  rfl

/-- Projection of an edge recovers its original chain, in the original orientation. -/
theorem markedRelativeNerveProjection_edge (F : C ⥤ MarkedSSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ relativeNerve (F ⋙ MarkedSSet.forget)) :
    SSet.yonedaEquiv (e ≫ (markedRelativeNerveProjection F).hom) = (SSet.yonedaEquiv e).base :=
  rfl

variable {F G H : C ⥤ MarkedSSet.{u}}

/-- A natural transformation of marked diagrams induces a marked map of relative nerves. -/
def markedRelativeNerveMap (η : F ⟶ G) : markedRelativeNerve F ⟶ markedRelativeNerve G where
  hom := relativeNerveMap (Functor.whiskerRight η MarkedSSet.forget)
  map_mem {e} he :=
    (η.app ((SSet.yonedaEquiv e).base.obj 1)).map_mem ((mem_markedRelativeNerve_iff F e).1 he)

@[simp]
theorem markedRelativeNerveMap_hom (η : F ⟶ G) :
    (markedRelativeNerveMap η).hom = relativeNerveMap (Functor.whiskerRight η MarkedSSet.forget) :=
  rfl

/-- Under a natural transformation the target value is postcomposed at the same index. -/
theorem markedRelativeNerve_edgeTargetValue_naturality (η : F ⟶ G)
    (e : (Δ[1] : SSet.{u}) ⟶ relativeNerve (F ⋙ MarkedSSet.forget)) :
    RelativeNerve.edgeTargetValue (e ≫ (markedRelativeNerveMap η).hom) =
      RelativeNerve.edgeTargetValue e ≫ (η.app ((SSet.yonedaEquiv e).base.obj 1)).hom :=
  rfl

@[reassoc (attr := simp)]
theorem markedRelativeNerveMap_projection (η : F ⟶ G) :
    markedRelativeNerveMap η ≫ markedRelativeNerveProjection G = markedRelativeNerveProjection F :=
  MarkedSSet.hom_ext (relativeNerveMap_projection _)

@[simp]
theorem markedRelativeNerveMap_id (F : C ⥤ MarkedSSet.{u}) :
    markedRelativeNerveMap (𝟙 F) = 𝟙 (markedRelativeNerve F) := by
  apply MarkedSSet.hom_ext
  exact relativeNerveMap_id _

@[simp]
theorem markedRelativeNerveMap_comp (η : F ⟶ G) (θ : G ⟶ H) :
    markedRelativeNerveMap (η ≫ θ) = markedRelativeNerveMap η ≫ markedRelativeNerveMap θ := by
  apply MarkedSSet.hom_ext
  exact relativeNerveMap_comp (Functor.whiskerRight η MarkedSSet.forget)
    (Functor.whiskerRight θ MarkedSSet.forget)

/-- The marked relative nerve as a functor to the slice over the sharply marked indexing nerve. -/
def markedRelativeNerveFunctor : (C ⥤ MarkedSSet.{u}) ⥤ MarkedSSetOver (nerve C) where
  obj F := Over.mk (markedRelativeNerveProjection (C := C) F)
  map η := Over.homMk (markedRelativeNerveMap η) (markedRelativeNerveMap_projection η)
  map_id F := Over.OverMorphism.ext (markedRelativeNerveMap_id F)
  map_comp η θ := Over.OverMorphism.ext (markedRelativeNerveMap_comp η θ)

@[simp]
theorem markedRelativeNerveFunctor_obj_hom (F : C ⥤ MarkedSSet.{u}) :
    (markedRelativeNerveFunctor.obj F).hom = markedRelativeNerveProjection F :=
  rfl

@[simp]
theorem markedRelativeNerveFunctor_map_left (η : F ⟶ G) :
    (markedRelativeNerveFunctor.map η).left = markedRelativeNerveMap η :=
  rfl

end

end HigherToposTheory
