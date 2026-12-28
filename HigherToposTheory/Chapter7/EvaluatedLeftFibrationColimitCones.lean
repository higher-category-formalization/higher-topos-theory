module

public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
public import HigherToposTheory.Chapter7.InternalColimitPresheafComparison

import all HigherToposTheory.Chapter5.FilteredSpaceColimits

/-!
# Evaluating a family of classified left fibrations over colimit cones

A single pullback square over the parameter and cone compares the total
diagram to the pointed-spaces classifier. Its restriction to a parameter
vertex is again a classifier square for the same total projection. The
geometric base-inclusion criterion can therefore be used at every vertex
of one coherent family, as needed in the presheaf colimit comparison.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Fix the parameter of a diagram with shape `K`. -/
abbrev parameterVertexInclusion {D : SSet.{u}} (K : SSet.{u}) (d : D _⦋0⦌) :
    K ⟶ D ⊗ K :=
  lift (SSet.const d) (𝟙 K)

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting one classifier square at a parameter vertex classifies the
actual restricted total projection. The colimit test uses that projection's
original base inclusion. -/
theorem isColimitDiagram_evalAtVertex_iff_geometric_of_pointedFamily
    {K D E : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ functorSimplicialSet D spaces.{u})
    (p : E ⟶ D ⊗ simplicialRightCone K) {g : E ⟶ simplicialUndercategory (onePointSpaceVertex.{u})}
    (h : IsPullback g p pointedSpacesProjection (uncurry q)) (d : D _⦋0⦌) :
    IsColimitDiagram (q ≫ evalAtVertex d spaces.{u}) ↔
      simplicialGeometricWeakEquivalences (pullback.fst
        (pullback.snd p (parameterVertexInclusion (simplicialRightCone K) d))
        (simplicialRightConeDiagram.app K)) := by
  let j := parameterVertexInclusion (simplicialRightCone K) d
  let p' := pullback.snd p j
  let q' := q ≫ evalAtVertex d spaces.{u}
  have he : j ≫ uncurry q = q' := (comp_evalAtVertex d q).symm
  have h' : IsPullback (pullback.fst p j ≫ g) p' pointedSpacesProjection q' :=
    (congrArg (IsPullback (pullback.fst p j ≫ g) p' pointedSpacesProjection) he).mp
      ((IsPullback.of_hasPullback p j).paste_horiz h)
  let a := h'.isoPullback
  let b : Over.mk p' ≅ Over.mk (pullback.snd pointedSpacesProjection q') :=
    Over.isoMk a (IsPullback.isoPullback_hom_snd h')
  have hp' : leftFibrations p' :=
    leftFibrations.of_isPullback h' leftFibrations_pointedSpacesProjection
  have hq' : leftFibrations (pullback.snd pointedSpacesProjection q') :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection q')
      leftFibrations_pointedSpacesProjection
  have hClass : LeftFibrationCovariantZigzag (Over.mk p')
      (Over.mk (pullback.snd pointedSpacesProjection q')) :=
    LeftFibrationCovariantZigzag.of_vertexFibres b.hom hp' hq'
      (fun _ ↦ simplicialGeometricWeakEquivalences.of_isIso _)
  exact (classifiedLeftFibrationColimitConditions_tfae q' p' hp' hClass).out 1 3

/-- An actual family of pointed classifier squares and the corresponding
geometric realization tests supply the coherent evaluated cones. The
comparison to the prescribed output stays natural in the parameter. -/
def FilteredSpaceColimitConeFamily.of_pointedFamily
    {K D E : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsFiltered K)
    {f : D ⟶ spaces.{u}}
    (q : simplicialRightCone K ⟶ functorSimplicialSet D spaces.{u})
    (p : E ⟶ D ⊗ simplicialRightCone K) {g : E ⟶ simplicialUndercategory (onePointSpaceVertex.{u})}
    (h : IsPullback g p pointedSpacesProjection (uncurry q))
    (hreal : ∀ d : D _⦋0⦌, simplicialGeometricWeakEquivalences (pullback.fst
      (pullback.snd p (parameterVertexInclusion (simplicialRightCone K) d))
      (simplicialRightConeDiagram.app K)))
    (hstage : ∀ k : K _⦋0⦌, IsLeftExact ((functionSpaceVertexEquiv D spaces.{u}).symm
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)))
    (hapex : AreHomotopic f ((functionSpaceVertexEquiv D spaces.{u}).symm (colimitConeApex q))) :
    FilteredSpaceColimitConeFamily f where
  shape := K
  small := inferInstance
  filtered := hK
  family := q
  pointwise_colimit := fun d ↦ (isColimitDiagram_evalAtVertex_iff_geometric_of_pointedFamily q p h d).2
    (hreal d)
  stage_leftExact := hstage
  apex_comparison := hapex

/-- Restrict the universal colimit cone along one coherent diagram classifier. -/
noncomputable def spaceColimitConeFamily {K D : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : D ⟶ functorSimplicialSet K spaces.{u}) :
    simplicialRightCone K ⟶ functorSimplicialSet D spaces.{u} :=
  spaceColimitCone K ≫ (pre b).app spaces.{u}

set_option backward.isDefEq.respectTransparency false in
/-- The chosen cone family restricts to the original diagram classifier in
every parameter degree. -/
theorem uncurry_spaceColimitConeFamily_restriction
    {K D : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : D ⟶ functorSimplicialSet K spaces.{u}) :
    (D ◁ simplicialRightConeDiagram.app K) ≫ uncurry (spaceColimitConeFamily b) =
      (β_ D K).hom ≫ uncurry b := by
  have hb : simplicialRightConeDiagram.app K ≫ spaceColimitConeFamily b = transposeFamily b := by
    rw [spaceColimitConeFamily, ← Category.assoc, spaceColimitCone_base]
    change transposeFamily (𝟙 ((ihom K).obj spaces.{u})) ≫ (pre b).app spaces.{u} = _
    rw [← transposeFamily_pre, Category.comp_id]
  rw [← uncurry_natural_left, hb, transposeFamily, uncurry_curry]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the chosen cone family gives a colimit cone at each
parameter vertex. -/
theorem isColimitDiagram_spaceColimitConeFamily_evalAtVertex
    {K D : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : D ⟶ functorSimplicialSet K spaces.{u}) (d : D _⦋0⦌) :
    IsColimitDiagram (spaceColimitConeFamily b ≫ evalAtVertex d spaces.{u}) := by
  rw [spaceColimitConeFamily, Category.assoc, evalAtVertex_pre]
  exact (isColimitDiagram_functorSpaces_iff _).1 (isColimitDiagram_spaceColimitCone K) _

set_option backward.isDefEq.respectTransparency false in
/-- The apex of the chosen cone family is the colimit of the actual
diagram classifier, as a functor on its entire parameter. -/
theorem spaceColimitConeFamily_apex {K D : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : D ⟶ functorSimplicialSet K spaces.{u}) :
    (functionSpaceVertexEquiv D spaces.{u}).symm (colimitConeApex (spaceColimitConeFamily b)) =
      b ≫ spaceColimitFunctor K := by
  have h : colimitConeApex (spaceColimitConeFamily b) =
      ((pre b).app spaces.{u}).app (op ⦋0⦌) (colimitConeApex (spaceColimitCone K)) := by
    rw [colimitConeApex_eq_app_coneApex, colimitConeApex_eq_app_coneApex]
    rfl
  have hcol : functionSpaceVertexEquiv ((ihom K).obj spaces.{u}) spaces.{u} (spaceColimitFunctor K) =
      colimitConeApex (spaceColimitCone K) :=
    (functionSpaceVertexEquiv ((ihom K).obj spaces.{u}) spaces.{u}).apply_symm_apply _
  have hpre := (congrArg (fun x ↦ ((pre b).app spaces.{u}).app (op ⦋0⦌) x) hcol.symm).trans
    (functionSpaceVertexEquiv_pre b (spaceColimitFunctor K))
  exact (congrArg (functionSpaceVertexEquiv D spaces.{u}).symm (h.trans hpre)).trans
    ((functionSpaceVertexEquiv D spaces.{u}).symm_apply_apply _)

set_option backward.isDefEq.respectTransparency false in
/-- A coherent evaluated diagram classifier yields the cone family for the
presheaf criterion. Its stages are the actual evaluation maps of the
classifier. -/
noncomputable def FilteredSpaceColimitConeFamily.of_evaluatedDiagrams
    {K D : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsFiltered K)
    {f : D ⟶ spaces.{u}} (b : D ⟶ functorSimplicialSet K spaces.{u})
    (hstage : ∀ k : K _⦋0⦌, IsLeftExact (b ≫ evalAtVertex k spaces.{u}))
    (hapex : AreHomotopic f (b ≫ spaceColimitFunctor K)) :
    FilteredSpaceColimitConeFamily f where
  shape := K
  small := inferInstance
  filtered := hK
  family := spaceColimitConeFamily b
  pointwise_colimit := isColimitDiagram_spaceColimitConeFamily_evalAtVertex b
  stage_leftExact := fun k ↦ by
    have hb : simplicialRightConeDiagram.app K ≫ spaceColimitConeFamily b = transposeFamily b := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_spaceColimitConeFamily_restriction, transposeFamily,
        uncurry_curry]
    have hEval : (functionSpaceVertexEquiv D spaces.{u}).symm
        ((transposeFamily b).app (op ⦋0⦌) k) = b ≫ evalAtVertex k spaces.{u} :=
      (transposeFamily_apply (transposeFamily b) k).symm.trans
        (congrArg (· ≫ evalAtVertex k spaces.{u}) (transposeFamily_twice b))
    let evaluate (q : K ⟶ functorSimplicialSet D spaces.{u}) :=
      (functionSpaceVertexEquiv D spaces.{u}).symm (q.app (op ⦋0⦌) k)
    exact (congrArg IsLeftExact ((congrArg evaluate hb).trans hEval)).mpr (hstage k)
  apex_comparison := (congrArg (AreHomotopic f) (spaceColimitConeFamily_apex b)).mpr hapex

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pointed-space total realization of a chosen cone extends the same
base total fibration by a pullback square over the full parameter. At each
parameter vertex, the resulting base inclusion is a geometric weak
equivalence. -/
theorem exists_pointedSpaceColimitConeFamily_extension
    {K D E : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : D ⟶ functorSimplicialSet K spaces.{u}) (p : E ⟶ D ⊗ K)
    {g : E ⟶ simplicialUndercategory (onePointSpaceVertex.{u})}
    (h : IsPullback g p pointedSpacesProjection ((β_ D K).hom ≫ uncurry b)) :
    let q := spaceColimitConeFamily b
    let p' := pullback.snd pointedSpacesProjection (uncurry q)
    ∃ a : E ⟶ pullback pointedSpacesProjection (uncurry q),
      IsPullback a p p' (D ◁ simplicialRightConeDiagram.app K) ∧
      ∀ d : D _⦋0⦌, simplicialGeometricWeakEquivalences (pullback.fst
        (pullback.snd p' (parameterVertexInclusion (simplicialRightCone K) d))
        (simplicialRightConeDiagram.app K)) := by
  intro q p'
  let i := D ◁ simplicialRightConeDiagram.app K
  have hb : i ≫ uncurry q = (β_ D K).hom ≫ uncurry b :=
    uncurry_spaceColimitConeFamily_restriction b
  let a := pullback.lift g (p ≫ i) (by rw [Category.assoc, hb]; exact h.w)
  have hProj : a ≫ p' = p ≫ i := pullback.lift_snd _ _ _
  have hApex : IsPullback (a ≫ pullback.fst pointedSpacesProjection (uncurry q)) p
      pointedSpacesProjection (i ≫ uncurry q) := by
    rw [show a ≫ pullback.fst pointedSpacesProjection (uncurry q) = g from pullback.lift_fst _ _ _, hb]
    exact h
  have ha := IsPullback.of_right hApex hProj
    (IsPullback.of_hasPullback pointedSpacesProjection (uncurry q))
  refine ⟨a, ha, fun d ↦ ?_⟩
  exact (isColimitDiagram_evalAtVertex_iff_geometric_of_pointedFamily q p'
    (IsPullback.of_hasPullback pointedSpacesProjection (uncurry q)) d).1
    (isColimitDiagram_spaceColimitConeFamily_evalAtVertex b d)

end HigherToposTheory
