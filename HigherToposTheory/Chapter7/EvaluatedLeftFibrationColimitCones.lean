module

public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
public import HigherToposTheory.Chapter6.UniversalColimitsLocalization
public import HigherToposTheory.Chapter7.InternalColimitPresheafComparison

import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization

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

set_option backward.isDefEq.respectTransparency false in
private theorem pointedSpaceColimitConeFamily_extensionPullback
    {K D E : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : D ⟶ functorSimplicialSet K spaces.{u}) (p : E ⟶ D ⊗ K)
    {g : E ⟶ simplicialUndercategory (onePointSpaceVertex.{u})}
    (h : IsPullback g p pointedSpacesProjection ((β_ D K).hom ≫ uncurry b)) :
    let q := spaceColimitConeFamily b
    let p' := pullback.snd pointedSpacesProjection (uncurry q)
    ∃ a : E ⟶ pullback pointedSpacesProjection (uncurry q),
      a ≫ pullback.fst pointedSpacesProjection (uncurry q) = g ∧
      IsPullback a p p' (D ◁ simplicialRightConeDiagram.app K) := by
  intro q p'
  let i := D ◁ simplicialRightConeDiagram.app K
  have hb : i ≫ uncurry q = (β_ D K).hom ≫ uncurry b :=
    uncurry_spaceColimitConeFamily_restriction b
  let a := pullback.lift g (p ≫ i) (by rw [Category.assoc, hb]; exact h.w)
  have hProj : a ≫ p' = p ≫ i := pullback.lift_snd _ _ _
  have hClass : a ≫ pullback.fst pointedSpacesProjection (uncurry q) = g := pullback.lift_fst _ _ _
  have hApex : IsPullback (a ≫ pullback.fst pointedSpacesProjection (uncurry q)) p
      pointedSpacesProjection (i ≫ uncurry q) := by
    rw [hClass, hb]
    exact h
  have ha := IsPullback.of_right hApex hProj
    (IsPullback.of_hasPullback pointedSpacesProjection (uncurry q))
  exact ⟨a, hClass, ha⟩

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
  obtain ⟨a, _, ha⟩ := pointedSpaceColimitConeFamily_extensionPullback b p h
  refine ⟨a, ha, fun d ↦ ?_⟩
  exact (isColimitDiagram_evalAtVertex_iff_geometric_of_pointedFamily q p'
    (IsPullback.of_hasPullback pointedSpacesProjection (uncurry q)) d).1
    (isColimitDiagram_spaceColimitConeFamily_evalAtVertex b d)

set_option backward.isDefEq.respectTransparency false in
/-- The chosen evaluated cone restricts along the entire diagram parameter. -/
theorem spaceColimitConeFamily_precompose {K P D : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (i : P ⟶ D) (b : D ⟶ functorSimplicialSet K spaces.{u}) :
    spaceColimitConeFamily (i ≫ b) = spaceColimitConeFamily b ≫ (pre i).app spaces.{u} := by
  simp only [spaceColimitConeFamily, pre_map, NatTrans.comp_app, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A change of indexing shape compares the chosen colimit cone of the restricted
classifier with the original colimit cone restricted to that shape. The joined
interval records one map of cones over the common diagram in the entire parameter. -/
theorem exists_spaceColimitConeFamily_reindex {K L D : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) :
    ∃ q : simplicialJoin K (Δ[1] : SSet.{u + 1}) ⟶ functorSimplicialSet D spaces.{u},
      joinIntervalConeInclusion K 0 ≫ q = spaceColimitConeFamily (b ≫ (pre r).app spaces.{u}) ∧
      joinIntervalConeInclusion K 1 ≫ q = simplicialRightConeFunctor.map r ≫ spaceColimitConeFamily b := by
  let q₀ := spaceColimitConeFamily (b ≫ (pre r).app spaces.{u})
  let q₁ := simplicialRightConeFunctor.map r ≫ spaceColimitConeFamily b
  have hbase (M : SSet.{u + 1}) [FunctorToTypes.Small.{u} M]
      (a : D ⟶ functorSimplicialSet M spaces.{u}) :
      simplicialRightConeDiagram.app M ≫ spaceColimitConeFamily a = transposeFamily a := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_spaceColimitConeFamily_restriction, transposeFamily, uncurry_curry]
  have htranspose : transposeFamily (b ≫ (pre r).app spaces.{u}) = r ≫ transposeFamily b := by
    calc
      _ = transposeFamily (transposeFamily (r ≫ transposeFamily b)) := by
        rw [transposeFamily_pre r (transposeFamily b), transposeFamily_twice]
      _ = _ := transposeFamily_twice _
  have h₀ : simplicialJoinInl K Δ[0] ≫ q₀ = r ≫ transposeFamily b :=
    (hbase K _).trans htranspose
  have h₁ : simplicialJoinInl K Δ[0] ≫ q₁ = r ≫ transposeFamily b := by
    change simplicialRightConeDiagram.app K ≫
      (simplicialRightConeFunctor.map r ≫ spaceColimitConeFamily b) = _
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality r, Functor.id_map,
      Category.assoc, hbase]
  have hcol : IsColimitDiagram q₀ := (isColimitDiagram_functorSpaces_iff _).2
    (isColimitDiagram_spaceColimitConeFamily_evalAtVertex _)
  exact exists_joinInterval_of_isColimitDiagram q₀ q₁ h₀ h₁ hcol

/-- Choose the shape comparison on the universal diagram classifier and
precompose with the supplied family. All parameter simplices then use the
same comparison. -/
noncomputable def spaceColimitReindexingConeFamily {K L D : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) :
    simplicialJoin K (Δ[1] : SSet.{u + 1}) ⟶ functorSimplicialSet D spaces.{u} :=
  (exists_spaceColimitConeFamily_reindex r (𝟙 (functorSimplicialSet L spaces.{u}))).choose ≫
    (pre b).app spaces.{u}

set_option backward.isDefEq.respectTransparency false in
/-- The universal choice restricts to the two given colimit cone families. -/
theorem spaceColimitReindexingConeFamily_ends {K L D : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) :
    joinIntervalConeInclusion K 0 ≫ spaceColimitReindexingConeFamily r b =
      spaceColimitConeFamily (b ≫ (pre r).app spaces.{u}) ∧
    joinIntervalConeInclusion K 1 ≫ spaceColimitReindexingConeFamily r b =
      simplicialRightConeFunctor.map r ≫ spaceColimitConeFamily b := by
  have h := (exists_spaceColimitConeFamily_reindex r (𝟙 (functorSimplicialSet L spaces.{u}))).choose_spec
  constructor
  · rw [spaceColimitReindexingConeFamily, ← Category.assoc, h.1,
      ← spaceColimitConeFamily_precompose, Category.id_comp]
  · rw [spaceColimitReindexingConeFamily, ← Category.assoc, h.2, Category.assoc,
      ← spaceColimitConeFamily_precompose, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the chosen shape comparison along any simplicial operator
gives the chosen comparison on the restricted classifier. -/
theorem spaceColimitReindexingConeFamily_precompose {K L D D' : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) (i : D' ⟶ D) :
    spaceColimitReindexingConeFamily r (i ≫ b) = spaceColimitReindexingConeFamily r b ≫ (pre i).app spaces.{u} := by
  simp only [spaceColimitReindexingConeFamily, pre_map, NatTrans.comp_app, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The colimit comparison at the apex restricts along every parameter
map, including the face and degeneracy operators of a site simplex. -/
theorem spaceColimitReindexingConeFamily_apex_precompose {K L D D' : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) (i : D' ⟶ D) :
    uncurry (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ spaceColimitReindexingConeFamily r (i ≫ b)) =
      (i ▷ (Δ[1] : SSet.{u + 1})) ≫
        uncurry (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ spaceColimitReindexingConeFamily r b) := by
  rw [spaceColimitReindexingConeFamily_precompose, ← Category.assoc, uncurry_pre_app]

/-- The pointed total space of the chosen shape comparison. -/
noncomputable abbrev pointedSpaceColimitReindexingTotal {K L D : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) : SSet.{u + 1} :=
  pullback pointedSpacesProjection (uncurry (spaceColimitReindexingConeFamily r b))

set_option backward.isDefEq.respectTransparency false in
private theorem uncurry_spaceColimitReindexingConeFamily_precompose {K L D D' : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) {b' : D' ⟶ functorSimplicialSet L spaces.{u}}
    (i : D' ⟶ D) (hi : i ≫ b = b') :
    (i ▷ simplicialJoin K (Δ[1] : SSet.{u + 1})) ≫ uncurry (spaceColimitReindexingConeFamily r b) =
      uncurry (spaceColimitReindexingConeFamily r b') := by
  rw [← uncurry_pre_app, ← spaceColimitReindexingConeFamily_precompose, hi]

/-- The canonical map of pointed comparison totals along a restriction
of the classifier parameter. -/
noncomputable def pointedSpaceColimitReindexingTotalMap {K L D D' : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) {b' : D' ⟶ functorSimplicialSet L spaces.{u}}
    (i : D' ⟶ D) (hi : i ≫ b = b') :
    pointedSpaceColimitReindexingTotal r b' ⟶ pointedSpaceColimitReindexingTotal r b :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (i ▷ simplicialJoin K (Δ[1] : SSet.{u + 1})))
    (by rw [Category.assoc, uncurry_spaceColimitReindexingConeFamily_precompose r b i hi];
        exact pullback.condition)

@[reassoc]
theorem pointedSpaceColimitReindexingTotalMap_fst {K L D D' : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) {b' : D' ⟶ functorSimplicialSet L spaces.{u}}
    (i : D' ⟶ D) (hi : i ≫ b = b') :
    pointedSpaceColimitReindexingTotalMap r b i hi ≫ pullback.fst _ _ =
      pullback.fst pointedSpacesProjection (uncurry (spaceColimitReindexingConeFamily r b')) :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem pointedSpaceColimitReindexingTotalMap_snd {K L D D' : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) {b' : D' ⟶ functorSimplicialSet L spaces.{u}}
    (i : D' ⟶ D) (hi : i ≫ b = b') :
    pointedSpaceColimitReindexingTotalMap r b i hi ≫ pullback.snd _ _ =
      pullback.snd pointedSpacesProjection (uncurry (spaceColimitReindexingConeFamily r b')) ≫
        (i ▷ simplicialJoin K (Δ[1] : SSet.{u + 1})) :=
  pullback.lift_snd _ _ _

/-- The comparison total is pulled back along the original restriction
of the classifier parameter. -/
theorem isPullback_pointedSpaceColimitReindexingTotalMap {K L D D' : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) {b' : D' ⟶ functorSimplicialSet L spaces.{u}}
    (i : D' ⟶ D) (hi : i ≫ b = b') :
    IsPullback (pointedSpaceColimitReindexingTotalMap r b i hi)
      (pullback.snd pointedSpacesProjection (uncurry (spaceColimitReindexingConeFamily r b')))
      (pullback.snd pointedSpacesProjection (uncurry (spaceColimitReindexingConeFamily r b)))
      (i ▷ simplicialJoin K (Δ[1] : SSet.{u + 1})) := by
  refine IsPullback.of_right ?_ (pointedSpaceColimitReindexingTotalMap_snd r b i hi)
    (IsPullback.of_hasPullback pointedSpacesProjection (uncurry (spaceColimitReindexingConeFamily r b)))
  rw [pointedSpaceColimitReindexingTotalMap_fst, uncurry_spaceColimitReindexingConeFamily_precompose r b i hi]
  exact IsPullback.of_hasPullback _ _

/-- The pointed total map on an identity parameter is the identity. -/
theorem pointedSpaceColimitReindexingTotalMap_id {K L D : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) :
    pointedSpaceColimitReindexingTotalMap r b (𝟙 D) (Category.id_comp b) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [pointedSpaceColimitReindexingTotalMap_fst, Category.id_comp]
  · rw [pointedSpaceColimitReindexingTotalMap_snd, Category.id_comp, id_whiskerRight, Category.comp_id]

/-- The pointed total map for successive parameter restrictions is their
composite on the same chosen comparison. -/
theorem pointedSpaceColimitReindexingTotalMap_comp {K L D D' D'' : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) {b' : D' ⟶ functorSimplicialSet L spaces.{u}}
    {b'' : D'' ⟶ functorSimplicialSet L spaces.{u}}
    (i : D' ⟶ D) (hi : i ≫ b = b') (j : D'' ⟶ D') (hj : j ≫ b' = b'') :
    pointedSpaceColimitReindexingTotalMap r b (j ≫ i) ((Category.assoc _ _ _).trans
      ((congrArg (j ≫ ·) hi).trans hj)) =
      pointedSpaceColimitReindexingTotalMap r b' j hj ≫ pointedSpaceColimitReindexingTotalMap r b i hi := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pointedSpaceColimitReindexingTotalMap_fst]
  · simp only [Category.assoc, pointedSpaceColimitReindexingTotalMap_snd,
      pointedSpaceColimitReindexingTotalMap_snd_assoc, comp_whiskerRight]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the given input total and its comparison along a parameter
map yields the corresponding square for the restricted chosen cone. The
map of input totals commutes with the canonical map of comparison totals. -/
theorem exists_pointedSpaceColimitReindexingConeFamily_source_precompose
    {K L D D' E : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L]
    (r : K ⟶ L) (b : D ⟶ functorSimplicialSet L spaces.{u}) {b' : D' ⟶ functorSimplicialSet L spaces.{u}}
    (i : D' ⟶ D) (hi : i ≫ b = b') (p : E ⟶ D ⊗ K) (a : E ⟶ pointedSpaceColimitReindexingTotal r b)
    (ha : IsPullback a p (pullback.snd pointedSpacesProjection (uncurry (spaceColimitReindexingConeFamily r b)))
      (D ◁ simplicialJoinInl K (Δ[1] : SSet.{u + 1}))) :
    ∃ a' : pullback p (i ▷ K) ⟶ pointedSpaceColimitReindexingTotal r b',
      a' ≫ pointedSpaceColimitReindexingTotalMap r b i hi = pullback.fst p (i ▷ K) ≫ a ∧
      IsPullback a' (pullback.snd p (i ▷ K))
        (pullback.snd pointedSpacesProjection (uncurry (spaceColimitReindexingConeFamily r b')))
        (D' ◁ simplicialJoinInl K (Δ[1] : SSet.{u + 1})) := by
  let k := simplicialJoinInl K (Δ[1] : SSet.{u + 1})
  have hl := IsPullback.of_hasPullback p (i ▷ K)
  have hr := isPullback_pointedSpaceColimitReindexingTotalMap r b i hi
  have hw : (pullback.fst p (i ▷ K) ≫ a) ≫
      pullback.snd pointedSpacesProjection (uncurry (spaceColimitReindexingConeFamily r b)) =
        (pullback.snd p (i ▷ K) ≫ (D' ◁ k)) ≫ (i ▷ simplicialJoin K (Δ[1] : SSet.{u + 1})) := by
    rw [Category.assoc, ha.w, ← Category.assoc, hl.w, Category.assoc, ← whisker_exchange, Category.assoc]
  let a' := hr.lift (pullback.fst p (i ▷ K) ≫ a) (pullback.snd p (i ▷ K) ≫ (D' ◁ k)) hw
  have hF : a' ≫ pointedSpaceColimitReindexingTotalMap r b i hi = pullback.fst p (i ▷ K) ≫ a :=
    hr.lift_fst _ _ _
  have hS : a' ≫ pullback.snd pointedSpacesProjection (uncurry (spaceColimitReindexingConeFamily r b')) =
      pullback.snd p (i ▷ K) ≫ (D' ◁ k) := hr.lift_snd _ _ _
  refine ⟨a', hF, IsPullback.of_right ?_ hS hr⟩
  rw [hF, whisker_exchange]
  exact hl.paste_horiz ha

set_option backward.isDefEq.respectTransparency false in
private theorem spaceColimitConeFamily_tip {K D : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : D ⟶ functorSimplicialSet K spaces.{u}) :
    simplicialRightConePoint.app K ≫ spaceColimitConeFamily b =
      SSet.const (functionSpaceVertexEquiv D spaces.{u} (b ≫ spaceColimitFunctor K)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply (functionSpaceVertexEquiv D spaces.{u}).symm.injective
  rw [Equiv.symm_apply_apply]
  exact spaceColimitConeFamily_apex b

set_option backward.isDefEq.respectTransparency false in
private theorem uncurry_spaceColimitConeFamily_tip {K D : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (b : D ⟶ functorSimplicialSet K spaces.{u}) :
    uncurry (simplicialRightConePoint.app K ≫ spaceColimitConeFamily b) =
      fst D (Δ[0] : SSet.{u + 1}) ≫ b ≫ spaceColimitFunctor K := by
  rw [spaceColimitConeFamily_tip, ← SSet.yonedaEquiv_symm_zero]
  have hConst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [hConst, Category.id_comp] using uncurry_functionSpaceDiagramPoint (b ≫ spaceColimitFunctor K) Δ[0]

private theorem joinIntervalConeInclusion_tip (K : SSet.{u + 1}) (j : Fin 2) :
    stdSimplex.δ j.rev ≫ simplicialJoinInr K Δ[1] =
      simplicialRightConePoint.app K ≫ joinIntervalConeInclusion K j :=
  (simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ j.rev)).symm

private theorem simplicialRightConePoint_map {K L : SSet.{u + 1}} (r : K ⟶ L) :
    simplicialRightConePoint.app K ≫ simplicialRightConeFunctor.map r = simplicialRightConePoint.app L := by
  rw [← simplicialRightConePoint.naturality r]
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
/-- The map of cones across a change of shape induces an actual natural
transformation between the two evaluated colimit functors. -/
theorem exists_spaceColimitFunctor_reindex {K L D : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) :
    ∃ a : (Δ[1] : SSet.{u + 1}) ⟶ functorSimplicialSet D spaces.{u},
      stdSimplex.δ (1 : Fin 2) ≫ a = SSet.const
        (functionSpaceVertexEquiv D spaces.{u} (b ≫ (pre r).app spaces.{u} ≫ spaceColimitFunctor K)) ∧
      stdSimplex.δ (0 : Fin 2) ≫ a = SSet.const
        (functionSpaceVertexEquiv D spaces.{u} (b ≫ spaceColimitFunctor L)) := by
  let q := spaceColimitReindexingConeFamily r b
  obtain ⟨h₀, h₁⟩ := spaceColimitReindexingConeFamily_ends r b
  have hEnd₀ : stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInr K Δ[1] =
      simplicialRightConePoint.app K ≫ joinIntervalConeInclusion K 0 := joinIntervalConeInclusion_tip K 0
  have hEnd₁ : stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K Δ[1] =
      simplicialRightConePoint.app K ≫ joinIntervalConeInclusion K 1 := joinIntervalConeInclusion_tip K 1
  refine ⟨simplicialJoinInr K Δ[1] ≫ q, ?_, ?_⟩
  · rw [← Category.assoc, hEnd₀, Category.assoc, show joinIntervalConeInclusion K 0 ≫ q = _ from h₀,
      spaceColimitConeFamily_tip, Category.assoc]
  · rw [← Category.assoc, hEnd₁, Category.assoc, show joinIntervalConeInclusion K 1 ≫ q = _ from h₁,
      ← Category.assoc, simplicialRightConePoint_map,
      spaceColimitConeFamily_tip]

set_option backward.isDefEq.respectTransparency false in
/-- The original pointed total is a pullback of the comparison chosen on
the universal classifier. -/
theorem exists_pointedSpaceColimitReindexingConeFamily_source {K L D E : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) (p : E ⟶ D ⊗ K)
    {g : E ⟶ simplicialUndercategory (onePointSpaceVertex.{u})}
    (h : IsPullback g p pointedSpacesProjection ((β_ D K).hom ≫ uncurry (b ≫ (pre r).app spaces.{u}))) :
    let q := spaceColimitReindexingConeFamily r b
    ∃ a : E ⟶ pullback pointedSpacesProjection (uncurry q),
      a ≫ pullback.fst pointedSpacesProjection (uncurry q) = g ∧
      IsPullback a p (pullback.snd pointedSpacesProjection (uncurry q))
        (D ◁ simplicialJoinInl K (Δ[1] : SSet.{u + 1})) := by
  intro q
  have h₀ : joinIntervalConeInclusion K 0 ≫ q = spaceColimitConeFamily (b ≫ (pre r).app spaces.{u}) :=
    (spaceColimitReindexingConeFamily_ends r b).1
  let i := D ◁ simplicialJoinInl K (Δ[1] : SSet.{u + 1})
  have hb : i ≫ uncurry q = (β_ D K).hom ≫ uncurry (b ≫ (pre r).app spaces.{u}) := by
    change (D ◁ simplicialJoinInl K Δ[1]) ≫ uncurry q = _
    rw [← uncurry_natural_left, ← joinIntervalConeInclusion_base K 0, Category.assoc, h₀]
    exact uncurry_spaceColimitConeFamily_restriction _
  let a := pullback.lift g (p ≫ i) (by rw [Category.assoc, hb]; exact h.w)
  have ha : a ≫ pullback.fst pointedSpacesProjection (uncurry q) = g := pullback.lift_fst _ _ _
  have hApex : IsPullback (a ≫ pullback.fst pointedSpacesProjection (uncurry q)) p
      pointedSpacesProjection (i ≫ uncurry q) := by
    rw [ha, hb]
    exact h
  exact ⟨a, ha, IsPullback.of_right hApex (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback pointedSpacesProjection (uncurry q))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The comparison across a change of shape retains the original total
space. Its given pointed classifier square is the restriction of the
comparison's total pointed fibration along the original diagram inclusion. -/
theorem exists_pointedSpaceColimitConeFamily_reindex {K L D E : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u}) (p : E ⟶ D ⊗ K)
    {g : E ⟶ simplicialUndercategory (onePointSpaceVertex.{u})}
    (h : IsPullback g p pointedSpacesProjection ((β_ D K).hom ≫ uncurry (b ≫ (pre r).app spaces.{u}))) :
    ∃ q : simplicialJoin K (Δ[1] : SSet.{u + 1}) ⟶ functorSimplicialSet D spaces.{u},
      joinIntervalConeInclusion K 0 ≫ q = spaceColimitConeFamily (b ≫ (pre r).app spaces.{u}) ∧
      joinIntervalConeInclusion K 1 ≫ q = simplicialRightConeFunctor.map r ≫ spaceColimitConeFamily b ∧
      ∃ a : E ⟶ pullback pointedSpacesProjection (uncurry q),
        a ≫ pullback.fst pointedSpacesProjection (uncurry q) = g ∧
        IsPullback a p (pullback.snd pointedSpacesProjection (uncurry q))
          (D ◁ simplicialJoinInl K (Δ[1] : SSet.{u + 1})) := by
  obtain ⟨h₀, h₁⟩ := spaceColimitReindexingConeFamily_ends r b
  exact ⟨spaceColimitReindexingConeFamily r b, h₀, h₁, exists_pointedSpaceColimitReindexingConeFamily_source r b p h⟩

set_option backward.isDefEq.respectTransparency false in
/-- A value change of diagrams over the whole parameter induces the actual
map of colimit values. One pointed total family yields the cone, and the
two endpoint totals are restrictions of the same pullback square. -/
theorem exists_pointedSpaceColimitConeFamily_valueChange {K D E : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K]
    (γ : (Δ[1] : SSet.{u + 1}) ⟶ functorSimplicialSet D (functorSimplicialSet K spaces.{u}))
    (p : E ⟶ (D ⊗ (Δ[1] : SSet.{u + 1})) ⊗ K)
    {g : E ⟶ simplicialUndercategory (onePointSpaceVertex.{u})}
    (h : IsPullback g p pointedSpacesProjection ((β_ (D ⊗ Δ[1]) K).hom ≫ uncurry (uncurry γ))) :
    let P := D ⊗ (Δ[1] : SSet.{u + 1})
    let q := spaceColimitConeFamily (uncurry γ)
    let p' := pullback.snd pointedSpacesProjection (uncurry q)
    let v := uncurry (γ ≫ (ihom D).map (spaceColimitFunctor K))
    let t := P ◁ simplicialRightConePoint.app K
    (functionSpaceVertexEquiv P spaces.{u}).symm (colimitConeApex q) = v ∧
    IsPullback (pullback.fst p' t ≫ pullback.fst pointedSpacesProjection (uncurry q))
      (pullback.snd p' t) pointedSpacesProjection (fst P (Δ[0] : SSet.{u + 1}) ≫ v) ∧
    (∀ i : Fin 2, q ≫ (pre (D ◁ stdSimplex.δ i)).app spaces.{u} =
      spaceColimitConeFamily (uncurry (stdSimplex.δ i ≫ γ))) ∧
    ∃ a : E ⟶ pullback pointedSpacesProjection (uncurry q),
      a ≫ pullback.fst pointedSpacesProjection (uncurry q) = g ∧
      IsPullback a p p' (P ◁ simplicialRightConeDiagram.app K) ∧
      ∀ i : Fin 2,
        let j := (D ◁ stdSimplex.δ i) ▷ K
        IsPullback (pullback.fst p j ≫ a) (pullback.snd p j) p'
          (j ≫ (P ◁ simplicialRightConeDiagram.app K)) := by
  intro P q p' v t
  obtain ⟨a, hClass, ha⟩ := pointedSpaceColimitConeFamily_extensionPullback (uncurry γ) p h
  have hv : uncurry γ ≫ spaceColimitFunctor K = v := (uncurry_natural_right _ _).symm
  have ht : t ≫ uncurry q = fst P (Δ[0] : SSet.{u + 1}) ≫ v := by
    change (P ◁ simplicialRightConePoint.app K) ≫ uncurry q = _
    rw [← uncurry_natural_left, uncurry_spaceColimitConeFamily_tip, hv]
  refine ⟨(spaceColimitConeFamily_apex _).trans hv, ?_, ?_, a, hClass, ha, fun i ↦ ?_⟩
  · rw [← ht]
    exact (IsPullback.of_hasPullback p' t).paste_horiz
      (IsPullback.of_hasPullback pointedSpacesProjection (uncurry q))
  · intro i
    rw [uncurry_natural_left]
    exact (spaceColimitConeFamily_precompose _ _).symm
  · exact (IsPullback.of_hasPullback p _).paste_horiz ha

set_option backward.isDefEq.respectTransparency false in
/-- A value change to the reindexed classifier composes with the shape
comparison in the parameter functor category. The triangle retains the
original value change after application of the evaluated colimit functor. -/
theorem exists_spaceColimitFunctor_laxReindex {K L D : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (b : D ⟶ functorSimplicialSet L spaces.{u})
    (γ : (Δ[1] : SSet.{u + 1}) ⟶ functorSimplicialSet D (functorSimplicialSet K spaces.{u}))
    (hγ : stdSimplex.δ (0 : Fin 2) ≫ γ = SSet.const
      (functionSpaceVertexEquiv _ _ (b ≫ (pre r).app spaces.{u}))) :
    ∃ (s : (Δ[1] : SSet.{u + 1}) ⟶ functorSimplicialSet D spaces.{u})
      (t : (Δ[2] : SSet.{u + 1}) ⟶ functorSimplicialSet D spaces.{u}),
      stdSimplex.δ (1 : Fin 2) ≫ s = SSet.const
        (functionSpaceVertexEquiv D spaces.{u} (b ≫ (pre r).app spaces.{u} ≫ spaceColimitFunctor K)) ∧
      stdSimplex.δ (0 : Fin 2) ≫ s = SSet.const
        (functionSpaceVertexEquiv D spaces.{u} (b ≫ spaceColimitFunctor L)) ∧
      stdSimplex.δ (2 : Fin 3) ≫ t = γ ≫ (ihom D).map (spaceColimitFunctor K) ∧
      stdSimplex.δ (0 : Fin 3) ≫ t = s := by
  obtain ⟨s, hs₀, hs₁⟩ := exists_spaceColimitFunctor_reindex r b
  let V := functorSimplicialSet D spaces.{u}
  let : V.Quasicategory := functorSimplicialSet_quasicategory D spaces.{u}
  let v := γ ≫ (ihom D).map (spaceColimitFunctor K)
  have hEnds : stdSimplex.δ (0 : Fin 2) ≫ v = stdSimplex.δ (1 : Fin 2) ≫ s := by
    change stdSimplex.δ (0 : Fin 2) ≫ (γ ≫ _) = _
    rw [← Category.assoc, hγ, SSet.const_comp, hs₀]
    apply congrArg (SSet.const (X := Δ[0]))
    exact (functionSpaceVertexEquiv_post (b ≫ (pre r).app spaces.{u}) (spaceColimitFunctor K)).trans
      (congrArg (functionSpaceVertexEquiv D spaces.{u}) (Category.assoc _ _ _))
  let x : V _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ s)
  let e : Edge (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ v)) x :=
    Edge.mk (SSet.yonedaEquiv v) (stdSimplex.yonedaEquiv_δ_comp _ _).symm
      ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hEnds))
  let f : Edge x (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ s)) :=
    Edge.mk (SSet.yonedaEquiv s) (stdSimplex.yonedaEquiv_δ_comp _ _).symm
      (stdSimplex.yonedaEquiv_δ_comp _ _).symm
  let c := e.compStruct f
  refine ⟨s, SSet.yonedaEquiv.symm c.simplex, hs₀, hs₁, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact c.d₂
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact c.d₀

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The change of shape is compatible with an actual value change. The two
shape comparisons are faces of one family of cones, and its apex square has
the original value change evaluated by each colimit functor as its other
two sides. The input total and the apex total come from that same family. -/
theorem exists_pointedSpaceColimitConeFamily_shapeValueSquare {K L D E : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} L] (r : K ⟶ L)
    (γ : (Δ[1] : SSet.{u + 1}) ⟶ functorSimplicialSet D (functorSimplicialSet L spaces.{u}))
    (p : E ⟶ (D ⊗ (Δ[1] : SSet.{u + 1})) ⊗ K)
    {g : E ⟶ simplicialUndercategory (onePointSpaceVertex.{u})}
    (h : IsPullback g p pointedSpacesProjection
      ((β_ (D ⊗ Δ[1]) K).hom ≫ uncurry (uncurry γ ≫ (pre r).app spaces.{u}))) :
    let P := D ⊗ (Δ[1] : SSet.{u + 1})
    ∃ q : simplicialJoin K (Δ[1] : SSet.{u + 1}) ⟶ functorSimplicialSet P spaces.{u},
      let v := uncurry (simplicialJoinInr K Δ[1] ≫ q)
      let t := P ◁ simplicialJoinInr K (Δ[1] : SSet.{u + 1})
      let p' := pullback.snd pointedSpacesProjection (uncurry q)
      (∀ i : Fin 2,
        let qᵢ := q ≫ (pre (D ◁ stdSimplex.δ i)).app spaces.{u}
        joinIntervalConeInclusion K 0 ≫ qᵢ =
          spaceColimitConeFamily (uncurry (stdSimplex.δ i ≫ γ) ≫ (pre r).app spaces.{u}) ∧
        joinIntervalConeInclusion K 1 ≫ qᵢ =
          simplicialRightConeFunctor.map r ≫ spaceColimitConeFamily (uncurry (stdSimplex.δ i ≫ γ))) ∧
      (P ◁ stdSimplex.δ (1 : Fin 2)) ≫ v = fst P (Δ[0] : SSet.{u + 1}) ≫
        uncurry (γ ≫ (ihom D).map ((pre r).app spaces.{u} ≫ spaceColimitFunctor K)) ∧
      (P ◁ stdSimplex.δ (0 : Fin 2)) ≫ v = fst P (Δ[0] : SSet.{u + 1}) ≫
        uncurry (γ ≫ (ihom D).map (spaceColimitFunctor L)) ∧
      IsPullback (pullback.fst p' t ≫ pullback.fst pointedSpacesProjection (uncurry q))
        (pullback.snd p' t) pointedSpacesProjection v ∧
      ∃ a : E ⟶ pullback pointedSpacesProjection (uncurry q),
        a ≫ pullback.fst pointedSpacesProjection (uncurry q) = g ∧
        IsPullback a p p' (P ◁ simplicialJoinInl K (Δ[1] : SSet.{u + 1})) := by
  intro P
  obtain ⟨q, h₀, h₁, a, ha, hp⟩ := exists_pointedSpaceColimitConeFamily_reindex r (uncurry γ) p h
  have hEnd₀ : stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInr K Δ[1] =
      simplicialRightConePoint.app K ≫ joinIntervalConeInclusion K 0 := joinIntervalConeInclusion_tip K 0
  have hEnd₁ : stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K Δ[1] =
      simplicialRightConePoint.app K ≫ joinIntervalConeInclusion K 1 := joinIntervalConeInclusion_tip K 1
  refine ⟨q, ?_, ?_, ?_, ?_, a, ha, hp⟩
  · intro i qᵢ
    have hParam : (D ◁ stdSimplex.δ i) ≫ uncurry γ = uncurry (stdSimplex.δ i ≫ γ) :=
      (uncurry_natural_left _ _).symm
    constructor
    · change joinIntervalConeInclusion K 0 ≫ (q ≫ _) = _
      rw [← Category.assoc, h₀, ← spaceColimitConeFamily_precompose, ← Category.assoc, hParam]
    · change joinIntervalConeInclusion K 1 ≫ (q ≫ _) = _
      rw [← Category.assoc, h₁, Category.assoc, ← spaceColimitConeFamily_precompose, hParam]
  · change (P ◁ stdSimplex.δ (1 : Fin 2)) ≫ uncurry (simplicialJoinInr K Δ[1] ≫ q) = _
    rw [← uncurry_natural_left, ← Category.assoc, hEnd₀, Category.assoc, h₀,
      uncurry_spaceColimitConeFamily_tip, uncurry_natural_right, Category.assoc]
  · change (P ◁ stdSimplex.δ (0 : Fin 2)) ≫ uncurry (simplicialJoinInr K Δ[1] ≫ q) = _
    rw [← uncurry_natural_left, ← Category.assoc, hEnd₁, Category.assoc, h₁,
      ← Category.assoc, simplicialRightConePoint_map, uncurry_spaceColimitConeFamily_tip,
      uncurry_natural_right]
  · change IsPullback _ _ _ (uncurry (simplicialJoinInr K Δ[1] ≫ q))
    rw [uncurry_natural_left]
    exact (IsPullback.of_hasPullback _ _).paste_horiz
      (IsPullback.of_hasPullback pointedSpacesProjection (uncurry q))

end HigherToposTheory
