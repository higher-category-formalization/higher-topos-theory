module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction

import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionOppositeInterval
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import HigherToposTheory.Chapter5.ConsecutiveCocartesianLifts
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Left adjoints from pointwise universal arrows

A functor `g : D ⟶ C` of quasicategories admits a left adjoint as soon as every object `x` of `C`
admits a universal arrow `x ⟶ g(y)`: an edge such that, for every object `z` of `D`, applying `g`
and precomposing with it is an equivalence `Map_D(y, z) ⟶ Map_C(x, g z)`. This is the pointwise
form of [HTT Proposition 5.2.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=368)
(dual version). Any left adjoint sends `x` to an object isomorphic to `y` in the homotopy category.

## Main results

- `IsUniversalArrow g x y u`: the universal-arrow condition.
- `exists_quasicategoryLeftAdjoint_of_universalArrows`.
- `homotopyIso_leftAdjoint_of_universalArrow`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse rightMappingSpaceMap_comp rightMappingSpacePostcompose
    toKanHomotopyCategory quasicategory_op)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Pointwise universal-arrow criterion for quasicategory left adjoints -/

section PointwiseLeftAdjoint

/-- The comparison `Map_D(y, z) ⟶ Map_C(x, g z)` on right mapping spaces of opposites. -/
abbrev UniversalMappingMap {C D : SSet.{u}} [C.Quasicategory] (g : D ⟶ C)
    (x : C _⦋0⦌) (y z : D _⦋0⦌) (u : Edge x (g.app (Opposite.op ⦋0⦌) y)) :=
  letI : C.op.Quasicategory := quasicategory_op
  LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map g)
      (opObjEquiv.symm z) (opObjEquiv.symm y) ≫
    rightMappingSpacePostcompose (opObjEquiv.symm (g.app (Opposite.op ⦋0⦌) z)) (opEdge u)

/-- A pointwise universal arrow `(y, u : x ⟶ g(y))` for `g : D ⟶ C`: for every object `z` of `D`,
applying `g` and precomposing with `u` is an equivalence on right mapping spaces. -/
@[expose]
def IsUniversalArrow {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) (x : C _⦋0⦌) (y : D _⦋0⦌) (u : Edge x (g.app (op ⦋0⦌) y)) : Prop :=
  letI : C.op.Quasicategory := quasicategory_op
  ∀ z : D _⦋0⦌, IsIso (toKanHomotopyCategory.map (UniversalMappingMap g x y z u))

private theorem universalMappingMap_geometricHomMap {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (g : D ⟶ C) (x : C _⦋0⦌) (y z : D _⦋0⦌)
    (u : Edge x (g.app (op ⦋0⦌) y)) :
    letI : C.op.Quasicategory := quasicategory_op
    letI : D.op.Quasicategory := quasicategory_op
    toSimplicialGeometricHomotopyCategory.map (UniversalMappingMap g x y z u) ≫
        (rightMappingSpaceHomotopyIso (opObjEquiv.symm (g.app (op ⦋0⦌) z))
          (opObjEquiv.symm x)).hom ≫
        (geometricHomOppositeIso x (g.app (op ⦋0⦌) z)).hom =
      ((rightMappingSpaceHomotopyIso (opObjEquiv.symm z) (opObjEquiv.symm y)).hom ≫
        (geometricHomOppositeIso y z).hom) ≫
        homotopyHomMap g (x := y) (y := z) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge u)
          (SimplicialMap.homotopyEnrichmentVertex C (g.app (op ⦋0⦌) z)) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let gy := g.app (op ⦋0⦌) z
  let gfy := g.app (op ⦋0⦌) y
  let yp : D.op _⦋0⦌ := opObjEquiv.symm z
  let fyp : D.op _⦋0⦌ := opObjEquiv.symm y
  let gyp : C.op _⦋0⦌ := opObjEquiv.symm gy
  let gfyp : C.op _⦋0⦌ := opObjEquiv.symm gfy
  let xp : C.op _⦋0⦌ := opObjEquiv.symm x
  change toSimplicialGeometricHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map g) yp fyp ≫
        rightMappingSpacePostcompose gyp (opEdge u)) ≫
        (rightMappingSpaceHomotopyIso gyp xp).hom ≫ (geometricHomOppositeIso x gy).hom = _
  have hm : toSimplicialGeometricHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map g) yp fyp) ≫
        (rightMappingSpaceHomotopyIso gyp gfyp).hom =
      (rightMappingSpaceHomotopyIso yp fyp).hom ≫ homotopyHomMap (opFunctor.map g)
        (x := yp) (y := fyp) (x' := gyp) (y' := gfyp) rfl rfl :=
    rightMappingSpaceHomotopyIso_naturality (opFunctor.map g) yp fyp
  have hop : homotopyHomMap (opFunctor.map g) (x := yp) (y := fyp) (x' := gyp) (y' := gfyp)
      rfl rfl ≫ (geometricHomOppositeIso gfy gy).hom = (geometricHomOppositeIso y z).hom ≫
        homotopyHomMap g (x := y) (y := z) (x' := gfy) (y' := gy) rfl rfl :=
    geometricHomOppositeIso_naturality g y z
  rw [Functor.map_comp, Category.assoc, rightMappingSpaceHomotopyIso_postcompose_assoc]
  change toSimplicialGeometricHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map g) yp fyp) ≫
      (rightMappingSpaceHomotopyIso gyp gfyp).hom ≫
      homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex C.op gyp)
        (homotopyEnrichmentEdge (opEdge u)) ≫ (geometricHomOppositeIso x gy).hom = _
  rw [reassoc_of% hm, geometricHomOppositeIso_postcompose, geometricHomOppositeIso_edge,
    reassoc_of% hop]
  simp only [Category.assoc, gy]
  rfl

private theorem isIso_universalMappingMap_iff_geometric {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (g : D ⟶ C) (x : C _⦋0⦌) (y z : D _⦋0⦌)
    (u : Edge x (g.app (op ⦋0⦌) y)) :
    letI : C.op.Quasicategory := quasicategory_op
    IsIso (toKanHomotopyCategory.map (UniversalMappingMap g x y z u)) ↔
      IsIso (homotopyHomMap g (x := y) (y := z) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge u)
          (SimplicialMap.homotopyEnrichmentVertex C (g.app (op ⦋0⦌) z))) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  rw [← isIso_geometricMap_iff]
  have heq := universalMappingMap_geometricHomMap g x y z u
  let iR := (rightMappingSpaceHomotopyIso (opObjEquiv.symm (g.app (op ⦋0⦌) z))
      (opObjEquiv.symm x)).hom ≫ (geometricHomOppositeIso x (g.app (op ⦋0⦌) z)).hom
  let iL := (rightMappingSpaceHomotopyIso (opObjEquiv.symm z) (opObjEquiv.symm y)).hom ≫
      (geometricHomOppositeIso y z).hom
  have : IsIso iR := inferInstance
  have : IsIso iL := inferInstance
  constructor
  · intro h
    have : IsIso (iL ≫ homotopyHomMap g (x := y) (y := z) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge u)
          (SimplicialMap.homotopyEnrichmentVertex C (g.app (op ⦋0⦌) z))) := by
      rw [← heq]; infer_instance
    exact (isIso_comp_left_iff iL _).1 this
  · intro h
    have : IsIso (toSimplicialGeometricHomotopyCategory.map (UniversalMappingMap g x y z u) ≫ iR) := by
      rw [heq]; infer_instance
    exact (isIso_comp_right_iff _ iR).1 this

/-- The universal-arrow condition for `u` depends only on the class of `u` in the homotopy
category. -/
theorem isIso_universalMappingMap_iff_of_homMk_eq {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (g : D ⟶ C) (x : C _⦋0⦌) (y z : D _⦋0⦌)
    {u v : Edge x (g.app (op ⦋0⦌) y)} (h : HomotopyCategory.homMk u = HomotopyCategory.homMk v) :
    letI : C.op.Quasicategory := quasicategory_op
    IsIso (toKanHomotopyCategory.map (UniversalMappingMap g x y z u)) ↔
      IsIso (toKanHomotopyCategory.map (UniversalMappingMap g x y z v)) := by
  have he : homotopyEnrichmentEdge u = homotopyEnrichmentEdge v := by
    change eEdge u = eEdge v
    rw [eEdge_eq u, eEdge_eq v, h]
  rw [isIso_universalMappingMap_iff_geometric, isIso_universalMappingMap_iff_geometric, he]

private theorem isIso_eHomWhiskerLeft_of_isIso {V : Type*} [Category V] [MonoidalCategory V]
    {E : Type*} [Category E] [EnrichedOrdinaryCategory V E] (X : E) {Y Y' : E} (f : Y ⟶ Y')
    [IsIso f] : IsIso (eHomWhiskerLeft V X f) :=
  ⟨eHomWhiskerLeft V X (inv f), by rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id],
    by rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id]⟩

/-- Invariance of the universal-arrow condition in the test object `z` under isomorphism in the
homotopy category of `D`. -/
theorem isIso_universalMappingMap_iff_of_iso {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (g : D ⟶ C) (x : C _⦋0⦌) (y : D _⦋0⦌)
    (u : Edge x (g.app (op ⦋0⦌) y)) {z₁ z₂ : D _⦋0⦌}
    (hIso : Nonempty (HomotopyCategory.mk z₁ ≅ HomotopyCategory.mk z₂)) :
    letI : C.op.Quasicategory := quasicategory_op
    IsIso (toKanHomotopyCategory.map (UniversalMappingMap g x y z₁ u)) ↔
      IsIso (toKanHomotopyCategory.map (UniversalMappingMap g x y z₂ u)) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [isIso_universalMappingMap_iff_geometric, isIso_universalMappingMap_iff_geometric]
  obtain ⟨iso⟩ := hIso
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom iso.hom
  have heIso : IsIso (HomotopyCategory.homMk e) := by rw [he]; infer_instance
  let H := SimplicialGeometricHomotopyCategory.{u}
  have heEnr : IsIso (ForgetEnrichment.homOf H (homotopyEnrichmentEdge e)) :=
    (isIso_eEdge_iff e).2 heIso
  have hgeIso : IsIso (HomotopyCategory.homMk (e.map g)) := by
    change IsIso ((SSet.mapHomotopyCategory g).map (HomotopyCategory.homMk e))
    infer_instance
  have hgeEnr : IsIso (ForgetEnrichment.homOf H (homotopyEnrichmentEdge (e.map g))) :=
    (isIso_eEdge_iff (e.map g)).2 hgeIso
  let postD := homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex D y)
    (homotopyEnrichmentEdge e)
  let postC_gy := homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex C (g.app (op ⦋0⦌) y))
    (homotopyEnrichmentEdge (e.map g))
  let postC_x := homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex C x)
    (homotopyEnrichmentEdge (e.map g))
  have : IsIso postD := by
    change IsIso (eHomWhiskerLeft H _ (ForgetEnrichment.homOf H (homotopyEnrichmentEdge e)))
    exact isIso_eHomWhiskerLeft_of_isIso _ _
  have : IsIso postC_x := by
    change IsIso (eHomWhiskerLeft H _ (ForgetEnrichment.homOf H (homotopyEnrichmentEdge (e.map g))))
    exact isIso_eHomWhiskerLeft_of_isIso _ _
  have hnat_g : postD ≫ homotopyHomMap g (x := y) (y := z₂) rfl rfl =
      homotopyHomMap g (x := y) (y := z₁) rfl rfl ≫ postC_gy := by
    dsimp only [postD, postC_gy]
    rw [homotopyHomMap_normalize, homotopyHomMap_normalize]
    have h1 := normalizedHomPostcompose_naturality (SimplicialMap.homotopyEnrichedFunctor g)
      (a := SimplicialMap.homotopyEnrichmentVertex D y)
      (b := SimplicialMap.homotopyEnrichmentVertex D z₁)
      (c := SimplicialMap.homotopyEnrichmentVertex D z₂)
      (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
        coherentRealization coherentRealizationObjectsIso g y)
      (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
        coherentRealization coherentRealizationObjectsIso g z₁)
      (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
        coherentRealization coherentRealizationObjectsIso g z₂)
      (homotopyEnrichmentEdge e)
    have hedge : (homotopyEnrichmentEdge e ≫
        (SimplicialMap.homotopyEnrichedFunctor g).map
          (SimplicialMap.homotopyEnrichmentVertex D z₁)
          (SimplicialMap.homotopyEnrichmentVertex D z₂)) ≫
        eqToHom (congrArg₂ (fun l r : SimplicialMap.homotopyEnrichment C ↦ l ⟶[H] r)
          (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
            coherentRealization coherentRealizationObjectsIso g z₁)
          (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
            coherentRealization coherentRealizationObjectsIso g z₂)) =
        homotopyEnrichmentEdge (e.map g) := by
      rw [Category.assoc, ← homotopyHomMap_normalize g rfl rfl,
        homotopyEnrichmentEdge_formula, homotopyEnrichmentEdge_formula]
      exact geometricIntervalEdgePoint_comp (SSet.yonedaEquiv.symm e.edge) g
        (SSet.yonedaEquiv.symm (e.map g).edge) (by rw [Edge.map_edge, SSet.yonedaEquiv_symm_comp])
        (edgeYoneda_source e) (edgeYoneda_target e) rfl rfl
        (edgeYoneda_source (e.map g)) (edgeYoneda_target (e.map g))
    rw [hedge] at h1
    exact h1
  have hexch : postC_gy ≫ homotopyHomPrecompose (homotopyEnrichmentEdge u)
        (SimplicialMap.homotopyEnrichmentVertex C (g.app (op ⦋0⦌) z₂)) =
      homotopyHomPrecompose (homotopyEnrichmentEdge u)
        (SimplicialMap.homotopyEnrichmentVertex C (g.app (op ⦋0⦌) z₁)) ≫ postC_x := by
    dsimp only [postC_gy, postC_x, homotopyHomPostcompose, homotopyHomPrecompose]
    exact (eHom_whisker_exchange H (ForgetEnrichment.homOf H (homotopyEnrichmentEdge u))
      (ForgetEnrichment.homOf H (homotopyEnrichmentEdge (e.map g))))
  have hsq : postD ≫ (homotopyHomMap g (x := y) (y := z₂) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge u)
          (SimplicialMap.homotopyEnrichmentVertex C (g.app (op ⦋0⦌) z₂))) =
      (homotopyHomMap g (x := y) (y := z₁) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge u)
          (SimplicialMap.homotopyEnrichmentVertex C (g.app (op ⦋0⦌) z₁))) ≫ postC_x := by
    rw [← Category.assoc, hnat_g, Category.assoc, hexch, Category.assoc]
  rw [← isIso_comp_right_iff _ postC_x, ← hsq, isIso_comp_left_iff]

/-- A universal arrow `(y, u : x ⟶ g(y))` produces a coCartesian edge over `𝟙 Δ[1]` in the
Cartesian correspondence of `g`. -/
private theorem exists_cocartesianEdge_of_universalArrow {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (g : D ⟶ C) (x : C _⦋0⦌) (y : D _⦋0⦌)
    (u : Edge x (g.app (op ⦋0⦌) y)) (hu : IsUniversalArrow g x y u) :
    let N := CartesianIntervalCorrespondence.correspondence g
    ∃ l : (Δ[1] : SSet.{u}) ⟶ N.total,
      stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const (N.sourceInclusion.app (op ⦋0⦌) x) ∧
      l ≫ N.projection = 𝟙 (Δ[1] : SSet.{u}) ∧
      IsCocartesianEdge N.projection l := by
  intro N
  open CartesianIntervalCorrespondence in
  have hCart := isCartesianFibration_correspondence g
  let : InnerFibration N.projection := hCart.innerFibration
  let : N.total.Quasicategory := quasicategory_of_innerFibration N.projection
  let : N.total.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let l01 : (Δ[1] : SSet.{u}) ⟶ N.total :=
    SSet.yonedaEquiv.symm u.edge ≫ N.sourceInclusion
  let l12 : (Δ[1] : SSet.{u}) ⟶ N.total :=
    IntervalCorrespondence.intervalEdge y ≫ (associatedRightCylinder g).hom
  have h01_tgt : stdSimplex.δ (0 : Fin 2) ≫ l01 =
      SSet.const (N.sourceInclusion.app (op ⦋0⦌) (g.app (op ⦋0⦌) y)) := by
    dsimp only [l01]
    rw [← Category.assoc, u.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  have h12_src : stdSimplex.δ (1 : Fin 2) ≫ l12 =
      SSet.const (N.sourceInclusion.app (op ⦋0⦌) (g.app (op ⦋0⦌) y)) := by
    dsimp only [l12]
    have hsrc : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge y =
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) ≫ IntervalCorrespondence.intervalFace D 0 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace, SSet.comp_const]
      · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
          SSet.comp_const, stdSimplex.δ_one_eq_const]
    rw [← Category.assoc, hsrc, Category.assoc, (associatedRightCylinder g).atSource,
      SSet.const_comp]
    rfl
  let a : (horn 2 1 : SSet.{u}) ⟶ N.total :=
    horn₂₁.isPushout.desc l01 l12 (h01_tgt.trans h12_src.symm)
  have ha01 : horn₂₁.ι₀₁ ≫ a = l01 := horn₂₁.isPushout.inl_desc _ _ _
  have ha12 : horn₂₁.ι₁₂ ≫ a = l12 := horn₂₁.isPushout.inr_desc _ _ _
  have hδ₂ : horn₂₁.ι₀₁.{u} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
  have hδ₀ : horn₂₁.ι₁₂.{u} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
  have hσ0_δ2 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    change stdSimplex.map _ ≫ stdSimplex.map _ = _
    rw [← Functor.map_comp]
    have h : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 := by
      apply SimplexCategory.Hom.ext _ _; apply OrderHom.ext; funext i; fin_cases i <;> rfl
    rw [h]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_map, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    exact stdSimplex.ext _ _ fun _ ↦ rfl
  have hσ0_δ0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
  have hσ0_δ1 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
  have hl01_proj : l01 ≫ N.projection = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    dsimp only [l01]
    change SSet.yonedaEquiv.symm u.edge ≫
      (N.source ≫ pullback.fst N.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
        N.projection = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const, SSet.comp_const]
  have hl12_proj : l12 ≫ N.projection = 𝟙 (Δ[1] : SSet.{u}) :=
    (associatedRightCylinder g).edge_over y
  have hsq : CommSq a (horn 2 1).ι N.projection (stdSimplex.σ (0 : Fin 2)) := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, ha01, ← Category.assoc, hδ₂, hl01_proj, hσ0_δ2]
    · rw [← Category.assoc, ha12, ← Category.assoc, hδ₀, hl12_proj, hσ0_δ0]⟩
  have hi := innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)
  obtain ⟨T⟩ := ((hi N.projection (mem_innerFibrations N.projection)).sq_hasLift hsq).exists_lift
  have hT2 : stdSimplex.δ (2 : Fin 3) ≫ T.l = l01 := by
    rw [← hδ₂, Category.assoc, T.fac_left, ha01]
  have hT0 : stdSimplex.δ (0 : Fin 3) ≫ T.l = l12 := by
    rw [← hδ₀, Category.assoc, T.fac_left, ha12]
  let l : (Δ[1] : SSet.{u}) ⟶ N.total := stdSimplex.δ (1 : Fin 3) ≫ T.l
  have hl_src : stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const (N.sourceInclusion.app (op ⦋0⦌) x) := by
    dsimp only [l]
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
      CosimplicialObject.δ_comp_δ_self stdSimplex (i := 1)
    rw [← Category.assoc, hδ, Category.assoc, hT2]
    dsimp only [l01]
    rw [← Category.assoc, u.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  have hl_tgt : stdSimplex.δ (0 : Fin 2) ≫ l = SSet.const (N.targetInclusion.app (op ⦋0⦌) y) := by
    dsimp only [l]
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
      (CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 0) (by decide)).symm
    rw [← Category.assoc, hδ, Category.assoc, hT0]
    dsimp only [l12]
    have htgt : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge y =
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) ≫ IntervalCorrespondence.intervalFace D 1 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace, SSet.comp_const]
      · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
          SSet.comp_const, stdSimplex.δ_zero_eq_const]
    rw [← Category.assoc, htgt, Category.assoc, (associatedRightCylinder g).atTarget,
      SSet.const_comp]
  have hl_proj : l ≫ N.projection = 𝟙 (Δ[1] : SSet.{u}) := by
    dsimp only [l]; rw [Category.assoc, T.fac_right, hσ0_δ1]
  refine ⟨l, hl_src, hl_proj, ?_⟩
  let e_l : Edge (N.sourceInclusion.app (Opposite.op ⦋0⦌) x)
      (N.targetInclusion.app (Opposite.op ⦋0⦌) y) :=
    Edge.mk (SSet.yonedaEquiv l)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hl_src, SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hl_tgt, SSet.yonedaEquiv_const])
  have he_l : SSet.yonedaEquiv.symm e_l.edge = l := Equiv.symm_apply_apply _ _
  -- Check coCartesianity via opposite mapping-space postcomposition.
  let p' := oppositeIntervalProjection N.projection
  let : InnerFibration p' := inferInstanceAs (InnerFibration (oppositeIntervalProjection N.projection))
  rw [← he_l, isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalEdge]
  have hcart := isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose p'
    (oppositeIntervalEdge e_l) (oppositeIntervalEdge_over_forward N.projection e_l (he_l.symm ▸ hl_proj))
  rw [show IsCartesianEdge p' (SSet.yonedaEquiv.symm (oppositeIntervalEdge e_l).edge) ↔
      ∀ w : N.total.op _⦋0⦌, p'.app (Opposite.op ⦋0⦌) w = stdSimplex.obj₀Equiv.symm 0 →
        IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose w (opEdge e_l))) from by
    simpa only [oppositeIntervalEdge_eq_opEdge] using hcart]
  intro w hw
  obtain ⟨v, hv⟩ := exists_correspondenceFiber_one_vertex_of_oppositeIntervalProjection_zero
    N.projection hw
  let z : D _⦋0⦌ := (targetFiberIso g).inv.app (op ⦋0⦌) v
  have hzw : opObjEquiv.symm (N.targetInclusion.app (op ⦋0⦌) z) = w := by
    change opObjEquiv.symm ((pullback.fst N.projection _).app (op ⦋0⦌)
      (((targetFiberIso g).inv ≫ (targetFiberIso g).hom).app (op ⦋0⦌) v)) = w
    rw [Iso.inv_hom_id]
    exact hv
  rw [← hzw]
  let q := sourceCoordinate g
  let uProj : Edge ((N.sourceInclusion ≫ q).app (op ⦋0⦌) x)
      ((N.targetInclusion ≫ q).app (op ⦋0⦌) y) :=
    Edge.mk u.edge
      (u.src_eq.trans (sourceCoordinate_source_vertex g x).symm)
      (u.tgt_eq.trans (sourceCoordinate_target_vertex g y).symm)
  have hTriProj : Edge.CompStruct uProj (Edge.id ((N.targetInclusion ≫ q).app (op ⦋0⦌) y))
      (e_l.map q) := by
    refine ⟨SSet.yonedaEquiv (T.l ≫ q), ?_, ?_, ?_⟩
    · change C.δ (2 : Fin 3) (SSet.yonedaEquiv (T.l ≫ q)) = u.edge
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hT2]
      dsimp only [l01]
      rw [Category.assoc, sourceInclusion_sourceCoordinate, Category.comp_id,
        Equiv.apply_symm_apply]
    · change C.δ (0 : Fin 3) (SSet.yonedaEquiv (T.l ≫ q)) = (Edge.id _).edge
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hT0]
      dsimp only [l12]
      rw [Category.assoc, associatedRightCylinder_sourceCoordinate]
      have h1 : IntervalCorrespondence.intervalEdge y ≫ fst D Δ[1] ≫ g =
          SSet.const (g.app (op ⦋0⦌) y) := by
        rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
      rw [h1, ← sourceCoordinate_target_vertex g y, ← yonedaEquiv_symm_id_edge,
        Equiv.apply_symm_apply]
      rfl
    · change C.δ (1 : Fin 3) (SSet.yonedaEquiv (T.l ≫ q)) = q.app (op ⦋1⦌) e_l.edge
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      change SSet.yonedaEquiv (l ≫ q) = _
      rw [SSet.yonedaEquiv_comp]
      rfl
  let j := opFunctor.map N.targetInclusion
  let m := opFunctor.map q
  let z' : D.op _⦋0⦌ := opObjEquiv.symm z
  let y' : D.op _⦋0⦌ := opObjEquiv.symm y
  let c : N.total.op _⦋0⦌ := opObjEquiv.symm (N.sourceInclusion.app (op ⦋0⦌) x)
  have hOpMap : opEdge (e_l.map q) = (opEdge e_l).map m := Edge.ext rfl
  have τ : Edge.CompStruct (Edge.id ((j ≫ m).app (op ⦋0⦌) y')) (opEdge uProj)
      ((opEdge e_l).map m) := by
    have hτ := opCompStruct hTriProj
    rw [opEdge_id, hOpMap] at hτ
    exact hτ
  have hj : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap j z' y')) := by
    have := isIso_op_targetInclusion_mappingSpace g z' y'
    exact toKanHomotopyCategory.map_isIso _
  have hm : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap m (j.app (Opposite.op ⦋0⦌) z') c)) :=
    isIso_map_rightMappingSpaceMap_op_sourceCoordinate g x z
  have hCompose : j ≫ m = opFunctor.map g := by
    change opFunctor.map N.targetInclusion ≫ opFunctor.map q = _
    rw [← opFunctor.map_comp, targetInclusion_sourceCoordinate]
  have hEnd : m.app (op ⦋0⦌) c = opObjEquiv.symm x := by
    change (opFunctor.map q).app (op ⦋0⦌)
      (opObjEquiv.symm (N.sourceInclusion.app (op ⦋0⦌) x)) = _
    rw [opFunctor_map, Equiv.apply_symm_apply, sourceCoordinate_source_vertex]
  exact ((isIso_postcompose_iff_of_projected_triangle j m z' y' c (opEdge e_l) (opEdge uProj)
    τ hj hm).trans
    (isIso_postcompose_comparison_congr hCompose z' y' hEnd
      (u := opEdge uProj) (u' := opEdge u) rfl)).2 (hu z)

/-- **Pointwise left-adjoint existence criterion.** A functor `g : D ⟶ C` between quasicategories
admits a left adjoint once every object `x` of `C` admits a universal arrow `(y, u : x ⟶ g(y))`. -/
theorem exists_quasicategoryLeftAdjoint_of_universalArrows {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (g : D ⟶ C)
    (h : ∀ x : C _⦋0⦌, ∃ (y : D _⦋0⦌) (u : Edge x (g.app (op ⦋0⦌) y)),
      IsUniversalArrow g x y u) :
    ∃ L : C ⟶ D, IsQuasicategoryLeftAdjoint L g := by
  let N := CartesianIntervalCorrespondence.correspondence g
  have hCart := CartesianIntervalCorrespondence.isCartesianFibration_correspondence g
  let : InnerFibration N.projection := hCart.innerFibration
  have hCocart : IsCocartesianFibration N.projection := by
    apply isCocartesianFibration_of_consecutive_lifts N.projection
    intro i x₀ hx₀
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    subst hi
    have hEdge : consecutiveSimplexEdge (0 : Fin 1) = 𝟙 (Δ[1] : SSet.{u}) := by
      change stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin 2) 1 _) = 𝟙 _
      have h1 : SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide) = 𝟙 ⦋1⦌ := by
        apply SimplexCategory.Hom.ext _ _; apply OrderHom.ext; funext j; fin_cases j <;> rfl
      rw [h1]; exact stdSimplex.map_id ⦋1⦌
    rw [hEdge] at hx₀ ⊢
    let v0 : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber N.projection 0 :=
      pullback.lift x₀ (𝟙 _) (by
        simpa only [Category.comp_id, stdSimplex.δ_one_eq_const, Category.id_comp] using hx₀)
    let x : C _⦋0⦌ := SSet.yonedaEquiv (v0 ≫ inv N.source)
    have hx_eq : SSet.const (N.sourceInclusion.app (op ⦋0⦌) x) = x₀ := by
      rw [← SSet.const_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      change (v0 ≫ inv N.source) ≫ (N.source ≫ pullback.fst _ _) = x₀
      rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
    obtain ⟨y, u, hu⟩ := h x
    obtain ⟨l, hl_src, hl_proj, hl_cocart⟩ := exists_cocartesianEdge_of_universalArrow g x y u hu
    exact ⟨l, hl_src.trans hx_eq, hl_proj, hl_cocart⟩
  exact (N.isCocartesianFibration_iff_exists_leftAdjoint hCart
    (CartesianIntervalCorrespondence.isAssociatedRight g)).1 hCocart

/-- Morphisms of `ForgetEnrichment W C` are the points of the enriched Homs. -/
private def forgetEnrichmentHomEquiv (W : Type*) [Category W] [MonoidalCategory W] {C : Type*}
    [EnrichedCategory W C] (X Y : C) :
    (ForgetEnrichment.of W X ⟶ ForgetEnrichment.of W Y) ≃ (𝟙_ W ⟶ (X ⟶[W] Y)) where
  toFun := ForgetEnrichment.homTo W
  invFun := ForgetEnrichment.homOf W
  left_inv f := ForgetEnrichment.homOf_homTo W f
  right_inv f := ForgetEnrichment.homTo_homOf W f

/-- **Universal arrows on homotopy categories.** If `(y, u : x ⟶ g(y))` is a universal arrow for
`g : D ⟶ C`, then for every object `z` of `ho(D)` the map `α ↦ [u] ≫ g(α)` from `ho(D)(y, z)` to
`ho(C)(x, g(z))` is bijective. -/
theorem bijective_homMk_comp_map_of_universalArrow {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (g : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (u : Edge x (g.app (op ⦋0⦌) y)) (hu : IsUniversalArrow g x y u) (z : D.HomotopyCategory) :
    Function.Bijective (fun α : HomotopyCategory.mk y ⟶ z ↦
      HomotopyCategory.homMk u ≫ (SSet.mapHomotopyCategory g).map α) := by
  let H := SimplicialGeometricHomotopyCategory.{u}
  obtain ⟨z₀, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective z
  have hIso : IsIso (homotopyHomMap g (x := y) (y := z₀) rfl rfl ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge u)
        (SimplicialMap.homotopyEnrichmentVertex C (g.app (op ⦋0⦌) z₀))) :=
    (isIso_universalMappingMap_iff_geometric g x y z₀ u).1 (hu z₀)
  let fEnr := homotopyHomMap g (x := y) (y := z₀) rfl rfl ≫
    homotopyHomPrecompose (homotopyEnrichmentEdge u)
      (SimplicialMap.homotopyEnrichmentVertex C (g.app (op ⦋0⦌) z₀))
  let eqD : (HomotopyCategory.mk y ⟶ HomotopyCategory.mk z₀) ≃
      (𝟙_ H ⟶ (SimplicialMap.homotopyEnrichmentVertex D y ⟶[H]
        SimplicialMap.homotopyEnrichmentVertex D z₀)) :=
    (hoToForgetEnrichmentFF D).homEquiv.trans
      ((Iso.homCongr (eqToIso (hoToForgetEnrichment_obj y))
        (eqToIso (hoToForgetEnrichment_obj z₀))).trans
        (forgetEnrichmentHomEquiv H _ _))
  let eqC : (HomotopyCategory.mk x ⟶ HomotopyCategory.mk (g.app (Opposite.op ⦋0⦌) z₀)) ≃
      (𝟙_ H ⟶ (SimplicialMap.homotopyEnrichmentVertex C x ⟶[H]
        SimplicialMap.homotopyEnrichmentVertex C (g.app (Opposite.op ⦋0⦌) z₀))) :=
    (hoToForgetEnrichmentFF C).homEquiv.trans
      ((Iso.homCongr (eqToIso (hoToForgetEnrichment_obj x))
        (eqToIso (hoToForgetEnrichment_obj (g.app (Opposite.op ⦋0⦌) z₀)))).trans
        (forgetEnrichmentHomEquiv H _ _))
  have hcomm (α : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z₀) :
      eqC (HomotopyCategory.homMk u ≫ (SSet.mapHomotopyCategory g).map α) =
        eqD α ≫ fEnr := by
    obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom α
    have hD : eqD (HomotopyCategory.homMk e) = homotopyEnrichmentEdge e := by
      dsimp only [eqD]
      change forgetEnrichmentHomEquiv H _ _ (eqToHom (hoToForgetEnrichment_obj y).symm ≫
        (hoToForgetEnrichment D).map (HomotopyCategory.homMk e) ≫
          eqToHom (hoToForgetEnrichment_obj z₀)) = _
      rw [← eEdge_eq e]
      rfl
    have hC : eqC (HomotopyCategory.homMk u ≫
          (SSet.mapHomotopyCategory g).map (HomotopyCategory.homMk e)) =
        forgetEnrichmentHomEquiv H _ _ (eEdge u ≫ eEdge (e.map g)) := by
      rw [SSet.mapHomotopyCategory_map_homMk]
      dsimp only [eqC]
      change forgetEnrichmentHomEquiv H _ _ (eqToHom (hoToForgetEnrichment_obj x).symm ≫
        (hoToForgetEnrichment C).map (HomotopyCategory.homMk u ≫
          HomotopyCategory.homMk (e.map g)) ≫
          eqToHom (hoToForgetEnrichment_obj (g.app (Opposite.op ⦋0⦌) z₀))) = _
      rw [Functor.map_comp, eEdge_eq u, eEdge_eq (e.map g)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rfl
    rw [hD, hC]
    dsimp only [fEnr, homotopyHomPrecompose]
    have hmap : homotopyEnrichmentEdge e ≫ homotopyHomMap g (x := y) (y := z₀) rfl rfl =
        homotopyEnrichmentEdge (e.map g) := by
      rw [homotopyEnrichmentEdge_formula, homotopyEnrichmentEdge_formula]
      exact geometricIntervalEdgePoint_comp (SSet.yonedaEquiv.symm e.edge) g
        (SSet.yonedaEquiv.symm (e.map g).edge) (by rw [Edge.map_edge, SSet.yonedaEquiv_symm_comp])
        (edgeYoneda_source e) (edgeYoneda_target e) rfl rfl
        (edgeYoneda_source (e.map g)) (edgeYoneda_target (e.map g))
    rw [← Category.assoc, hmap]
    change eHomEquiv H (eEdge u ≫ eEdge (e.map g)) =
      eHomEquiv H (eEdge (e.map g)) ≫
        eHomWhiskerRight H (eEdge u)
          (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex C (g.app (Opposite.op ⦋0⦌) z₀)))
    rw [eHomWhiskerRight, eHomEquiv_comp, leftUnitor_inv_comp_tensorHom_assoc]
    rfl
  have hPostBij : Function.Bijective (fun p : 𝟙_ H ⟶ _ ↦ p ≫ fEnr) :=
    ⟨fun _ _ h ↦ (cancel_mono fEnr).1 h, fun q ↦ ⟨q ≫ inv fEnr, by
      change (q ≫ inv fEnr) ≫ fEnr = q
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩
  refine Function.Bijective.of_comp_iff' eqC.bijective _ |>.1 ?_
  have hfun : (fun α : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z₀ ↦ eqC (HomotopyCategory.homMk u ≫ (SSet.mapHomotopyCategory g).map α)) =
      (fun α : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z₀ ↦ eqD α ≫ fEnr) := funext hcomm
  exact (congrArg Function.Bijective hfun).mpr (hPostBij.comp eqD.bijective)

/-- **Uniqueness of the value of a left adjoint at a universal arrow.** Let `L` be left adjoint
to `g : D ⟶ C` on homotopy categories and `(y, u : x ⟶ g(y))` a universal arrow. The morphism
`L(x) ⟶ y` which corresponds to `u` under the adjunction is an isomorphism. -/
theorem exists_iso_homEquiv_eq_of_universalArrow {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {g : D ⟶ C}
    (adj : SSet.mapHomotopyCategory L ⊣ SSet.mapHomotopyCategory g) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (u : Edge x (g.app (op ⦋0⦌) y)) (hu : IsUniversalArrow g x y u) :
    ∃ e : HomotopyCategory.mk (L.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk y,
      adj.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk y) e.hom =
        HomotopyCategory.homMk u := by
  have hBij (z : D.HomotopyCategory) := bijective_homMk_comp_map_of_universalArrow g u hu z
  let φ (z : D.HomotopyCategory) :
      (HomotopyCategory.mk y ⟶ z) ≃ (HomotopyCategory.mk x ⟶ (SSet.mapHomotopyCategory g).obj z) :=
    Equiv.ofBijective _ (hBij z)
  let h : HomotopyCategory.mk (L.app (Opposite.op ⦋0⦌) x) ⟶ HomotopyCategory.mk y :=
    (adj.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk y)).symm (HomotopyCategory.homMk u)
  let k : HomotopyCategory.mk y ⟶ HomotopyCategory.mk (L.app (Opposite.op ⦋0⦌) x) :=
    (φ (HomotopyCategory.mk (L.app (Opposite.op ⦋0⦌) x))).symm (adj.unit.app (HomotopyCategory.mk x))
  refine ⟨⟨h, k, ?_, ?_⟩, Equiv.apply_symm_apply _ _⟩
  · apply (adj.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk (L.app (Opposite.op ⦋0⦌) x))).injective
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
    change φ (HomotopyCategory.mk (L.app (Opposite.op ⦋0⦌) x)) k =
      adj.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk (L.app (Opposite.op ⦋0⦌) x))
        (𝟙 (HomotopyCategory.mk (L.app (Opposite.op ⦋0⦌) x)))
    rw [Equiv.apply_symm_apply, adj.homEquiv_unit]
    exact (Category.comp_id _).symm.trans (congrArg (fun t ↦ adj.unit.app (HomotopyCategory.mk x) ≫ t)
      ((SSet.mapHomotopyCategory g).map_id _).symm)
  · apply (φ (HomotopyCategory.mk y)).injective
    change HomotopyCategory.homMk u ≫ (SSet.mapHomotopyCategory g).map (k ≫ h) =
      HomotopyCategory.homMk u ≫ (SSet.mapHomotopyCategory g).map (𝟙 (HomotopyCategory.mk y))
    rw [Functor.map_comp, ← Category.assoc]
    have hk : HomotopyCategory.homMk u ≫ (SSet.mapHomotopyCategory g).map k =
        adj.unit.app (HomotopyCategory.mk x) :=
      (φ (HomotopyCategory.mk (L.app (Opposite.op ⦋0⦌) x))).apply_symm_apply _
    rw [hk, ← adj.homEquiv_unit, Equiv.apply_symm_apply, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm

/-- **Uniqueness of the value of a left adjoint at a universal arrow.** For ANY left adjoint `L`
to `g : D ⟶ C` and any universal arrow `(y, u : x ⟶ g(y))`, `L(x)` is isomorphic to `y` in the
homotopy category of `D`. -/
theorem homotopyIso_leftAdjoint_of_universalArrow {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {g : D ⟶ C}
    (hL : IsQuasicategoryLeftAdjoint L g) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (u : Edge x (g.app (op ⦋0⦌) y)) (hu : IsUniversalArrow g x y u) :
    Nonempty (HomotopyCategory.mk (L.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk y) := by
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  exact ⟨(exists_iso_homEquiv_eq_of_universalArrow adj u hu).choose⟩

/-- **The comparison map at a universal arrow, for a specified adjunction.** Let `adj : l ⊣ r` be
an adjunction of ordinary categories, `g` a fully faithful functor out of the target of `r`,
`i : g(a) ≅ c` an isomorphism, and `u : c ⟶ g(r(y))` such that `β ↦ u ≫ g(r(β))` is bijective on
every `B(y, z)`. Then the morphism `l(a) ⟶ y` which corresponds under `adj` to the unique lift of
`i ≫ u` along `g` is an isomorphism. -/
theorem isIso_homEquiv_symm_preimage_of_bijective {A B E : Type*} [Category A] [Category B]
    [Category E] {l : A ⥤ B} {r : B ⥤ A} (adj : l ⊣ r) (g : A ⥤ E) [g.Full] [g.Faithful]
    {a : A} {c : E} (i : g.obj a ≅ c) {y : B} (u : c ⟶ g.obj (r.obj y))
    (hu : ∀ z : B, Function.Bijective (fun β : y ⟶ z ↦ u ≫ g.map (r.map β))) :
    IsIso ((adj.homEquiv a y).symm (g.preimage (i.hom ≫ u))) := by
  set e := (adj.homEquiv a y).symm (g.preimage (i.hom ≫ u)) with he
  have key {z : B} (β : y ⟶ z) :
      g.map (adj.homEquiv a z (e ≫ β)) = i.hom ≫ u ≫ g.map (r.map β) := by
    rw [adj.homEquiv_naturality_right, he, Equiv.apply_symm_apply, g.map_comp, g.map_preimage,
      Category.assoc]
  have hinj {z : B} (β β' : y ⟶ z) (h : e ≫ β = e ≫ β') : β = β' := by
    apply (hu z).1
    have h' := congrArg (fun t ↦ g.map (adj.homEquiv a z t)) h
    simp only [key] at h'
    exact (cancel_epi i.hom).1 h'
  obtain ⟨β, hβ⟩ := (hu (l.obj a)).2 (i.inv ≫ g.map (adj.homEquiv a (l.obj a) (𝟙 _)))
  have h1 : e ≫ β = 𝟙 _ := by
    apply (adj.homEquiv a _).injective
    apply g.map_injective
    rw [key]
    simp only at hβ
    rw [hβ, Iso.hom_inv_id_assoc]
  refine ⟨β, h1, hinj _ _ ?_⟩
  rw [← Category.assoc, h1, Category.id_comp, Category.comp_id]

/-- The special case of `isIso_homEquiv_symm_preimage_of_bijective` without `g`: if
`β ↦ u ≫ r(β)` is bijective on every `B(y, z)`, the morphism `l(a) ⟶ y` adjoint to
`u : a ⟶ r(y)` is an isomorphism. -/
theorem isIso_homEquiv_symm_of_bijective {A B : Type*} [Category A] [Category B]
    {l : A ⥤ B} {r : B ⥤ A} (adj : l ⊣ r) {a : A} {y : B} (u : a ⟶ r.obj y)
    (hu : ∀ z : B, Function.Bijective (fun β : y ⟶ z ↦ u ≫ r.map β)) :
    IsIso ((adj.homEquiv a y).symm u) := by
  have h := isIso_homEquiv_symm_preimage_of_bijective adj (𝟭 A) (Iso.refl a) u hu
  have hpre : (𝟭 A).preimage ((Iso.refl a).hom ≫ u) = u :=
    (𝟭 A).map_injective (((𝟭 A).map_preimage _).trans (by simp))
  rwa [hpre] at h

end PointwiseLeftAdjoint

end

end HigherToposTheory
