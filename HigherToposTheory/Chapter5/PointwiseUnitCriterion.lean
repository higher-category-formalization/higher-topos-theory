module

public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import HigherToposTheory.Chapter5.AdjunctionOppositeInterval
import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import HigherToposTheory.Chapter2.CocartesianEdges
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies

/-!
# A pointwise unit criterion for left adjoints

The dual of HTT Proposition 5.2.4.2 in its mapping-space form. A functor
`g : D ⟶ C` of quasicategories has a left adjoint once every object `x` of
`C` admits an edge `e : x ⟶ g y` such that `Map(y, z) ⟶ Map(x, g z)`,
`h ↦ g(h) ∘ e`, is an equivalence for every `z`. No global unit
transformation or left functor is supplied: the left adjoint is extracted from
the coCartesian structure on the canonical Cartesian correspondence of `g`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories (rightMappingSpacePostcompose toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}}

/-- The composition map of an arbitrary edge `e : x ⟶ g y` with the actual
functor on mapping spaces: `Map(y, z) ⟶ Map(x, g z)`, `h ↦ g(h) ∘ e`, in the
opposite right mapping-space model. -/
@[expose]
def pointwiseUnitComparison [C.Quasicategory] (g : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (e : Edge x (g.app (op ⦋0⦌) y)) (z : D _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightMappingSpace (opObjEquiv.symm z : D.op _⦋0⦌) (opObjEquiv.symm y) ⟶
      LeanFormalizations.Quasicategories.rightMappingSpace (opObjEquiv.symm (g.app (op ⦋0⦌) z) : C.op _⦋0⦌)
        (opObjEquiv.symm x) := by
  let : C.op.Quasicategory := quasicategory_op
  exact LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map g) (opObjEquiv.symm z) (opObjEquiv.symm y) ≫
    rightMappingSpacePostcompose (opObjEquiv.symm (g.app (op ⦋0⦌) z)) (opEdge e)

/-- An edge `e : x ⟶ g y` is a unit at `x` when every composition map
`Map(y, z) ⟶ Map(x, g z)` is an isomorphism in the Kan homotopy category. -/
@[expose]
def IsPointwiseUnit [C.Quasicategory] (g : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (e : Edge x (g.app (op ⦋0⦌) y)) : Prop :=
  ∀ z : D _⦋0⦌, IsIso (toKanHomotopyCategory.map (pointwiseUnitComparison g e z))

/-- The components of a unit transformation in the global sense are units
in the pointwise sense. -/
theorem AdjunctionUnitTransformation.isPointwiseUnit_component [C.Quasicategory] {f : C ⟶ D}
    {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) (x : C _⦋0⦌) :
    IsPointwiseUnit g (η.component x) :=
  hη x

open CartesianIntervalCorrespondence

private theorem intervalEndomorphism_cases (b : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    b = 𝟙 _ ∨ ∃ i : Fin 2, b = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  let d := stdSimplex.fullyFaithful.preimage b
  have hd : stdSimplex.map d = b := stdSimplex.fullyFaithful.map_preimage b
  have hFin : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  have hm : d.toOrderHom 0 ≤ d.toOrderHom 1 := d.toOrderHom.monotone (by decide)
  have hext (e : ⦋1⦌ ⟶ ⦋1⦌) (h0 : d.toOrderHom 0 = e.toOrderHom 0)
      (h1 : d.toOrderHom 1 = e.toOrderHom 1) : d = e := by
    apply SimplexCategory.Hom.ext _ _; apply OrderHom.ext; funext i; fin_cases i
    · exact h0
    · exact h1
  have hconst (i : Fin 2) (h : d = SimplexCategory.const ⦋1⦌ ⦋1⦌ i) :
      b = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    rw [← hd, h]
    apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
    apply stdSimplex.ext; intro j; rfl
  rcases hFin (d.toOrderHom 0) with h0 | h0 <;> rcases hFin (d.toOrderHom 1) with h1 | h1
  · exact Or.inr ⟨0, hconst 0 (hext _ h0 h1)⟩
  · left
    have h : d = 𝟙 ⦋1⦌ := hext _ h0 h1
    rw [← hd, h, CategoryTheory.Functor.map_id]
  · rw [h0, h1] at hm
    exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hm)
  · exact Or.inr ⟨1, hconst 1 (hext _ h0 h1)⟩

private def finalVertexOfId :
    (Δ[0] : SSet.{u}) ⟶ (colored (Over.mk (𝟙 (Δ[1] : SSet.{u}))) : SSet.{u}) :=
  (stdSimplex.faceSingletonIso (1 : Fin 2)).hom ≫
    (Subcomplex.eqToIso (Subcomplex.preimage_id CartesianIntervalCorrespondence.final).symm).hom

private instance : IsIso finalVertexOfId.{u} := by
  unfold finalVertexOfId
  infer_instance

@[reassoc]
private theorem finalVertexOfId_ι :
    finalVertexOfId.{u} ≫ (colored (Over.mk (𝟙 (Δ[1] : SSet.{u})))).ι =
      stdSimplex.δ (0 : Fin 2) := by
  rw [finalVertexOfId, Category.assoc]
  change (stdSimplex.faceSingletonIso.{u} (1 : Fin 2)).hom ≫
    ((stdSimplex.face {(1 : Fin 2)}) : (Δ[1] : SSet.{u}).Subcomplex).ι = _
  exact stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ

/-- The edge of the canonical correspondence over the interval whose
source coordinate is the given edge `x ⟶ g y` and whose target label is `y`. -/
private def unitEdgeOver (g : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (e : Edge x (g.app (op ⦋0⦌) y)) : Over.mk (𝟙 (Δ[1] : SSet.{u})) ⟶ totalOver g :=
  (probeEquiv g _).symm ⟨SSet.yonedaEquiv.symm e.edge,
    (colored (Over.mk (𝟙 (Δ[1] : SSet.{u})))).ι ≫ SSet.const y, by
      rw [← cancel_epi finalVertexOfId, finalVertexOfId_ι_assoc, Category.assoc,
        finalVertexOfId_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
        SSet.yonedaEquiv_symm_zero, SSet.const_comp, SSet.comp_const]⟩

private theorem unitEdgeOver_base (g : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (e : Edge x (g.app (op ⦋0⦌) y)) :
    (probeEquiv g _ (unitEdgeOver g e)).base = SSet.yonedaEquiv.symm e.edge := by
  unfold unitEdgeOver
  rw [Equiv.apply_symm_apply]

private theorem unitEdgeOver_label (g : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (e : Edge x (g.app (op ⦋0⦌) y)) :
    (probeEquiv g _ (unitEdgeOver g e)).label =
      (colored (Over.mk (𝟙 (Δ[1] : SSet.{u})))).ι ≫ SSet.const y := by
  unfold unitEdgeOver
  rw [Equiv.apply_symm_apply]

/-- The underlying edge of `unitEdgeOver` in the correspondence. -/
private def unitEdge (g : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (e : Edge x (g.app (op ⦋0⦌) y)) : (Δ[1] : SSet.{u}) ⟶ (correspondence g).total :=
  (unitEdgeOver g e).left

private theorem unitEdge_projection (g : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (e : Edge x (g.app (op ⦋0⦌) y)) : unitEdge g e ≫ (correspondence g).projection = 𝟙 _ :=
  Over.w (unitEdgeOver g e)

private theorem unitEdge_sourceCoordinate (g : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (e : Edge x (g.app (op ⦋0⦌) y)) :
    unitEdge g e ≫ sourceCoordinate g = SSet.yonedaEquiv.symm e.edge := by
  exact (probeEquiv_base_eq_comp_sourceCoordinate g (unitEdgeOver g e)).symm.trans
    (unitEdgeOver_base g e)

/-- Every vertex of the canonical correspondence over the zero endpoint is
the actual source inclusion of its source coordinate. -/
private theorem sourceVertex_eq (g : D ⟶ C) (v : (Δ[0] : SSet.{u}) ⟶ (correspondence g).total)
    (hv : v ≫ (correspondence g).projection = SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
    v = SSet.const ((correspondence g).sourceInclusion.app (op ⦋0⦌)
      ((sourceCoordinate g).app (op ⦋0⦌) (SSet.yonedaEquiv v))) := by
  let A : Over (Δ[1] : SSet.{u}) :=
    Over.mk (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
  let a : A ⟶ totalOver g := Over.homMk v hv
  let c : (Δ[0] : SSet.{u}) ⟶ C := SSet.const ((sourceCoordinate g).app (op ⦋0⦌) (SSet.yonedaEquiv v))
  let b : A ⟶ totalOver g := constantProbeMap c 0 ≫ sourceOver g
  have hab : a = b := by
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base, probeEquiv_sourceOver, probeEquiv_base_eq_comp_sourceCoordinate]
      change v ≫ sourceCoordinate g = c ≫ 𝟙 C
      rw [Category.comp_id]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    · exact ((colored_zero (Δ[0] : SSet.{u})).symm ▸
        SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).hom_ext _ _
  have h := congrArg Over.Hom.left hab
  change v = c ≫ (sourceOver g).left at h
  have h' : v = c ≫ (correspondence g).sourceInclusion := h
  conv_lhs => rw [h']
  exact SSet.const_comp _ _

private theorem unitEdgeOver_source (g : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (e : Edge x (g.app (op ⦋0⦌) y)) :
    stdSimplex.δ (1 : Fin 2) ≫ unitEdge g e =
      SSet.const ((correspondence g).sourceInclusion.app (op ⦋0⦌) x) := by
  have hover : (stdSimplex.δ (1 : Fin 2) ≫ unitEdge g e) ≫
      (correspondence g).projection = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [Category.assoc, unitEdge_projection]
    exact (Category.comp_id _).trans stdSimplex.δ_one_eq_const
  have hq : (stdSimplex.δ (1 : Fin 2) ≫ unitEdge g e) ≫ sourceCoordinate g =
      SSet.const x := by
    rw [Category.assoc, unitEdge_sourceCoordinate, stdSimplex.δ_comp_yonedaEquiv_symm,
      e.src_eq, SSet.yonedaEquiv_symm_zero]
  have hx : (sourceCoordinate g).app (op ⦋0⦌)
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ unitEdge g e)) = x :=
    (congrArg SSet.yonedaEquiv hq).trans (SSet.yonedaEquiv_const _)
  exact (sourceVertex_eq g _ hover).trans
    (congrArg (fun t => SSet.const ((correspondence g).sourceInclusion.app (op ⦋0⦌) t)) hx)

private theorem unitEdgeOver_target (g : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (e : Edge x (g.app (op ⦋0⦌) y)) :
    stdSimplex.δ (0 : Fin 2) ≫ unitEdge g e =
      SSet.const ((correspondence g).targetInclusion.app (op ⦋0⦌) y) := by
  let A : Over (Δ[1] : SSet.{u}) :=
    Over.mk (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
  let a : A ⟶ Over.mk (𝟙 (Δ[1] : SSet.{u})) :=
    Over.homMk (stdSimplex.δ (0 : Fin 2)) (by
      change stdSimplex.δ (0 : Fin 2) ≫ 𝟙 _ = _
      rw [Category.comp_id, stdSimplex.δ_zero_eq_const]
      rfl)
  let c : (Δ[0] : SSet.{u}) ⟶ D := SSet.const y
  let b : A ⟶ totalOver g := constantProbeMap c 1 ≫ targetOver g
  have hab : a ≫ unitEdgeOver g e = b := by
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, unitEdgeOver_base, probeEquiv_targetOver]
      change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = c ≫ 𝟙 D ≫ g
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero,
        Category.id_comp, SSet.const_comp]
    · rw [probeEquiv_precomp_label, probeEquiv_precomp_label, unitEdgeOver_label,
        probeEquiv_targetOver, SSet.comp_const]
      change _ = coloredMap (constantProbeMap c 1) ≫ (colored (constantProbe D 1)).ι ≫ 𝟙 D
      erw [Category.comp_id, coloredMap_ι]
      exact (SSet.comp_const _ _).symm
  have h := congrArg Over.Hom.left hab
  have h' : stdSimplex.δ (0 : Fin 2) ≫ unitEdge g e = c ≫ (correspondence g).targetInclusion := h
  rw [h']
  exact SSet.const_comp _ _

/-- The edge `unitEdge` as a typed edge from the source inclusion of `x` to
the target inclusion of `y`. -/
private def unitEdgeTyped (g : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (e : Edge x (g.app (op ⦋0⦌) y)) :
    Edge ((correspondence g).sourceInclusion.app (op ⦋0⦌) x)
      ((correspondence g).targetInclusion.app (op ⦋0⦌) y) :=
  Edge.mk (SSet.yonedaEquiv (unitEdge g e))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, unitEdgeOver_source, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, unitEdgeOver_target, SSet.yonedaEquiv_const])

private theorem unitEdgeTyped_yoneda (g : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (e : Edge x (g.app (op ⦋0⦌) y)) :
    SSet.yonedaEquiv.symm (unitEdgeTyped g e).edge = unitEdge g e := by
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (unitEdge g e)) = _
  exact Equiv.symm_apply_apply _ _

/-- The unit edge with source coordinate a pointwise unit is coCartesian in
the canonical correspondence (the dual of HTT Proposition 5.2.2.8, read at a
single object). -/
private theorem isCocartesianEdge_unitEdge [C.Quasicategory] [D.Quasicategory] (g : D ⟶ C)
    {x : C _⦋0⦌} {y : D _⦋0⦌} (e : Edge x (g.app (op ⦋0⦌) y)) (he : IsPointwiseUnit g e) :
    IsCocartesianEdge (correspondence g).projection (unitEdge g e) := by
  let N := correspondence g
  let p := N.projection
  let p' := oppositeIntervalProjection p
  let : InnerFibration p := (isCartesianFibration_correspondence g).innerFibration
  let : InnerFibration p' := inferInstanceAs (InnerFibration (oppositeIntervalProjection p))
  let : N.total.Quasicategory := quasicategory_of_innerFibration p
  let : N.total.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let E := unitEdgeTyped g e
  have hE : SSet.yonedaEquiv.symm E.edge = unitEdge g e := unitEdgeTyped_yoneda g e
  have hover : SSet.yonedaEquiv.symm E.edge ≫ p = 𝟙 _ := by
    rw [hE]
    exact unitEdge_projection g e
  have hcover (w : N.total.op _⦋0⦌) (hw : p'.app (op ⦋0⦌) w = stdSimplex.obj₀Equiv.symm 0) :
      ∃ z : D _⦋0⦌, opObjEquiv.symm (N.targetInclusion.app (op ⦋0⦌) z) = w := by
    obtain ⟨v, hv⟩ := exists_correspondenceFiber_one_vertex_of_oppositeIntervalProjection_zero p hw
    refine ⟨(targetFiberIso g).inv.app _ v, ?_⟩
    change opObjEquiv.symm ((pullback.fst p _).app (op ⦋0⦌)
      (((targetFiberIso g).inv ≫ (targetFiberIso g).hom).app (op ⦋0⦌) v)) = w
    rw [Iso.inv_hom_id]
    exact hv
  rw [← hE, isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalEdge]
  have hcart := isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose p'
    (oppositeIntervalEdge E) (oppositeIntervalEdge_over_forward p _ hover)
  simp only [oppositeIntervalEdge_eq_opEdge] at hcart
  rw [oppositeIntervalEdge_eq_opEdge]
  refine hcart.2 ?_
  intro w hw
  obtain ⟨z, rfl⟩ := hcover w hw
  let j := opFunctor.map N.targetInclusion
  let m := opFunctor.map (sourceCoordinate g)
  let z' : D.op _⦋0⦌ := opObjEquiv.symm z
  let y' : D.op _⦋0⦌ := opObjEquiv.symm y
  let c : N.total.op _⦋0⦌ := opObjEquiv.symm (N.sourceInclusion.app (op ⦋0⦌) x)
  let E' : Edge (j.app (op ⦋0⦌) y') c := opEdge E
  let u : Edge ((j ≫ m).app (op ⦋0⦌) y') (m.app (op ⦋0⦌) c) := E'.map m
  have hj : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap j z' y')) := by
    have := isIso_op_targetInclusion_mappingSpace g z' y'
    exact toKanHomotopyCategory.map_isIso _
  have hm : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap m (j.app (op ⦋0⦌) z') c)) :=
    isIso_map_rightMappingSpaceMap_op_sourceCoordinate g x z
  have hCompose : j ≫ m = opFunctor.map g := by
    change opFunctor.map N.targetInclusion ≫ opFunctor.map (sourceCoordinate g) = _
    rw [← opFunctor.map_comp, targetInclusion_sourceCoordinate]
  have hEnd : m.app (op ⦋0⦌) c = opObjEquiv.symm x := by
    change (opFunctor.map (sourceCoordinate g)).app (op ⦋0⦌)
      (opObjEquiv.symm (N.sourceInclusion.app (op ⦋0⦌) x)) = _
    rw [opFunctor_map, Equiv.apply_symm_apply, sourceCoordinate_source_vertex]
  have hedge : (sourceCoordinate g).app (op ⦋1⦌) E.edge = e.edge := by
    change (sourceCoordinate g).app _ (SSet.yonedaEquiv (unitEdge g e)) = _
    rw [← SSet.yonedaEquiv_comp, unitEdge_sourceCoordinate, Equiv.apply_symm_apply]
  refine (isIso_postcompose_iff_of_projected_triangle j m z' y' c E' u
    (Edge.CompStruct.idComp u) hj hm).2 ?_
  exact (isIso_postcompose_comparison_congr hCompose z' y' hEnd (u := u) (u' := opEdge e)
    (congrArg opObjEquiv.symm hedge)).2 (he z)

/-- **HTT Proposition 5.2.4.2 (dual, pointwise mapping-space form).** Let
`g : D ⟶ C` be a functor of quasicategories. If every object `x` of `C`
admits an edge `e : x ⟶ g y` for which every composition map
`Map(y, z) ⟶ Map(x, g z)`, `h ↦ g(h) ∘ e`, is an equivalence, then `g` admits
a left adjoint. -/
theorem exists_leftAdjoint_of_forall_exists_isPointwiseUnit [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C)
    (h : ∀ x : C _⦋0⦌, ∃ (y : D _⦋0⦌) (e : Edge x (g.app (op ⦋0⦌) y)), IsPointwiseUnit g e) :
    ∃ f : C ⟶ D, IsQuasicategoryLeftAdjoint f g := by
  refine ((correspondence g).isCocartesianFibration_iff_exists_leftAdjoint
    (isCartesianFibration_correspondence g) (isAssociatedRight g)).1 ?_
  let p := (correspondence g).projection
  let : InnerFibration p := (isCartesianFibration_correspondence g).innerFibration
  rw [isCocartesianFibration_iff_exists_isCocartesianEdge]
  refine ⟨inferInstance, fun b v hv ↦ ?_⟩
  rcases intervalEndomorphism_cases b with rfl | ⟨i, rfl⟩
  · have hv0 : v ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [hv, Category.comp_id]
      exact stdSimplex.δ_one_eq_const
    obtain ⟨y, e, he⟩ := h ((sourceCoordinate g).app (op ⦋0⦌) (SSet.yonedaEquiv v))
    refine ⟨unitEdge g e, ?_, unitEdge_projection g e, isCocartesianEdge_unitEdge g e he⟩
    rw [unitEdgeOver_source]
    exact (sourceVertex_eq g v hv0).symm
  · let w := SSet.yonedaEquiv v
    have hw : SSet.const w = v := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    refine ⟨SSet.const w, ?_, ?_, (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const p w)⟩
    · rwa [SSet.comp_const]
    · rw [SSet.const_comp]
      have hv' : v ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm i) :=
        hv.trans (SSet.comp_const _ _)
      have h' := congrArg SSet.yonedaEquiv hv'
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h'
      exact congrArg
        (fun t : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (SSet.const t : (Δ[1] : SSet.{u}) ⟶ Δ[1])) h'

end

end HigherToposTheory
