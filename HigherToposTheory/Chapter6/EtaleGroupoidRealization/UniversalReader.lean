module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CornerEdge
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.FiberAction
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellVertical
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierRight
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.StraighteningJoinedSimplices
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter6.UniversalFiberTransport

/-!
HTT 6.3.5.13 (b″), pp. 623–626. Common strict universal-fiber reader functor `D`
for `CornerEdge`, following Keima Akasaka (`@Yonoha`), Hub #4060 comment 8021263839.

We instantiate `FiberAction.transposedFiberMapFunctor` on the strict universal fiber
`pullback ambientUniversalProjection.hom (universalPoint χ a)` over `universalPoint χ a`
with reader `CornerEdge.fiberReader χ a` (`pullback.fst`), followed by
`CornerEdge.transposedValueChart` along `collapsedVertexLabel`, prove
`CornerEdge.ReadsUniversalFiberEdges χ a`, and discharge the `(D, hD)` premise of
`CornerEdge.cellCorners_liftedCell_upperFace` for `χ := inverseImages X`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection

open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open ProperGeometricMorphisms
noncomputable section

/-! ### Abstract cast helpers -/

section
variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]

private theorem map_cast_sandwich (G : C₁ ⥤ C₂) {x₁ x₂ y₁ y₂ : C₁}
    (c₁ : x₁ = y₁) (f : y₁ ⟶ y₂) (c₂ : y₂ = x₂) :
    G.map (eqToHom c₁ ≫ f ≫ eqToHom c₂) =
      eqToHom (congrArg G.obj c₁) ≫ G.map f ≫ eqToHom (congrArg G.obj c₂) := by
  subst c₁ c₂
  simp

end

private theorem comp_mapHomotopyCategory_map_homMk_of_simplex_eq
    {K V M : SSet.{v}}
    (F_raw : HomotopyCategory K ⥤ HomotopyCategory V)
    (ι : V ⟶ M)
    {t₁ t₂ : K _⦋0⦌} (d : K.Edge t₁ t₂)
    {v₁ v₂ : V _⦋0⦌} (u : V.Edge v₁ v₂)
    (c₁ : F_raw.obj (.mk t₁) = .mk v₁)
    (c₂ : .mk v₂ = F_raw.obj (.mk t₂))
    (hF : F_raw.map (homMk d) = eqToHom c₁ ≫ homMk u ≫ eqToHom c₂)
    {w₁ w₂ : M _⦋0⦌} (e_target : M.Edge w₁ w₂)
    (hsimp : SSet.yonedaEquiv.symm (u.map ι).edge =
      SSet.yonedaEquiv.symm e_target.edge) :
    ∃ (h₁ : (F_raw ⋙ mapHomotopyCategory ι).obj (.mk t₁) = .mk w₁)
      (h₂ : (F_raw ⋙ mapHomotopyCategory ι).obj (.mk t₂) = .mk w₂),
      (F_raw ⋙ mapHomotopyCategory ι).map (homMk d) =
        eqToHom h₁ ≫ homMk e_target ≫ eqToHom h₂.symm := by
  let G := mapHomotopyCategory ι
  obtain ⟨ha, hb, hmk⟩ := homMk_eq_of_simplex_eq (u.map ι) e_target hsimp
  have hG : G.map (homMk u) = homMk (u.map ι) := mapHomotopyCategory_map_homMk ι u
  have h₁ : G.obj (F_raw.obj (.mk t₁)) = .mk w₁ :=
    (congrArg G.obj c₁).trans (congrArg HomotopyCategory.mk ha)
  have h₂_inv : .mk w₂ = G.obj (F_raw.obj (.mk t₂)) :=
    ((congrArg HomotopyCategory.mk hb).symm).trans (congrArg G.obj c₂)
  refine ⟨h₁, h₂_inv.symm, ?_⟩
  change G.map (F_raw.map (homMk d)) = eqToHom h₁ ≫ homMk e_target ≫ eqToHom h₂_inv
  rw [hF, map_cast_sandwich G c₁ (homMk u) c₂, hG, hmk]
  exact eqToHom_comp_mid (homMk e_target)
    (congrArg G.obj c₁) (congrArg HomotopyCategory.mk ha)
    (congrArg HomotopyCategory.mk hb).symm (congrArg G.obj c₂)

-- Perform both endpoint transports while the diagram is still abstract.
attribute [local irreducible] transposedFiberVertex transposedFiberEdgeTyped in
private theorem transposedFiberMapFunctor_map_homMk_typed
    {Z S : SSet.{v}} {B : SmallSimplicialCategory.{v}}
    (p : Z ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (F : SimplicialPresheafDiagram B)
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F)
    (s : Δ[0] ⟶ S) {K : SSet.{v}} (j : K ⟶ Z)
    (hj : j ≫ p = SSet.const (SSet.yonedaEquiv s))
    {M : SSet.{v}}
    (ι : F.presheaf.value (straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv s)) ⟶ M)
    (D : HomotopyCategory K ⥤ HomotopyCategory M)
    (hD : D = transposedFiberMapFunctor p φ F m s j hj ⋙ mapHomotopyCategory ι)
    {t₁ t₂ : K _⦋0⦌} (d : K.Edge t₁ t₂)
    {w₁ w₂ : M _⦋0⦌} (e : M.Edge w₁ w₂)
    (hs : SSet.yonedaEquiv.symm ((transposedFiberEdgeTyped p φ F m
      (SSet.yonedaEquiv.symm (d.map j).edge) s (fiberEdge_over_point p s j hj d)).map ι).edge =
      SSet.yonedaEquiv.symm e.edge) :
    ∃ (h₁ : D.obj (.mk t₁) = .mk w₁) (h₂ : D.obj (.mk t₂) = .mk w₂),
      D.map (homMk d) = eqToHom h₁ ≫ homMk e ≫ eqToHom h₂.symm := by
  subst D
  let hd := fiberEdge_over_point p s j hj d
  let ep := fiberEdge_endpoints j d
  exact comp_mapHomotopyCategory_map_homMk_of_simplex_eq
    (transposedFiberMapFunctor p φ F m s j hj) ι d
    (transposedFiberEdgeTyped p φ F m (SSet.yonedaEquiv.symm (d.map j).edge) s hd)
    (congrArg HomotopyCategory.mk
      (transposedFiberVertex_congr p φ F m s (fiberVertex_over_point p s j hj t₁)
        (edgeFace_over_point p hd 1) ep.1.symm))
    (congrArg HomotopyCategory.mk
      (transposedFiberVertex_congr p φ F m s (edgeFace_over_point p hd 0)
        (fiberVertex_over_point p s j hj t₂) ep.2))
    (transposedFiberMapFunctor_map_homMk p φ F m s j hj d) e hs

/-! ### Strict universal-fiber reader functor and `ReadsUniversalFiberEdges` -/

section
variable {S : SSet.{v + 1}} (χ : S ⟶ ambientOppositeCatInfinity.{v}) (a : S _⦋0⦌)

private theorem universalFiberId_over :
    𝟙 (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ≫
      (SSet.const (χ.app (op ⦋0⦌) a) :
        pullback ambientUniversalProjection.{v}.hom (universalPoint χ a) ⟶ _) =
      SSet.const (SSet.yonedaEquiv (universalPoint χ a)) :=
  (Category.id_comp _).trans
    (congrArg SSet.const (SSet.yonedaEquiv_const (χ.app (op ⦋0⦌) a)).symm)

/-- Raw reader functor on the strict universal fiber over `universalPoint χ a`
into the homotopy category of the uncast presheaf value at the collapsed base label,
using `fiberReader χ a` (`pullback.fst`). -/
private def universalFiberRawReader :
    HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (ambientMarkedEvaluation.{v}.diagram.presheaf.value
        (straighteningLabel (𝟙 _) ShiftSection.ambientLabel
          (SSet.yonedaEquiv (universalPoint χ a)))) :=
  transposedFiberMapFunctor
    (SSet.const (χ.app (op ⦋0⦌) a))
    ShiftSection.ambientLabel
    ambientMarkedEvaluation.{v}.diagram
    (asUnstraightened (fiberReader χ a))
    (universalPoint χ a)
    (𝟙 (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)))
    (universalFiberId_over χ a)

set_option backward.isDefEq.respectTransparency false in
/-- Exact target cast from the uncast presheaf value at `universalPoint χ a` to `modelAt χ a`,
agreeing with `collapsedVertexLabel (universalPoint χ a)`. -/
private theorem universalFiberTargetCast_eq :
    eqToHom (rightDiagram_value_eq_modelAt χ a (rfl : universalPoint χ a = universalPoint χ a)) =
      eqToHom (congrArg ambientMarkedEvaluation.{v}.diagram.presheaf.value
        (collapsedVertexLabel (universalPoint χ a))) :=
  rfl

/-- Strict universal-fiber reader functor `D` on
`HomotopyCategory (pullback ambientUniversalProjection.hom (universalPoint χ a))`
into `HomotopyCategory (modelAt χ a)`, constructed from `transposedFiberMapFunctor`
with `fiberReader χ a` followed by `transposedValueChart` for `collapsedVertexLabel`. -/
private def universalFiberReader :
    HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a) :=
  universalFiberRawReader χ a ⋙
    transposedValueChart χ a (rfl : universalPoint χ a = universalPoint χ a)

set_option backward.isDefEq.respectTransparency false in
/-- Exact vertex action of `universalFiberReader χ a` on any 0-simplex `t` of the
strict universal fiber. -/
private theorem universalFiberReader_obj
    (t : Δ[0] ⟶ pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) :
    (universalFiberReader χ a).obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ a t)) := by
  let p_x : pullback ambientUniversalProjection.{v}.hom (universalPoint χ a) ⟶
      ambientOppositeCatInfinity.{v} := SSet.const (χ.app (op ⦋0⦌) a)
  let m' := asUnstraightened (fiberReader χ a)
  let s := universalPoint χ a
  let j := 𝟙 (pullback ambientUniversalProjection.{v}.hom s)
  let hj := universalFiberId_over χ a
  change (transposedValueChart χ a (rfl : s = universalPoint χ a)).obj
      ((universalFiberRawReader χ a).obj (HomotopyCategory.mk (SSet.yonedaEquiv t))) = _
  rw [show (universalFiberRawReader χ a).obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (transposedFiberObj p_x ShiftSection.ambientLabel
        ambientMarkedEvaluation.diagram m' s j hj (SSet.yonedaEquiv t)) from rfl,
    transposedValueChart_obj]
  apply congrArg HomotopyCategory.mk
  rw [transposedFiberObj_eq, ← SSet.yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  rw [Category.assoc, eqToHom_trans]
  have ht : SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) (SSet.yonedaEquiv t)) = t :=
    Equiv.symm_apply_apply SSet.yonedaEquiv t
  have aux (u : Δ[0] ⟶ pullback ambientUniversalProjection.{v}.hom s) (hu : u = t)
      (he : ambientMarkedEvaluation.{v}.diagram.presheaf.value
        (straighteningLabel p_x ShiftSection.ambientLabel (SSet.yonedaEquiv u)) = modelAt χ a) :
      transposedVertex p_x ShiftSection.ambientLabel ambientMarkedEvaluation.diagram m' u ≫
        eqToHom he = fiberVertex χ a t := by
    subst u
    rfl
  exact aux _ ht _

/-- Vertex action of `universalFiberReader χ a` on `HomotopyCategory.mk t₀`. -/
private theorem universalFiberReader_obj_mk
    (t₀ : (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) _⦋0⦌) :
    (universalFiberReader χ a).obj (HomotopyCategory.mk t₀) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ a (SSet.const t₀))) := by
  have h := universalFiberReader_obj χ a (SSet.const t₀)
  rw [SSet.yonedaEquiv_const] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem universalFiberSimplex_eq_fiberEdge
    {t₁ t₂ : (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) _⦋0⦌}
    (d : Edge t₁ t₂) :
    let p_x : pullback ambientUniversalProjection.{v}.hom (universalPoint χ a) ⟶
        ambientOppositeCatInfinity.{v} := SSet.const (χ.app (op ⦋0⦌) a)
    let s := universalPoint χ a
    let j := 𝟙 (pullback ambientUniversalProjection.{v}.hom s)
    let hj := universalFiberId_over χ a
    let hd := fiberEdge_over_point p_x s j hj d
    let u_typed := transposedFiberEdgeTyped p_x ShiftSection.ambientLabel
      ambientMarkedEvaluation.diagram (asUnstraightened (fiberReader χ a))
      (SSet.yonedaEquiv.symm (d.map j).edge) s hd
    let ι := eqToHom (rightDiagram_value_eq_modelAt χ a (rfl : s = universalPoint χ a))
    SSet.yonedaEquiv.symm (u_typed.map ι).edge =
      SSet.yonedaEquiv.symm (fiberTypedEdge χ a d).edge := by
  intro p_x s j hj hd u_typed ι
  rw [fiberTypedEdge_eq, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    transposedFiberEdgeTyped_edge]
  have hι : ι = eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value
      (collapsedVertexLabel s)) := universalFiberTargetCast_eq χ a
  rw [hι]
  exact readEdge_eq s (fiberReader χ a) (fiberReader χ a) _ _ hd _
    (congrArg (fun k ↦ SSet.yonedaEquiv.symm k ≫ (fiberReader χ a).left)
      (Edge.map_edge d j))

private theorem universalFiberReader_eq :
    universalFiberReader χ a =
      transposedFiberMapFunctor
        (SSet.const (χ.app (op ⦋0⦌) a)) ShiftSection.ambientLabel
        ambientMarkedEvaluation.{v}.diagram (asUnstraightened (fiberReader χ a))
        (universalPoint χ a)
        (𝟙 (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)))
        (universalFiberId_over χ a) ⋙
      mapHomotopyCategory (eqToHom (rightDiagram_value_eq_modelAt χ a
        (rfl : universalPoint χ a = universalPoint χ a))) :=
  rfl

-- Package the two laws before specializing the strict fiber functor.
set_option backward.isDefEq.respectTransparency false in
private theorem readsUniversalFiberEdges_mk
    (D : HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a))
    (hobj : ∀ t, D.obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ a t)))
    (hedge : ∀ {t₁ t₂ : (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) _⦋0⦌}
      (d : Edge t₁ t₂),
      ∃ (h₁ : D.obj (.mk t₁) = .mk (SSet.yonedaEquiv (fiberVertex χ a (SSet.const t₁))))
        (h₂ : D.obj (.mk t₂) = .mk (SSet.yonedaEquiv (fiberVertex χ a (SSet.const t₂)))),
        D.map (homMk d) = eqToHom h₁ ≫ homMk (fiberTypedEdge χ a d) ≫ eqToHom h₂.symm) :
    ReadsUniversalFiberEdges χ a D :=
  ⟨hobj, hedge⟩

private theorem universalFiberReader_edge
    {t₁ t₂ : (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) _⦋0⦌}
    (d : Edge t₁ t₂) :
    let D := universalFiberReader χ a
    ∃ (h₁ : D.obj (.mk t₁) = .mk (SSet.yonedaEquiv (fiberVertex χ a (SSet.const t₁))))
      (h₂ : D.obj (.mk t₂) = .mk (SSet.yonedaEquiv (fiberVertex χ a (SSet.const t₂)))),
      D.map (homMk d) = eqToHom h₁ ≫ homMk (fiberTypedEdge χ a d) ≫ eqToHom h₂.symm :=
  transposedFiberMapFunctor_map_homMk_typed
    (Z := pullback ambientUniversalProjection.{v}.hom (universalPoint χ a))
    (S := ambientOppositeCatInfinity.{v})
    (K := pullback ambientUniversalProjection.{v}.hom (universalPoint χ a))
    (M := modelAt χ a)
    (SSet.const (χ.app (op ⦋0⦌) a)) ShiftSection.ambientLabel
    ambientMarkedEvaluation.{v}.diagram (asUnstraightened (fiberReader χ a))
    (universalPoint χ a)
    (𝟙 (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)))
    (universalFiberId_over χ a)
    (eqToHom (rightDiagram_value_eq_modelAt χ a
      (rfl : universalPoint χ a = universalPoint χ a)))
    (universalFiberReader χ a) (universalFiberReader_eq χ a) d
    (fiberTypedEdge χ a d) (universalFiberSimplex_eq_fiberEdge χ a d)

/-- The common reader uses the very vertices and edges specified by CornerEdge. -/
private theorem readsUniversalFiberEdges_universalFiberReader :
    ReadsUniversalFiberEdges χ a (universalFiberReader χ a) :=
  readsUniversalFiberEdges_mk χ a (universalFiberReader χ a)
    (universalFiberReader_obj χ a) (@universalFiberReader_edge _ χ a)

/-- Explicit edge action of `universalFiberReader χ a` with the exact endpoint casts
`universalFiberReader_obj_mk`. -/
private theorem universalFiberReader_map_homMk
    {t₁ t₂ : (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) _⦋0⦌}
    (d : Edge t₁ t₂) :
    (universalFiberReader χ a).map (homMk d) =
      eqToHom (universalFiberReader_obj_mk χ a t₁) ≫
        homMk (fiberTypedEdge χ a d) ≫
        eqToHom (universalFiberReader_obj_mk χ a t₂).symm :=
  (universalFiberReader_edge χ a d).choose_spec.choose_spec

private theorem universalFiberReader_lift_obj (z : HomotopyCategory (modelAt χ a)) :
    (universalFiberReader χ a).obj
      ((mapHomotopyCategory (universalFiberLift (universalPoint χ a))).obj z) = z :=
  universalFiberLift_left_obj χ a (universalFiberReader χ a)
    (universalFiberReader_obj χ a) z

private theorem universalFiberReader_lift_map
    {z₁ z₂ : HomotopyCategory (modelAt χ a)} (ψ : z₁ ⟶ z₂) :
    (universalFiberReader χ a).map
        ((mapHomotopyCategory (universalFiberLift (universalPoint χ a))).map ψ) =
      eqToHom (universalFiberReader_lift_obj χ a z₁) ≫ ψ ≫
        eqToHom (universalFiberReader_lift_obj χ a z₂).symm :=
  universalFiberLift_left_map χ a (universalFiberReader χ a)
    (readsUniversalFiberEdges_universalFiberReader χ a) ψ

/-- Natural isomorphism witnessing that `universalFiberReader χ a` is left-inverse to
`mapHomotopyCategory (universalFiberLift (universalPoint χ a))`. -/
private def universalFiberLiftCompReaderIso :
    mapHomotopyCategory (universalFiberLift (universalPoint χ a)) ⋙
      universalFiberReader χ a ≅ 𝟭 (HomotopyCategory (modelAt χ a)) :=
  NatIso.ofComponents
    (fun z ↦ eqToIso (universalFiberReader_lift_obj χ a z))
    (fun {z₁ z₂} ψ ↦ by
      dsimp only [Functor.comp_map, Functor.id_map, eqToIso.hom]
      rw [universalFiberReader_lift_map χ a ψ, Category.assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id])

end

/-- Direct discharge of the `(D, hD)` input of `CornerEdge.cellCorners_liftedCell_upperFace`
for `χ := inverseImages X` at row node `(k, i)`. -/
private theorem readsUniversalFiberEdges_inverseImages_rowNode
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (e : Δ[1] ⟶ Base.{u + 2}) (k i : Fin 2) :
    ReadsUniversalFiberEdges (inverseImages X) (node e k i)
      (universalFiberReader (inverseImages X) (node e k i)) :=
  readsUniversalFiberEdges_universalFiberReader (inverseImages X) (node e k i)

/-- Apply the upper-face comparison at the shifted row's initial node, retaining
the original classifier, lifted square and vertical adjunctions. -/
private theorem cellCorners_liftedCell_upperFace_universal
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (inverseImages X))
    (e : Δ[1] ⟶ Base.{u + 2})
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hc : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)) :
    let χ := inverseImages X
    let P := transport q e H h
    let r := pullback.snd q (row e 1)
    let hfr : IsCartesianFibration r :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let hfr' : IsCartesianFibration (P ≫ r) := by
      unfold P r
      rw [transport_proj]
      exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let a := verticalAdjunction q e hq H h h₀ hc
    ∃ (f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom χ)
      (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1})
      (hf : f ≫ pullback.snd _ χ = q) (hm : m.left = f ≫ pullback.fst _ χ),
      SimplicialMap.IsCategoricalEquivalence f ∧
      (rowCornerFunctor q e χ hf 0 (P ≫ r) (transport_proj q e H h) 0).IsEquivalence ∧
      ∀ y : (correspondenceFiber r 1) _⦋0⦌,
        ∃ L : Δ[1] ⊗ Δ[1] ⟶ Z,
          L ≫ q = square e ∧
          CartesianSides q L ∧
          LiftedUpperFaceComponent q e χ hf m hm P r (transport_proj q e H h)
            hfr hfr' (rightTransport r hfr).choose_spec
            (rightTransport (P ≫ r) hfr').choose_spec a
            (universalFiberReader χ (node e 0 0))
            (readsUniversalFiberEdges_inverseImages_rowNode X e 0 0).1 y L :=
  cellCorners_liftedCell_upperFace X q hq hclass e H h h₀ hc
    (universalFiberReader (inverseImages X) (node e 0 0))
    (readsUniversalFiberEdges_inverseImages_rowNode X e 0 0)

/-! ### A moving edge in the strict fiber over the walking arrow -/

-- The interval test compares the lifted edge against a chosen left inverse.
set_option maxHeartbeats 400000 in
private theorem exists_nonIso_of_leftInverse_ulift_interval
    {Z₀ M : SSet.{1}}
    (hM : M = (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}))
    (L : HomotopyCategory M ⥤ HomotopyCategory Z₀)
    (G : HomotopyCategory Z₀ ⥤ HomotopyCategory M)
    (iso : L ⋙ G ≅ 𝟭 (HomotopyCategory M)) :
    ∃ (x₁ x₂ : HomotopyCategory Z₀) (f : x₁ ⟶ x₂),
      ¬ IsIso (G.map f) ∧ ¬ Nonempty (G.obj x₁ ≅ G.obj x₂) := by
  subst hM
  let M₁ := (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})
  let : M₁.Quasicategory := (quasicategory_ulift_iff (Δ[1] : SSet.{0})).2 inferInstance
  let v₀ : M₁ _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 0)
  let v₁ : M₁ _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 1)
  let e₀ : M₁.Edge v₀ v₁ := by
    refine Edge.mk (ULift.up (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))) ?_ ?_
    · apply congrArg ULift.up
      change (Δ[1] : SSet.{0}).δ (1 : Fin 2) (SSet.yonedaEquiv (𝟙 _)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_const]
    · apply congrArg ULift.up
      change (Δ[1] : SSet.{0}).δ (0 : Fin 2) (SSet.yonedaEquiv (𝟙 _)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const,
        SSet.yonedaEquiv_const]
  have hnoiso : ¬ Nonempty ((HomotopyCategory.mk v₀ : HomotopyCategory M₁) ≅
      HomotopyCategory.mk v₁) := by
    rintro ⟨hiso⟩
    obtain ⟨e_inv, _⟩ := exists_edge_of_homotopyCategory_hom hiso.inv
    have h0 : (Δ[1] : SSet.{0}).δ 1 e_inv.edge.down = stdSimplex.obj₀Equiv.symm 1 :=
      congrArg ULift.down e_inv.src_eq
    have h1 : (Δ[1] : SSet.{0}).δ 0 e_inv.edge.down = stdSimplex.obj₀Equiv.symm 0 :=
      congrArg ULift.down e_inv.tgt_eq
    let w : (Δ[1] : SSet.{0}) ⟶ Δ[1] := SSet.yonedaEquiv.symm e_inv.edge.down
    have hw1 : (stdSimplex.δ (1 : Fin 2) ≫ w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm 1 := by
      have h := stdSimplex.δ_comp_yonedaEquiv_symm e_inv.edge.down (1 : Fin 2)
      rw [h0, SSet.yonedaEquiv_symm_zero] at h
      exact congrFun (congrArg (fun k ↦ (k.app (op ⦋0⦌) : _ → _)) h) _
    have hw0 : (stdSimplex.δ (0 : Fin 2) ≫ w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm 0 := by
      have h := stdSimplex.δ_comp_yonedaEquiv_symm e_inv.edge.down (0 : Fin 2)
      rw [h1, SSet.yonedaEquiv_symm_zero] at h
      exact congrFun (congrArg (fun k ↦ (k.app (op ⦋0⦌) : _ → _)) h) _
    rcases stdSimplex_one_edge_eq_id_or_const w with hw | ⟨k, hw⟩
    · rw [hw, Category.comp_id, stdSimplex.δ_one_eq_const] at hw1
      exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hw1)
    · rw [hw, SSet.comp_const] at hw1 hw0
      exact (by decide : (1 : Fin 2) ≠ 0)
        (stdSimplex.obj₀Equiv.symm.injective (hw1.symm.trans hw0))
  let z₀ : HomotopyCategory M₁ := HomotopyCategory.mk v₀
  let z₁ : HomotopyCategory M₁ := HomotopyCategory.mk v₁
  refine ⟨L.obj z₀, L.obj z₁, L.map (homMk e₀), ?_, ?_⟩
  · intro hiso
    exact hnoiso ⟨(iso.app z₀).symm ≪≫ asIso (G.map (L.map (homMk e₀))) ≪≫ iso.app z₁⟩
  · rintro ⟨hiso⟩
    exact hnoiso ⟨(iso.app z₀).symm ≪≫ hiso ≪≫ iso.app z₁⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_modelAt_eq_ulift_interval :
    ∃ (χ : (Δ[0] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{0})
      (a : (Δ[0] : SSet.{1}) _⦋0⦌),
      modelAt χ a = (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) := by
  let C₁ : SmallQuasicategory.{0} := ⟨(Δ[1] : SSet.{0}), inferInstance⟩
  let b : (ambientOppositeCatInfinity.{0}) _⦋0⦌ :=
    (coherentNerveVertexEquiv ambientOppositeQuasicategories.{0}).symm (op C₁)
  let χ : (Δ[0] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{0} := SSet.const b
  let a := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  refine ⟨χ, a, ?_⟩
  have hc : (SSet.const (χ.app (op ⦋0⦌) a) : Δ[0] ⟶ _) = SSet.const b :=
    (SSet.const_comp a χ).symm.trans (SSet.comp_const (SSet.const a) b)
  dsimp only [modelAt]
  rw [hc, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]

-- Moving non-degenerate arrow witness on the walking arrow Δ[1]:
-- `universalFiberReader χ a` maps a lifted non-invertible arrow in the strict universal
-- fiber to a non-invertible morphism between non-isomorphic objects in `HomotopyCategory (modelAt χ a)`.
example :
    ∃ (χ : (Δ[0] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{0})
      (a : (Δ[0] : SSet.{1}) _⦋0⦌)
      (x₁ x₂ : HomotopyCategory
        (pullback ambientUniversalProjection.{0}.hom (universalPoint χ a)))
      (f : x₁ ⟶ x₂),
      ¬ IsIso ((universalFiberReader χ a).map f) ∧
      ¬ Nonempty ((universalFiberReader χ a).obj x₁ ≅
        (universalFiberReader χ a).obj x₂) := by
  obtain ⟨χ, a, hmodel⟩ := exists_modelAt_eq_ulift_interval
  obtain ⟨x₁, x₂, f, h₁, h₂⟩ :=
    exists_nonIso_of_leftInverse_ulift_interval hmodel
      (mapHomotopyCategory (universalFiberLift (universalPoint χ a)))
      (universalFiberReader χ a)
      (universalFiberLiftCompReaderIso χ a)
  exact ⟨χ, a, x₁, x₂, f, h₁, h₂⟩

end
end HigherToposTheory.ShiftSection
