module

public import HigherToposTheory.Chapter3.RelativeNerveUnstraightening
public import HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
import HigherToposTheory.Chapter1.CoherentTriangleHom
public import LeanFormalizations.Quasicategories.CartesianEdges
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

/-!
# The joined edge of the relative-nerve comparison

For the opposite of a relative edge, the joined edge of the coherent
unstraightening reads the opposite terminal-value edge. This is the
compatibility with the marked relative nerve used in HTT 3.2.5.18–3.2.5.21
(April 2017, printed pp. 203–204,
[PDF p. 221](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=221)).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.SimplicialPresheaf.Correspondence (asSCat old apex inclusion)
open LeanFormalizations.Quasicategories (opEdgeMap)
open LeanFormalizations.Quasicategories.MixedPathQuotient (pt tip)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp vertex)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

private abbrev pathTriangleEdge : (Δ[1] : SSet.{u}) ⟶ MixedHom.{u} (1 : Fin 2) :=
  thickeningTriangleEdge (x := pt (0 : Fin 2)) (y := pt (1 : Fin 2)) (z := tip 1)
    (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
private theorem pathTriangleEdge_max (j : Fin 2) :
    LeanFormalizations.Quasicategories.subdivisionMaximum 1
      (LeanFormalizations.Quasicategories.MixedPathQuotient.pathPrefix
        ((SSet.yonedaEquiv pathTriangleEdge.{u}).obj j)) = ULift.up j := by
  open LeanFormalizations.Quasicategories in
  let d : pt.{u} (0 : Fin 2) ⟶ tip 1 := thickeningEndpointPath _ _ (by decide)
  let a : pt.{u} (0 : Fin 2) ⟶ pt (1 : Fin 2) := thickeningEndpointPath _ _ (by decide)
  let b : pt.{u} (1 : Fin 2) ⟶ tip 1 := thickeningEndpointPath _ _ (by decide)
  have h0 : (SSet.yonedaEquiv pathTriangleEdge.{u}).obj 0 = d := by
    rw [pathTriangleEdge, thickeningTriangleEdge]
    exact congrArg (fun t : (MixedHom.{u} (1 : Fin 2)) _⦋1⦌ ↦ t.obj 0)
      (Equiv.apply_symm_apply _ _)
  have h1 : (SSet.yonedaEquiv pathTriangleEdge.{u}).obj 1 = a ≫ b := by
    rw [pathTriangleEdge, thickeningTriangleEdge]
    exact congrArg (fun t : (MixedHom.{u} (1 : Fin 2)) _⦋1⦌ ↦ t.obj 1)
      (Equiv.apply_symm_apply _ _)
  fin_cases j
  · change LeanFormalizations.Quasicategories.subdivisionMaximum 1
      (LeanFormalizations.Quasicategories.MixedPathQuotient.pathPrefix ((SSet.yonedaEquiv pathTriangleEdge.{u}).obj 0)) = ULift.up 0
    rw [h0]
    change (LeanFormalizations.Quasicategories.MixedPathQuotient.pathPrefix d).finset.max'
      (LeanFormalizations.Quasicategories.MixedPathQuotient.pathPrefix d).nonempty = ULift.up 0
    apply (Finset.max'_eq_iff _ _ _).2
    refine ⟨(LeanFormalizations.Quasicategories.MixedPathQuotient.mem_prefix d 0).2 d.left, ?_⟩
    rintro ⟨k⟩ hk
    have h := (LeanFormalizations.Quasicategories.MixedPathQuotient.mem_prefix d k).1 hk
    fin_cases k
    · exact le_rfl
    · have hf : (ULift.up ((1 : Fin 2).castSucc) : ULift.{u} (Fin 3)) ∉ d.I := by
        change _ ∉ ({ULift.up (0 : Fin 3), ULift.up (2 : Fin 3)} : Set (ULift.{u} (Fin 3)))
        simp [ULift.ext_iff]
      exact (hf h).elim
  · change LeanFormalizations.Quasicategories.subdivisionMaximum 1
      (LeanFormalizations.Quasicategories.MixedPathQuotient.pathPrefix ((SSet.yonedaEquiv pathTriangleEdge.{u}).obj 1)) = ULift.up 1
    rw [h1]
    change (LeanFormalizations.Quasicategories.MixedPathQuotient.pathPrefix (a ≫ b)).finset.max'
      (LeanFormalizations.Quasicategories.MixedPathQuotient.pathPrefix (a ≫ b)).nonempty = ULift.up 1
    apply (Finset.max'_eq_iff _ _ _).2
    refine ⟨(LeanFormalizations.Quasicategories.MixedPathQuotient.mem_prefix (a ≫ b) 1).2 ?_, ?_⟩
    · exact Or.inl a.right
    · rintro ⟨k⟩ hk
      exact ULift.up_le.2 (Fin.le_last k)

set_option backward.isDefEq.respectTransparency false in
private theorem pathTriangleEdge_weight : pathTriangleEdge.{u} ≫ mixedHomPrefix (1 : Fin 2) =
    (stdSimplex.opIso ⦋1⦌).inv := by
  change pathTriangleEdge.{u} ≫ mixedHomPrefix (Fin.last 1) = _
  rw [mixedHomPrefix_last]
  apply SSet.yonedaEquiv.injective
  apply SSet.opObjEquiv.injective
  have hr : SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋1⦌).inv) =
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
    apply stdSimplex.ext
    intro k
    change SSet.opObjEquiv (stdSimplex.opObjEquiv.{u,u}.symm
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) k = (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) k
    rw [stdSimplex.opObjEquiv_opObjEquiv_symm_apply.{u,u}]
    exact Fin.rev_rev k
  refine Eq.trans ?_ hr.symm
  apply stdSimplex.ext
  intro j
  rw [SSet.yonedaEquiv_comp]
  refine (mixedHomWeight_vertex (Fin.last 1) (SSet.yonedaEquiv pathTriangleEdge.{u}) j).trans ?_
  change (LeanFormalizations.Quasicategories.subdivisionMaximum 1
    (LeanFormalizations.Quasicategories.MixedPathQuotient.pathPrefix ((SSet.yonedaEquiv pathTriangleEdge.{u}).obj j.rev))).down.rev = j
  rw [pathTriangleEdge_max]
  exact Fin.rev_rev j

private theorem pathTriangleEdge_evaluation {C : Type u} [SmallCategory C] {F : C ⥤ SSet.{u}}
    (x : Simplex F 1) : pathTriangleEdge.{u} ≫ mixedHomEvaluation x (1 : Fin 2) = opEdgeMap (x.value 1) := by
  rw [mixedHomEvaluation, ← Category.assoc, pathTriangleEdge_weight]
  unfold opEdgeMap
  rfl

section JoinedEdgeMate

variable {X S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (p : X ⟶ S)
  (φ : coherentRealization.obj S ⟶ B) (F : SimplicialPresheafDiagram B)
  (m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F)
  (e : (Δ[1] : SSet.{u}) ⟶ X)

private theorem joinedEdgeLabel_of_mate :
    straighteningEdgeLabel ((coherentUnstraighteningFunctor φ).obj F).hom φ (e ≫ m.left) =
      straighteningEdgeLabel p φ e :=
  straighteningEdgeLabel_map φ (Over.homMk m.left (Over.w m)) e

private theorem component_transport {P Q : SimplicialPresheafDiagram B} (a : P ⟶ Q)
    {i j : B} (h : i = j) :
    eqToHom (congrArg P.presheaf.value h) ≫ SimplicialPresheafDiagram.component a j =
      SimplicialPresheafDiagram.component a i ≫ eqToHom (congrArg Q.presheaf.value h) := by
  subst j
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem joinedEdge_of_mate :
    coherentUnstraighteningJoinedEdge φ F (e ≫ m.left) ≫
        eqToHom (congrArg F.presheaf.value (joinedEdgeLabel_of_mate p φ F m e)) =
      straighteningJoinedEdge p φ e ≫
        SimplicialPresheafDiagram.component (coherentStraighteningHomEquiv φ (Over.mk p) F m)
          (straighteningEdgeLabel p φ e) := by
  let Q := (coherentUnstraighteningFunctor φ).obj F
  let m' : Over.mk p ⟶ Over.mk Q.hom := Over.homMk m.left (Over.w m)
  let a := (coherentStraighteningAdjunction φ).counit.app F
  rw [← coherentStraighteningAdjunction_homEquiv_symm, Adjunction.homEquiv_counit,
    SimplicialPresheafDiagram.component_comp, ← Category.assoc]
  change _ = (straighteningJoinedEdge p φ e ≫
    SimplicialPresheafDiagram.component ((coherentStraighteningFunctor φ).map m') _) ≫
      SimplicialPresheafDiagram.component a _
  rw [straighteningJoinedEdge_naturality φ m' e, Category.assoc,
    component_transport a (straighteningEdgeLabel_map φ m' e)]
  unfold coherentUnstraighteningJoinedEdge
  dsimp only [Q, m', a]
  rfl

end JoinedEdgeMate

variable {C : Type u} [SmallCategory C] {F : C ⥤ SSet.{u}}

/-- The strict diagram in its opposite presheaf presentation. -/
abbrev ordinaryOppositePresheafDiagram (F : C ⥤ SSet.{u}) :
    SimplicialPresheafDiagram (OrdinaryOppositeBase C) := ⟨ordinaryOppositePresheaf F⟩

/-- The actual relative edge read in the opposite simplicial set. -/
abbrev relativeOppositeEdge (x : Simplex F 1) : (Δ[1] : SSet.{u}) ⟶ (relativeNerve F).op :=
  SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm x)

private abbrev baseProjection (F : C ⥤ SSet.{u}) : (relativeNerve F).op ⟶ (nerve C).op :=
  opFunctor.map (relativeNerveProjection F)

private abbrev φ (C : Type u) [SmallCategory C] := ordinaryOppositeAugmentation C

private abbrev q (F : C ⥤ SSet.{u}) := relativeNerveToCoherentUnstraightening F
private abbrev coneLegMate (F : C ⥤ SSet.{u}) :=
  coherentUnstraighteningHomEquiv (baseProjection F) (φ C)
    (inclusion (ordinaryOppositePresheaf F)) (apex (ordinaryOppositePresheaf F)) (q F)

set_option backward.isDefEq.respectTransparency false in
private theorem relativeEdgeCone_eq (x : Simplex F 1) :
    straighteningJoinedOrdinalSimplex (baseProjection F) (φ C) (relativeOppositeEdge x) ≫
      (coneLegMate F).val = relativeSimplexCoherentCone x := by
  let P := ordinaryOppositePresheaf F
  let y := coherentUnstraighteningNervePoint (D := asSCat P) (apex P)
  let b := (coherentRealizationAdjunction.homEquiv _ _) (φ C ≫ inclusion P)
  let σ := (simplicialOvercategoryHomEquiv y ((relativeNerve F).op)
    ((q F).left ≫ pullback.fst (simplicialOvercategoryProjection y) b)).val
  let a : (Δ[2] : SSet.{u}) ⟶ simplicialJoin (relativeNerve F).op Δ[0] :=
    (simplicialJoinStdIso 1 0).inv ≫ simplicialJoinBifunctor.map (relativeOppositeEdge x ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have hσ : a ≫ σ = SSet.yonedaEquiv.symm (relativeSimplexCoherentCone x) := by
    dsimp only [a, σ]
    rw [relativeNerveToCoherentUnstraightening_left_fst, Category.assoc,
      ← simplicialOvercategoryHomEquiv_naturality, relativeNerveCoherentSliceMap_generator,
      Iso.inv_hom_id_assoc]
  have gen := coherentRealizationAdjunction_generator ((coherentRealizationAdjunction.homEquiv _ _).symm σ) a
  rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_comp, hσ, Equiv.apply_symm_apply] at gen
  unfold straighteningJoinedOrdinalSimplex straighteningJoinedSimplex
  rw [Category.assoc, Category.assoc, coherentUnstraighteningHomEquiv_coneLeg]
  exact gen.symm

private theorem coneLabel (x : Simplex F 1) :
    straighteningEdgeLabel (baseProjection F) (φ C) (relativeOppositeEdge x) = op (x.base.obj 1) := by
  let J := straighteningJoinedSimplex (baseProjection F) (φ C) (relativeOppositeEdge x)
  let g := (coneLegMate F).val
  let label := straighteningEdgeLabel (baseProjection F) (φ C) (relativeOppositeEdge x)
  have ho : (straighteningJoinedOrdinalSimplex (baseProjection F) (φ C) (relativeOppositeEdge x) ≫ g).obj
      (pt.{u} (0 : Fin 2)) = old (ordinaryOppositePresheaf F) label := by
    change g.obj (J.obj (coherentTriangleVertex 0)) = _
    rw [straighteningJoinedEdge_obj_source]
    exact congrArg (fun k : OrdinaryOppositeBase C ⟶ asSCat (ordinaryOppositePresheaf F) ↦ k.obj label)
      (coneLegMate F).property.1
  rw [relativeEdgeCone_eq] at ho
  have h := (relativeSimplexCoherentCone_old_obj x (1 : Fin 2)).symm.trans ho
  exact (Option.some.inj h).symm

/-- The source label of the opposed relative edge is the opposite of its
original terminal indexing object. -/
theorem relativeNerveJoinedEdge_label (x : Simplex F 1) :
    straighteningEdgeLabel (ordinaryOppositeUnstraightening F).hom (ordinaryOppositeAugmentation C)
      (relativeOppositeEdge x ≫ (relativeNerveToCoherentUnstraightening F).left) = op (x.base.obj 1) := by
  exact (joinedEdgeLabel_of_mate (baseProjection F) (φ C) (ordinaryOppositePresheafDiagram F)
    (q F) (relativeOppositeEdge x)).trans (coneLabel x)

set_option backward.isDefEq.respectTransparency false in
private theorem homMap_transport_old {A B : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf B) (G : A ⟶ asSCat P) {a b : A} {i j : B}
    (h0 : G.obj a = old P i) (h1 : G.obj b = apex P) (h : i = j) :
    homMap G h0 h1 ≫ eqToHom (congrArg P.value h) =
      homMap G (h0.trans (congrArg (old P) h)) h1 := by
  subst j
  rw [eqToHom_refl, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem joinedEdge_mate_evaluation (x : Simplex F 1) :
    straighteningJoinedEdge (baseProjection F) (φ C) (relativeOppositeEdge x) ≫
      SimplicialPresheafDiagram.component
        (coherentStraighteningHomEquiv (φ C) (Over.mk (baseProjection F))
          (ordinaryOppositePresheafDiagram F) (q F))
        (straighteningEdgeLabel (baseProjection F) (φ C) (relativeOppositeEdge x)) ≫
      eqToHom (congrArg (ordinaryOppositePresheaf F).value (coneLabel x)) =
        opEdgeMap (x.value 1) := by
  let P := ordinaryOppositePresheaf F
  let E := coherentRealizationStdSimplexIso.inv.app ⦋2⦌
  let J := straighteningJoinedSimplex (baseProjection F) (φ C) (relativeOppositeEdge x)
  let G := (coneLegMate F).val
  let l := straighteningEdgeLabel (baseProjection F) (φ C) (relativeOppositeEdge x)
  let i := pt.{u} (0 : Fin 2)
  let j := tip.{u} 1
  have hJ0 := straighteningJoinedEdge_obj_source (baseProjection F) (φ C) (relativeOppositeEdge x)
  have hJ2 := straighteningJoinedEdge_obj_target (baseProjection F) (φ C) (relativeOppositeEdge x)
  have hG0 : G.obj ((coherentRelativeConeBase (baseProjection F) (φ C)).obj l) = old P l :=
    congrArg (fun k : OrdinaryOppositeBase C ⟶ asSCat P ↦ k.obj l) (coneLegMate F).property.1
  have hG2 : G.obj (coherentRelativeConeApex (baseProjection F) (φ C)) = apex P :=
    (coneLegMate F).property.2
  have hJE0 : (E ≫ J).obj i = (coherentRelativeConeBase (baseProjection F) (φ C)).obj l := hJ0
  have hJE2 : (E ≫ J).obj j = coherentRelativeConeApex (baseProjection F) (φ C) := hJ2
  have hComp : E.map i j ≫ homMap J hJ0 hJ2 = homMap (E ≫ J) hJE0 hJE2 := by
    have hE : E.map i j = homMap E rfl rfl := by simp [homMap]
    rw [hE]
    exact homMap_comp rfl rfl rfl hJ0 hJ2 hJE0 hJE2
  have hComp' : homMap (E ≫ J) hJE0 hJE2 ≫
      homMap G (hG0.trans (congrArg (old P) (coneLabel x))) hG2 =
        homMap (relativeSimplexCoherentCone x) (relativeSimplexCoherentCone_old_obj x (1 : Fin 2))
          (relativeSimplexCoherentCone_tip x) :=
    homMap_comp (relativeEdgeCone_eq x) hJE0 hJE2
      (hG0.trans (congrArg (old P) (coneLabel x))) hG2 _ _
  rw [straighteningJoinedEdge_eq, coherentStraighteningHomEquiv_mk_component]
  change (coherentTriangleHomEdge ≫ homMap J hJ0 hJ2) ≫ homMap G hG0 hG2 ≫ _ = _
  rw [Category.assoc, homMap_transport_old P G hG0 hG2 (coneLabel x)]
  rw [coherentTriangleHomEdge]
  change (pathTriangleEdge ≫ E.map i j) ≫ homMap J hJ0 hJ2 ≫ _ = _
  rw [Category.assoc, ← Category.assoc (E.map i j), hComp, hComp', relativeSimplexCoherentCone_mixed]
  exact pathTriangleEdge_evaluation x

set_option backward.isDefEq.respectTransparency false in
/-- The joined edge of the actual unstraightening comparison, at its original
source label in the opposed diagram, is exactly the opposite of the terminal
value edge of the relative simplex. -/
theorem relativeNerveJoinedEdge_eq (x : Simplex F 1) :
    coherentUnstraighteningJoinedEdge (ordinaryOppositeAugmentation C) (ordinaryOppositePresheafDiagram F)
        (relativeOppositeEdge x ≫ (relativeNerveToCoherentUnstraightening F).left) ≫
      eqToHom (congrArg (ordinaryOppositePresheaf F).value (relativeNerveJoinedEdge_label x)) =
    opEdgeMap (x.value 1) := by
  let h := joinedEdgeLabel_of_mate (baseProjection F) (φ C) (ordinaryOppositePresheafDiagram F)
    (q F) (relativeOppositeEdge x)
  have hc : eqToHom (congrArg (ordinaryOppositePresheaf F).value (relativeNerveJoinedEdge_label x)) =
      eqToHom (congrArg (ordinaryOppositePresheaf F).value h) ≫
        eqToHom (congrArg (ordinaryOppositePresheaf F).value (coneLabel x)) := by
    rw [eqToHom_trans]
  rw [hc, ← Category.assoc, joinedEdge_of_mate]
  exact joinedEdge_mate_evaluation x

end

end HigherToposTheory.RelativeNerve
