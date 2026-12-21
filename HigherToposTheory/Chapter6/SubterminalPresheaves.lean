module

public import HigherToposTheory.Chapter6.GrothendieckTopologies
public import HigherToposTheory.Chapter5.Presheaves
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter3.PointedSpacesClassifier

import HigherToposTheory.Chapter2.LowKanTruncation
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import all HigherToposTheory.Chapter5.PrintedYonedaLimits

/-!
# Subterminal presheaves and sieves

[HTT Lemma 6.2.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
identifies the equivalence classes of subterminal presheaves with the
sieves on their original indexing quasicategory.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace presheaves

local instance noncomputableDecidable (P : Prop) : Decidable P := Classical.propDecidable P

private theorem homotopyCategory_objEquiv_symm {C : SSet.{v}} (x : C _⦋0⦌) :
    HomotopyCategory.objEquiv.symm x = HomotopyCategory.mk x := rfl

private abbrev L := SSet.uliftFunctor.{u + 1, u}

private abbrev liftedVertex {C : SSet.{u}} (x : C _⦋0⦌) :
    (L.obj C.op) _⦋0⦌ := ULift.up (SSet.opObjEquiv.symm x)

/-- The actual Kan complex which is the value of a presheaf at a vertex. -/
def kanValue {C : SSet.{u}} (U : (presheaves C) _⦋0⦌) (x : C _⦋0⦌) : KanCat.{u} :=
  spaces.vertexEquiv ((vertexEquiv C U).app (op ⦋0⦌) (liftedVertex x))

abbrev emptySpace : KanCat.{u} :=
  KanCat.of ((SimplicialObject.const (Type u)).obj PEmpty)

/-- The genuine map from the empty Kan complex to the point. Its opposite
is the characteristic interval, with the supported value at the first
vertex. -/
private def subterminalInterval : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  SSet.yonedaEquiv.symm (spacesEdge (emptySpaceMap : emptySpace.obj ⟶ onePointSpace.obj)).edge
where
  emptySpaceMap : emptySpace.obj ⟶ onePointSpace.obj :=
    (Functor.isTerminalConst _ Types.isTerminalPUnit).from _

/-- The presheaf given by the original characteristic map, followed by the
opposite of the actual map from the empty Kan complex to the point. -/
def ofSieve {C : SSet.{u}} (S : InfinitySieve C) : (presheaves C) _⦋0⦌ :=
  (vertexEquiv C).symm
    (L.map (opFunctor.map (InfinitySieve.charMapEquiv C S)) ≫
      L.map (stdSimplex.opIso.{u} ⦋1⦌).hom ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom ≫
      subterminalInterval)

private def spaceEdgeMap {X Y : KanCat.{u}}
    (e : SSet.Edge (spaces.ofKan X) (spaces.ofKan Y)) : X.obj ⟶ Y.obj := by
  let r := (rightMappingSpaceIso (spaces.ofKan X) (spaces.ofKan Y)).inv ≫
    (spacesInternalHomToRightMapping_homotopyInverse X Y).choose
  let t := (r.app (op ⦋0⦌)
    ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _).symm e)).down
  exact CartesianMonoidalCategory.lift (𝟙 X.obj) (stdSimplex.isTerminalObj₀.from _) ≫
    uncurry (SSet.yonedaEquiv.symm t : (Δ[0] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj)

private def originalSpaceEdgeMap {x y : spaces.{u} _⦋0⦌} (e : SSet.Edge x y) :
    (spaces.vertexEquiv x).obj ⟶ (spaces.vertexEquiv y).obj :=
  spaceEdgeMap ⟨e.edge, e.src_eq.trans (spaces.ofKan_vertexEquiv x).symm,
    e.tgt_eq.trans (spaces.ofKan_vertexEquiv y).symm⟩

private abbrev nonemptySpaceObject (x : spaces.{u}.HomotopyCategory) : Prop :=
  Nonempty ((spaces.vertexEquiv (SSet.HomotopyCategory.objEquiv x)).obj _⦋0⦌)

private theorem spaceNonempty_of_hom {x y : spaces.{u}.HomotopyCategory} (f : x ⟶ y) :
    nonemptySpaceObject x → nonemptySpaceObject y := by
  induction f using SSet.HomotopyCategory.hom_rec with
  | homMk e => exact Nonempty.map ((originalSpaceEdgeMap e).app (op ⦋0⦌))
  | comp _ _ hf hg => exact hg.comp hf

private theorem spaceNonempty_of_edge {x y : spaces.{u} _⦋0⦌} (f : SSet.Edge x y) :
    Nonempty ((spaces.vertexEquiv x).obj _⦋0⦌) → Nonempty ((spaces.vertexEquiv y).obj _⦋0⦌) :=
  Nonempty.map ((originalSpaceEdgeMap f).app (op ⦋0⦌))

private def liftedOppositeEdge {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u + 1}) ⟶ L.obj C.op :=
  (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (opEdgeMap f)

private theorem liftedOppositeEdge_vertex {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C)
    (i : Fin 2) :
    (liftedOppositeEdge f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      liftedVertex (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.rev i))) := by
  fin_cases i <;> rfl

/-- The sieve consisting of the original objects at which the presheaf has
a nonempty value. -/
def supportSieve {C : SSet.{u}} (U : (presheaves C) _⦋0⦌) : InfinitySieve C where
  obj c := Nonempty ((kanValue U (SSet.HomotopyCategory.objEquiv c)).obj _⦋0⦌)
  closed := (InfinitySieve.closed_iff_edges _).2 (by
    intro f hf
    let m := liftedOppositeEdge f ≫ vertexEquiv C U
    let edge := SSet.yonedaEquiv m
    have h (i : Fin 2) :
        spaces.{u}.δ i edge = (vertexEquiv C U).app (op ⦋0⦌)
          (liftedVertex (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) := by
      fin_cases i
      · change spaces.{u}.δ 0 edge = _
        have he := edge_δ_zero m
        change spaces.{u}.δ 0 edge = _ at he
        rw [he]
        change (vertexEquiv C U).app (op ⦋0⦌)
          ((liftedOppositeEdge f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _
        rw [liftedOppositeEdge_vertex]
        rfl
      · change spaces.{u}.δ 1 edge = _
        have he := edge_δ_one m
        change spaces.{u}.δ 1 edge = _ at he
        rw [he]
        change (vertexEquiv C U).app (op ⦋0⦌)
          ((liftedOppositeEdge f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
        rw [liftedOppositeEdge_vertex]
        rfl
    let e : SSet.Edge (spaces.{u}.δ 1 edge) (spaces.{u}.δ 0 edge) := SSet.Edge.mk' edge
    have hh := spaceNonempty_of_edge e
    rw [h 0, h 1] at hh
    exact hh hf)

/-- The support tests nonemptiness at the original vertex. -/
theorem supportSieve_obj_mk {C : SSet.{u}} (U : (presheaves C) _⦋0⦌) (x : C _⦋0⦌) :
    (supportSieve U).obj (HomotopyCategory.mk x) ↔ Nonempty ((kanValue U x).obj _⦋0⦌) := by
  unfold supportSieve
  rfl

private theorem finiteLimits_spaces {K : SSet.{u + 1}} (hK : K.Finite) (p : K ⟶ spaces.{u}) :
    ∃ c, IsInfinityLimit p c := by
  let : K.Finite := hK
  let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  obtain ⟨q, hq, _, hL⟩ := exists_limitDiagram_spaces p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  apply (isInfinityLimit_iff_isLimitDiagram _ _).2
  simpa only [Equiv.apply_symm_apply] using hL

private theorem finiteColimits_opSpaces : IsKappaClosed spaces.{u}.op Cardinal.aleph0.{u + 1} :=
  ⟨quasicategory_op, Cardinal.isRegular_aleph0, fun {_} h p ↦
    (hasKappaSmallLimits_iff_op_hasKappaSmallColimits spaces.{u} Cardinal.aleph0.{u + 1}).1
      (fun {J} hJ ↦ finiteLimits_spaces ((isKappaSmall_aleph0_iff J).1 hJ)) h p⟩

private theorem finiteColimits_opFunctorSpace (S : SSet.{u + 1}) :
    IsKappaClosed ((ihom S).obj spaces.{u}).op Cardinal.aleph0.{u + 1} := by
  let D := spaces.{u}
  let I := functorOppositeIso S D
  let : D.op.Quasicategory := quasicategory_op
  let : ((ihom S).obj D).Quasicategory := functorSimplicialSet_quasicategory S D
  let : ((ihom S).obj D).op.Quasicategory := quasicategory_op
  refine ⟨quasicategory_op, Cardinal.isRegular_aleph0, ?_⟩
  intro K hK p
  obtain ⟨q, hq, hqC⟩ := exists_colimitDiagram_functorSimplicialSet (p ≫ I.hom)
    (fun s ↦ finiteColimits_opSpaces.exists_colimitDiagram hK ((p ≫ I.hom) ≫ evalAtVertex s D.op))
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q ≫ I.inv, by
    rw [← Category.assoc]
    change (simplicialRightConeDiagram.app K ≫ q) ≫ I.inv = p
    rw [hq, Category.assoc, I.hom_inv_id, Category.comp_id]⟩
  refine ⟨c, (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
  dsimp only [c]
  rw [Equiv.apply_symm_apply]
  exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso I.inv) q).2 hqC

private theorem finiteLimits_functorSpace (S : SSet.{u + 1}) {K : SSet.{u + 1}}
    (hK : K.Finite) (p : K ⟶ (ihom S).obj spaces.{u}) : ∃ c, IsInfinityLimit p c :=
  (hasKappaSmallLimits_iff_op_hasKappaSmallColimits _ Cardinal.aleph0.{u + 1}).2
    (fun _ h q ↦ (finiteColimits_opFunctorSpace S).exists_colimit h q)
    ((isKappaSmall_aleph0_iff K).2 hK) p

private theorem isLeftExact_value (S : SSet.{u + 1}) (s : S _⦋0⦌) :
    IsLeftExact (evalAtVertex s spaces.{u}) := by
  let D := spaces.{u}
  let I := functorOppositeIso S D
  let : D.op.Quasicategory := quasicategory_op
  let : ((ihom S).obj D).Quasicategory := functorSimplicialSet_quasicategory S D
  let : ((ihom S).obj D).op.Quasicategory := quasicategory_op
  apply (isKappaLeftExact_iff_op _ _).2
  apply (isRightExact_iff_preservesFiniteColimits (finiteColimits_opFunctorSpace S) _).2
  intro K hK q hq
  rw [← functorOppositeIso_evaluation, ← Category.assoc]
  have hI : IsColimitDiagram (q ≫ I.hom) :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso I.hom) q).2 hq
  exact (isColimitDiagram_functorSimplicialSet_iff _ (fun t ↦
    finiteColimits_opSpaces.exists_colimitDiagram ((isKappaSmall_aleph0_iff K).2 hK) _)).1 hI
    (opObjEquiv.symm s)

private theorem eval_presheaf {C : SSet.{u}} (U : (presheaves C) _⦋0⦌)
    (x : C _⦋0⦌) :
    (evalAtVertex (liftedVertex x) spaces.{u}).app (op ⦋0⦌) U =
      spaces.ofKan (kanValue U x) := by
  unfold kanValue
  rw [spaces.ofKan_vertexEquiv]
  let g := vertexEquiv C U
  have hU : U = functionSpaceVertexEquiv _ _ g := (Equiv.symm_apply_apply (vertexEquiv C) U).symm
  change (evalAtVertex (liftedVertex x) spaces.{u}).app (op ⦋0⦌) U =
    g.app (op ⦋0⦌) (liftedVertex x)
  rw [hU, ← Equiv.apply_symm_apply SSet.yonedaEquiv (functionSpaceVertexEquiv _ _ g),
    ← SSet.yonedaEquiv_comp, comp_evalAtVertex]
  have he : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ _ g)) =
      fst _ (Δ[0] : SSet.{u + 1}) ≫ g := by
    have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [hδ, Category.id_comp] using uncurry_functionSpaceDiagramPoint g Δ[0]
  rw [he, lift_fst_assoc, SSet.const_comp, SSet.yonedaEquiv_const]

private theorem isTruncatedValue_of_isTruncated {C : SSet.{u}}
    {U : (presheaves C) _⦋0⦌} (hU : IsTruncatedObject (-1) U) (x : C _⦋0⦌) :
    IsHomotopyTruncated (-1) (kanValue U x).obj := by
  let : (kanValue U x).obj.KanComplex := (kanValue U x).property
  apply (isTruncatedObject_spaces_iff _ _).1
  rw [← eval_presheaf]
  exact (isLeftExact_value _ (liftedVertex x)).isTruncatedObject_map
    (fun _ h p ↦ finiteLimits_functorSpace _ h p) (-1) hU

private theorem subterminalInterval_vertex (i : Fin 2) :
    subterminalInterval.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      spaces.ofKan (if i = 0 then emptySpace else onePointSpace) := by
  let e := spacesEdge subterminalInterval.emptySpaceMap
  fin_cases i
  · change edgeVertex subterminalInterval 0 = spaces.ofKan emptySpace
    rw [← edge_δ_one, subterminalInterval, Equiv.apply_symm_apply]
    exact e.src_eq
  · change edgeVertex subterminalInterval 1 = spaces.ofKan onePointSpace
    rw [← edge_δ_zero, subterminalInterval, Equiv.apply_symm_apply]
    exact e.tgt_eq

private theorem liftOppositeInterval_vertex (i : Fin 2) :
    (L.map (stdSimplex.opIso.{u} ⦋1⦌).hom ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom).app
      (op ⦋0⦌) (liftedVertex (stdSimplex.obj₀Equiv.symm i)) =
        stdSimplex.obj₀Equiv.symm (Fin.rev i) := by
  fin_cases i <;> rfl

/-- The characteristic presheaf has the point exactly on the sieve and the
empty Kan complex at each remaining vertex. -/
theorem kanValue_ofSieve {C : SSet.{u}} (S : InfinitySieve C) (x : C _⦋0⦌) :
    kanValue (ofSieve S) x =
      if S.obj (HomotopyCategory.mk x) then onePointSpace else emptySpace := by
  classical
  let χ := InfinitySieve.charMapEquiv C S
  let i := stdSimplex.obj₀Equiv (χ.app (op ⦋0⦌) x)
  have hi : i = 0 ↔ S.obj (HomotopyCategory.mk x) := by
    change ((InfinitySieve.charMapEquiv C).symm χ).obj (HomotopyCategory.mk x) ↔ _
    rw [Equiv.symm_apply_apply]
  have hv : χ.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm i := (Equiv.symm_apply_apply _ _).symm
  unfold kanValue ofSieve
  rw [Equiv.apply_symm_apply]
  change spaces.vertexEquiv (subterminalInterval.app (op ⦋0⦌)
    ((L.map (stdSimplex.opIso.{u} ⦋1⦌).hom ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom).app
      (op ⦋0⦌) (liftedVertex (χ.app (op ⦋0⦌) x)))) = _
  rw [hv, liftOppositeInterval_vertex, subterminalInterval_vertex, spaces.vertexEquiv_ofKan, ← hi]
  have hRev (j : Fin 2) :
      (if j.rev = 0 then emptySpace.{u} else onePointSpace) =
        @ite KanCat (j = 0) (noncomputableDecidable _) onePointSpace emptySpace := by
    fin_cases j
    · change (if (0 : Fin 2).rev = 0 then _ else _) =
        @ite KanCat ((0 : Fin 2) = 0) (noncomputableDecidable _) _ _
      rw [ite_eq_right (by decide : (0 : Fin 2).rev ≠ 0),
        ite_eq_left (rfl : (0 : Fin 2) = 0)]
    · change (if (1 : Fin 2).rev = 0 then _ else _) =
        @ite KanCat ((1 : Fin 2) = 0) (noncomputableDecidable _) _ _
      rw [ite_eq_left (by decide : (1 : Fin 2).rev = 0),
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  exact hRev i

/-- The support of the presheaf constructed from a sieve is the given sieve. -/
theorem supportSieve_ofSieve {C : SSet.{u}} (S : InfinitySieve C) :
    supportSieve (ofSieve S) = S := by
  classical
  ext c
  obtain ⟨x, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective c
  rw [homotopyCategory_objEquiv_symm]
  change Nonempty ((kanValue (ofSieve S) x).obj _⦋0⦌) ↔ S.obj (HomotopyCategory.mk x)
  rw [kanValue_ofSieve]
  by_cases hx : S.obj (HomotopyCategory.mk x)
  · rw [ite_eq_left hx]
    exact ⟨fun _ ↦ hx, fun _ ↦ ⟨PUnit.unit⟩⟩
  · rw [ite_eq_right hx]
    exact ⟨fun h ↦ h.elim PEmpty.elim, fun h ↦ (hx h).elim⟩

private noncomputable def edgeToFinal {D : SSet.{v}} {z : D _⦋0⦌} (hz : IsFinal D z)
    (x : D _⦋0⦌) : SSet.Edge x z := by
  classical
  let e := (hz.exists_hom x).choose
  exact ⟨e, (hz.exists_hom x).choose_spec.1, (hz.exists_hom x).choose_spec.2⟩

private theorem selfPullbackCone_map {D E : SSet.{v}} {x y : D _⦋0⦌}
    (f : SSet.Edge x y) (F : D ⟶ E) :
    selfPullbackCone f ≫ F = selfPullbackCone (f.map F) := by
  apply isPushout_cospanCone.hom_ext
  · unfold selfPullbackCone
    rw [← Category.assoc, isPushout_cospanCone.inl_desc, isPushout_cospanCone.inl_desc,
      Category.assoc, SSet.yonedaEquiv_symm_comp]
    rfl
  · unfold selfPullbackCone
    rw [← Category.assoc, isPushout_cospanCone.inr_desc, isPushout_cospanCone.inr_desc,
      Category.assoc, SSet.yonedaEquiv_symm_comp]
    rfl

private theorem selfPullbackCone_limit_iff {D : SSet.{v}} [D.Quasicategory] {x y : D _⦋0⦌}
    (f : SSet.Edge x y) (hLim : ∃ c, IsInfinityLimit (cospanDiag f) c) :
    IsLimitDiagram (selfPullbackCone f) ↔ IsTruncatedMorphism (-1) f := by
  let p := cospanDiag f
  let z := selfPullbackVertex f
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory _
  have hz : IsInfinityLimit p z ↔ IsLimitDiagram (selfPullbackCone f) := by
    rw [isInfinityLimit_iff_isLimitDiagram p z]
    change IsLimitDiagram ((simplicialOvercategoryVertexEquiv p)
      ((simplicialOvercategoryVertexEquiv p).symm _)).val ↔ _
    rw [Equiv.apply_symm_apply]
  rw [← hz]
  constructor
  · intro h
    have hid : IsTruncatedMorphism (-2) ((SSet.Edge.id z).map
        (simplicialOvercategoryProjection p)) := by
      apply (isTruncatedMorphism_neg_two_iff_isIso _).2
      simp
      infer_instance
    exact (isTruncatedMorphism_iff_diagonal (by decide : (-1 : ℤ) ≤ -1)
      f h (SSet.Edge.id z)).2 hid
  · intro hf
    obtain ⟨v, hv⟩ := hLim
    let e := edgeToFinal hv z
    have he : IsTruncatedMorphism (-2) e :=
      ((isRightFibration_simplicialOvercategoryProjection p).isTruncatedMorphism_map_iff (-2) e).2
        ((isTruncatedMorphism_iff_diagonal (by decide : (-1 : ℤ) ≤ -1) f hv e).1 hf)
    let : IsIso (HomotopyCategory.homMk e) := (isTruncatedMorphism_neg_two_iff_isIso _).1 he
    exact (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedObject_iff_of_iso (asIso (HomotopyCategory.homMk e)) _).2
        ((isTruncatedObject_neg_two_iff_isFinal _).2 hv))

/-- A presheaf whose values are subterminal is subterminal in the literal
presheaf quasicategory. The diagonal cone of its arrow to a final object
is a pullback because the same cone is a pullback at every value. -/
theorem isTruncatedObject_of_subterminalValues {C : SSet.{u}} (U : (presheaves C) _⦋0⦌)
    (hU : ∀ x, IsHomotopyTruncated (-1) (kanValue U x).obj) : IsTruncatedObject (-1) U := by
  let P := presheaves C
  let I : SSet.{u + 1} := ↑(⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex)
  let p : I ⟶ P := SSet.Subcomplex.isInitialBot.to P
  obtain ⟨a, ha⟩ := finiteLimits_functorSpace (L.obj C.op) finite_bot_subcomplex p
  have hIso := isIso_simplicialOvercategoryProjection_of_isInitial SSet.Subcomplex.isInitialBot p
  let T := (simplicialOvercategoryProjection p).app (op ⦋0⦌) a
  have hT : IsFinal P T := ha.map_iso (asIso (simplicialOvercategoryProjection p))
  let f := edgeToFinal hT U
  have hTr (s : (L.obj C.op) _⦋0⦌) :
      IsTruncatedMorphism (-1) (f.map (evalAtVertex s spaces.{u})) := by
    let x : C _⦋0⦌ := opObjEquiv s.down
    have hs : s = liftedVertex x := ULift.ext (Equiv.symm_apply_apply _ _).symm
    let F := evalAtVertex s spaces.{u}
    have hFT := (isLeftExact_value _ s).isFinal_image hT
    have hFU : IsTruncatedObject (-1) (F.app (op ⦋0⦌) U) := by
      change IsTruncatedObject (-1) ((evalAtVertex s spaces.{u}).app (op ⦋0⦌) U)
      rw [hs, eval_presheaf]
      let : (kanValue U x).obj.KanComplex := (kanValue U x).property
      change IsTruncatedObject (-1) (spaces.ofKan (KanCat.of (kanValue U x).obj))
      exact (isTruncatedObject_spaces_iff _ _).2 (hU x)
    exact (isTruncatedObject_source_iff_isTruncatedMorphism
      (isTruncatedObject_of_isFinal _ hFT) (f.map F)).1 hFU
  have hSelf : IsLimitDiagram (selfPullbackCone f) := by
    apply limitDiagram_of_pointwise
    intro s
    rw [selfPullbackCone_map]
    exact (selfPullbackCone_limit_iff _ (finiteLimits_spaces finite_horn₂₂ _)).2 (hTr s)
  exact (isTruncatedObject_source_iff_isTruncatedMorphism
    (isTruncatedObject_of_isFinal _ hT) f).2
    ((selfPullbackCone_limit_iff f (finiteLimits_functorSpace _ finite_horn₂₂ _)).1 hSelf)

private theorem kanValue_ofSieve_truncated {C : SSet.{u}} (S : InfinitySieve C) (x : C _⦋0⦌) :
    IsHomotopyTruncated (-1) (kanValue (ofSieve S) x).obj := by
  classical
  rw [kanValue_ofSieve]
  by_cases hx : S.obj (HomotopyCategory.mk x)
  · rw [ite_eq_left hx]
    exact (isTruncatedObject_spaces_iff (-1) _).1
      (((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_onePointSpace.{u})).mono (by decide))
  · rw [ite_eq_right hx]
    let : IsEmpty (emptySpace.{u}.obj _⦋0⦌) := inferInstanceAs (IsEmpty PEmpty)
    exact isHomotopyTruncated_of_isEmpty (by decide)

theorem ofSieve_isTruncatedObject {C : SSet.{u}} (S : InfinitySieve C) :
    IsTruncatedObject (-1) (ofSieve S) :=
  isTruncatedObject_of_subterminalValues _ (kanValue_ofSieve_truncated S)

private abbrev subterminalSpaces := truncatedObjects (-1) spaces.{u}

private abbrev subterminalInclusion : (subterminalSpaces.{u} : SSet.{u + 1}) ⟶ spaces.{u} :=
  subterminalSpaces.ι

private def emptySieve : InfinitySieve spaces.{u} where
  obj z := ¬ nonemptySpaceObject z
  closed {_ _} f hf hx := hf (spaceNonempty_of_hom f hx)

private abbrev subterminalClassifier :
    (subterminalSpaces.{u} : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) :=
  subterminalInclusion ≫ InfinitySieve.charMapEquiv _ emptySieve

private theorem char_vertex_zero {D : SSet.{v}} (S : InfinitySieve D) (x : D _⦋0⦌) :
    stdSimplex.obj₀Equiv ((InfinitySieve.charMapEquiv D S).app (op ⦋0⦌) x) = 0 ↔
      S.obj (HomotopyCategory.mk x) := by
  change ((InfinitySieve.charMapEquiv D).symm ((InfinitySieve.charMapEquiv D) S)).obj
    (HomotopyCategory.mk x) ↔ _
  rw [Equiv.symm_apply_apply]

private theorem subterminalClassifier_zero (x : (subterminalSpaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    stdSimplex.obj₀Equiv (subterminalClassifier.app (op ⦋0⦌) x) = 0 ↔
      ¬ Nonempty ((spaces.vertexEquiv (subterminalInclusion.app (op ⦋0⦌) x)).obj _⦋0⦌) :=
  char_vertex_zero emptySieve _

private theorem subterminal_vertex (x : (subterminalSpaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsTruncatedObject (-1) (subterminalInclusion.app (op ⦋0⦌) x) :=
  (mem_fullSubcategory_obj_zero (truncatedObjectProperty (-1) spaces.{u}) _).1 x.property

private def liftSubterminalVertex (x : spaces.{u} _⦋0⦌) (h : IsTruncatedObject (-1) x) :
    (subterminalSpaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨x, (mem_fullSubcategory_obj_zero (truncatedObjectProperty (-1) spaces.{u}) x).2 h⟩

private theorem onePoint_truncated : IsTruncatedObject (-1) (spaces.ofKan onePointSpace.{u}) :=
  ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace).mono (by decide)

private theorem empty_truncated : IsTruncatedObject (-1) (spaces.ofKan emptySpace.{u}) := by
  let : IsEmpty (emptySpace.{u}.obj _⦋0⦌) := inferInstanceAs (IsEmpty PEmpty)
  exact (isTruncatedObject_spaces_iff _ _).2 (isHomotopyTruncated_of_isEmpty (by decide))

private theorem subterminalClassifier_surjective :
    Function.Surjective (subterminalClassifier.{u}.app (op ⦋0⦌)) := by
  intro v
  let i := stdSimplex.obj₀Equiv v
  by_cases hi : i = 0
  · let x := liftSubterminalVertex _ (empty_truncated.{u})
    refine ⟨x, stdSimplex.obj₀Equiv.injective ?_⟩
    change _ = i
    rw [hi, subterminalClassifier_zero]
    change ¬ Nonempty ((spaces.vertexEquiv (spaces.ofKan emptySpace.{u})).obj _⦋0⦌)
    rw [spaces.vertexEquiv_ofKan]
    exact fun h ↦ h.elim PEmpty.elim
  · let x := liftSubterminalVertex _ (onePoint_truncated.{u})
    refine ⟨x, stdSimplex.obj₀Equiv.injective ?_⟩
    change _ = i
    have hx : stdSimplex.obj₀Equiv (subterminalClassifier.app (op ⦋0⦌) x) ≠ 0 := by
      intro hx
      have h := (subterminalClassifier_zero x).1 hx
      apply h
      change Nonempty ((spaces.vertexEquiv (spaces.ofKan onePointSpace.{u})).obj _⦋0⦌)
      rw [spaces.vertexEquiv_ofKan]
      exact ⟨PUnit.unit⟩
    exact Fin.eq_of_val_eq (by omega)

private theorem subterminal_edge_exists
    {x y : (subterminalSpaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hxy : stdSimplex.obj₀Equiv (subterminalClassifier.app (op ⦋0⦌) x) ≤
      stdSimplex.obj₀Equiv (subterminalClassifier.app (op ⦋0⦌) y)) :
    Nonempty (SSet.Edge x y) := by
  classical
  let a := subterminalInclusion.app (op ⦋0⦌) x
  let b := subterminalInclusion.app (op ⦋0⦌) y
  let A := spaces.vertexEquiv a
  let B := spaces.vertexEquiv b
  let : A.obj.KanComplex := A.property
  let : B.obj.KanComplex := B.property
  have hMap : Nonempty (A.obj ⟶ B.obj) := by
    by_cases hy : Nonempty (B.obj _⦋0⦌)
    · obtain ⟨v⟩ := hy
      exact ⟨SSet.const v⟩
    · have h₁ := (subterminalClassifier_zero y).2 hy
      have h₀ := Fin.le_zero_iff.mp (h₁ ▸ hxy)
      have ha := (subterminalClassifier_zero x).1 h₀
      obtain ⟨hI⟩ := nonempty_isInitial_iff_isEmpty.2 (not_nonempty_iff.mp ha)
      exact ⟨hI.to _⟩
  obtain ⟨k⟩ := hMap
  let g := spacesEdge k
  let e : SSet.Edge a b := ⟨g.edge, g.src_eq.trans (spaces.ofKan_vertexEquiv a),
    g.tgt_eq.trans (spaces.ofKan_vertexEquiv b)⟩
  let p := SSet.yonedaEquiv.symm e.edge
  let pT : (Δ[1] : SSet.{u + 1}) ⟶ subterminalSpaces.{u} :=
    Subcomplex.lift p (range_le_fullSubcategory_of_vertices _ p (by
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · have h : p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
        change edgeVertex p 0 = a
        rw [← edge_δ_one p, Equiv.apply_symm_apply, e.src_eq]
      change IsTruncatedObject (-1) (p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      rw [h]
      exact subterminal_vertex x
    · have h : p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
        change edgeVertex p 1 = b
        rw [← edge_δ_zero p, Equiv.apply_symm_apply, e.tgt_eq]
      change IsTruncatedObject (-1) (p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
      rw [h]
      exact subterminal_vertex y))
  refine ⟨⟨SSet.yonedaEquiv pT, ?_, ?_⟩⟩
  · change subterminalSpaces.{u}.toSSet.δ 1 (SSet.yonedaEquiv pT) = x
    rw [edge_δ_one]
    apply Subtype.ext
    change subterminalInclusion.app (op ⦋0⦌) (edgeVertex pT 0) = a
    change edgeVertex (pT ≫ subterminalInclusion) 0 = a
    rw [Subcomplex.lift_ι, ← edge_δ_one, Equiv.apply_symm_apply, e.src_eq]
  · change subterminalSpaces.{u}.toSSet.δ 0 (SSet.yonedaEquiv pT) = y
    rw [edge_δ_zero]
    apply Subtype.ext
    change subterminalInclusion.app (op ⦋0⦌) (edgeVertex pT 1) = b
    change edgeVertex (pT ≫ subterminalInclusion) 1 = b
    rw [Subcomplex.lift_ι, ← edge_δ_zero, Equiv.apply_symm_apply, e.tgt_eq]

private theorem truncatedSpaces_mapping (x y : (subterminalSpaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsHomotopyTruncated (-1) (rightMappingSpace x y) := by
  have H := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    subterminalInclusion).1
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty (-1) spaces.{u})) x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (subterminalInclusion.app (op ⦋0⦌) x)
    (subterminalInclusion.app (op ⦋0⦌) y)).KanComplex := rightMappingSpace_kanComplex _ _
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence H (-1)).2
    (subterminal_vertex y _)

private theorem interval_mapping_subsingleton (x y : (Δ[1] : SSet.{v}) _⦋0⦌)
    (n : ℕ) : Subsingleton ((rightMappingSpace x y) _⦋n⦌) := by
  let i := stdSimplex.isoNerve.{v} 1
  let f := rightMappingSpaceMap i.hom x y
  let : IsIso f := isIso_rightMappingSpaceMap_of_iso i x y
  let e := nerveRightMappingSpaceEquiv (i.hom.app (op ⦋0⦌) x) (i.hom.app (op ⦋0⦌) y) n
  let : Subsingleton ((rightMappingSpace (i.hom.app (op ⦋0⦌) x)
      (i.hom.app (op ⦋0⦌) y)) _⦋n⦌) := e.injective.subsingleton
  exact (ConcreteCategory.bijective_of_isIso (f.app (op ⦋n⦌))).1.subsingleton

private theorem interval_edge_order {x y : (Δ[1] : SSet.{v}) _⦋0⦌} (e : SSet.Edge x y) :
    stdSimplex.obj₀Equiv x ≤ stdSimplex.obj₀Equiv y := by
  have h₀ : e.edge.down.toOrderHom 0 = stdSimplex.obj₀Equiv x :=
    congrArg stdSimplex.obj₀Equiv e.src_eq
  have h₁ : e.edge.down.toOrderHom 1 = stdSimplex.obj₀Equiv y :=
    congrArg stdSimplex.obj₀Equiv e.tgt_eq
  exact h₀ ▸ h₁ ▸ e.edge.down.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)

private theorem classifier_mapping (x y : (subterminalSpaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap subterminalClassifier x y) := by
  let x' := subterminalClassifier.app (op ⦋0⦌) x
  let y' := subterminalClassifier.app (op ⦋0⦌) y
  let A := rightMappingSpace x y
  let B := rightMappingSpace x' y'
  let f : A ⟶ B := rightMappingSpaceMap subterminalClassifier x y
  let : (Δ[1] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 1
  let : A.KanComplex := rightMappingSpace_kanComplex _ _
  let : B.KanComplex := rightMappingSpace_kanComplex _ _
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  by_cases hB : Nonempty (B _⦋0⦌)
  · obtain ⟨b⟩ := hB
    let e : SSet.Edge x' y' := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _
      ((rightMappingSpaceIso x' y').hom.app (op ⦋0⦌) b)
    obtain ⟨a⟩ := subterminal_edge_exists (interval_edge_order e)
    have hA : Nonempty (A _⦋0⦌) :=
      ⟨(rightMappingSpaceIso x y).inv.app (op ⦋0⦌)
        ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _).symm a)⟩
    have hAc : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from A) := by
      rcases (isHomotopyTruncated_neg_one_iff.1 (truncatedSpaces_mapping x y)) with h | h
      · exact ((nonempty_isInitial_iff_isEmpty.1 h).false (Classical.choice hA)).elim
      · exact h
    let hBt : IsTerminal B := IsTerminal.ofUniqueHom (fun _ ↦ SSet.const b) (fun _ g ↦ by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro z
      let : Subsingleton (B.obj d) := interval_mapping_subsingleton x' y' d.unop.len
      exact Subsingleton.elim _ _)
    have hBc : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from B) :=
      hasSimplicialHomotopyInverse_of_isIso (hBt.uniqueUpToIso stdSimplex.isTerminalObj₀).hom
    apply hasSimplicialHomotopyInverse_of_comp_right (f := f) hBc
    rw [stdSimplex.isTerminalObj₀.hom_ext
      (f ≫ stdSimplex.isTerminalObj₀.from B) (stdSimplex.isTerminalObj₀.from A)]
    exact hAc
  · have hA : IsEmpty (A _⦋0⦌) := ⟨fun a ↦ hB ⟨f.app (op ⦋0⦌) a⟩⟩
    obtain ⟨iA⟩ := nonempty_isInitial_iff_isEmpty.2 hA
    obtain ⟨iB⟩ := nonempty_isInitial_iff_isEmpty.2 (not_nonempty_iff.mp hB)
    have h : f = (iA.uniqueUpToIso iB).hom := iA.hom_ext _ _
    change HasSimplicialHomotopyInverse f
    rw [h]
    exact hasSimplicialHomotopyInverse_of_isIso _

private theorem classifier_categoricalEquivalence :
    SimplicialMap.IsCategoricalEquivalence subterminalClassifier.{u} := by
  let : (Δ[1] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 1
  have hf : SimplicialMap.IsFullyFaithful subterminalClassifier.{u} :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
      classifier_mapping
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  apply (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).2
  refine ⟨⟨fun y ↦ ?_⟩,
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1 hf⟩
  obtain ⟨x, hx⟩ := subterminalClassifier_surjective (HomotopyCategory.objEquiv y)
  exact ⟨HomotopyCategory.mk x, ⟨eqToIso (HomotopyCategory.objEquiv.injective hx)⟩⟩

private theorem subterminalValues_at_liftedVertex {C : SSet.{u}}
    {U : (presheaves C) _⦋0⦌} (hU : IsTruncatedObject (-1) U) (v : (L.obj C.op) _⦋0⦌) :
    IsTruncatedObject (-1) ((vertexEquiv C U).app (op ⦋0⦌) v) := by
  let x : C _⦋0⦌ := opObjEquiv v.down
  have hv : v = liftedVertex x := ULift.ext (Equiv.symm_apply_apply _ _).symm
  rw [hv]
  have h : spaces.ofKan (kanValue U x) = (vertexEquiv C U).app (op ⦋0⦌) (liftedVertex x) :=
    spaces.ofKan_vertexEquiv _
  rw [← h]
  let : (kanValue U x).obj.KanComplex := (kanValue U x).property
  change IsTruncatedObject (-1) (spaces.ofKan (KanCat.of (kanValue U x).obj))
  exact (isTruncatedObject_spaces_iff _ _).2 (isTruncatedValue_of_isTruncated hU x)

private def liftSubterminalPresheaf {C : SSet.{u}} {U : (presheaves C) _⦋0⦌}
    (hU : IsTruncatedObject (-1) U) : L.obj C.op ⟶ subterminalSpaces.{u} :=
  Subcomplex.lift (vertexEquiv C U) (range_le_fullSubcategory_of_vertices _
    (vertexEquiv C U) (subterminalValues_at_liftedVertex hU))

private theorem liftSubterminalPresheaf_inclusion {C : SSet.{u}} {U : (presheaves C) _⦋0⦌}
    (hU : IsTruncatedObject (-1) U) :
    liftSubterminalPresheaf hU ≫ subterminalInclusion = vertexEquiv C U := Subcomplex.lift_ι _ _

private theorem liftSubterminalPresheaf_zero {C : SSet.{u}} {U : (presheaves C) _⦋0⦌}
    (hU : IsTruncatedObject (-1) U) (x : C _⦋0⦌) :
    stdSimplex.obj₀Equiv
      ((liftSubterminalPresheaf hU ≫ subterminalClassifier).app (op ⦋0⦌) (liftedVertex x)) = 0 ↔
      ¬ (supportSieve U).obj (HomotopyCategory.mk x) :=
  subterminalClassifier_zero _

private theorem maps_to_interval_eq_of_vertex_zero {K : SSet.{v}} {f g : K ⟶ (Δ[1] : SSet.{v})}
    (h : ∀ x : K _⦋0⦌, stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) x) = 0 ↔
      stdSimplex.obj₀Equiv (g.app (op ⦋0⦌) x) = 0) : f = g := by
  apply (InfinitySieve.charMapEquiv K).symm.injective
  apply InfinitySieve.ext
  intro c
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
  exact h x

private theorem areHomotopic_of_classifier_eq {K : SSet.{u + 1}}
    {f g : K ⟶ subterminalSpaces.{u}} (h : f ≫ subterminalClassifier = g ≫ subterminalClassifier) :
    AreHomotopic f g := by
  let : (Δ[1] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 1
  let F := SSet.mapHomotopyCategory ((ihom K).map subterminalClassifier)
  have hm : ∀ T : SSet.{u + 1},
      SimplicialMap.IsCategoricalEquivalence ((ihom T).map subterminalClassifier) :=
    ((categoricalEquivalence_functorSpaces_tfae subterminalClassifier).out 1 2).1
      classifier_categoricalEquivalence
  let : F.IsEquivalence := (hm K).isEquivalence_mapHomotopyCategory
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  refine ⟨F.preimageIso (eqToIso ?_)⟩
  change HomotopyCategory.mk (((ihom K).map subterminalClassifier).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ f)) =
    HomotopyCategory.mk (((ihom K).map subterminalClassifier).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ g))
  rw [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post, h]

private theorem iso_of_supportSieve_eq {C : SSet.{u}} {U V : (presheaves C) _⦋0⦌}
    (hU : IsTruncatedObject (-1) U) (hV : IsTruncatedObject (-1) V)
    (h : supportSieve U = supportSieve V) :
    Nonempty (HomotopyCategory.mk U ≅ HomotopyCategory.mk V) := by
  have he : liftSubterminalPresheaf hU ≫ subterminalClassifier =
      liftSubterminalPresheaf hV ≫ subterminalClassifier := by
    apply maps_to_interval_eq_of_vertex_zero
    intro v
    let x : C _⦋0⦌ := opObjEquiv v.down
    have hv : v = liftedVertex x := ULift.ext (Equiv.symm_apply_apply _ _).symm
    rw [hv, liftSubterminalPresheaf_zero, liftSubterminalPresheaf_zero, h]
  have hUV := (areHomotopic_of_classifier_eq he).comp_right subterminalInclusion
  rw [liftSubterminalPresheaf_inclusion, liftSubterminalPresheaf_inclusion] at hUV
  change Nonempty (HomotopyCategory.mk ((vertexEquiv C).symm ((vertexEquiv C) U)) ≅
    HomotopyCategory.mk ((vertexEquiv C).symm ((vertexEquiv C) V))) at hUV
  simpa only [Equiv.symm_apply_apply] using hUV

private theorem supportSieve_eq_of_iso {C : SSet.{u}} {U V : (presheaves C) _⦋0⦌}
    (e : HomotopyCategory.mk U ≅ HomotopyCategory.mk V) : supportSieve U = supportSieve V := by
  apply InfinitySieve.ext
  intro c
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
  change Nonempty ((kanValue U x).obj _⦋0⦌) ↔ Nonempty ((kanValue V x).obj _⦋0⦌)
  let E := evalAtVertex (liftedVertex x) spaces.{u}
  let i := (SSet.mapHomotopyCategory E).mapIso e
  change HomotopyCategory.mk (E.app (op ⦋0⦌) U) ≅
    HomotopyCategory.mk (E.app (op ⦋0⦌) V) at i
  have hi : (HomotopyCategory.mk (spaces.ofKan (kanValue U x))) ≅
      (HomotopyCategory.mk (spaces.ofKan (kanValue V x))) := by
    dsimp only [E] at i
    rwa [eval_presheaf, eval_presheaf] at i
  have h₁ := spaceNonempty_of_hom hi.hom
  have h₂ := spaceNonempty_of_hom hi.inv
  change Nonempty ((spaces.vertexEquiv (spaces.ofKan (kanValue U x))).obj _⦋0⦌) →
    Nonempty ((spaces.vertexEquiv (spaces.ofKan (kanValue V x))).obj _⦋0⦌) at h₁
  change Nonempty ((spaces.vertexEquiv (spaces.ofKan (kanValue V x))).obj _⦋0⦌) →
    Nonempty ((spaces.vertexEquiv (spaces.ofKan (kanValue U x))).obj _⦋0⦌) at h₂
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Subterminal presheaves identified by equivalences in the original
presheaf quasicategory. -/
def subterminalPresheafSetoid (C : SSet.{u}) :
    Setoid {U : (presheaves C) _⦋0⦌ // IsTruncatedObject (-1) U} where
  r U V := Nonempty (HomotopyCategory.mk U.val ≅ HomotopyCategory.mk V.val)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ ↦ ⟨e ≪≫ f⟩⟩

/-- The set of equivalence classes of subterminal objects of the literal
presheaf quasicategory. -/
abbrev SubterminalPresheafClasses (C : SSet.{u}) := Quotient (subterminalPresheafSetoid C)

/-- The original equivalence class of a subterminal presheaf. -/
def subterminalPresheafClass {C : SSet.{u}} (U : (presheaves C) _⦋0⦌)
    (hU : IsTruncatedObject (-1) U) : SubterminalPresheafClasses C :=
  Quotient.mk _ ⟨U, hU⟩

/-- HTT Lemma 6.2.2.4. The support of a subterminal presheaf gives a
bijection from its equivalence class to a sieve on the original small
quasicategory. The inverse is the characteristic presheaf. -/
def subterminalPresheafClassesEquivSieve (C : SSet.{u}) [C.Quasicategory] :
    SubterminalPresheafClasses C ≃ InfinitySieve C where
  toFun := Quotient.lift (fun U ↦ supportSieve U.val)
    (fun _ _ h ↦ h.elim supportSieve_eq_of_iso)
  invFun S := subterminalPresheafClass (ofSieve S) (ofSieve_isTruncatedObject S)
  left_inv q := Quotient.inductionOn q fun U ↦ Quotient.sound
    (iso_of_supportSieve_eq (ofSieve_isTruncatedObject (supportSieve U.val)) U.property
      (supportSieve_ofSieve _))
  right_inv := supportSieve_ofSieve

theorem subterminalPresheafClassesEquivSieve_apply {C : SSet.{u}} [C.Quasicategory]
    (U : (presheaves C) _⦋0⦌) (hU : IsTruncatedObject (-1) U) :
    subterminalPresheafClassesEquivSieve C (subterminalPresheafClass U hU) = supportSieve U := by
  unfold subterminalPresheafClassesEquivSieve subterminalPresheafClass
  rfl

theorem subterminalPresheafClassesEquivSieve_symm_apply {C : SSet.{u}} [C.Quasicategory]
    (S : InfinitySieve C) : (subterminalPresheafClassesEquivSieve C).symm S =
      subterminalPresheafClass (ofSieve S) (ofSieve_isTruncatedObject S) := by
  unfold subterminalPresheafClassesEquivSieve
  rfl

end presheaves

end

end HigherToposTheory
