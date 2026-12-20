module

public import HigherToposTheory.Chapter3.RelativeNerveCocartesian
public import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

import all HigherToposTheory.Chapter3.RelativeNerve
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.FibrationDuality
import all LeanFormalizations.Quasicategories.LastOuterHornFilling

/-!
# Fibrations of relative nerves

[HTT Lemma 3.2.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=216),
April 2017, printed pp. 198–199. The map is induced by the original natural
transformation over the nerve of the original indexing category.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve

variable {C : Type u} [SmallCategory C] {F G : C ⥤ SSet.{u}}

private theorem terminalEvaluation_naturality (η : F ⟶ G) {t : C} (ht : IsTerminal t) :
    relativeNerveMap η ≫ terminalEvaluation G ht = terminalEvaluation F ht ≫ η.app t := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  change SSet.yonedaEquiv
      ((x.value (Fin.last d.unop.len) ≫ η.app _) ≫ G.map (ht.from _)) =
    (η.app t).app d (SSet.yonedaEquiv (x.terminalValue ht))
  rw [Category.assoc, ← η.naturality, ← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

private theorem eq_of_previousFace_and_terminalEvaluation {n : ℕ} {t : C} (ht : IsTerminal t)
    {x y : (Δ[n+1] : SSet.{u}) ⟶ relativeNerve F}
    (hb : x ≫ relativeNerveProjection F = y ≫ relativeNerveProjection F)
    (hp : SSet.stdSimplex.map (previousFace n) ≫ x = SSet.stdSimplex.map (previousFace n) ≫ y)
    (hl : (SSet.yonedaEquiv x).base.obj (Fin.last (n + 1)) = t)
    (hv : x ≫ terminalEvaluation F ht = y ≫ terminalEvaluation F ht) : x = y := by
  rw [terminalEvaluation_comp, terminalEvaluation_comp] at hv
  have hbase := congrArg SSet.yonedaEquiv hb
  rw [projection_comp, projection_comp] at hbase
  have hprev := congrArg SSet.yonedaEquiv hp
  rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality] at hprev
  exact SSet.yonedaEquiv.injective
    (Simplex.ext_previousFace hbase hprev (Simplex.lastValue_heq_of_terminalValue ht hbase hl hv))

private theorem exists_lift_horn_map_terminal (η : F ⟶ G)
    {n : ℕ} {i : Fin (n + 2)} (hi : i < Fin.last (n + 1)) {t : C} (ht : IsTerminal t)
    {a : (Λ[n+1, i] : SSet.{u}) ⟶ relativeNerve F}
    {b : (Δ[n+1] : SSet.{u}) ⟶ relativeNerve G}
    (sq : CommSq a Λ[n+1, i].ι (relativeNerveMap η) b)
    (hLast : (SSet.yonedaEquiv b).base.obj (Fin.last (n + 1)) = t)
    (v : (Δ[n+1] : SSet.{u}) ⟶ F.obj t)
    (hv : a ≫ terminalEvaluation F ht = Λ[n+1, i].ι ≫ v)
    (hv' : v ≫ η.app t = b ≫ terminalEvaluation G ht) :
    ∃ l : sq.LiftStruct, l.l ≫ terminalEvaluation F ht = v := by
  let sqBase : CommSq a Λ[n+1, i].ι (relativeNerveProjection F)
      (b ≫ relativeNerveProjection G) := ⟨by
    rw [← relativeNerveMap_projection η, ← Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨l, hEval⟩ := exists_lift_horn_terminal hi ht
    ((congrArg (fun x : ComposableArrows C (n + 1) ↦ x.obj (Fin.last (n + 1)))
      (projection_comp b)).trans hLast) sqBase v hv
  refine ⟨⟨l.l, l.fac_left, ?_⟩, hEval⟩
  have hBase : (l.l ≫ relativeNerveMap η) ≫ relativeNerveProjection G =
      b ≫ relativeNerveProjection G := by rw [Category.assoc, relativeNerveMap_projection, l.fac_right]
  refine eq_of_previousFace_and_terminalEvaluation ht hBase ?_ ?_ ?_
  · have hFace := SSet.horn.ι_ι i (Fin.last (n + 1)) hi.ne'
    rw [previousFace_eq_δ]
    change SSet.stdSimplex.δ _ ≫ _ = SSet.stdSimplex.δ _ ≫ _
    rw [← hFace]
    simp only [Category.assoc, ← Category.assoc (Λ[n+1, i].ι), l.fac_left, sq.w]
  · have h := congrArg SSet.yonedaEquiv hBase
    rw [projection_comp, projection_comp] at h
    exact (congrArg (fun x : ComposableArrows C (n + 1) ↦ x.obj (Fin.last (n + 1))) h).trans hLast
  · rw [Category.assoc, terminalEvaluation_naturality, ← Category.assoc, hEval, hv']

/-- HTT Lemma 3.2.5.11(1). Objectwise inner fibrations induce an inner
fibration of relative nerves over the original indexing category. -/
theorem innerFibration_relativeNerveMap (η : F ⟶ G)
    (hη : ∀ c, InnerFibration (η.app c)) : InnerFibration (relativeNerveMap η) := by
  constructor
  intro A B j hj
  obtain @⟨n, i, hi₀, hi⟩ := hj
  constructor
  intro a b sq
  let Q := liftOrdinalChain (b ≫ relativeNerveProjection G)
  let e := (stdSimplex.isoNerve.{u} (n + 2)).hom
  let P := isPullback_relativeNerveReindex Q F
  let R := isPullback_relativeNerveReindex Q G
  have he : e ≫ nerveMap Q = b ≫ relativeNerveProjection G := liftOrdinalChain_nerve _
  have ha : a ≫ relativeNerveProjection F = (Λ[n+2, i].ι ≫ e) ≫ nerveMap Q := by
    rw [Category.assoc, he, ← Category.assoc, ← sq.w, Category.assoc, relativeNerveMap_projection]
  let a' := P.lift a _ ha
  let b' := R.lift b e he.symm
  let θ := Functor.whiskerLeft Q η
  let t := terminalOrdinalVertex.{u} (n + 2)
  let ht := terminalOrdinalVertex_isTerminal.{u} (n + 2)
  have hMap : relativeNerveMap θ ≫ relativeNerveReindex Q G =
      relativeNerveReindex Q F ≫ relativeNerveMap η := rfl
  have sq' : CommSq a' Λ[n+2, i].ι (relativeNerveMap θ) b' := ⟨by
    apply R.hom_ext
    · rw [Category.assoc, hMap, ← Category.assoc, P.lift_fst,
        Category.assoc, R.lift_fst, sq.w]
    · rw [Category.assoc, relativeNerveMap_projection, P.lift_snd,
        Category.assoc, R.lift_snd]⟩
  have hLast : (SSet.yonedaEquiv b').base.obj (Fin.last (n + 2)) = t := by
    rw [← projection_comp, R.lift_snd]
    rfl
  have sqValue : CommSq (a' ≫ terminalEvaluation (Q ⋙ F) ht) Λ[n+2, i].ι (θ.app t)
      (b' ≫ terminalEvaluation (Q ⋙ G) ht) := ⟨by
    rw [Category.assoc, ← terminalEvaluation_naturality, ← Category.assoc, sq'.w, Category.assoc]⟩
  let : InnerFibration (θ.app t) := hη (Q.obj t)
  obtain ⟨v⟩ := ((mem_innerFibrations (θ.app t)) _ ⟨i, hi₀, hi⟩).sq_hasLift sqValue |>.exists_lift
  obtain ⟨l, _⟩ := exists_lift_horn_map_terminal θ hi ht sq' hLast v.l v.fac_left.symm v.fac_right
  refine CommSq.HasLift.mk' ⟨l.l ≫ relativeNerveReindex Q F, ?_, ?_⟩
  · rw [← Category.assoc, l.fac_left, P.lift_fst]
  · rw [Category.assoc, ← hMap, ← Category.assoc, l.fac_right, R.lift_fst]

/-- HTT Lemma 3.2.5.11(2). The relative nerve of a pointwise quasicategory
diagram is a quasicategory. -/
theorem quasicategory_relativeNerve (hF : ∀ c, (F.obj c).Quasicategory) :
    (relativeNerve F).Quasicategory := by
  let : InnerFibration (relativeNerveProjection F) := innerFibration_relativeNerveProjection hF
  exact quasicategory_of_innerFibration (relativeNerveProjection F)

private theorem equivalence_comp {X Y : SSet.{u}} {e : (Δ[1] : SSet.{u}) ⟶ X}
    (h : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) (p : X ⟶ Y) :
    Nonempty (Edge.mk' (SSet.yonedaEquiv (e ≫ p))).InvStruct := by
  rw [SSet.yonedaEquiv_comp]
  exact ⟨(h.some.map p).ofEq rfl⟩

private theorem equivalence_of_isCocartesianEdge {X Y : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ X)
    (hc : HigherToposTheory.IsCocartesianEdge p e)
    (hp : Nonempty (Edge.mk' (SSet.yonedaEquiv (e ≫ p))).InvStruct) :
    Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  let : Y.op.Quasicategory := quasicategory_op
  let : InnerFibration (opFunctor.map p) := (innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations p).1 (mem_innerFibrations p))
  let f := Edge.mk' (SSet.yonedaEquiv (opEdgeMap e))
  have hf : SSet.yonedaEquiv.symm f.edge = opEdgeMap e := Equiv.symm_apply_apply _ _
  have hmap : Nonempty (f.map (opFunctor.map p)).InvStruct := by
    have h := nonempty_invStruct_op _ hp
    have hop : opEdgeMap e ≫ opFunctor.map p = opEdgeMap (e ≫ p) := by
      unfold opEdgeMap
      rw [Functor.map_comp, Category.assoc]
    rw [← yonedaEquiv_opEdgeMap] at h
    change Nonempty (Edge.mk' (SSet.yonedaEquiv (opEdgeMap (e ≫ p)))).InvStruct at h
    rw [← hop, SSet.yonedaEquiv_comp] at h
    exact ⟨h.some.ofEq rfl⟩
  have hcart : IsCartesianEdge (opFunctor.map p) (opEdgeMap e) := hc
  have hinv := (invStruct_iff_isCartesianEdge_and_invStruct_map (opFunctor.map p) f).2
    ⟨by rw [hf]; exact (isCartesianEdge_iff_shared _ _).1 hcart, hmap⟩
  change Nonempty (Edge.mk' (SSet.yonedaEquiv (opEdgeMap e))).InvStruct at hinv
  unfold opEdgeMap at hinv
  rw [yonedaEquiv_opEdgeMap] at hinv
  obtain ⟨inv⟩ := nonempty_invStruct_op _ hinv
  exact ⟨(inv.map (opFunctorCompOpFunctorIso.hom.app X)).ofEq rfl⟩

private theorem value_comp_eqToHom_of_eq {n : ℕ} {x y : Simplex F n} (h : x = y) (j : Fin (n + 1)) :
    x.value j ≫ F.map (eqToHom (congrArg (fun z : Simplex F n ↦ z.base.obj j) h)) = y.value j := by
  subst y
  simp

private theorem of_heq_value {c d : C} (h : c = d)
    {v : (Δ[1] : SSet.{u}) ⟶ F.obj c} {w : (Δ[1] : SSet.{u}) ⟶ F.obj d}
    (hv : HEq v w) {P : ∀ c, ((Δ[1] : SSet.{u}) ⟶ F.obj c) → Prop} (hw : P d w) :
    P c v := by
  subst d
  rw [eq_of_heq hv]
  exact hw

set_option backward.isDefEq.respectTransparency false in
private theorem exists_equivalenceLift_relativeNerveMap (η : F ⟶ G)
    (hF : ∀ c, (F.obj c).Quasicategory) (hG : ∀ c, (G.obj c).Quasicategory)
    (hη : ∀ c, LiftsEquivalenceEdges (η.app c)) :
    LiftsEquivalenceEdges (relativeNerveMap η) := by
  intro a e ha he
  let x := SSet.yonedaEquiv a
  let y := SSet.yonedaEquiv e
  have hs : SSet.yonedaEquiv (a ≫ relativeNerveMap η) = y.restrict (previousFace 0) := by
    rw [ha, previousFace_eq_δ]
    exact (SSet.yonedaEquiv_naturality _ _).symm
  have hx : x.base = (nerve C).map (previousFace 0).op y.base :=
    congrArg (fun z : Simplex G 0 ↦ z.base) hs
  let g := y.base.map (homOfLE (Fin.le_last ((Fin.last 0).castSucc)))
  let p := eqToHom (congrArg (fun z : ComposableArrows C 0 ↦ z.obj (Fin.last 0)) hx)
  -- Start in the target value by transporting the prescribed source along the base edge.
  let aTarget := x.value (Fin.last 0) ≫ F.map (p ≫ g)
  have hsource : aTarget ≫ η.app (y.base.obj (Fin.last 1)) =
      stdSimplex.δ (1 : Fin 2) ≫ edgeTargetValue e := by
    change (x.value (Fin.last 0) ≫ F.map (p ≫ g)) ≫ η.app _ = _
    rw [Category.assoc, η.naturality, G.map_comp, ← Category.assoc]
    have hv := value_comp_eqToHom_of_eq hs (Fin.last 0)
    rw [Simplex.previousFace_value] at hv
    rw [← Category.assoc]
    change ((x.value (Fin.last 0) ≫ η.app _) ≫ G.map p) ≫ G.map g = _
    rw [show (x.value (Fin.last 0) ≫ η.app _) ≫ G.map p =
      y.value (Fin.last 0).castSucc from hv]
    rw [← show SSet.stdSimplex.map (previousFace 0) = stdSimplex.δ (1 : Fin 2) by
      rw [previousFace_eq_δ]; rfl]
    exact (y.compatible (Fin.le_last ((Fin.last 0).castSucc))).symm
  let : InnerFibration (relativeNerveProjection G) := innerFibration_relativeNerveProjection hG
  have hTarget : IsEquivalenceInTarget e :=
    (isCocartesianEdge_iff_isEquivalenceInTarget hG e).1
      ((isCocartesianEdge_iff_shared _ _).2 (isCocartesianEdge_of_invStruct _ e he))
  obtain ⟨w, h₀, hηw, hw⟩ := hη _ aTarget (edgeTargetValue e) hsource hTarget
  have hz : SSet.stdSimplex.map (previousFace 0) ≫ w = aTarget := by
    rw [previousFace_eq_δ]
    exact h₀
  let z := x.append y.base hx w hz
  let l : (Δ[1] : SSet.{u}) ⟶ relativeNerve F := SSet.yonedaEquiv.symm z
  have hl : SSet.yonedaEquiv l = z := Equiv.apply_symm_apply _ _
  have hl₀ : SSet.stdSimplex.map (previousFace 0) ≫ l = a := by
    apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality, hl]
    exact Simplex.append_previousFace _ _ _ _ _
  have hb : z.base = y.base := Simplex.append_base _ _ _ _ _
  have hv : HEq (z.value (Fin.last 1)) w := Simplex.append_lastValue _ _ _ _ _
  have hc : z.base.obj (Fin.last 1) = y.base.obj (Fin.last 1) :=
    congrArg (fun s : ComposableArrows C 1 ↦ s.obj (Fin.last 1)) hb
  have hlη : l ≫ relativeNerveMap η = e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, hl]
    refine Simplex.ext_previousFace hb ?_ ?_
    · have h := congrArg SSet.yonedaEquiv (congrArg (· ≫ relativeNerveMap η) hl₀)
      rw [Category.assoc, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, hl] at h
      exact h.trans hs
    · change HEq (z.value (Fin.last 1) ≫ η.app (z.base.obj (Fin.last 1))) (y.value (Fin.last 1))
      exact of_heq_value hc hv
        (P := fun c v ↦ HEq (v ≫ η.app c) (y.value (Fin.last 1))) (heq_of_eq hηw)
  have hlTarget : IsEquivalenceInTarget l := by
    unfold IsEquivalenceInTarget edgeTargetValue
    rw [hl]
    exact of_heq_value hc hv
      (P := fun _ v ↦ Nonempty (Edge.mk' (SSet.yonedaEquiv v)).InvStruct) hw
  let : InnerFibration (relativeNerveProjection F) := innerFibration_relativeNerveProjection hF
  refine ⟨l, ?_, hlη, equivalence_of_isCocartesianEdge _ l
    ((isCocartesianEdge_iff_isEquivalenceInTarget hF l).2 hlTarget) ?_⟩
  · rw [previousFace_eq_δ] at hl₀
    exact hl₀
  · have hproj : l ≫ relativeNerveProjection F = e ≫ relativeNerveProjection G := by
      rw [← hlη, Category.assoc, relativeNerveMap_projection]
    rw [hproj]
    exact equivalence_comp he _

/-- HTT Lemma 3.2.5.11(3). Objectwise categorical fibrations of
quasicategories induce a categorical fibration of relative nerves. -/
theorem categoricalFibrations_relativeNerveMap (η : F ⟶ G)
    (hF : ∀ c, (F.obj c).Quasicategory) (hG : ∀ c, (G.obj c).Quasicategory)
    (hη : ∀ c, categoricalFibrations (η.app c)) :
    categoricalFibrations (relativeNerveMap η) := by
  let : (relativeNerve G).Quasicategory := quasicategory_relativeNerve hG
  have hp (c : C) : InnerFibration (η.app c) ∧ LiftsEquivalenceEdges (η.app c) := by
    let : (G.obj c).Quasicategory := hG c
    exact (categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 (hη c)
  exact (categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).2
    ⟨innerFibration_relativeNerveMap η (fun c ↦ (hp c).1),
      exists_equivalenceLift_relativeNerveMap η hF hG (fun c ↦ (hp c).2)⟩

end HigherToposTheory.RelativeNerve
