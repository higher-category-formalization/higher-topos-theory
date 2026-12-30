module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.CylinderPostcomposition
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ParameterizedUnitSquares
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ParameterizedTranspose
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateFibers
import HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMate
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# The pointwise unit comparison on cylinders

Reverse the entire triangle, including the parameter, to read precomposition
in the opposite right mapping-space model of `pointwiseUnitComparison`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.AdjointFunctorCategories LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C U V : SSet.{u}}

local notation "I" => Δ[1]
local notation "prism(" p ")" => Iso.hom (β_ _ I) ≫ Subtype.val (cylinderMappingFiberHomEquiv _ _ p)

private theorem reverse_face (s : U ⊗ Δ[2] ⟶ C) (i : Fin 3) :
    U.op ◁ stdSimplex.δ i ≫ (U.op ◁ (stdSimplex.opIso ⦋2⦌).inv) ≫
      inv (CartesianMonoidalCategory.prodComparison opFunctor U Δ[2]) ≫ opFunctor.map s =
      reversedArrow (U ◁ stdSimplex.δ i.rev ≫ s) := by
  have h : stdSimplex.δ i ≫ (stdSimplex.opIso.{u} ⦋2⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) := by
    fin_cases i <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.ext <;>
      intro k <;> fin_cases k <;> rfl
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp,
    reversedArrow, Functor.map_comp, opPair, opPair]
  rfl

/-- Reversal exchanges the short faces and preserves the long face. -/
theorem ComposesOver.reversed {f g k : U ⊗ I ⟶ C} (h : ComposesOver f g k) :
    ComposesOver (reversedArrow g) (reversedArrow f) (reversedArrow k) := by
  obtain ⟨s, rfl, rfl, rfl⟩ := h
  exact ⟨_, reverse_face s 2, reverse_face s 0, reverse_face s 1⟩

private theorem reverse_prism {x y : C _⦋0⦌} (p : U ⟶ cylinderMappingFiber x y) :
    reversedArrow (prism(p)) = (prism(opFunctor.map p ≫ oppositeCylinderHom x y)) := by
  rw [oppositeCylinderHom_comp, oppositeCylinderTests_computation, reversedArrow,
    Functor.map_comp, opPair]
  rfl

private theorem reverse_const (U : SSet.{u}) {x y : C _⦋0⦌} (e : C.Edge x y) :
    reversedArrow (snd U I ≫ SSet.yonedaEquiv.symm e.edge) =
      snd U.op I ≫ SSet.yonedaEquiv.symm (opEdge e).edge := by
  have h : SSet.yonedaEquiv.symm (opEdge e).edge =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm e.edge) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply, Equiv.apply_symm_apply, opEdge_edge]
  rw [h, reversedArrow, Functor.map_comp, opPair]
  rfl

private theorem op_iso_iff (p : U ⟶ V) :
    IsIso (toKanHomotopyCategory.map (opFunctor.map p)) ↔ IsIso (toKanHomotopyCategory.map p) := by
  rw [← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    ← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_opFunctor_map_iff]

private theorem reverse_iso_iff {x y : C _⦋0⦌} (p : U ⟶ cylinderMappingFiber x y) :
    IsIso (toKanHomotopyCategory.map (opFunctor.map p ≫ oppositeCylinderHom x y)) ↔
      IsIso (toKanHomotopyCategory.map p) := by
  let := oppositeCylinderHom_isIso x y
  rw [Functor.map_comp, ← op_iso_iff p]
  exact ⟨fun _ ↦ IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (oppositeCylinderHom x y)),
    fun _ ↦ inferInstance⟩

/-- A cylinder family `q` realizing `g(h) ∘ e` over a weakly equivalent
parameter tests the actual pointwise unit condition, with no thinness assumption. -/
theorem ComposesOver.pointwiseUnitComparison_iso_iff [C.Quasicategory] [V.Quasicategory]
    (g : V ⟶ C) {x : C _⦋0⦌} {y z : V _⦋0⦌} (e : C.Edge x (g.app (op ⦋0⦌) y))
    (p : U ⟶ cylinderMappingFiber y z) (q : U ⟶ cylinderMappingFiber x (g.app (op ⦋0⦌) z))
    (hp : IsIso (toKanHomotopyCategory.map p))
    (hq : ComposesOver (snd _ I ≫ SSet.yonedaEquiv.symm e.edge) ((prism(p)) ≫ g) (prism(q))) :
    IsIso (toKanHomotopyCategory.map q) ↔
      IsIso (toKanHomotopyCategory.map (pointwiseUnitComparison g e z)) := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : V.op.Quasicategory := HigherToposTheory.quasicategory_op
  have h := hq.reversed
  have hg : reversedArrow ((prism(p)) ≫ g) = reversedArrow (prism(p)) ≫ opFunctor.map g := by
    simp only [reversedArrow, Functor.map_comp, Category.assoc]
  rw [hg, reverse_const, reverse_prism, reverse_prism] at h
  rw [← reverse_iso_iff q]
  exact h.postcompose_iso_iff (opFunctor.map g) (opEdge e) _ _ ((reverse_iso_iff p).2 hp)

private theorem target_iso (U : SSet.{u}) [U.Quasicategory] :
    IsIso (toKanHomotopyCategory.map (twistedArrowTarget U)) := by
  let f := twistedArrowTarget U
  let j := pullback.fst f (𝟙 U.op)
  have h : IsIso (toKanHomotopyCategory.map (pullback.snd f (𝟙 U.op))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_isCofinal
        (twistedArrowTarget_baseChange_isCofinal (𝟙 U.op)))
  have hj : j ≫ f = pullback.snd f (𝟙 U.op) := by
    rw [← Category.comp_id (pullback.snd _ _), ← pullback.condition]
  rw [← hj, Functor.map_comp] at h
  exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map j) _

private theorem src_iso (U : SSet.{u}) [U.Quasicategory] :
    IsIso (toKanHomotopyCategory.map (src U)) := by
  let : U.op.Quasicategory := HigherToposTheory.quasicategory_op
  have := target_iso U.op
  rw [src, op_iso_iff, ← twistedArrowOppositeIso_target, Functor.map_comp, Functor.map_comp]
  infer_instance

private theorem tgt_iso (U : SSet.{u}) [U.Quasicategory] :
    IsIso (toKanHomotopyCategory.map (tgt U)) := by
  have := (op_iso_iff _).2 (target_iso U)
  rw [tgt, Functor.map_comp]
  infer_instance

private theorem pre_iso [C.Quasicategory] [V.Quasicategory]
    (g : V ⟶ C) {x : C _⦋0⦌} {y z : V _⦋0⦌} (e : C.Edge x (g.app (op ⦋0⦌) y))
    (he : IsPointwiseUnit g e) {v : C _⦋0⦌} (hv : g.app (op ⦋0⦌) z = v)
    (p : U ⟶ cylinderMappingFiber y z) (q : U ⟶ cylinderMappingFiber x v)
    (hp : IsIso (toKanHomotopyCategory.map p))
    (hq : ComposesOver (snd _ I ≫ SSet.yonedaEquiv.symm e.edge) ((prism(p)) ≫ g) (prism(q))) :
    IsIso (toKanHomotopyCategory.map q) := by
  subst v
  exact (hq.pointwiseUnitComparison_iso_iff g e p q hp).2 (he z)

local instance [C.Quasicategory] : C.op.Quasicategory := HigherToposTheory.quasicategory_op

private theorem eval_iso [C.Quasicategory] {mul : C ⊗ C ⟶ C} {x a b w : C _⦋0⦌}
    (ev : C.op.Edge (opObjEquiv.symm x)
      ((opFunctor.map (leftMultiplication mul a)).app (op ⦋0⦌) (opObjEquiv.symm w)))
    (hev : IsPointwiseUnit (opFunctor.map (leftMultiplication mul a)) ev)
    (d : C.Edge (mul.app (op ⦋0⦌) (a, w)) x) (hd : d.edge = opObjEquiv ev.edge)
    (p : cylinderMappingFiber b w ⟶ cylinderMappingFiber (mul.app (op ⦋0⦌) (a, b)) x)
    (hp : ComposesOver ((prism(𝟙 (cylinderMappingFiber b w))) ≫ leftMultiplication mul a)
      (snd _ I ≫ SSet.yonedaEquiv.symm d.edge) (prism(p))) :
    IsIso (toKanHomotopyCategory.map p) := by
  let L := leftMultiplication mul a
  have h := hp.reversed
  have hL : reversedArrow ((prism(𝟙 (cylinderMappingFiber b w))) ≫ L) =
      reversedArrow (prism(𝟙 (cylinderMappingFiber b w))) ≫ opFunctor.map L := by
    simp only [reversedArrow, Functor.map_comp, Category.assoc]
  rw [hL, reverse_const, reverse_prism, reverse_prism, opEdge_edge, hd,
    Equiv.symm_apply_apply] at h
  apply (reverse_iso_iff p).1
  exact pre_iso _ ev hev (z := opObjEquiv.symm b)
    (congrArg opObjEquiv.symm (leftMultiplication_app mul a b)) _ _
    ((reverse_iso_iff (𝟙 (cylinderMappingFiber b w))).2 (by infer_instance)) h

private theorem unit_of_eq [C.Quasicategory] (g : C ⟶ C) {x y z : C _⦋0⦌}
    (e : C.Edge x (g.app (op ⦋0⦌) y)) (he : IsPointwiseUnit g e)
    (f : C.Edge x (g.app (op ⦋0⦌) z)) (h : y = z) (hf : e.edge = f.edge) :
    IsPointwiseUnit g f := by
  subst z
  rwa [← Edge.ext hf]

namespace ProductAdjointFamily

variable [C.Quasicategory] {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul)

theorem pairedUnitEdge_isPointwiseUnit (a b : C _⦋0⦌) :
    IsPointwiseUnit (F.rightAtVertex b) (F.pairedUnitEdge a b) := by
  let h := F.unitAt (SSet.yonedaEquiv.symm b)
  exact unit_of_eq (F.rightAtVertex b)
    (y := (atPoint C (SSet.yonedaEquiv.symm b) ≫ mul).app (op ⦋0⦌) a)
    (h.choose.component a) (h.choose.isPointwiseUnit_component h.choose_spec.2 a) _
    (productAtVertex mul a b) rfl

private theorem exponential_iso {x a b w : C _⦋0⦌}
    (e : C.Edge a ((F.exponential x).app (op ⦋0⦌) (opObjEquiv.symm w)))
    (q : cylinderMappingFiber b w ⟶ cylinderMappingFiber a ((F.rightAtVertex b).app (op ⦋0⦌) x))
    (hq : IsIso (toKanHomotopyCategory.map q))
    (ht : ComposesOver (snd (T (cylinderMappingFiber b w)) I ≫ SSet.yonedaEquiv.symm e.edge)
      ((src (cylinderMappingFiber b w) ▷ I) ≫
        reversedArrow (prism(𝟙 (cylinderMappingFiber b w))) ≫ F.exponential x)
      (prism(tgt (cylinderMappingFiber b w) ≫ q))) :
    IsIso (toKanHomotopyCategory.map
      (pointwiseUnitComparison (F.exponential x) e (opObjEquiv.symm b))) := by
  let W := cylinderMappingFiber b w
  let : W.KanComplex := cylinderMappingFiber_kanComplex b w
  let p := src W ≫ oppositeCylinderHom b w
  have hs := src_iso W
  have hj := tgt_iso W
  let := oppositeCylinderHom_isIso b w
  have hp : IsIso (toKanHomotopyCategory.map p) := by
    dsimp only [p]
    rw [Functor.map_comp]
    infer_instance
  have h : (src W ▷ I) ≫ reversedArrow (prism(𝟙 W)) = (prism(p)) := by
    rw [reverse_prism, CategoryTheory.Functor.map_id, Category.id_comp]
    dsimp only [p]
    rw [cylinderMappingFiberHomEquiv_naturality, ← Category.assoc, ← Category.assoc]
    rfl
  rw [← Category.assoc, h] at ht
  have aux (v : C _⦋0⦌) (hv : (F.exponential x).app (op ⦋0⦌) (opObjEquiv.symm b) = v)
      (r : T W ⟶ cylinderMappingFiber a v) (hr : IsIso (toKanHomotopyCategory.map r))
      (t : ComposesOver (snd (T W) I ≫ SSet.yonedaEquiv.symm e.edge)
        ((prism(p)) ≫ F.exponential x) (prism(r))) :
      IsIso (toKanHomotopyCategory.map
        (pointwiseUnitComparison (F.exponential x) e (opObjEquiv.symm b))) := by
    subst v
    exact (t.pointwiseUnitComparison_iso_iff (F.exponential x) e p r hp).1 hr
  exact aux _ (F.exponential_app_vertex x b) (tgt W ≫ q)
    (by rw [Functor.map_comp]; infer_instance) ht

/-- Exponent-slot dinaturality for the actual paired unit family. Apply the
three triangle comparisons to the universal cylinder of arrows `b ⟶ w`. -/
theorem exponentMate (x : C _⦋0⦌) : F.ExponentMate x := by
  intro a y ev e he hev z
  obtain ⟨w, rfl⟩ := opObjEquiv.symm.surjective y
  obtain ⟨b, rfl⟩ := opObjEquiv.symm.surjective z
  obtain ⟨d, hd⟩ := exists_evaluation_of_opEdge mul a x (opObjEquiv.symm w) ev
  rw [← hd] at he
  let i := 𝟙 (cylinderMappingFiber b w)
  obtain ⟨p, q, hp, hq, ht⟩ := F.exists_transpose_cylinders (prism(i))
    (prism_start i) (prism_end i) a d e he
  have hp' := eval_iso ev hev d hd p hp
  have hq' := (hq.pointwiseUnitComparison_iso_iff (F.rightAtVertex b)
    (F.pairedUnitEdge a b) p q hp').2 (F.pairedUnitEdge_isPointwiseUnit a b x)
  exact F.exponential_iso e q hq' ht
