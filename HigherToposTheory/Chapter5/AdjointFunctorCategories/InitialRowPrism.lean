module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter2.CocartesianEdges
public import Mathlib.CategoryTheory.Monoidal.Closed.Functor
public import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory HigherToposTheory
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem opConst {A B : SSet.{u}} (x : B _⦋0⦌) :
    opFunctor.map (SSet.const x : A ⟶ B) = SSet.const (SSet.opObjEquiv.symm x) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  rfl

private theorem eval_op {K X : SSet.{u}} (x : K _⦋0⦌) :
    (expComparison opFunctor K).app X ≫ evalAtVertex (SSet.opObjEquiv.symm x) X.op =
      opFunctor.map (evalAtVertex x X) := by
  rw [comp_evalAtVertex, uncurry_expComparison]
  have h : lift (SSet.const (SSet.opObjEquiv.symm x)) (𝟙 ((ihom K).obj X).op) ≫
      inv (CartesianMonoidalCategory.prodComparison opFunctor K ((ihom K).obj X)) =
        opFunctor.map (lift (SSet.const x) (𝟙 ((ihom K).obj X))) := by
    apply (cancel_mono (CartesianMonoidalCategory.prodComparison opFunctor K ((ihom K).obj X))).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp, lift_fst, opConst]
    · rw [lift_snd, Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp, lift_snd]
      exact (opFunctor.map_id _).symm
  rw [← Category.assoc]
  change (lift (SSet.const (SSet.opObjEquiv.symm x)) (𝟙 ((ihom K).obj X).op) ≫
    inv (CartesianMonoidalCategory.prodComparison opFunctor K ((ihom K).obj X))) ≫
      opFunctor.map ((ihom.ev K).app X) = _
  rw [h, ← Functor.map_comp]
  rfl

/-- Pointwise coCartesian edges are coCartesian in the actual exponential.
The comparison uses the opposite functor's literal exponential comparison. -/
theorem isCocartesianEdge_ihom_of_pointwise {K X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj X)
    (he : ∀ x : K _⦋0⦌, IsCocartesianEdge p (e ≫ evalAtVertex x X)) :
    IsCocartesianEdge ((ihom K).map p) e := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let : MonoidalClosedFunctor opFunctor.{u} :=
    cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts _ opEquivalence.symm.toAdjunction
  let q := (ihom K).map p
  let q' := (ihom K.op).map (opFunctor.map p)
  let iX := (expComparison opFunctor K).app X
  let iS := (expComparison opFunctor K).app S
  let : IsIso iX := NatIso.isIso_app_of_isIso _ _
  let : IsIso iS := NatIso.isIso_app_of_isIso _ _
  have hp' : IsCartesianFibration (opFunctor.map p) := by
    rw [isCartesianFibration_iff_shared, ←
      LeanFormalizations.Quasicategories.cocartesianFibrations_iff_op_cartesianFibrations,
      ← isCocartesianFibration_iff_shared]
    exact hp
  have hN : opFunctor.map q ≫ iS = iX ≫ q' :=
    (expComparison opFunctor K).naturality p
  have hC : IsCartesianEdge q' (opEdgeMap e ≫ iX) := by
    apply (isCartesianEdge_ihom_map_iff hp' K.op _).2
    intro x
    have hx := (LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op p _).1
      ((isCocartesianEdge_iff_shared p _).1 (he (SSet.opObjEquiv x)))
    apply (isCartesianEdge_iff_shared _ _).2
    change LeanFormalizations.Quasicategories.IsCartesianEdge (opFunctor.map p)
      ((opEdgeMap e ≫ iX) ≫ evalAtVertex x X.op)
    rw [Category.assoc, show iX ≫ evalAtVertex x X.op =
      opFunctor.map (evalAtVertex (SSet.opObjEquiv x) X) from
        by simpa only [Equiv.symm_apply_apply] using eval_op (X := X) (SSet.opObjEquiv x)]
    simpa only [opEdgeMap_comp] using hx
  have hcomp : IsCartesianEdge (opFunctor.map q ≫ iS) (opEdgeMap e) := by
    rw [hN]
    exact isCartesianEdge_comp iX q' _ (isCartesianEdge_of_isIso iX _) hC
  let : InnerFibration q' := (isCartesianFibration_ihom_map hp' K.op).innerFibration
  let : InnerFibration iX := (isCartesianFibration_of_isIso iX).innerFibration
  let : InnerFibration (inv iS) := (isCartesianFibration_of_isIso (inv iS)).innerFibration
  let : InnerFibration (opFunctor.map q) := by
    have hq : opFunctor.map q = iX ≫ q' ≫ inv iS := by
      rw [← Category.assoc, ← hN, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [hq]
    exact (innerFibration_iff _).2 (innerFibrations.comp_mem iX _ (mem_innerFibrations iX)
      (innerFibrations.comp_mem q' _ (mem_innerFibrations q') (mem_innerFibrations (inv iS))))
  have hOp := isCartesianEdge_of_isCartesianEdge_comp (opFunctor.map q) iS _
    (isCartesianEdge_of_isIso iS _) hcomp
  apply (isCocartesianEdge_iff_shared q e).2
  exact (LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op q e).2
    ((isPCartesianEdge_iff_shared _ _).1 hOp)

/-- Extend the whole fixed-correspondence row from a boundary prism and
the source sheet, with only the initial vertical edge required to be
pointwise coCartesian. -/
theorem fillInitialRowPrism {K X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (hp' : IsCocartesianFibration p)
    (n : ℕ) (d : (initialPrism (n + 1)).toSSet ⟶ (ihom K).obj X)
    (b : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) ⟶ (ihom K).obj S)
    (hd : d ≫ (ihom K).map p = (initialPrism (n + 1)).ι ≫ b)
    (he : ∀ x : K _⦋0⦌,
      IsCocartesianEdge p (initialPrismVerticalEdge n ≫ d ≫ evalAtVertex x X)) :
    ∃ v : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) ⟶ (ihom K).obj X,
      (initialPrism (n + 1)).ι ≫ v = d ∧ v ≫ (ihom K).map p = b := by
  let q := (ihom K).map p
  let : InnerFibration q := (isCartesianFibration_ihom_map hp K).innerFibration
  let e := initialPrismVerticalEdge n ≫ d
  have hc : IsPCocartesianEdge q e := (isPCocartesianEdge_iff_shared q e).2
    ((isCocartesianEdge_iff_shared q e).1
      (isCocartesianEdge_ihom_of_pointwise hp' e (fun x ↦ by simpa only [e, Category.assoc] using he x)))
  let sq : CommSq d (initialPrism (n + 1)).ι q b := ⟨hd⟩
  obtain ⟨L⟩ := (((isPCocartesianEdge_iff_hasLift_initialPrism q e).1 hc) n sq rfl).exists_lift
  exact ⟨L.l, L.fac_left, L.fac_right⟩

end
end HigherToposTheory.AdjointFunctorCategories
