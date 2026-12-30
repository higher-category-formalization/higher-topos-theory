module

import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
import all Examples.PresentableFibrations

/-!
# Presentable fibrations and functors to `Pr^L`

Examples for `HigherToposTheory.Chapter5.PresentableFibrationClassifiers`
([HTT](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=485) Proposition 5.5.3.3).

* `adjFibration`, a presentable fibration over `Δ[1]` with fibers a point and `{1 < 2}`, is
  classified by a functor to `Pr^L`.
* Let `P` be the poset `{a, b₀, b₁}` with `a ≤ b₁` and `b₀ ≤ b₁`. The projection of `N(P)` to
  `{0 < 1}` with `a ↦ 0` and `b₀, b₁ ↦ 1` is a coCartesian fibration with presentable fibers. Its
  pushforward functor sends the point to `b₁`, which is not an initial object. So the values of the
  classifying functor `χ` are presentable, but `χ` does not factor through `Pr^L`.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.PresentableFibrations
open scoped Simplicial

namespace HigherToposTheory.Examples.PresentableFibrationClassifiers

open HigherToposTheory.Examples.PresentableFibrations

noncomputable section

example : ∃ χ : (SSet.uliftFunctor.{2, 1}).obj (Δ[1] : SSet.{1}) ⟶ (prL.{0} : SSet.{2}),
    ClassifiesCocartesianFibration adjFibration (χ ≫ prL.{0}.ι) :=
  let ⟨χ, hχ, _⟩ := isPresentableFibration_adjFibration.exists_classifier_prL
  ⟨χ, hχ⟩

/-- The poset `{a, b₀, b₁}` with `a ≤ b₁` and `b₀ ≤ b₁`. -/
inductive CospanPoset : Type 0 where
  | a
  | b0
  | b1
  deriving DecidableEq

private def cospanLe (x y : CospanPoset) : Bool :=
  match x, y with
  | _, .b1 => true
  | .a, .a => true
  | .b0, .b0 => true
  | _, _ => false

private instance : PartialOrder CospanPoset where
  le x y := cospanLe x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

private def cospanLevel (x : CospanPoset) : Fin 2 :=
  match x with
  | .a => 0
  | .b0 => 1
  | .b1 => 1

private def cospanProjection : ULift.{1} CospanPoset →o ULift.{1} (Fin 2) where
  toFun x := ULift.up (cospanLevel x.down)
  monotone' := by
    rintro ⟨x⟩ ⟨y⟩ h
    have h' : cospanLe x y = true := h
    cases x <;> cases y <;> simp_all [cospanLevel, cospanLe]

private instance : cospanProjection.dual.monotone.functor.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun x R g ↦ ?_
  induction x using OrderDual.rec with
  | toDual x =>
  induction R using OrderDual.rec with
  | toDual R =>
  rcases x with ⟨x⟩
  rcases R with ⟨r⟩
  have hle : cospanLevel x ≤ r := (leOfHom g :
    OrderDual.toDual (ULift.up r) ≤ cospanProjection.dual (OrderDual.toDual (ULift.up x)))
  by_cases hr : r = cospanLevel x
  · subst hr
    exact ⟨OrderDual.toDual (ULift.up x), homOfLE le_rfl,
      isStronglyCartesian_of_poset cospanProjection.dual le_rfl rfl g (fun _ _ hcb ↦ hcb)⟩
  · obtain ⟨rfl, rfl⟩ : x = .a ∧ r = 1 := by
      cases x <;> fin_cases r <;> simp_all [cospanLevel]
    have h : OrderDual.toDual (ULift.up CospanPoset.b1) ≤
        OrderDual.toDual (ULift.up CospanPoset.a) := show cospanLe .a .b1 = true from rfl
    refine ⟨OrderDual.toDual (ULift.up .b1), homOfLE h,
      isStronglyCartesian_of_poset cospanProjection.dual h rfl g (fun c hfc hcb ↦ ?_)⟩
    induction c using OrderDual.rec with
    | toDual c =>
    rcases c with ⟨c⟩
    have hfc' : (1 : Fin 2) ≤ cospanLevel c := hfc
    change cospanLe .b1 c = true
    have hcb' : cospanLe .a c = true := hcb
    revert hfc' hcb'
    cases c <;> decide

/-- The projection of `N{a, b₀, b₁}` to `N{0 < 1}`. -/
def cospanFibration : nerve (ULift.{1} CospanPoset) ⟶ nerve (ULift.{1} (Fin 2)) :=
  nerveMap cospanProjection.monotone.functor

theorem isCocartesianFibration_cospanFibration : IsCocartesianFibration cospanFibration :=
  isCocartesianFibration_nerveMap_poset cospanProjection

private def cospanFiberZeroIso :
    { x : ULift.{1} CospanPoset // cospanProjection x = ULift.up 0 } ≃o ULift.{1} PUnit.{1} where
  toFun _ := ULift.up PUnit.unit
  invFun _ := ⟨ULift.up .a, rfl⟩
  left_inv := by
    rintro ⟨⟨x⟩, hx⟩
    have hx' : cospanLevel x = 0 := congrArg ULift.down hx
    cases x <;> simp_all [cospanLevel]
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨x⟩, hx⟩ ⟨⟨y⟩, hy⟩
    have hx' : cospanLevel x = 0 := congrArg ULift.down hx
    have hy' : cospanLevel y = 0 := congrArg ULift.down hy
    cases x <;> cases y <;> simp_all [cospanLevel]

private def cospanFiberOneIso :
    { x : ULift.{1} CospanPoset // cospanProjection x = ULift.up 1 } ≃o ULift.{1} Bool where
  toFun x := ULift.up (decide (x.1.down = .b1))
  invFun b := if b.down then ⟨ULift.up .b1, rfl⟩ else ⟨ULift.up .b0, rfl⟩
  left_inv := by
    rintro ⟨⟨x⟩, hx⟩
    have hx' : cospanLevel x = 1 := congrArg ULift.down hx
    cases x <;> simp_all [cospanLevel]
  right_inv := by rintro ⟨b⟩; cases b <;> rfl
  map_rel_iff' := by
    rintro ⟨⟨x⟩, hx⟩ ⟨⟨y⟩, hy⟩
    have hx' : cospanLevel x = 1 := congrArg ULift.down hx
    have hy' : cospanLevel y = 1 := congrArg ULift.down hy
    cases x <;> cases y <;> simp_all [cospanLevel, LE.le, cospanLe]

theorem isPresentable_strictFiber_cospanFibration (s : (nerve (ULift.{1} (Fin 2))) _⦋0⦌) :
    IsPresentableQuasicategory.{0, 1} (strictFiber cospanFibration s) := by
  obtain ⟨q, rfl⟩ := nerveEquiv.symm.surjective s
  let : InnerFibration cospanFibration := innerFibration_nerveMap _
  let : (strictFiber cospanFibration (nerveEquiv.symm q)).Quasicategory :=
    quasicategory_of_innerFibration (Limits.pullback.snd _ _)
  let e := strictFiberNervePosetIso cospanProjection q
  rcases q with ⟨k⟩
  fin_cases k
  · exact (isPresentable_nerve_finiteCompleteLattice PUnit.{1}).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (e ≪≫ nerveIsoOfOrderIso cospanFiberZeroIso).inv)
  · exact (isPresentable_nerve_finiteCompleteLattice Bool).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (e ≪≫ nerveIsoOfOrderIso cospanFiberOneIso).inv)

/-- No morphism of `{a, b₀, b₁}` over `0 < 1` has target `b₀`. -/
theorem not_isCartesianFibration_cospanFibration : ¬ IsCartesianFibration cospanFibration := by
  intro h
  let f : (Δ[1] : SSet.{1}) ⟶ nerve (ULift.{1} (Fin 2)) := SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (homOfLE (show ULift.up (0 : Fin 2) ≤ ULift.up 1 from by
      change (0 : Fin 2) ≤ 1
      decide)))
  let y : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} CospanPoset) :=
    SSet.const (nerveEquiv.symm (ULift.up .b0))
  have hf : SSet.yonedaEquiv f = ComposableArrows.mk₁ _ := Equiv.apply_symm_apply _ _
  have hy : y ≫ cospanFibration = stdSimplex.δ (0 : Fin 2) ≫ f := by
    apply SSet.yonedaEquiv.injective
    have hl : SSet.yonedaEquiv (y ≫ cospanFibration) =
        cospanFibration.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up .b0)) :=
      (congrArg _ (SSet.const_comp _ _)).trans (SSet.yonedaEquiv_const _)
    rw [hl, stdSimplex.yonedaEquiv_δ_comp, hf]
    exact ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨e, he, hef, -⟩ := h.2 f y hy
  let arr : ComposableArrows (ULift.{1} CospanPoset) 1 := SSet.yonedaEquiv e
  have h₁ : arr.obj 1 = ULift.up .b0 := by
    have h : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) = nerveEquiv.symm (ULift.up .b0) :=
      (congrArg _ he).trans (SSet.yonedaEquiv_const _)
    rw [stdSimplex.yonedaEquiv_δ_comp] at h
    exact congrArg (fun z : ComposableArrows (ULift.{1} CospanPoset) 0 ↦ z.obj 0) h
  have h₀ : cospanProjection (arr.obj 0) = ULift.up 0 := by
    have h := (SSet.yonedaEquiv_comp e cospanFibration).symm.trans
      ((congrArg SSet.yonedaEquiv hef).trans (Equiv.apply_symm_apply _ _))
    exact congrArg (fun z : ComposableArrows (ULift.{1} (Fin 2)) 1 ↦ z.obj 0) h
  have hle : arr.obj 0 ≤ arr.obj 1 := leOfHom (arr.map (homOfLE (by decide)))
  rw [h₁] at hle
  rcases hx : arr.obj 0 with ⟨x⟩
  rw [hx] at h₀ hle
  have hle' : cospanLe x .b0 = true := hle
  have h₀' : cospanLevel x = 0 := congrArg ULift.down h₀
  cases x <;> simp_all [cospanLevel, cospanLe]

/-- The functor that classifies `cospanFibration` does not factor through `Pr^L`. -/
theorem not_factorsThrough_prL_cospanFibration
    {χ : (SSet.uliftFunctor.{2, 1}).obj (nerve (ULift.{1} (Fin 2))) ⟶ largeCatInfinity.{0}}
    (hχ : ClassifiesCocartesianFibration cospanFibration χ) :
    ¬ FactorsThroughSubcategory χ prL.{0} := fun h ↦
  not_isCartesianFibration_cospanFibration
    (hχ.isPresentableFibration_iff_factorsThrough_prL.2 h).isCartesian

/-- The fibers of `cospanFibration` are presentable, so some pushforward functor does not preserve
small colimits. -/
example : ∃ (e : (Δ[1] : SSet.{1}) ⟶ nerve (ULift.{1} (Fin 2))) (g : _ ⟶ _),
    (IntervalCorrespondence.ofEdge cospanFibration e).IsAssociatedLeft g ∧
      ¬ PresheafAmbient.PreservesSmallColimits.{0, 1} g := by
  obtain ⟨χ, hχ⟩ := exists_classifiesCocartesianFibration isCocartesianFibration_cospanFibration
  by_contra! h
  exact not_factorsThrough_prL_cospanFibration hχ
    (hχ.factorsThrough_prLAt_iff.{0, 1}.2 ⟨isPresentable_strictFiber_cospanFibration, h⟩)

end

end HigherToposTheory.Examples.PresentableFibrationClassifiers
