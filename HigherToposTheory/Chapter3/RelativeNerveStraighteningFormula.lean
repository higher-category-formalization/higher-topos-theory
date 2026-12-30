module

public import HigherToposTheory.Chapter3.RelativeNerveStraighteningMate
public import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
public import HigherToposTheory.Chapter3.StraighteningJoinedSimplices
import all HigherToposTheory.Chapter3.RelativeNerveStraighteningMate
import all HigherToposTheory.Chapter3.RelativeNerveUnstraightening

/-!
# The formula for the straightening comparison of the relative nerve

[HTT Remark 3.2.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=215)
(April 9, 2017, printed pp. 197-198).

The book specifies `α_C(X) : St_φ(Xᵒᵖ) ⟶ 𝔉_X(C)ᵒᵖ` by naturality and by a formula for the nerve of
a partially ordered set, where a finite chain goes to its smallest element. This file proves such a
formula for every small category `C` and every simplicial set `X` over its nerve.

Requirement (3) of the remark also identifies the straightening of the nerve of a partially ordered
set with the nerves of its posets of chains. That identification is false. Chains only map to the
value of straightening, and different chains can have the same image, because `φ` lands in an
ordinary category. `Examples/RelativeNerveChainModelCounterexample.lean` gives the counterexample
`[2]` (Hub #3639). The formula below uses only the map from chains.

A simplex `x : Δⁿ ⟶ X` over a chain `c₀ ⟶ ⋯ ⟶ cₙ` and an index `i` give a map
`straighteningSimplexValue X x i` from the nerve of the poset of chains in `{0, ..., n}` with
largest element `i` to `St_φ(Xᵒᵖ)(cᵢ)`. Its composite with `α_C(X)` is the map
`mixedHomPrefix i`, which sends a chain to its smallest element (see `mixedHomWeight_vertex`),
followed by the opposite of the simplex `Δⁱ ⟶ 𝔉_X(C)(cᵢ)` given by the initial segment of `x` and
the identity of `cᵢ`. These maps detect equality of maps out of `St_φ(Xᵒᵖ)`, so the formula
determines `α_C(X)`.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.MixedPathQuotient
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open HigherToposTheory.SimplicialPresheaf.Correspondence (asSCat old apex inclusion)
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

variable {C : Type u} [SmallCategory C]

local notation "φ" => ordinaryOppositeAugmentation C

/-- The simplex of `Xᵒᵖ` given by a simplex of `X`. -/
abbrev oppositeSimplex (X : Over (nerve C)) {n : ℕ} (x : X.left _⦋n⦌) :
    (Δ[n] : SSet.{u}) ⟶ X.left.op :=
  SSet.yonedaEquiv.symm (opObjEquiv.symm x)

/-- The simplex of the relative nerve of `𝔉_X(C)` which the unit assigns to a simplex of `X`. -/
abbrev tautologicalSimplex (X : Over (nerve C)) {n : ℕ} (x : X.left _⦋n⦌) :
    Simplex (leftAdjointObj X) n :=
  unitSimplex X (d := ⦋n⦌) x (X.hom.app (op ⦋n⦌) x) rfl

/-- The cone in the relative cone of `Xᵒᵖ` on a simplex of `X`, written on the thickened ordinal. -/
def straighteningSimplexCone (X : Over (nerve C)) {n : ℕ} (x : X.left _⦋n⦌) :
    cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶
      coherentRelativeCone ((overOpFunctor (nerve C)).obj X).hom φ :=
  (coherentRealizationStdSimplexIso.app ⦋n + 1⦌).inv ≫
    straighteningJoinedSimplex ((overOpFunctor (nerve C)).obj X).hom φ (oppositeSimplex X x)

section Classification

variable {Q : SimplicialPresheaf (OrdinaryOppositeBase C)}

private abbrev sliceMap {X : Over (nerve C)}
    (m : Over.mk ((overOpFunctor (nerve C)).obj X).hom ⟶ Q.unstraightening φ) :
    X.left.op ⟶ simplicialOvercategory
      (coherentUnstraighteningNervePoint (D := asSCat Q) (apex Q)) :=
  m.left ≫ pullback.fst (simplicialOvercategoryProjection
    (coherentUnstraighteningNervePoint (D := asSCat Q) (apex Q)))
      ((coherentRealizationAdjunction.homEquiv _ _) (φ ≫ inclusion Q))

private abbrev classify {X : Over (nerve C)}
    (m : Over.mk ((overOpFunctor (nerve C)).obj X).hom ⟶ Q.unstraightening φ) :=
  coherentUnstraighteningHomEquiv ((overOpFunctor (nerve C)).obj X).hom φ (inclusion Q) (apex Q) m

set_option backward.isDefEq.respectTransparency false in
private theorem straighteningSimplexCone_classify {X : Over (nerve C)}
    (m : Over.mk ((overOpFunctor (nerve C)).obj X).hom ⟶ Q.unstraightening φ) {n : ℕ}
    (x : X.left _⦋n⦌) :
    straighteningSimplexCone X x ≫ (classify m).val =
      SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ (simplicialOvercategoryHomEquiv
        (coherentUnstraighteningNervePoint (D := asSCat Q) (apex Q)) Δ[n]
          (oppositeSimplex X x ≫ sliceMap m)).val) := by
  let P := (overOpFunctor (nerve C)).obj X
  let σ := oppositeSimplex X x
  let a : (Δ[n + 1] : SSet.{u}) ⟶ simplicialJoin P.left Δ[0] :=
    (simplicialJoinStdIso n 0).inv ≫ simplicialJoinBifunctor.map (σ ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  let s := (simplicialOvercategoryHomEquiv
    (coherentUnstraighteningNervePoint (D := asSCat Q) (apex Q)) P.left (sliceMap m)).val
  have hleg := coherentUnstraighteningHomEquiv_coneLeg P.hom φ (inclusion Q) (apex Q) m
  have hgen := coherentRealizationAdjunction_generator
    ((coherentRealizationAdjunction.homEquiv _ (asSCat Q)).symm s) a
  rw [Equiv.apply_symm_apply] at hgen
  have hc : straighteningSimplexCone X x ≫ (classify m).val =
      (coherentRealizationStdSimplexIso.app ⦋n + 1⦌).inv ≫ coherentRealization.map a ≫
        (coherentRealizationAdjunction.homEquiv _ (asSCat Q)).symm s := by
    rw [← hleg]
    simp only [straighteningSimplexCone, straighteningJoinedSimplex, Category.assoc]
    rfl
  refine hc.trans (hgen.symm.trans ((SSet.yonedaEquiv_comp a s).symm.trans ?_))
  exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
    (congrArg ((simplicialJoinStdIso n 0).inv ≫ ·) (simplicialOvercategoryHomEquiv_naturality
      (coherentUnstraighteningNervePoint (D := asSCat Q) (apex Q)) σ (sliceMap m)).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem classify_ext {X : Over (nerve C)}
    {m m' : Over.mk ((overOpFunctor (nerve C)).obj X).hom ⟶ Q.unstraightening φ}
    (h : ∀ (n : ℕ) (x : X.left _⦋n⦌), straighteningSimplexCone X x ≫ (classify m).val =
      straighteningSimplexCone X x ≫ (classify m').val) : m = m' := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change sliceMap m = sliceMap m'
    ext d z
    rcases d with ⟨⟨n⟩⟩
    let x : X.left _⦋n⦌ := opObjEquiv z
    have h₁ := h n x
    rw [straighteningSimplexCone_classify, straighteningSimplexCone_classify] at h₁
    have h₂ := (simplicialOvercategoryHomEquiv
      (coherentUnstraighteningNervePoint (D := asSCat Q) (apex Q)) Δ[n]).injective
        (Subtype.ext ((cancel_epi (simplicialJoinStdIso n 0).inv).1
          (SSet.yonedaEquiv.injective h₁)))
    have h₃ := congrArg SSet.yonedaEquiv h₂
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h₃
    exact h₃
  · exact (Over.w m).trans (Over.w m').symm

end Classification

private def mateMap (X : Over (nerve C)) :
    Over.mk ((overOpFunctor (nerve C)).obj X).hom ⟶
      (ordinaryOppositePresheaf (leftAdjointObj X)).unstraightening φ :=
  (overOpFunctor (nerve C)).map (adjunction.unit.app X) ≫
    relativeNerveToCoherentUnstraightening (leftAdjointFunctor.obj X)

private abbrev classified (X : Over (nerve C)) :=
  coherentUnstraighteningHomEquiv ((overOpFunctor (nerve C)).obj X).hom φ
    (inclusion (ordinaryOppositePresheaf (leftAdjointObj X)))
    (apex (ordinaryOppositePresheaf (leftAdjointObj X))) (mateMap X)

set_option backward.isDefEq.respectTransparency false in
private theorem straighteningSimplexCone_classified (X : Over (nerve C)) {n : ℕ}
    (x : X.left _⦋n⦌) :
    straighteningSimplexCone X x ≫ (classified X).val =
      relativeSimplexCoherentCone (tautologicalSimplex X x) := by
  have hl : sliceMap (mateMap X) =
      opFunctor.map (unitMap X) ≫ relativeNerveCoherentSliceMap (leftAdjointObj X) :=
    (Category.assoc _ _ _).trans (congrArg (opFunctor.map (unitMap X) ≫ ·)
      (relativeNerveToCoherentUnstraightening_left_fst (leftAdjointObj X)))
  have hσ : oppositeSimplex X x ≫ opFunctor.map (unitMap X) =
      SSet.yonedaEquiv.symm (opObjEquiv.symm (tautologicalSimplex X x)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have h := relativeNerveCoherentSliceMap_generator (tautologicalSimplex X x)
  rw [← hσ, Category.assoc, ← hl] at h
  refine (straighteningSimplexCone_classify (mateMap X) x).trans ?_
  refine (congrArg (fun k ↦ SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ k)) h).trans ?_
  rw [Iso.inv_hom_id_assoc]
  exact Equiv.apply_symm_apply _ _

private def straighteningSimplexBase (X : Over (nerve C)) {n : ℕ} (x : X.left _⦋n⦌) :
    cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ OrdinaryOppositeBase C :=
  (coherentRealizationStdSimplexIso.app ⦋n⦌).inv ≫
    coherentRealization.map (oppositeSimplex X x ≫ ((overOpFunctor (nerve C)).obj X).hom) ≫ φ

private theorem straighteningSimplexCone_oldFace (X : Over (nerve C)) {n : ℕ} (x : X.left _⦋n⦌) :
    cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫
        straighteningSimplexCone X x =
      straighteningSimplexBase X x ≫
        coherentRelativeConeBase ((overOpFunctor (nerve C)).obj X).hom φ := by
  let P := (overOpFunctor (nerve C)).obj X
  let σ := oppositeSimplex X x
  have hn := coherentRealizationStdSimplexIso.{u}.inv.naturality
    (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌)
  have h₀ := straighteningJoinedSimplex_oldFace P.hom φ σ
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ straighteningJoinedSimplex P.hom φ σ)
    hn).trans ((Category.assoc _ _ _).trans ((congrArg
      (coherentRealizationStdSimplexIso.inv.app ⦋n⦌ ≫ ·) h₀).trans ?_)))
  simp only [straighteningSimplexBase, Category.assoc]
  rfl

/-- The old vertices of the cone on a simplex are the vertices of its chain in the base. -/
theorem straighteningSimplexCone_obj_old (X : Over (nerve C)) {n : ℕ} (x : X.left _⦋n⦌)
    (i : Fin (n + 1)) :
    (straighteningSimplexCone X x).obj (pt i.rev) =
      (coherentRelativeConeBase ((overOpFunctor (nerve C)).obj X).hom φ).obj
        (op ((X.hom.app (op ⦋n⦌) x).obj i)) := by
  let P := (overOpFunctor (nerve C)).obj X
  let Q := ordinaryOppositePresheaf (leftAdjointObj X)
  let k := straighteningSimplexBase X x
  let j : cosimplicialThickening.{u}.obj ⦋n⦌ := ⟨⟨i.rev⟩⟩
  have hj : (straighteningSimplexCone X x).obj (pt i.rev) =
      (coherentRelativeConeBase P.hom φ).obj (k.obj j) :=
    (congrArg (straighteningSimplexCone X x).obj
      (congrArg (fun a ↦ SimplicialThickening.mk (ULift.up a))
        (AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋0⦌ i.rev)).symm).trans
      (congrArg (fun f : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ coherentRelativeCone P.hom φ ↦
        f.obj j) (straighteningSimplexCone_oldFace X x))
  have hk : old Q (k.obj j) = old Q (op ((X.hom.app (op ⦋n⦌) x).obj i)) := by
    have h₁ := congrArg (fun f : OrdinaryOppositeBase C ⟶ asSCat Q ↦ f.obj (k.obj j))
      (classified X).property.1
    have h₂ := congrArg (fun f : cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ asSCat Q ↦
      f.obj (pt i.rev)) (straighteningSimplexCone_classified X x)
    exact h₁.symm.trans ((congrArg (classified X).val.obj hj).symm.trans
      (h₂.trans (relativeSimplexCoherentCone_old_obj (tautologicalSimplex X x) i)))
  rw [hj, Option.some.inj hk]

/-- The last vertex of the cone on a simplex is the apex. -/
theorem straighteningSimplexCone_obj_tip (X : Over (nerve C)) {n : ℕ} (x : X.left _⦋n⦌) :
    (straighteningSimplexCone X x).obj (tip n) =
      coherentRelativeConeApex ((overOpFunctor (nerve C)).obj X).hom φ := by
  let v : coherentRealization.obj (Δ[n + 1] : SSet.{u}) := RightMappingComparison.vertex
    coherentRealization coherentRealizationObjectsIso
      (SSet.yonedaEquiv (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌)))
  have hv : (coherentRealizationStdSimplexIso.app ⦋n + 1⦌).inv.obj (tip n) = v := by
    have h := coherentRealizationObjectsIso_stdSimplex ⦋n + 1⦌
      ((coherentRealizationStdSimplexIso.{u}.app ⦋n + 1⦌).inv.obj (tip n))
    have ht : (coherentRealizationStdSimplexIso.{u}.hom.app ⦋n + 1⦌).obj
        ((coherentRealizationStdSimplexIso.{u}.app ⦋n + 1⦌).inv.obj (tip n)) = tip n :=
      congrArg (fun f : cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶
        cosimplicialThickening.{u}.obj ⦋n + 1⦌ ↦ f.obj (tip n))
          (coherentRealizationStdSimplexIso.{u}.app ⦋n + 1⦌).inv_hom_id
    rw [ht] at h
    refine (Iso.hom_inv_id_app_apply coherentRealizationObjectsIso.{u} _ _).symm.trans
      (congrArg (coherentRealizationObjectsIso.{u}.inv.app _) (h.trans ?_))
    apply stdSimplex.ext
    intro l
    obtain rfl : l = 0 := Fin.fin_one_eq_zero l
    exact (AugmentedSimplexCategory.inr'_eval ⦋n⦌ ⦋0⦌ 0).symm
  exact (congrArg (straighteningJoinedSimplex _ φ (oppositeSimplex X x)).obj hv).trans
    (straighteningJoinedSimplex_apex _ φ (oppositeSimplex X x))

/-- A simplex `x` of `X` over `c₀ ⟶ ⋯ ⟶ cₙ` maps the nerve of the poset of chains in
`{0, ..., n}` with largest element `i` to the value of straightening at `cᵢ`. In the reversed
order used here such a chain is a path from `i` to the added last vertex. This map need not be
injective, even for the identity simplex of `N([2])`. -/
def straighteningSimplexValue (X : Over (nerve C)) {n : ℕ} (x : X.left _⦋n⦌) (i : Fin (n + 1)) :
    MixedHom.{u} i ⟶ ((coherentStraighteningFunctor φ).obj
      ((overOpFunctor (nerve C)).obj X)).presheaf.value (op ((X.hom.app (op ⦋n⦌) x).obj i)) :=
  homMap (straighteningSimplexCone X x) (straighteningSimplexCone_obj_old X x i)
    (straighteningSimplexCone_obj_tip X x)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 3.2.5.10, the formula for `α_C(X)`.** On the chains of a simplex `x` with
largest element `i`, the comparison takes the smallest element, as a vertex of `Δⁱ`, and applies
the simplex of `𝔉_X(C)(cᵢ)` given by the initial segment of `x` ending at `i`. -/
theorem straighteningSimplexValue_comparison (X : Over (nerve C)) {n : ℕ} (x : X.left _⦋n⦌)
    (i : Fin (n + 1)) :
    straighteningSimplexValue X x i ≫ SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison C).app X) (op ((X.hom.app (op ⦋n⦌) x).obj i)) =
      mixedHomPrefix i ≫ opFunctor.map (SSet.yonedaEquiv.symm (prefixGenerator X x _ rfl i)) := by
  let P := (overOpFunctor (nerve C)).obj X
  let Q := ordinaryOppositePresheaf (leftAdjointObj X)
  let c : OrdinaryOppositeBase C := op ((X.hom.app (op ⦋n⦌) x).obj i)
  have hα : (relativeNerveStraighteningComparison C).app X =
      coherentStraighteningHomEquiv φ (Over.mk P.hom) ⟨Q⟩ (mateMap X) :=
    coherentStraighteningAdjunction_homEquiv_symm φ P ⟨Q⟩ _
  have hm := (congrArg (fun k ↦ SimplicialPresheafDiagram.component k c) hα).trans
    (coherentStraighteningHomEquiv_mk_component φ P.hom ⟨Q⟩ (mateMap X) c)
  refine (congrArg (straighteningSimplexValue X x i ≫ ·) hm).trans ?_
  refine (homMap_comp (straighteningSimplexCone_classified X x) _ _ _ _
    (relativeSimplexCoherentCone_old_obj (tautologicalSimplex X x) i)
    (relativeSimplexCoherentCone_tip (tautologicalSimplex X x))).trans ?_
  exact relativeSimplexCoherentCone_mixed (tautologicalSimplex X x) i

/-- Forgetting the arrow to `cᵢ`, the comparison sends a chain with largest element `i` to the
vertex of `X` at its smallest element. -/
theorem straighteningSimplexValue_comparison_toInput (X : Over (nerve C)) {n : ℕ}
    (x : X.left _⦋n⦌) (i : Fin (n + 1)) :
    straighteningSimplexValue X x i ≫ SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison C).app X) (op ((X.hom.app (op ⦋n⦌) x).obj i)) ≫
          opFunctor.map (leftAdjointValueToInput X ((X.hom.app (op ⦋n⦌) x).obj i)) =
      mixedHomWeight i ≫ opFunctor.map (SSet.yonedaEquiv.symm x) := by
  let g := prefixGenerator X (d := ⦋n⦌) x _ rfl i
  let q := leftAdjointValueToInput X ((X.hom.app (op ⦋n⦌) x).obj i)
  have hg : SSet.yonedaEquiv.symm g ≫ q =
      stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ i.isLt)) ≫ SSet.yonedaEquiv.symm x := by
    rw [SSet.yonedaEquiv_symm_naturality_left]
    erw [SSet.yonedaEquiv_symm_comp]
    rfl
  calc
    _ = (mixedHomPrefix i ≫ opFunctor.map (SSet.yonedaEquiv.symm g)) ≫ opFunctor.map q :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ opFunctor.map q) (straighteningSimplexValue_comparison X x i))
    _ = mixedHomPrefix i ≫ opFunctor.map (SSet.yonedaEquiv.symm g ≫ q) := by
      rw [Functor.map_comp, Category.assoc]
    _ = _ := by rw [hg, Functor.map_comp, ← mixedHomPrefix_toFull, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A map out of `St_φ(Xᵒᵖ)` is determined by its restriction to the mapping spaces of the
simplices of `X`. -/
theorem coherentStraightening_hom_ext {X : Over (nerve C)}
    {F : SimplicialPresheafDiagram (OrdinaryOppositeBase C)}
    {a b : (coherentStraighteningFunctor φ).obj ((overOpFunctor (nerve C)).obj X) ⟶ F}
    (h : ∀ (n : ℕ) (x : X.left _⦋n⦌) (i : Fin (n + 1)),
      straighteningSimplexValue X x i ≫ SimplicialPresheafDiagram.component a _ =
        straighteningSimplexValue X x i ≫ SimplicialPresheafDiagram.component b _) :
    a = b := by
  obtain ⟨Q⟩ := F
  let P := (overOpFunctor (nerve C)).obj X
  let e := coherentStraighteningHomEquiv φ (Over.mk P.hom) ⟨Q⟩
  obtain ⟨m, rfl⟩ := e.surjective a
  obtain ⟨m', rfl⟩ := e.surjective b
  refine congrArg e (classify_ext fun n x ↦ ?_)
  have hold (m : Over.mk P.hom ⟶ Q.unstraightening φ) :
      relativeConeOldInclusion n ≫ straighteningSimplexCone X x ≫ (classify m).val =
        straighteningSimplexBase X x ≫ inclusion Q := by
    rw [oldIncl_eq]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (classify m).val)
      (straighteningSimplexCone_oldFace X x)).trans ((Category.assoc _ _ _).trans ?_))
    exact congrArg (straighteningSimplexBase X x ≫ ·) (classify m).property.1
  have htip (m : Over.mk P.hom ⟶ Q.unstraightening φ) :
      (straighteningSimplexCone X x ≫ (classify m).val).obj (tip n) = apex Q :=
    (congrArg (classify m).val.obj (straighteningSimplexCone_obj_tip X x)).trans
      (classify m).property.2
  have hobj (m : Over.mk P.hom ⟶ Q.unstraightening φ) (i : Fin (n + 1)) :
      (straighteningSimplexCone X x ≫ (classify m).val).obj (pt i.rev) =
        old Q (op ((X.hom.app (op ⦋n⦌) x).obj i)) :=
    (congrArg (classify m).val.obj (straighteningSimplexCone_obj_old X x i)).trans
      (congrArg (fun k : OrdinaryOppositeBase C ⟶ asSCat Q ↦ k.obj _) (classify m).property.1)
  have hval (m : Over.mk P.hom ⟶ Q.unstraightening φ) (i : Fin (n + 1)) :
      homMap (straighteningSimplexCone X x ≫ (classify m).val) (hobj m i) (htip m) =
        straighteningSimplexValue X x i ≫ SimplicialPresheafDiagram.component (e m)
          (op ((X.hom.app (op ⦋n⦌) x).obj i)) :=
    ((congrArg (straighteningSimplexValue X x i ≫ ·)
      (coherentStraighteningHomEquiv_mk_component φ P.hom ⟨Q⟩ m _)).trans
        (homMap_comp rfl _ _ _ _ _ _)).symm
  refine coneOrdinal_hom_ext ((hold m).trans (hold m').symm) ((htip m).trans (htip m').symm) ?_
  intro t
  obtain ⟨i, rfl⟩ : ∃ i, i.rev = t := ⟨t.rev, Fin.rev_rev t⟩
  exact homMap_cancel_transport _ _ (hobj m' i) (htip m')
    ((hval m i).trans ((h n x i).trans (hval m' i).symm))

/-- **HTT Remark 3.2.5.10, uniqueness.** The formula of `straighteningSimplexValue_comparison`
determines `α_C(X)`. -/
theorem eq_relativeNerveStraighteningComparison (X : Over (nerve C))
    (a : (coherentStraighteningFunctor φ).obj ((overOpFunctor (nerve C)).obj X) ⟶
      (ordinaryOppositePresheafFunctor C).obj (leftAdjointFunctor.obj X))
    (h : ∀ (n : ℕ) (x : X.left _⦋n⦌) (i : Fin (n + 1)),
      straighteningSimplexValue X x i ≫ SimplicialPresheafDiagram.component a _ =
        mixedHomPrefix i ≫ opFunctor.map (SSet.yonedaEquiv.symm (prefixGenerator X x _ rfl i))) :
    a = (relativeNerveStraighteningComparison C).app X :=
  coherentStraightening_hom_ext fun n x i ↦
    (h n x i).trans (straighteningSimplexValue_comparison X x i).symm

end

end HigherToposTheory.RelativeNerve
