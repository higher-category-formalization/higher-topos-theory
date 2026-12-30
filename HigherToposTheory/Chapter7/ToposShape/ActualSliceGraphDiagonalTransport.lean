module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceMarkedGraph
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceMarkedGraph
import HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import HigherToposTheory.Chapter3.MarkedLimits
import all HigherToposTheory.Chapter6.ColimitTransformations

/-!
# The diagonal contraction of the actual slice graph

Contract the literal fixed slice to its identity, then apply the actual
Cartesian graph and its certified marked chart to the full contraction.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open ColimitTransformation
open scoped Simplicial

open HigherToposTheory.EtaleSliceFibration

universe u
namespace HigherToposTheory.ToposShape

noncomputable section

private abbrev I := (Δ[1] : SSet.{u})
private abbrev iv (i : Fin 2) := stdSimplex.obj₀Equiv.symm i

private def sliceContractReindex (A : SSet.{u}) : I ⊗ (A ⊗ I) ⟶ I ⊗ A :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMax) (snd _ _ ≫ fst _ _)

private theorem sliceContractReindex_timeZero (A : SSet.{u}) :
    (I ◁ SSet.ι₀) ≫ sliceContractReindex A = 𝟙 _ := by
  have h : (I ◁ SSet.ι₀) ≫ lift (fst I (A ⊗ I)) (snd _ _ ≫ snd A I) =
      lift (fst I A) (SSet.const (iv 0)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, sliceContractReindex, lift_fst, ← Category.assoc, h,
      lift_intervalMax_const_zero, Category.id_comp]
  · simp [sliceContractReindex, SSet.ι₀]

private theorem sliceContractReindex_timeOne (A : SSet.{u}) :
    (I ◁ SSet.ι₁) ≫ sliceContractReindex A = snd I A ≫ leftCylinderEndpoint 1 A := by
  have h : (I ◁ SSet.ι₁) ≫ lift (fst I (A ⊗ I)) (snd _ _ ≫ snd A I) =
      lift (fst I A) (SSet.const (iv 1)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, sliceContractReindex, lift_fst, ← Category.assoc, h,
      lift_intervalMax_const_one]
    simp [leftCylinderEndpoint, SSet.comp_const]
  · simp [sliceContractReindex, SSet.ι₁, leftCylinderEndpoint]

private theorem sliceContractReindex_source (A : SSet.{u}) :
    leftCylinderEndpoint 0 (A ⊗ I) ≫ sliceContractReindex A = (β_ A I).hom := by
  have h : leftCylinderEndpoint 0 (A ⊗ I) ≫
      lift (fst I (A ⊗ I)) (snd _ _ ≫ snd A I) =
      lift (SSet.const (iv 0)) (snd A I) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, sliceContractReindex, lift_fst, ← Category.assoc, h,
      lift_const_zero_intervalMax, braiding_hom_fst]
  · simp [sliceContractReindex, leftCylinderEndpoint]

private theorem sliceContractReindex_target (A : SSet.{u}) :
    leftCylinderEndpoint 1 (A ⊗ I) ≫ sliceContractReindex A =
      fst A I ≫ leftCylinderEndpoint 1 A := by
  have h : leftCylinderEndpoint 1 (A ⊗ I) ≫
      lift (fst I (A ⊗ I)) (snd _ _ ≫ snd A I) =
      lift (SSet.const (iv 1)) (snd A I) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, sliceContractReindex, lift_fst, ← Category.assoc, h,
      lift_const_one_intervalMax]
    simp [leftCylinderEndpoint, SSet.comp_const]
  · simp [sliceContractReindex, leftCylinderEndpoint]

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The prescribed contraction of the literal strict slice to its identity
has the entire universal arrow family as its source projection. -/
theorem exists_actualSliceIdentityContraction {C : SSet.{u}} (K : C _⦋0⦌) :
    let I := (Δ[1] : SSet.{u})
    let P := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{u}) ⟶ C)
    let i : P ⟶ (ihom I).obj C := pullback.fst _ _
    let a := arrowEndpoint C 0
    ∃ (z : P _⦋0⦌) (s : P ⊗ I ⟶ P),
      (SSet.const z : (Δ[0] : SSet.{u}) ⟶ P) ≫ i = SSet.const K ≫ curry (snd I C) ∧
      SSet.ι₀ ≫ s = 𝟙 P ∧ SSet.ι₁ ≫ s = SSet.const z ∧
      s ≫ i ≫ a = (β_ P I).hom ≫ uncurry i := by
  intro I P i a
  let p := arrowEndpoint C 1
  let d : P ⊗ I ⟶ (ihom I).obj C := curry (sliceContractReindex P ≫ uncurry i)
  have hi : i ≫ p = SSet.const K := by
    change pullback.fst p (SSet.const K) ≫ p = _
    rw [pullback.condition, SSet.comp_const]
  have h₀ : SSet.ι₀ ≫ d = i := by
    apply uncurry_injective
    rw [uncurry_natural_left, show d = curry (sliceContractReindex P ≫ uncurry i) from rfl,
      uncurry_curry, ← Category.assoc, sliceContractReindex_timeZero, Category.id_comp]
  have h₁ : SSet.ι₁ ≫ d = SSet.const K ≫ curry (snd I C) := by
    apply uncurry_injective
    rw [uncurry_natural_left, show d = curry (sliceContractReindex P ≫ uncurry i) from rfl,
      uncurry_curry, ← Category.assoc, sliceContractReindex_timeOne, Category.assoc,
      ← curry_arrowEndpoint, curry_uncurry, hi, uncurry_natural_left, uncurry_curry,
      whiskerLeft_snd]
  have hdp : d ≫ p = SSet.const K := by
    change curry (sliceContractReindex P ≫ uncurry i) ≫ arrowEndpoint C 1 = _
    rw [curry_arrowEndpoint, ← Category.assoc, sliceContractReindex_target, Category.assoc,
      ← curry_arrowEndpoint, curry_uncurry, hi, SSet.comp_const]
  have hda : d ≫ a = (β_ P I).hom ≫ uncurry i := by
    change curry (sliceContractReindex P ≫ uncurry i) ≫ arrowEndpoint C 0 = _
    rw [curry_arrowEndpoint, ← Category.assoc, sliceContractReindex_source]
  let s : P ⊗ I ⟶ P := pullback.lift d (stdSimplex.isTerminalObj₀.from _) (by rw [hdp, SSet.comp_const])
  have hs : s ≫ i = d := pullback.lift_fst _ _ _
  let z₀ : (Δ[0] : SSet.{u}) ⟶ P :=
    pullback.lift (SSet.const K ≫ curry (snd I C)) (𝟙 _) (by
      have h : curry (snd I C) ≫ p = 𝟙 C := by
        change curry (snd I C) ≫ arrowEndpoint C 1 = _
        rw [curry_arrowEndpoint, leftCylinderEndpoint, lift_snd]
      rw [Category.assoc, h, Category.comp_id, Category.id_comp])
  let z := SSet.yonedaEquiv z₀
  have hz (A : SSet.{u}) : (SSet.const z : A ⟶ P) ≫ i = SSet.const K ≫ curry (snd I C) := by
    have h : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ P) = z₀ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    let e := stdSimplex.isTerminalObj₀.from A
    rw [← SSet.comp_const (f := e), Category.assoc, h, show z₀ ≫ i = _ from pullback.lift_fst _ _ _,
      ← Category.assoc, SSet.comp_const]
  refine ⟨z, s, hz _, ?_, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, hs, h₀, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · rw [Category.assoc, hs, h₁, hz]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [← Category.assoc, hs, hda]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The whole graph contracts through the actual Cartesian slice fibration to
its value on the identity. At each graph coordinate the resulting Cartesian
edge lies over the given input arrow. -/
theorem exists_actualSliceGraphDiagonalTransport (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let A := (Δ[0] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let a := arrowEndpoint C 0
    let P := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let i : P ⟶ E := pullback.fst _ _
    ∀ (t : I ⟶ (ihom E).obj E),
      t ≫ (ihom E).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a →
      (∀ e : I ⟶ E, HigherToposTheory.IsCartesianEdge p (e ≫ SSet.ι₀ ≫ uncurry t)) →
      (∀ e : I ⟶ E, e ≫ p = SSet.const K →
        HigherToposTheory.IsCartesianEdge p (e ≫ SSet.ι₁ ≫ uncurry t)) →
      ∃ (z : P _⦋0⦌) (s : P ⊗ I ⟶ P),
        (SSet.const z : A ⟶ P) ≫ i = SSet.const K ≫ curry (snd I C) ∧
        SSet.ι₀ ≫ s = 𝟙 P ∧ SSet.ι₁ ≫ s = SSet.const z ∧
        s ≫ i ≫ a = (β_ P I).hom ≫ uncurry i ∧
        ∀ (v : P _⦋0⦌) (j : I _⦋0⦌),
          let e : I ⟶ E := lift (SSet.const v) (𝟙 I) ≫ s ≫ i
          let g : I ⟶ E := lift e (SSet.const j) ≫ uncurry t
          HigherToposTheory.IsCartesianEdge p g ∧
          g ≫ p = arrowVertexEquiv C (i.app (op ⦋0⦌) v) := by
  intro C I A E p a P i t ht h₀ h₁
  obtain ⟨z, s, hz, hs₀, hs₁, hs⟩ := exists_actualSliceIdentityContraction K
  refine ⟨z, s, hz, hs₀, hs₁, hs, ?_⟩
  intro v j e g
  have hi : i ≫ p = SSet.const K := by
    change pullback.fst p (SSet.const K) ≫ p = _
    rw [pullback.condition, SSet.comp_const]
  have he : e ≫ p = SSet.const K := by
    change (lift (SSet.const v) (𝟙 I) ≫ s ≫ i) ≫ p = _
    simp only [Category.assoc, hi, SSet.comp_const]
  have hg : HigherToposTheory.IsCartesianEdge p g := by
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    fin_cases k
    · have he₀ : lift e (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = e ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
      change HigherToposTheory.IsCartesianEdge p
        (lift e (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ uncurry t)
      rw [he₀, Category.assoc]
      exact h₀ e
    · have he₁ : lift e (SSet.const (stdSimplex.obj₀Equiv.symm 1)) = e ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
      change HigherToposTheory.IsCartesianEdge p
        (lift e (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ uncurry t)
      rw [he₁, Category.assoc]
      exact h₁ e he
  refine ⟨hg, ?_⟩
  have heval : e ≫ a = arrowVertexEquiv C (i.app (op ⦋0⦌) v) := by
    change (lift (SSet.const v) (𝟙 I) ≫ s ≫ i) ≫ a = _
    have hs' : s ≫ i ≫ a = (β_ P I).hom ≫ uncurry i := hs
    rw [Category.assoc, Category.assoc, hs', ← Category.assoc, lift_braiding_hom]
    have hv : (SSet.const v : A ⟶ P) ≫ i = SSet.yonedaEquiv.symm (i.app (op ⦋0⦌) v) := by
      rw [← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_comp]
    have hReindex : lift (𝟙 I) (SSet.const v) =
        lift (𝟙 I) (stdSimplex.isTerminalObj₀.from I) ≫ (I ◁ (SSet.const v : A ⟶ P)) := by
      rw [lift_whiskerLeft]
      exact congrArg (lift (𝟙 I)) (SSet.comp_const _ _).symm
    rw [hReindex, Category.assoc, ← uncurry_natural_left, hv]
    have hEval := arrowVertexEquiv_yonedaEquiv_curry
      (uncurry (SSet.yonedaEquiv.symm (i.app (op ⦋0⦌) v)))
    rw [curry_uncurry, Equiv.apply_symm_apply] at hEval
    exact hEval.symm
  change (lift e (SSet.const j) ≫ uncurry t) ≫ p = _
  rw [Category.assoc, uncurry_vertical _ _ ht, lift_fst_assoc, heval]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual marked graph extends along the contraction of the entire fixed
slice to the diagonal, over the literal universal input family. -/
theorem exists_actualSliceMarkedGraphDiagonalTransport
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let A := (Δ[0] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let a := arrowEndpoint C 0
    let P := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let i : P ⟶ E := pullback.fst _ _
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let B := sliceClassifierSpaces.{u}
    let Z := cartesianClassifierPullback (actualSliceOppositeBase ψ ≫ SSet.opFunctor.map LTop.{u}.ι)
    let J := MarkedSSet.flat.obj (U.obj I)
    let G := MarkedSSet.diagramParameter
      ((MarkedSSet.sharpOver B).obj (Over.mk (U.map (i ≫ a)))) J
    ∀ (t : I ⟶ (ihom E).obj E),
      t ≫ (ihom E).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a →
      (∀ e : I ⟶ E, HigherToposTheory.IsCartesianEdge p (e ≫ SSet.ι₀ ≫ uncurry t)) →
      (∀ e : I ⟶ E, e ≫ p = SSet.const K →
        HigherToposTheory.IsCartesianEdge p (e ≫ SSet.ι₁ ≫ uncurry t)) →
      ∃ (z : P _⦋0⦌) (s : P ⊗ I ⟶ P) (c : U.obj E ⟶ Z.left.obj) (g : G ⟶ Z),
        let Q := MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj
          (Over.mk (U.map ((β_ P I).hom ≫ uncurry i)))) J
        ∃ H : Q ⟶ Z,
          (SSet.const z : A ⟶ P) ≫ i = SSet.const K ≫ curry (snd I C) ∧
          SSet.ι₀ ≫ s = 𝟙 P ∧ SSet.ι₁ ≫ s = SSet.const z ∧
          s ≫ i ≫ a = (β_ P I).hom ≫ uncurry i ∧
          c ≫ Z.hom.hom = U.map p ∧
          (∀ e : (Δ[1] : SSet.{u + 2}) ⟶ U.obj E,
            HigherToposTheory.IsCartesianEdge (U.map p) e →
            HigherToposTheory.IsCartesianEdge Z.hom.hom (e ≫ c)) ∧
          categoricalEquivalences c ∧
          g.left.hom = (Functor.Monoidal.μIso U P I).hom ≫ U.map ((i ▷ I) ≫ uncurry t) ≫ c ∧
          H.left.hom = (U.map s ▷ U.obj I) ≫ g.left.hom := by
  intro C I A E p a P i U B Z J G t ht h₀ h₁
  obtain ⟨z, s, hz, hs₀, hs₁, hs⟩ := exists_actualSliceIdentityContraction K
  obtain ⟨c, g, hc, hcCart, hcEq, hg, -⟩ :=
    exists_markedGraphOfCertifiedActualSlice hψ K t ht h₀ h₁
  let X := Over.mk (U.map ((β_ P I).hom ≫ uncurry i))
  let Y := Over.mk (U.map (i ≫ a))
  have hMap : U.map s ≫ Y.hom = X.hom := by
    change U.map s ≫ U.map (i ≫ a) = U.map ((β_ P I).hom ≫ uncurry i)
    rw [← Functor.map_comp, hs]
  let q : X ⟶ Y := Over.homMk (U.map s) hMap
  let H := MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver B).map q) (𝟙 J) ≫ g
  refine ⟨z, s, c, g, H, hz, hs₀, hs₁, hs, hc, hcCart, hcEq, hg, ?_⟩
  change ((((MarkedSSet.sharpOver B).map q).left ⊗ₘ 𝟙 J) ≫ g.left).hom = _
  rw [MarkedSSet.comp_hom, MarkedSSet.tensorHom_hom, MarkedSSet.id_hom, tensorHom_id]
  rfl

end
end HigherToposTheory.ToposShape
