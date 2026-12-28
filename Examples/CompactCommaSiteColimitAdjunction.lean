module

import HigherToposTheory.Chapter7.CompactCommaSiteColimitApex
import HigherToposTheory.Chapter7.CompactCommaSiteColimitAdjunction
import all Examples.CompactArrowPointComma

/-! The same left exact relative colimit over the empty-to-point edge
is left adjoint to literal precomposition and retains its original
universal pointed total. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.ParametrizedFatUndercategory
open HigherToposTheory.Examples.CompactArrowPointComma (Y U V F baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1})
    ∃ (χ : S.op ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S.op),
      ClassifiesLargeCocartesianFibration q χ ∧
      let D := functorSimplicialSet J spaces.{0}
      let W := functorSimplicialSet D spaces.{0}
      let b : J ⟶ W := curry ((β_ D J).hom ≫ uncurry (𝟙 D))
      let E := pullback pointedSpacesProjection (uncurry b)
      let p := pullback.snd pointedSpacesProjection (uncurry b)
      let K := Over.mk q
      let d : K ⟶ Over.mk (snd W S.op) := Over.homMk (lift b q) (lift_snd _ _)
      let Z := Over.mk (𝟙 S.op)
      ∃ c : FiberwiseColimitExtensions d Z,
        let c₀ := c.val.val.left ≫ fst W S.op
        let f : D ⟶ functorSimplicialSet S.op spaces.{0} := curry
          ((β_ S.op D).hom ≫ uncurry ((RelativeFatJoin.inrOver K Z ≫ c.val.val).left ≫ fst W S.op))
        HigherToposTheory.IsLeftExact f ∧ IsQuasicategoryLeftAdjoint f ((pre q).app spaces.{0}) ∧
        (∃ a : E ⟶ pullback pointedSpacesProjection (uncurry c₀),
          IsPullback a p (pullback.snd pointedSpacesProjection (uncurry c₀))
            (D ◁ (RelativeFatJoin.inlOver K Z).left)) ∧
        edgeEndpointPoint baseChange 0 ≠ edgeEndpointPoint baseChange 1 := by
  intro S
  obtain ⟨χ, J, q, -, hq, hApex⟩ :=
    exists_leftExact_relativeColimit_compactArrowPointComma isInfinityTopos_spaces F baseChange
  refine ⟨χ, J, q, hq, ?_⟩
  intro D W b E p K d Z
  obtain ⟨c, hf, a, -, ha⟩ := hApex
  refine ⟨c, hf, isQuasicategoryLeftAdjoint_relativeColimitApex hq c, ⟨a, ha⟩, ?_⟩
  rw [HigherToposTheory.Examples.CompactArrowPointComma.baseChange_endpoint_zero,
    HigherToposTheory.Examples.CompactArrowPointComma.baseChange_endpoint_one]
  intro h
  have hVU : V = U := by simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  have hT := congrArg (fun x : Y _⦋0⦌ ↦ (spaces.vertexEquiv x).obj _⦋0⦌) hVU
  change PEmpty = Fin 1 at hT
  exact (cast hT.symm (0 : Fin 1)).elim
