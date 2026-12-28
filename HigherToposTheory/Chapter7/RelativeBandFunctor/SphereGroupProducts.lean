module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.ChangeGroupProducts
import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter7.RelativeBandFunctor

/-! # The sphere evaluation group and changes of chosen finite products -/

open CategoryTheory Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.MonObj

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

variable {C : SSet.{u + 1}} [C.Quasicategory] {y : C _⦋0⦌} {m : ℕ}
  {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ C}
  (hq : simplicialJoinInr _ _ ≫ q = SSet.const y) (hl : IsLimitDiagram q)

local notation "H" => HomotopyCategory (sliceAt C y)
local notation "E" => HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (m + 1)))

set_option maxHeartbeats 500000 in
private theorem sphereEvaluation_mul_changeProducts (a b : CartesianMonoidalCategory H)
    {Z : H} (f g : Z ⟶ E) :
    (letI := a; letI : GrpObj E := sphereEvaluationGrpObj hq hl; f * g) =
      (letI := b; letI : GrpObj E := sphereEvaluationGrpObj hq hl; f * g) := by
  induction Z using HomotopyCategory.rec with
  | mk z =>
    let e := sphereEvaluationEquiv z hq hl
    apply e.symm.injective
    have h (cart : CartesianMonoidalCategory H) :
        e.symm (letI := cart; letI : GrpObj E := sphereEvaluationGrpObj hq hl; f * g) =
          e.symm f * e.symm g := by
      let := cart
      let : GrpObj E := sphereEvaluationGrpObj hq hl
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact (congrArg₂ (· * ·) (e.apply_symm_apply f).symm (e.apply_symm_apply g).symm).trans
        (show e (e.symm f) * e (e.symm g) = e (e.symm f * e.symm g) by
          simpa only [e, sphereEvaluationEquiv_apply] using
            (sphereEvaluationHom_mul hq hl (e.symm f) (e.symm g)).symm)
    exact (h a).trans (h b).symm

private theorem isMonHom_sphereEvaluation_changeProducts (a b : CartesianMonoidalCategory H) :
    letI := b
    let A := @sphereEvaluationGrpObj _ _ _ _ _ a hq hl
    let B := sphereEvaluationGrpObj hq hl
    @IsMonHom _ _ b.toMonoidalCategory _ _ B.toMonObj (grpObjChangeProducts a b A).toMonObj (𝟙 E) := by
  let := b
  let A := @sphereEvaluationGrpObj _ _ _ _ _ a hq hl
  let B := sphereEvaluationGrpObj hq hl
  let B' := grpObjChangeProducts a b A
  have hm : @IsMonHom _ _ _ _ _ B.toMonObj B'.toMonObj (Iso.refl E).hom :=
    @isMonHom_of_comp_mul _ _ b E E B.toMonObj B'.toMonObj (Iso.refl E) (fun {_} f g ↦ by
      simp only [Iso.refl_hom, Category.comp_id]
      exact (sphereEvaluation_mul_changeProducts hq hl b a f g).trans
        (grpObjChangeProducts_mul a b A f g))
  exact hm

end

end HigherToposTheory.RelativeBandFunctor
