module

import HigherToposTheory.Chapter7.GeometricPointEtaleCoproducts

/-! The two component labels come from distinct points of the actual étale covering fold. -/

open CategoryTheory Opposite AlgebraicGeometry
open HigherToposTheory.HypercoverInitiality.GeometricPointEtale

universe u

noncomputable section

variable (K : Type u) [Field K] [IsSepClosed K]

example :
    let A := ULift.{u} Bool
    let B := PUnit.{u + 1}
    let f : A ⟶ B := TypeCat.ofHom fun _ ↦ PUnit.unit
    let T := copiesOver K A
    let a : T.left := (copyInclusion K (ULift.up false : A)).left (closedPoint K)
    let b : T.left := (copyInclusion K (ULift.up true : A)).left (closedPoint K)
    Sieve.ofArrows (fun _ : Unit ↦ T) (fun _ ↦ copiesMap K f) ∈
        Scheme.smallEtaleTopology (base K) (copiesOver K B) ∧
      a ≠ b ∧ (copiesMap K f).left a = (copiesMap K f).left b := by
  dsimp only
  obtain ⟨hcover, hne, _⟩ := moving_copyLabels K
  refine ⟨hcover, ?_, ?_⟩
  · intro h
    apply hne
    rw [copyLabel_apply, copyLabel_apply, chartComponentEquiv_apply, chartComponentEquiv_apply, h]
  · let f : ULift.{u} Bool ⟶ PUnit.{u + 1} := TypeCat.ofHom fun _ ↦ PUnit.unit
    have hcharts : copyInclusion K (ULift.up false) ≫ copiesMap K f =
        copyInclusion K (ULift.up true) ≫ copiesMap K f :=
      (copyInclusion_comp K f (ULift.up false)).trans
        (copyInclusion_comp K f (ULift.up true)).symm
    exact congrArg (fun (g : point K ⟶ copiesOver K PUnit.{u + 1}) ↦
      g.left (closedPoint K)) hcharts

end
