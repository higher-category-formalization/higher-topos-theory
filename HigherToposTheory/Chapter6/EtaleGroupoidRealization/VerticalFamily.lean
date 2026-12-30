module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ZeroFace
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.OneFace
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VerticalSlice
import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import HigherToposTheory.Chapter3.CocartesianSliceExponentials

/-!
HTT 6.3.5.13 (b″), pp. 625–626. Vertical transport on the whole zero face
of the relative slice and its compatibility with the projection to Z.
The terminal shift follows Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open ShiftSlice

set_option backward.isDefEq.respectTransparency false

/-- Lift time with the prescribed initial inclusion. Forgetting the slice gives
a single family over the shift transformation, with its two original legs. -/
private theorem verticalFamily {Z : SSet.{u}} (q : Z ⟶ Base)
    (hq : IsCocartesianFibration q) (β : Δ[1] ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (hp : IsCocartesianFibration (sliceMap q β h)) :
    let s := lifted q β h
    let p := sliceMap q β h
    let A := pullback p SSet.ι₀
    let a := pullback.snd p SSet.ι₀
    ∃ (H : A ⊗ Δ[1] ⟶ total q baseCylinder s) (F : A ⟶ pullback p SSet.ι₁),
      let K := H ≫ ShiftSlice.forget q baseCylinder s ≫ pullback.fst q baseCylinder
      SSet.ι₀ ≫ H = pullback.fst p SSet.ι₀ ∧
      H ≫ p = a ▷ Δ[1] ∧
      (∀ x : A _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H)) ∧
      F ≫ pullback.fst p SSet.ι₁ = SSet.ι₁ ≫ H ∧
      F ≫ pullback.snd p SSet.ι₁ = a ∧
      K ≫ q = a ▷ Δ[1] ≫ baseCylinder ∧
      SSet.ι₀ ≫ K = zeroForget q baseCylinder s shift zeroBase ≫ pullback.fst q shift ∧
      SSet.ι₁ ≫ K = F ≫ oneForget q baseCylinder s ∧
      ∀ x : A _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ K) := by
  intro s p A a
  let b := (β_ Δ[1] A).hom ≫ a ▷ Δ[1]
  have w : pullback.fst p SSet.ι₀ ≫ p =
      lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ (1 : Fin 2)) (𝟙 A) ≫ b := by
    unfold b
    rw [pullback.condition, stdSimplex.δ_one_eq_const, SSet.comp_const,
      ← Category.assoc, lift_braiding_hom]
    exact (SSet.ι₀_comp a).symm
  obtain ⟨L, hL, hLp, hv⟩ := MarkedSSet.exists_cocartesian_lift_leftCylinder hp
    (pullback.fst p SSet.ι₀) b w
  let H := (β_ A Δ[1]).hom ≫ L
  have h₀ : SSet.ι₀ ≫ H = pullback.fst p SSet.ι₀ := by
    unfold H
    rw [← Category.assoc, SSet.ι₀, lift_braiding_hom]
    rwa [stdSimplex.δ_one_eq_const, SSet.comp_const] at hL
  have hH : H ≫ p = a ▷ Δ[1] := by
    unfold H
    rw [Category.assoc, hLp]
    unfold b
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  have hV (x : A _⦋0⦌) : IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H) := by
    unfold H
    rw [← Category.assoc, lift_braiding_hom]
    exact hv x
  let F : A ⟶ pullback p SSet.ι₁ := pullback.lift (SSet.ι₁ ≫ H) a
    (by rw [Category.assoc, hH, SSet.ι₁_comp])
  refine ⟨H, F, h₀, hH, hV, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc H, Category.assoc (ShiftSlice.forget _ _ _), forget_leg,
      ← Category.assoc, hH]
  · rw [← Category.assoc, h₀, zeroForget_leg]
  · unfold F oneForget
    rw [pullback.lift_fst_assoc, Category.assoc SSet.ι₁ H]
  · intro x
    have he := forgetEdge q baseCylinder s hq _ (hV x)
    simpa only [Category.assoc] using
      (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hq
        (IsPullback.of_hasPullback q baseCylinder) _).1 he

-- Every lifted edge traverses the full interval, even at a fixed zero-face object.
example {Z : SSet.{u}} (q : Z ⟶ Base) (hq : IsCocartesianFibration q)
    (β : Δ[1] ⊗ Base ⟶ Z) (h : β ≫ q = β₀) (hp : IsCocartesianFibration (sliceMap q β h))
    (x : (pullback (sliceMap q β h) SSet.ι₀) _⦋0⦌) :
    ∃ e : Δ[1] ⟶ total q baseCylinder (lifted q β h),
      IsCocartesianEdge (sliceMap q β h) e ∧
      e ≫ sliceMap q β h ≫ snd Base Δ[1] = 𝟙 Δ[1] := by
  obtain ⟨H, _, _, hH, hv, _⟩ := verticalFamily q hq β h hp
  refine ⟨_, hv x, ?_⟩
  rw [Category.assoc, ← Category.assoc H, hH, whiskerRight_snd, lift_snd]

end HigherToposTheory.ShiftSection
