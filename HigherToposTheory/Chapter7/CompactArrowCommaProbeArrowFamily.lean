module

public import HigherToposTheory.Chapter7.CompactArrowCommaProbeComparison
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter4.FixedTargetSliceComparison

/-!
# The fixed-target family of compact probe arrows

A vertical mate with the actual endpoint coordinates defines a map of
families over the probe slice.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

/-- A vertical arrow cylinder over a fixed target and with the specified
endpoints defines a map into the strict family of arrows to the terminal
endpoint. This recovers both the probe projection and the underlying arrow. -/
theorem exists_probeArrowMap_of_fixedTargetCylinder
    {D K C B : SSet.{v}} (p : C ⟶ B) (b : B _⦋0⦌)
    (q : D ⟶ K) (m : D ⊗ (Δ[1] : SSet.{v}) ⟶ C) (hm : m ≫ p = SSet.const b) :
    let c₀ := SSet.const (X := (Δ[0] : SSet.{v})) b
    let V := pullback p c₀
    ∀ (a : K ⟶ V) (c : V _⦋0⦌)
      (_ : SSet.ι₀ ≫ m = q ≫ a ≫ pullback.fst p c₀)
      (_ : SSet.ι₁ ≫ m = SSet.const (X := D) c ≫ pullback.fst p c₀),
      let c₁ := SSet.const (X := (Δ[0] : SSet.{v})) c
      let s := fixedTargetSource c₁
      ∃ u : D ⟶ pullback s a,
        u ≫ pullback.snd s a = q ∧
        u ≫ pullback.fst s a ≫ pullback.fst (arrowEndpoint V 1) c₁ ≫
          (ihom (Δ[1] : SSet.{v})).map (pullback.fst p c₀) = horizontalArrowDiagram m := by
  intro c₀ V a c ha hc c₁ s
  let I := (Δ[1] : SSet.{v})
  let n : D ⊗ I ⟶ V := pullback.lift m (stdSimplex.isTerminalObj₀.from _) (by rw [hm, SSet.comp_const])
  have hn : n ≫ pullback.fst p c₀ = m := pullback.lift_fst _ _ _
  have hn₀ : SSet.ι₀ ≫ n = q ≫ a := by
    apply pullback.hom_ext
    · rw [Category.assoc, hn, ha, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hn₁ : SSet.ι₁ ≫ n = SSet.const c := by
    apply pullback.hom_ext
    · rw [Category.assoc, hn, hc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let e : D ⟶ fixedTargetArrowFiber c₁ := pullback.lift (horizontalArrowDiagram n)
    (stdSimplex.isTerminalObj₀.from D) (by
      rw [horizontalArrowDiagram_endpoint_one, hn₁, SSet.comp_const])
  have he : e ≫ pullback.fst (arrowEndpoint V 1) c₁ = horizontalArrowDiagram n := pullback.lift_fst _ _ _
  have hs : e ≫ s = q ≫ a := by
    change e ≫ pullback.fst (arrowEndpoint V 1) c₁ ≫ arrowEndpoint V 0 = _
    rw [← Category.assoc, he, horizontalArrowDiagram_endpoint_zero, hn₀]
  let u : D ⟶ pullback s a := pullback.lift e q hs
  refine ⟨u, pullback.lift_snd _ _ _, ?_⟩
  have hu : u ≫ pullback.fst s a = e := pullback.lift_fst _ _ _
  rw [← Category.assoc u, hu, ← Category.assoc e, he]
  apply uncurry_injective
  rw [uncurry_natural_right]
  simp only [horizontalArrowDiagram, uncurry_curry, Category.assoc, hn]

end
end HigherToposTheory
