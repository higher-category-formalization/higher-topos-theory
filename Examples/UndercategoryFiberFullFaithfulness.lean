import HigherToposTheory.Chapter2.UndercategoryFiberFullFaithfulness
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse simplicialJoinStdIso_zero_zero_inl
    simplicialJoinStdIso_zero_zero_inr)
open scoped CategoryTheory.Prod Simplicial

namespace UndercategoryFiberFullFaithfulnessExamples

noncomputable section

private abbrev Shape : SSet.{0} := (Λ[2, 1] : SSet.{0})

/-- The full subcategory of `[2]` on the vertices `0` and `2`. -/
private def ends : Fin 2 ⥤ Fin 3 :=
  Monotone.functor (f := ![0, 2]) (by decide)

private def ends_fullyFaithful : ends.FullyFaithful where
  preimage {a b} f := homOfLE (by
    have h : ∀ a b : Fin 2, (![0, 2] : Fin 2 → Fin 3) a ≤ ![0, 2] b → a ≤ b := by decide
    exact h a b (leOfHom f))

private def diagram : Shape ⟶ nerve (Fin 2) :=
  Λ[2, 1].ι ≫ SSet.yonedaEquiv.symm
    (ComposableArrows.mk₂ (homOfLE (le_refl (0 : Fin 2))) (homOfLE (Fin.zero_le (1 : Fin 2))))

-- The diagram is an inner horn whose second edge is `0 → 1`. The inclusion misses the
-- vertex `1` of `[2]`, so it is not an equivalence, and its fibers still agree.
example : HasSimplicialHomotopyInverse
    (simplicialUndercategoryFiberPostcomp diagram (nerveMap ends)
      (SSet.const (nerveEquiv.symm (1 : Fin 2)))) :=
  (isFullyFaithful_nerveMap ends_fullyFaithful)
    |>.hasSimplicialHomotopyInverse_undercategoryFiberPostcomp diagram _

private abbrev collapse : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
private abbrev one : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev zero : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

-- Full faithfulness cannot be dropped. Under the constant horn at `1` there is no cocone
-- with apex `0`, while every horn in the point has one.
example : ¬ HasSimplicialHomotopyInverse
    (simplicialUndercategoryFiberPostcomp (SSet.const one : Shape ⟶ Δ[1]) collapse
      (SSet.const zero)) := by
  rintro ⟨t, -, -⟩
  let p : Shape ⟶ Δ[1] := SSet.const one
  let c : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategoryFiber (p ≫ collapse)
      (SSet.const zero ≫ collapse) :=
    pullback.lift ((simplicialUndercategoryHomEquiv _ _).symm
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩) (𝟙 _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let z := c ≫ t ≫ pullback.fst (simplicialUndercategoryProjection p) (SSet.const zero)
  let v : (Δ[0] : SSet.{0}) ⟶ Shape := stdSimplex.δ 0 ≫ horn₂₁.ι₀₁
  let e : simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ≅ Δ[1] :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso.{0} 0 0
  have he₀ : simplicialJoinInl Δ[0] Δ[0] ≫ e.hom = stdSimplex.δ 1 :=
    simplicialJoinStdIso_zero_zero_inl
  have he₁ : simplicialJoinInr Δ[0] Δ[0] ≫ e.hom = stdSimplex.δ 0 :=
    simplicialJoinStdIso_zero_zero_inr
  let F := simplicialUndercategoryHomEquiv p Δ[0] z
  let f := e.inv ≫ simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫ F.val
  have source : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const one := by
    rw [← he₀, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
      simplicialJoinInl_naturality, Category.assoc, F.property, SSet.comp_const]
  have target : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const zero := by
    rw [← he₁, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
      simplicialJoinInr_naturality, Category.id_comp, ← simplicialUndercategoryProjection_homEquiv]
    simp only [z, Category.assoc, pullback.condition, SSet.comp_const]
  let edge : Edge one zero := ⟨yonedaEquiv f, by
    change (Δ[1] : SSet.{0}).δ 1 (yonedaEquiv f) = one
    rw [← stdSimplex.yonedaEquiv_δ_comp, source, SSet.yonedaEquiv_const], by
    change (Δ[1] : SSet.{0}).δ 0 (yonedaEquiv f) = zero
    rw [← stdSimplex.yonedaEquiv_δ_comp, target, SSet.yonedaEquiv_const]⟩
  exact (by decide : ¬ (1 : Fin 2) ≤ 0)
    (le_of_hom_homotopyCategory_stdSimplex (SSet.HomotopyCategory.homMk edge))

end

end UndercategoryFiberFullFaithfulnessExamples
