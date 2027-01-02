module
import HigherToposTheory.Chapter1.NerveHornFillers
import Mathlib.CategoryTheory.Discrete.Basic

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

namespace B44Regression

private def swap : Discrete Bool ⥤ Discrete Bool :=
  Discrete.functor (fun b ↦ Discrete.mk (!b))

private theorem swap_comp : swap ⋙ swap = 𝟭 (Discrete Bool) := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  cases x with
  | mk b => cases b <;> rfl

private def swapCatIso : Cat.of (Discrete Bool) ≅ Cat.of (Discrete Bool) where
  hom := swap.toCatHom
  inv := swap.toCatHom
  hom_inv_id := Cat.ext swap_comp
  inv_hom_id := Cat.ext swap_comp

private def swapNerveIso : nerve (Discrete Bool) ≅ nerve (Discrete Bool) :=
  nerveFunctor.mapIso swapCatIso

private def simplex (b : Bool) : (Δ[2] : SSet.{0}) ⟶ nerve (Discrete Bool) :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₂ (𝟙 (Discrete.mk b)) (𝟙 (Discrete.mk b)))

private def horn (b : Bool) : (Λ[2, 1] : SSet.{0}) ⟶ nerve (Discrete Bool) :=
  Λ[2, 1].ι ≫ simplex b

private def firstLabel (g : (Δ[2] : SSet.{0}) ⟶ nerve (Discrete Bool)) : Bool :=
  ((SSet.yonedaEquiv g).obj 0).as

private theorem simplex_eval (b : Bool) :
    SSet.yonedaEquiv (simplex b) =
      ComposableArrows.mk₂ (𝟙 (Discrete.mk b)) (𝟙 (Discrete.mk b)) :=
  (SSet.yonedaEquiv (X := nerve (Discrete Bool)) (n := ⦋2⦌)).apply_symm_apply _

private theorem firstLabel_simplex (b : Bool) : firstLabel (simplex b) = b := by
  unfold firstLabel
  rw [simplex_eval]
  rfl

private theorem firstLabel_swap (b : Bool) :
    firstLabel (simplex b ≫ swapNerveIso.hom) = !b := by
  unfold firstLabel
  rw [SSet.yonedaEquiv_comp]
  change ((SSet.yonedaEquiv (simplex b) ⋙ swap).obj 0).as = !b
  rw [simplex_eval]
  rfl

/-- The same nonidentity nerve isomorphism must transport both labels without
altering the chosen horn or the original (untransported) filler. -/
theorem movingFiller (b : Bool) :
    ∃! g : (Δ[2] : SSet.{0}) ⟶ nerve (Discrete Bool),
      Λ[2, 1].ι ≫ g = horn b ∧ firstLabel g = b ∧
        firstLabel (g ≫ swapNerveIso.hom) = !b := by
  obtain ⟨g, hg, unique⟩ := existsUnique_innerHornFiller_of_iso_nerve swapNerveIso
    (n := 2) (i := 1) (by decide) (by decide) (horn b)
  have h : simplex b = g := unique _ rfl
  exact ⟨g, ⟨hg, h ▸ firstLabel_simplex b, h ▸ firstLabel_swap b⟩,
    fun g' hg' ↦ unique _ hg'.1⟩

/-- Different labelled horns cannot be assigned one common filler. -/
theorem noCommonFiller :
    ¬∃ g : (Δ[2] : SSet.{0}) ⟶ nerve (Discrete Bool),
      Λ[2, 1].ι ≫ g = horn false ∧ Λ[2, 1].ι ≫ g = horn true := by
  rintro ⟨g, h₀, h₁⟩
  have fill₀ := existsUnique_innerHornFiller_of_iso_nerve swapNerveIso
    (n := 2) (i := 1) (by decide) (by decide) (horn false)
  have fill₁ := existsUnique_innerHornFiller_of_iso_nerve swapNerveIso
    (n := 2) (i := 1) (by decide) (by decide) (horn true)
  have hg₀ : g = simplex false := fill₀.unique h₀ rfl
  have hg₁ : g = simplex true := fill₁.unique h₁ rfl
  have e := congrArg firstLabel (hg₀.symm.trans hg₁)
  exact Bool.false_ne_true (by simpa only [firstLabel_simplex] using e)

end B44Regression
