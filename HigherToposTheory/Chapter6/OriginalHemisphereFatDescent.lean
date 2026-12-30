module

import all HigherToposTheory.Chapter6.OriginalHemisphereChartDescent
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter4.FatJoinFibres
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction

/-!
# Global extension of cones from chart tests

For the transported cone of HTT Remark 6.5.1.5 (p. 660), the inclusion
is the right summand of the fat cone on the sphere with its marked arrow.
The conclusion concerns restriction itself, not its image on components.
-/

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

variable {K B C D : SSet.{u}}

private def terminalFatCones (p : K ⟶ ⊤_ SSet.{u}) : IsTerminal (fatOvercategory p) :=
  IsTerminal.ofUniqueHom
    (fun A => (fatOvercategoryHomEquiv p A).symm ⟨terminal.from _, terminal.hom_ext _ _⟩)
    (fun A _ => (fatOvercategoryHomEquiv p A).injective (Subtype.ext (terminal.hom_ext _ _)))

variable [D.Quasicategory]

private theorem chartFatRestriction_right (p : B ⟶ D) (j : K ⟶ B) [Mono j] :
    rightFibrations (fatOvercategoryChange (r := j ≫ p) p j (𝟙 D) (by simp)) := by
  let q := terminal.from D
  have hq := (quasicategory_iff_categoricalFibrations_terminal_from D).mp inferInstance
  have hr := (isRightFibration_iff_rightFibrations _).mp
    (isRightFibration_fatOvercategoryRelativeComparison j p q hq)
  let k := fatOvercategoryChange (r := j ≫ p ≫ q) (p ≫ q) j (𝟙 _) (by simp)
  have : IsIso k := isIso_of_isTerminal (terminalFatCones _) (terminalFatCones _) k
  rw [← fatOvercategoryRelativeComparison_fst j p q]
  exact rightFibrations.comp_mem _ _ hr (rightFibrations.of_isPullback
    (IsPullback.of_hasPullback _ k).flip (rightFibrations.of_isIso k))

/-- Convert chart tests on the actual fixed-apex fibers into a global
trivial Kan fibration of fat cones. In particular `p` may be the glued
cone, and `j` either inclusion into its fat join. -/
theorem fatRestriction_descent [C.Quasicategory] (J : C ⟶ D) (hJ : categoricalEquivalences J)
    (p : B ⟶ D) (j : K ⟶ B) [Mono j] (d : K ⟶ D) (w : j ≫ p = d)
    (h : ∀ a : C _⦋0⦌, IsIso (toKanHomotopyCategory.map
      (kanPullbackMapOver (fatOvercategoryChange (r := d) p j (𝟙 D) (by rw [Category.comp_id, w]))
        (show _ ≫ fatOvercategoryProjection d = fatOvercategoryProjection p by
          rw [fatOvercategoryChange_projection, Category.comp_id])
        (SSet.const (X := (Δ[0] : SSet.{u})) (J.app _ a))))) :
    trivialKanFibrations (fatOvercategoryChange (r := d) p j (𝟙 D) (by rw [Category.comp_id, w])) := by
  subst d
  refine chartRestriction_descent (p := fatOvercategoryProjection p)
    (q := fatOvercategoryProjection (j ≫ p)) (by rw [fatOvercategoryChange_projection, Category.comp_id])
    ((isRightFibration_iff_rightFibrations _).mp (isRightFibration_fatOvercategoryProjection _))
    ((isRightFibration_iff_rightFibrations _).mp (isRightFibration_fatOvercategoryProjection _))
    (chartFatRestriction_right p j) J hJ fun v => ?_
  obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
  rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  exact h a

end

end HigherToposTheory.RelativeHomotopyBoundary
