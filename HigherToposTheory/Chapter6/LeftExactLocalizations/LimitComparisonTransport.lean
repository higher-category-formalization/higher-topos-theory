module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.SuppliedConeComparison
public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst)
open LeanFormalizations.Quasicategories (nonempty_invStruct_iff_exists_coherentIso_extension)
open scoped Simplicial

universe u

namespace HigherToposTheory

open Chapter5.ArrowLimits
open EquivalenceCylinderBoundaryReduction

set_option backward.isDefEq.respectTransparency false in
/-- An actual transformation whose components are equivalences transports the
limit property between its two given endpoint cones. -/
theorem isLimitDiagram_iff_of_equivalenceCylinder {K C : SSet.{u}} [C.Quasicategory]
    (H : sJoin (Δ[0] : SSet.{u}) K ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (hH : IsEquivalenceCylinder H) :
    IsLimitDiagram (SSet.ι₀ ≫ H) ↔ IsLimitDiagram (SSet.ι₁ ≫ H) := by
  let A := sJoin (Δ[0] : SSet.{u}) K
  let e : (Δ[1] : SSet.{u}) ⟶ SSet.coherentIso.{u} :=
    SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge
  have hInv : Nonempty (Edge.mk' (SSet.yonedaEquiv (curry H))).InvStruct :=
    (isIso_homMk_iff_nonempty_invStruct _).1 hH
  obtain ⟨F, hF⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension (curry H)).1 hInv
  change e ≫ F = curry H at hF
  let Q : A ⊗ SSet.coherentIso.{u} ⟶ C := uncurry F
  have hQ : A ◁ e ≫ Q = H := by
    change A ◁ e ≫ uncurry F = H
    rw [← uncurry_natural_left, hF, uncurry_curry]
  have he₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ (Δ[1] : SSet.{u})) ≫ e =
      SSet.const coherentIso.x₀ := by
    have hface : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const coherentIso.x₀ := by
      dsimp only [e]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]
    conv_lhs => rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from A), ← stdSimplex.δ_one_eq_const, Category.assoc, hface, SSet.comp_const]
  have he₁ : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : A ⟶ (Δ[1] : SSet.{u})) ≫ e =
      SSet.const coherentIso.x₁ := by
    have hface : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const coherentIso.x₁ := by
      dsimp only [e]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]
    conv_lhs => rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from A), ← stdSimplex.δ_zero_eq_const, Category.assoc, hface, SSet.comp_const]
  have hi₀ : (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ≫ A ◁ e =
      lift (𝟙 A) (SSet.const coherentIso.x₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd, SSet.ι₀_snd_assoc] using he₀
  have hi₁ : (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ≫ A ◁ e =
      lift (𝟙 A) (SSet.const coherentIso.x₁) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd, SSet.ι₁_snd_assoc] using he₁
  rw [← hQ, ← Category.assoc, ← Category.assoc, hi₀, hi₁]
  exact isLimitDiagram_iff_of_coherentCylinder Q

end HigherToposTheory
