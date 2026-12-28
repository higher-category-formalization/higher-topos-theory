module

import all HigherToposTheory.Chapter7.HypercoverCoefficientZigzag
import all Examples.HypercoverMappingTransformations
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import LeanFormalizations.Quasicategories.ExInfinityUnitMonomorphism

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisFullDHI

open HypercoverColimit HoyoisLocalizedComparison

noncomputable section

universe u

variable {C : Type u} [SmallCategory C]

/-- The coefficient maps into the completed coordinate by constant families. -/
private def completedCoefficientCoaugmentation (A K : SSet.{u}) :
    K ⟶ (ihom (exInfinity.obj A)).obj K :=
  (unitNatIso.app K).hom ≫ (pre (toUnit (exInfinity.obj A))).app K

private theorem uncurry_unit (K : SSet.{u}) :
    uncurry (unitNatIso.app K).hom = (λ_ K).hom := by
  change uncurry (curry (λ_ K).hom) = _
  exact uncurry_curry _

private theorem coaugmentation_uncurry (A K : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (k : K.obj n) :
    uncurry (SSet.yonedaEquiv.symm
      (((completedCoefficientCoaugmentation A K ≫ (pre (exInfinityUnit.app A)).app K).app n) k)) =
      snd A (stdSimplex.obj n.unop) ≫ SSet.yonedaEquiv.symm k := by
  let q := completedCoefficientCoaugmentation A K ≫ (pre (exInfinityUnit.app A)).app K
  have hq : q = (unitNatIso.app K).hom ≫ (pre (toUnit A)).app K := by
    simp only [q, completedCoefficientCoaugmentation, Category.assoc, ← NatTrans.comp_app,
      ← pre_map, comp_toUnit, Functor.id_obj]
  calc
    _ = uncurry (SSet.yonedaEquiv.symm k ≫ q) :=
      congrArg (fun f : stdSimplex.obj n.unop ⟶ (ihom A).obj K ↦ uncurry f)
        (SSet.yonedaEquiv_symm_comp k q).symm
    _ = _ := by
      rw [hq, ← Category.assoc, uncurry_pre_app, uncurry_natural_left, uncurry_unit,
        leftUnitor_naturality, ← Category.assoc]
      exact congrArg (fun f : A ⊗ stdSimplex.obj n.unop ⟶ stdSimplex.obj n.unop ↦
        f ≫ SSet.yonedaEquiv.symm k) (whiskerRight_toUnit_comp_leftUnitor_hom A _)

/-- In every degree the coaugmentation is the same coefficient simplex at every site object. -/
private theorem strictCoefficientComparison_coaugmentation_app (U : Cᵒᵖ ⥤ SSet.{u}) (K : SSet.{u})
    (n : SimplexCategoryᵒᵖ) (k : K.obj n) (V : Cᵒᵖ) :
    (((completedCoefficientCoaugmentation (colimit U) K ≫
        strictCoefficientComparison U K).app n) k).app V =
      snd (U.obj V) (stdSimplex.obj n.unop) ≫ SSet.yonedaEquiv.symm k := by
  let q := completedCoefficientCoaugmentation (colimit U) K ≫
    (pre (exInfinityUnit.app (colimit U))).app K
  refine (congrArg
    (fun g : K ⟶ simplicialPresheafMappingSpace U ((Functor.const Cᵒᵖ).obj K) ↦
      (g.app n k).app V)
    (Category.assoc (completedCoefficientCoaugmentation (colimit U) K)
      ((pre (exInfinityUnit.app (colimit U))).app K) (colimitMappingIso U K).inv).symm).trans
    ((colimitMappingIso_inv_app U K n (q.app n k) V).trans ?_)
  exact (congrArg (fun f : colimit U ⊗ stdSimplex.obj n.unop ⟶ K ↦
    colimit.ι U V ▷ stdSimplex.obj n.unop ≫ f) (coaugmentation_uncurry (colimit U) K n k)).trans
    (whiskerRight_snd_assoc _ _ _)

/-- The original derived coefficient coordinate retains the marked Boolean change
after completion. Its strict coordinate reads the constant family at the actual cover. -/
theorem derivedCoefficientCoordinate_moves :
    completedCoefficientCoaugmentation (colimit W) K ≫
      derivedCoefficientCoordinate W K ≫
      exInfinity.map (simplicialPresheafMappingPostcomp W flip) ≠
      completedCoefficientCoaugmentation (colimit W) K ≫ derivedCoefficientCoordinate W K := by
  intro h
  let q := completedCoefficientCoaugmentation (colimit W) K ≫ strictCoefficientComparison W K
  let f := simplicialPresheafMappingPostcomp W flip
  have h' : (q ≫ f) ≫ exInfinityUnit.app _ = q ≫ exInfinityUnit.app _ := by
    have hn := exInfinityUnit.naturality f
    change f ≫ exInfinityUnit.app (simplicialPresheafMappingSpace W (constantCoefficient K)) =
      exInfinityUnit.app (simplicialPresheafMappingSpace W (constantCoefficient K)) ≫ exInfinity.map f at hn
    calc
      _ = (q ≫ exInfinityUnit.app (simplicialPresheafMappingSpace W (constantCoefficient K))) ≫ exInfinity.map f :=
        (Category.assoc q f _).trans ((congrArg (q ≫ ·) hn).trans (Category.assoc q _ _).symm)
      _ = completedCoefficientCoaugmentation (colimit W) K ≫
          derivedCoefficientCoordinate W K ≫ exInfinity.map f :=
        (congrArg (· ≫ exInfinity.map f) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)
      _ = completedCoefficientCoaugmentation (colimit W) K ≫ derivedCoefficientCoordinate W K := h
      _ = _ := (Category.assoc _ _ _).symm
  let := mono_exInfinityUnit_app (simplicialPresheafMappingSpace W (constantCoefficient K))
  have h'' := (cancel_mono (exInfinityUnit.app (simplicialPresheafMappingSpace W (constantCoefficient K)))).mp h'
  let eval (b : K ⟶ simplicialPresheafMappingSpace W (constantCoefficient K)) : Bool :=
    ((b.app (op ⦋0⦌) false).app (op base)).app (op ⦋0⦌)
      (𝟙 base, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0})))
  have h₀ : eval q = false := by
    unfold eval q
    rw [strictCoefficientComparison_coaugmentation_app W K]
    rfl
  have h₁ : eval (q ≫ f) = true := by
    change (((q.app (op ⦋0⦌) false).app (op base) ≫
      ((Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom Bool.not))).app
        (op ⦋0⦌)) (𝟙 base, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))) = true
    unfold q
    rw [strictCoefficientComparison_coaugmentation_app W K]
    rfl
  exact Bool.noConfusion (h₁.symm.trans ((congrArg eval h'').trans h₀))

end

end HigherToposTheory.HoyoisFullDHI
