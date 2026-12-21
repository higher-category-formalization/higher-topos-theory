module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.LeftUnitVertex
public import LeanFormalizations.Quasicategories.RightMappingSpaces

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits MonoidalClosed MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (homFiberAtVertexEquiv vertexFiberMap)
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

private abbrev Pt := (Δ[0] : SSet.{u})

/-- Parameterized maps in the strict fiber over an actual given diagram. -/
def fixedRestrictionHomEquiv {C P X K : SSet.{u}} (s : C ⟶ P) (x : C ⟶ X) :
    (K ⟶ fixedRestriction s (SSet.yonedaEquiv (curry (fst C Pt ≫ x)))) ≃
      { b : P ⊗ K ⟶ X // s ▷ K ≫ b = fst C K ≫ x } := by
  let z := SSet.yonedaEquiv (curry (fst C Pt ≫ x))
  have hConst : uncurry (SSet.const (X := K) z) = fst C K ≫ x := by
    have hp : (SSet.const (X := Pt) z : Pt ⟶ (ihom C).obj X) = curry (fst C Pt ≫ x) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from K), hp, uncurry_natural_left,
      uncurry_curry, whiskerLeft_fst_assoc]
  refine (homFiberAtVertexEquiv ((pre s).app X) z).trans ?_
  exact {
    toFun := fun a ↦ ⟨uncurry a.val, by
      rw [← uncurry_pre_app, a.property, hConst]⟩
    invFun := fun b ↦ ⟨curry b.val, by
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_curry, b.property, hConst]⟩
    left_inv := fun a ↦ Subtype.ext (curry_uncurry a.val)
    right_inv := fun b ↦ Subtype.ext (uncurry_curry b.val) }

/-- The representative is obtained by uncurrying the pullback's first projection. -/
theorem fixedRestrictionHomEquiv_val {C P X K : SSet.{u}} (s : C ⟶ P) (x : C ⟶ X)
    (a : K ⟶ fixedRestriction s (SSet.yonedaEquiv (curry (fst C Pt ≫ x)))) :
    (fixedRestrictionHomEquiv s x a).val = uncurry (a ≫ pullback.fst _ _) := by
  rfl

theorem fixedRestrictionHomEquiv_naturality {C P X K L : SSet.{u}}
    (s : C ⟶ P) (x : C ⟶ X) (j : L ⟶ K)
    (a : K ⟶ fixedRestriction s (SSet.yonedaEquiv (curry (fst C Pt ≫ x)))) :
    (fixedRestrictionHomEquiv s x (j ≫ a)).val =
      P ◁ j ≫ (fixedRestrictionHomEquiv s x a).val := by
  simp only [fixedRestrictionHomEquiv_val, Category.assoc, uncurry_natural_left]

private abbrev diagramVertex {C X : SSet.{u}} (x : C ⟶ X) :=
  SSet.yonedaEquiv (curry (fst C Pt ≫ x))

/-- The vertex represented by a map with the prescribed source restriction. -/
def fixedRestrictionVertex {C P X : SSet.{u}} (s : C ⟶ P) (x : C ⟶ X)
    (h : P ⟶ X) (eq : s ≫ h = x) : (fixedRestriction s (diagramVertex x)) _⦋0⦌ :=
  SSet.yonedaEquiv ((fixedRestrictionHomEquiv (K := Pt) s x).symm
    ⟨fst P Pt ≫ h, by rw [whiskerRight_fst_assoc, eq]⟩)

theorem fixedRestrictionVertex_spec {C P X : SSet.{u}} (s : C ⟶ P) (x : C ⟶ X)
    (h : P ⟶ X) (eq : s ≫ h = x) :
    (fixedRestrictionHomEquiv s x
      (SSet.yonedaEquiv.symm (fixedRestrictionVertex s x h eq))).val = fst P Pt ≫ h := by
  rw [fixedRestrictionVertex, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem fixedRestrictionVertex_map {C P Q X : SSet.{u}}
    (s : C ⟶ P) (j : P ⟶ Q) (x : C ⟶ X) (h : Q ⟶ X) (eq : (s ≫ j) ≫ h = x) :
    (fixedRestrictionMap s j (diagramVertex x)).app _ (fixedRestrictionVertex (s ≫ j) x h eq) =
      fixedRestrictionVertex s x (j ≫ h) ((Category.assoc _ _ _).symm.trans eq) := by
  let v := SSet.yonedaEquiv.symm (fixedRestrictionVertex (s ≫ j) x h eq)
  have hYoneda :
      SSet.yonedaEquiv (v ≫ fixedRestrictionMap s j (diagramVertex x)) =
        (fixedRestrictionMap s j (diagramVertex x)).app _
          (fixedRestrictionVertex (s ≫ j) x h eq) := by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (fun y ↦ (fixedRestrictionMap s j (diagramVertex x)).app _ y)
      (Equiv.apply_symm_apply _ _)
  rw [← hYoneda]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply (fixedRestrictionHomEquiv s x).injective
  apply Subtype.ext
  rw [fixedRestrictionVertex_spec, fixedRestrictionHomEquiv_val, Category.assoc]
  unfold fixedRestrictionMap vertexFiberMap
  rw [pullback.lift_fst]
  rw [← Category.assoc, uncurry_pre_app]
  have hv := fixedRestrictionVertex_spec (s ≫ j) x h eq
  rw [fixedRestrictionHomEquiv_val] at hv
  rw [show uncurry (v ≫ pullback.fst _ _) = fst Q Pt ≫ h from hv,
    whiskerRight_fst_assoc]

theorem fixedRestrictionVertex_transport {C P X : SSet.{u}} {s t : C ⟶ P} (e : s = t)
    (x : C ⟶ X) (h : P ⟶ X) (eq : s ≫ h = x) :
    (e ▸ fixedRestrictionVertex s x h eq) =
      fixedRestrictionVertex t x h (e ▸ eq) := by subst t; rfl

theorem leftUnitVertex_eq_fixedRestrictionVertex {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    leftUnitVertex η = fixedRestrictionVertex (LeftExtensionCylinder.sourceIn f) (𝟙 C)
      (leftUnitExtension η) (leftUnitExtension_source η) := by
  apply SSet.yonedaEquiv.symm.injective
  let s := LeftExtensionCylinder.sourceIn f
  unfold leftUnitVertex
  rw [Equiv.symm_apply_apply]
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    apply uncurry_injective
    rw [uncurry_curry]
    exact (fixedRestrictionVertex_spec s (𝟙 C) _ _).symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _


end
end HigherToposTheory.AdjointFunctorCategories
