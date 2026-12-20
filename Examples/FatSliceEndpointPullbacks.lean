import HigherToposTheory.Chapter4.FatSliceEndpointPullbacks
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-! The printed one-endpoint fibers in HTT 5.4.5.13 and 5.4.6.7 admit cylinders with a
nonconstant free end. The two branches of each cylinder are maps of the actual interval:
one is constant and the other is the edge from zero to one. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint uncurry_functionSpaceDiagramPoint)
open scoped Simplicial

namespace HigherToposTheory.Examples.FatSliceEndpointPullbacks

noncomputable section

private abbrev D : SSet.{0} := (Functor.const _).obj Bool
private abbrev I : SSet.{0} := Δ[1]
private abbrev P : SSet.{0} := Δ[0]

private def vertex (i : Fin 2) : I _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm i
private def fixed (i : Fin 2) : D ⟶ I := SSet.const (vertex i)

private def branches (left right : I ⟶ I) : D ⊗ I ⟶ I where
  app n := TypeCat.ofHom (fun x ↦ if (show Bool from x.1) then right.app n x.2 else left.app n x.2)
  naturality n m k := by
    ext ⟨b, t⟩
    cases b
    · exact NatTrans.naturality_apply left k t
    · exact NatTrans.naturality_apply right k t

private def underCylinder : D ⊗ I ⟶ I := branches (SSet.const (vertex 0)) (𝟙 I)
private def overCylinder : D ⊗ I ⟶ I := branches (𝟙 I) (SSet.const (vertex 1))
private def mixed : D ⟶ I := SSet.ι₀ ≫ branches (SSet.const (vertex 0)) (SSet.const (vertex 1))

private theorem under_zero : SSet.ι₀ ≫ underCylinder = fixed 0 := by
  ext n b
  cases b <;> rfl

private theorem under_one : SSet.ι₁ ≫ underCylinder = mixed := by
  ext n b
  cases b <;> rfl

private theorem over_zero : SSet.ι₀ ≫ overCylinder = mixed := by
  ext n b
  cases b <;> rfl

private theorem over_one : SSet.ι₁ ≫ overCylinder = fixed 1 := by
  ext n b
  cases b <;> rfl

private theorem mixed_ne_constant (c : P ⟶ I) :
    mixed ≠ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : D ⟶ P) ≫ c := by
  intro h
  have h₀ := NatTrans.congr_app h (op ⦋0⦌)
  have hz := congrArg (fun f : D.obj (op ⦋0⦌) ⟶ I.obj (op ⦋0⦌) ↦ f false) h₀
  have ho := congrArg (fun f : D.obj (op ⦋0⦌) ⟶ I.obj (op ⦋0⦌) ↦ f true) h₀
  have h01 : vertex 0 = vertex 1 := hz.trans ho.symm
  exact (by decide : (0 : Fin 2) ≠ 1) (SSet.stdSimplex.obj₀Equiv.symm.injective h01)

private theorem uncurry_diagramPoint {B : SSet.{0}} (d : B ⟶ I) :
    uncurry (functionSpaceDiagramPoint d) = fst B P ≫ d := by
  have h : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : P ⟶ P) = 𝟙 P :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using uncurry_functionSpaceDiagramPoint d P

private theorem cylinderPoint_restrict (d : D ⊗ I ⟶ I) (e : D ⟶ D ⊗ I) :
    functionSpaceDiagramPoint d ≫ (pre e).app I = functionSpaceDiagramPoint (e ≫ d) := by
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_diagramPoint, uncurry_diagramPoint,
    CartesianMonoidalCategory.whiskerRight_fst_assoc]

private theorem mixed_point_ne_constant (c : P ⟶ I) :
    functionSpaceDiagramPoint mixed ≠ c ≫ curry (snd D I) := by
  intro h
  have hm := congrArg uncurry h
  rw [uncurry_diagramPoint, uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd] at hm
  have he := congrArg (fun f ↦
    CartesianMonoidalCategory.lift (𝟙 D) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ f) hm
  exact mixed_ne_constant c (by simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst_assoc,
    CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp] using he)

/-- The original lower-end fiber contains this cylinder, which cannot come from a fat cocone. -/
example :
    (∃ x : P ⟶ pullback ((pre (SSet.ι₀ (X := D))).app I) (functionSpaceDiagramPoint (fixed 0)),
      x ≫ pullback.fst _ _ = functionSpaceDiagramPoint underCylinder) ∧
      ¬ ∃ x : P ⟶ fatUndercategory (fixed 0),
        x ≫ fatUndercategoryCylinder (fixed 0) = functionSpaceDiagramPoint underCylinder := by
  constructor
  · exact ⟨pullback.lift (functionSpaceDiagramPoint underCylinder) (𝟙 P) (by
      rw [cylinderPoint_restrict, under_zero, Category.id_comp]), pullback.lift_fst _ _ _⟩
  · rintro ⟨x, hx⟩
    have h := congrArg (fun f ↦ x ≫ f ≫ snd _ _)
      (isPullback_fatUndercategoryEndpoints (fixed 0)).w
    simp only [Category.assoc, fatUndercategoryEndpointValues, fatSliceEndpointRestrictions,
      CartesianMonoidalCategory.lift_snd] at h
    rw [← Category.assoc x (fatUndercategoryCylinder (fixed 0)), hx, cylinderPoint_restrict, under_one] at h
    exact mixed_point_ne_constant (x ≫ fatUndercategoryProjection (fixed 0))
      (by simpa only [Category.assoc] using h.symm)

/-- The original upper-end fiber contains the dual cylinder, which cannot come from a fat cone. -/
example :
    (∃ x : P ⟶ pullback ((pre (SSet.ι₁ (X := D))).app I) (functionSpaceDiagramPoint (fixed 1)),
      x ≫ pullback.fst _ _ = functionSpaceDiagramPoint overCylinder) ∧
      ¬ ∃ x : P ⟶ fatOvercategory (fixed 1),
        x ≫ fatOvercategoryCylinder (fixed 1) = functionSpaceDiagramPoint overCylinder := by
  constructor
  · exact ⟨pullback.lift (functionSpaceDiagramPoint overCylinder) (𝟙 P) (by
      rw [cylinderPoint_restrict, over_one, Category.id_comp]), pullback.lift_fst _ _ _⟩
  · rintro ⟨x, hx⟩
    have h := congrArg (fun f ↦ x ≫ f ≫ fst _ _)
      (isPullback_fatOvercategoryEndpoints (fixed 1)).w
    simp only [Category.assoc, fatOvercategoryEndpointValues, fatSliceEndpointRestrictions,
      CartesianMonoidalCategory.lift_fst] at h
    rw [← Category.assoc x (fatOvercategoryCylinder (fixed 1)), hx, cylinderPoint_restrict, over_zero] at h
    exact mixed_point_ne_constant (x ≫ fatOvercategoryProjection (fixed 1))
      (by simpa only [Category.assoc] using h.symm)

end

end HigherToposTheory.Examples.FatSliceEndpointPullbacks
