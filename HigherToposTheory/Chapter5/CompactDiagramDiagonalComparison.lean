module

public import HigherToposTheory.Chapter4.FatUndercategory
public import HigherToposTheory.Chapter5.DiagonalCofinal
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# The constant-diagram pullback of the fat undercategory

This is the isomorphism `C_{p/} ≅ C ×_{Fun(K, C)} Fun(K, C)_{P/}` used in the
proof of HTT Corollary 5.3.4.14, stated for the fat undercategory. The strict
comparison is independent of the choice of compactness test.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {K C : SSet.{u}}

/-- The shared diagram point is the curry of projection followed by the
original map. -/
theorem functionSpaceDiagramPoint_eq_curry (p : K ⟶ C) :
    functionSpaceDiagramPoint p = curry (fst K (Δ[0] : SSet.{u}) ≫ p) := by
  apply SSet.yonedaEquiv.injective
  simp only [functionSpaceDiagramPoint, Equiv.apply_symm_apply, functionSpaceVertexEquiv,
    Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
    curry', ← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom,
    whiskerLeft_fst_assoc]

private theorem const_functionSpaceDiagramPoint_uncurry (p : K ⟶ C) (T : SSet.{u}) :
    uncurry (SSet.const (SSet.yonedaEquiv (functionSpaceDiagramPoint p)) : T ⟶ (ihom K).obj C) =
      fst K T ≫ p := by
  let b := stdSimplex.isTerminalObj₀.{u}.from T
  let x := SSet.yonedaEquiv (functionSpaceDiagramPoint p)
  have hx : functionSpaceDiagramPoint p = SSet.const x :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hw : (SSet.const x : T ⟶ (ihom K).obj C) = b ≫ functionSpaceDiagramPoint p :=
    (SSet.comp_const b x).symm.trans (congrArg (b ≫ ·) hx.symm)
  rw [hw, uncurry_natural_left, functionSpaceDiagramPoint_eq_curry, uncurry_curry,
    ← Category.assoc, whiskerLeft_fst]

private theorem diag_uncurry {T : SSet.{u}} (b : T ⟶ C) :
    uncurry (b ≫ functorDiagonal K C) = snd K T ≫ b := by
  rw [uncurry_natural_left, uncurry_functorDiagonal, whiskerLeft_snd]

abbrev diagonalCylinder (p : K ⟶ C) : Over C :=
  Over.mk (pullback.snd (fixedSourceArrowsTarget (SSet.yonedaEquiv (functionSpaceDiagramPoint p)))
    (functorDiagonal K C))

private theorem fatCylinder_endpoint (T : SSet.{u}) (i : Fin 2) :
    (CartesianMonoidalCategory.lift (𝟙 (K ⊗ T))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))) ≫ (cylinderReorder K T).hom =
      K ◁ leftCylinderEndpoint i T :=
  cylinderReorder_endpoint K T i

private def fatDiagramToDiagonalProbe (p : K ⟶ C) {T : SSet.{u}}
    (a : T ⟶ fatUndercategory p) : T ⟶ (diagonalCylinder p).left := by
  let e := cylinderReorder K T
  let F := (fatUndercategoryHomEquiv p T a).val
  let b := a ≫ fatUndercategoryProjection p
  let x := SSet.yonedaEquiv (functionSpaceDiagramPoint p)
  let k := curry (e.inv ≫ fatJoinCylinder K T ≫ F)
  have he₀ : (SSet.ι₀ : K ⊗ T ⟶ (K ⊗ T) ⊗ Δ[1]) ≫ e.hom = K ◁ leftCylinderEndpoint 0 T :=
    fatCylinder_endpoint T 0
  have he₁ : (SSet.ι₁ : K ⊗ T ⟶ (K ⊗ T) ⊗ Δ[1]) ≫ e.hom = K ◁ leftCylinderEndpoint 1 T :=
    fatCylinder_endpoint T 1
  have hb : fatJoinInr K T ≫ F = b := (fatUndercategoryProjection_homEquiv p a).symm
  have hk₀ : leftCylinderEndpoint 0 T ≫ k = SSet.const x := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, const_functionSpaceDiagramPoint_uncurry,
      ← he₀, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, ι₀_fatJoinCylinder, Category.assoc]
    exact congrArg (fst K T ≫ ·) (fatUndercategoryHomEquiv p T a).property
  have hk₁ : leftCylinderEndpoint 1 T ≫ k = b ≫ functorDiagonal K C := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, diag_uncurry,
      ← he₁, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, ι₁_fatJoinCylinder, Category.assoc, hb]
  let w := (fixedSourceArrowsHomEquiv x).symm ⟨k, hk₀⟩
  refine pullback.lift w b ?_
  exact (fixedSourceArrowsHomEquiv_target x w).symm.trans
    ((congrArg (fun f ↦ leftCylinderEndpoint 1 T ≫ f.val)
      ((fixedSourceArrowsHomEquiv x).apply_symm_apply ⟨k, hk₀⟩)).trans hk₁)

private theorem fatDiagramToDiagonalProbe_base (p : K ⟶ C) {T : SSet.{u}}
    (a : T ⟶ fatUndercategory p) :
    fatDiagramToDiagonalProbe p a ≫ (diagonalCylinder p).hom = a ≫ fatUndercategoryProjection p := by
  unfold fatDiagramToDiagonalProbe
  exact pullback.lift_snd _ _ _

private theorem fatDiagramToDiagonalProbe_cylinder (p : K ⟶ C) {T : SSet.{u}}
    (a : T ⟶ fatUndercategory p) :
    (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv (functionSpaceDiagramPoint p))
      (fatDiagramToDiagonalProbe p a ≫ pullback.fst _ _)).val =
        curry ((cylinderReorder K T).inv ≫ fatJoinCylinder K T ≫
          (fatUndercategoryHomEquiv p T a).val) := by
  unfold fatDiagramToDiagonalProbe
  simp only [pullback.lift_fst, Equiv.apply_symm_apply]

private def diagonalToFatDiagramProbe (p : K ⟶ C) {T : SSet.{u}}
    (a : T ⟶ (diagonalCylinder p).left) : T ⟶ fatUndercategory p := by
  let e := cylinderReorder K T
  let x := SSet.yonedaEquiv (functionSpaceDiagramPoint p)
  let b := a ≫ (diagonalCylinder p).hom
  let w := a ≫ pullback.fst (fixedSourceArrowsTarget x) (functorDiagonal K C)
  let f := (fixedSourceArrowsHomEquiv x w).val
  have hf₀ : leftCylinderEndpoint 0 T ≫ f = SSet.const x := (fixedSourceArrowsHomEquiv x w).property
  have hf₁ : leftCylinderEndpoint 1 T ≫ f = b ≫ functorDiagonal K C := by
    rw [fixedSourceArrowsHomEquiv_target, Category.assoc, pullback.condition]
    exact (Category.assoc _ _ _).symm
  have h₀ : SSet.ι₀ ≫ e.hom ≫ uncurry f = fst K T ≫ p := by
    have hend : SSet.ι₀ ≫ e.hom = K ◁ leftCylinderEndpoint 0 T :=
      fatCylinder_endpoint T 0
    rw [← Category.assoc, hend, ← uncurry_natural_left, hf₀, const_functionSpaceDiagramPoint_uncurry]
  have h₁ : SSet.ι₁ ≫ e.hom ≫ uncurry f = snd K T ≫ b := by
    have hend : SSet.ι₁ ≫ e.hom = K ◁ leftCylinderEndpoint 1 T :=
      fatCylinder_endpoint T 1
    rw [← Category.assoc, hend, ← uncurry_natural_left, hf₁, diag_uncurry]
  exact (fatUndercategoryHomEquiv p T).symm
    ⟨fatJoin.desc p (e.hom ≫ uncurry f) b h₀ h₁, fatJoin.inl_desc _ _ _ _ _⟩

private theorem diagonalToFatDiagramProbe_base (p : K ⟶ C) {T : SSet.{u}}
    (a : T ⟶ (diagonalCylinder p).left) :
    diagonalToFatDiagramProbe p a ≫ fatUndercategoryProjection p = a ≫ (diagonalCylinder p).hom := by
  rw [fatUndercategoryProjection_homEquiv]
  unfold diagonalToFatDiagramProbe
  simp only [Equiv.apply_symm_apply, fatJoin.inr_desc]

private theorem diagonalToFatDiagramProbe_cylinder (p : K ⟶ C) {T : SSet.{u}}
    (a : T ⟶ (diagonalCylinder p).left) :
    fatJoinCylinder K T ≫ (fatUndercategoryHomEquiv p T (diagonalToFatDiagramProbe p a)).val =
      (cylinderReorder K T).hom ≫ uncurry
        (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv (functionSpaceDiagramPoint p))
          (a ≫ pullback.fst _ _)).val := by
  unfold diagonalToFatDiagramProbe
  simp only [Equiv.apply_symm_apply, fatJoin.cylinder_desc]

private theorem fatDiagramToDiagonalProbe_left_inverse (p : K ⟶ C) {T : SSet.{u}}
    (a : T ⟶ fatUndercategory p) :
    diagonalToFatDiagramProbe p (fatDiagramToDiagonalProbe p a) = a := by
  apply (fatUndercategoryHomEquiv p T).injective
  apply Subtype.ext
  apply fatJoin.hom_ext
  · exact ((fatUndercategoryHomEquiv p T _).property).trans (fatUndercategoryHomEquiv p T a).property.symm
  · rw [diagonalToFatDiagramProbe_cylinder, fatDiagramToDiagonalProbe_cylinder, uncurry_curry,
      Iso.hom_inv_id_assoc]
  · rw [← fatUndercategoryProjection_homEquiv, ← fatUndercategoryProjection_homEquiv,
      diagonalToFatDiagramProbe_base, fatDiagramToDiagonalProbe_base]

private theorem fatDiagramToDiagonalProbe_right_inverse (p : K ⟶ C) {T : SSet.{u}}
    (a : T ⟶ (diagonalCylinder p).left) :
    fatDiagramToDiagonalProbe p (diagonalToFatDiagramProbe p a) = a := by
  apply pullback.hom_ext
  · apply (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv (functionSpaceDiagramPoint p))).injective
    apply Subtype.ext
    rw [fatDiagramToDiagonalProbe_cylinder, diagonalToFatDiagramProbe_cylinder,
      Iso.inv_hom_id_assoc, curry_uncurry]
  · exact (fatDiagramToDiagonalProbe_base p _).trans (diagonalToFatDiagramProbe_base p _)

private theorem fatDiagramToDiagonalProbe_naturality (p : K ⟶ C) {T U : SSet.{u}}
    (k : T ⟶ U) (a : U ⟶ fatUndercategory p) :
    fatDiagramToDiagonalProbe p (k ≫ a) = k ≫ fatDiagramToDiagonalProbe p a := by
  let x := SSet.yonedaEquiv (functionSpaceDiagramPoint p)
  let z := pullback.fst (fixedSourceArrowsTarget x) (functorDiagonal K C)
  let b := (diagonalCylinder p).hom
  let f := fatDiagramToDiagonalProbe p a
  apply pullback.hom_ext
  · apply (fixedSourceArrowsHomEquiv x).injective
    apply Subtype.ext
    change (fixedSourceArrowsHomEquiv x (fatDiagramToDiagonalProbe p (k ≫ a) ≫ z)).val =
      (fixedSourceArrowsHomEquiv x ((k ≫ f) ≫ z)).val
    rw [Category.assoc, fixedSourceArrowsHomEquiv_naturality x k (f ≫ z)]
    rw [show (fixedSourceArrowsHomEquiv x (fatDiagramToDiagonalProbe p (k ≫ a) ≫ z)).val = _
      from fatDiagramToDiagonalProbe_cylinder p (k ≫ a),
      show (fixedSourceArrowsHomEquiv x (f ≫ z)).val = _ from fatDiagramToDiagonalProbe_cylinder p a,
      ← curry_natural_left, fatUndercategoryHomEquiv_naturality, fatJoin.cylinder_map_assoc]
    change curry ((cylinderReorder K T).inv ≫ ((K ◁ k) ▷ Δ[1]) ≫ _) = _
    rw [← Category.assoc, ← cylinderReorder_inv_naturality, Category.assoc]
  · change fatDiagramToDiagonalProbe p (k ≫ a) ≫ b = (k ≫ f) ≫ b
    exact (fatDiagramToDiagonalProbe_base p (k ≫ a)).trans ((Category.assoc _ _ _).trans
      ((congrArg (k ≫ ·) (fatDiagramToDiagonalProbe_base p a).symm).trans (Category.assoc _ _ _).symm))

/-- The original fat undercategory is the strict pullback of the
fixed-source cylinder along the literal constant-diagram diagonal.
Both objects are taken over the original target category. -/
def fatDiagramDiagonalIso (p : K ⟶ C) :
    Over.mk (fatUndercategoryProjection p) ≅ diagonalCylinder p := by
  let m := fatDiagramToDiagonalProbe p (𝟙 (fatUndercategory p))
  let n := diagonalToFatDiagramProbe p (𝟙 (diagonalCylinder p).left)
  have hn : fatDiagramToDiagonalProbe p n = 𝟙 _ := fatDiagramToDiagonalProbe_right_inverse p _
  have hnm : n ≫ m = 𝟙 _ :=
    ((fatDiagramToDiagonalProbe_naturality p n (𝟙 _)).symm.trans
      (congrArg (fatDiagramToDiagonalProbe p) (Category.comp_id n))).trans hn
  have hmn : m ≫ n = 𝟙 _ := by
    have e : fatDiagramToDiagonalProbe p (m ≫ n) = fatDiagramToDiagonalProbe p (𝟙 _) := by
      rw [fatDiagramToDiagonalProbe_naturality, hn, Category.comp_id]
    exact (fatDiagramToDiagonalProbe_left_inverse p _).symm.trans
      ((congrArg (diagonalToFatDiagramProbe p) e).trans (fatDiagramToDiagonalProbe_left_inverse p _))
  exact Over.isoMk ⟨m, n, hmn, hnm⟩
    ((fatDiagramToDiagonalProbe_base p _).trans (Category.id_comp _))

end

end HigherToposTheory
