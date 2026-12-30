module

import all HigherToposTheory.Chapter4.ConstantConeMappingSpace
import HigherToposTheory.Chapter4.FatOvercategory

/-! The cylinder coordinate for a constant diagram's actual fat cone fiber. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private def constantFatOverFiberHomEquiv {C K : SSet.{u}} (x y : C _⦋0⦌) (T : SSet.{u}) :
    (T ⟶ fatOvercategoryFiber (SSet.const y : K ⟶ C) (SSet.const x)) ≃
      { f : fatJoin T K ⟶ C // fatJoinInl T K ≫ f = SSet.const x ∧
        fatJoinInr T K ≫ f = SSet.const y } where
  toFun g := ⟨(fatOvercategoryHomEquiv (SSet.const y) T (g ≫ pullback.fst _ _)).val, by
    rw [← fatOvercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc, SSet.comp_const],
    (fatOvercategoryHomEquiv (SSet.const y) T (g ≫ pullback.fst _ _)).property⟩
  invFun f := pullback.lift ((fatOvercategoryHomEquiv (SSet.const y) T).symm ⟨f.val, f.property.2⟩)
    (SSet.stdSimplex.isTerminalObj₀.from T) (by
      rw [fatOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, f.property.1, SSet.comp_const])
  left_inv g := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply (fatOvercategoryHomEquiv (SSet.const y : K ⟶ C) T).injective
      rw [Equiv.apply_symm_apply]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv f := by
    apply Subtype.ext
    dsimp only
    rw [pullback.lift_fst, Equiv.apply_symm_apply]

private theorem constantFatOverFiberHomEquiv_naturality {C K T U : SSet.{u}}
    (x y : C _⦋0⦌) (k : T ⟶ U)
    (f : U ⟶ fatOvercategoryFiber (SSet.const y : K ⟶ C) (SSet.const x)) :
    (constantFatOverFiberHomEquiv (K := K) x y T (k ≫ f)).val =
      fatJoin.map k (𝟙 K) ≫ (constantFatOverFiberHomEquiv x y U f).val := by
  change (fatOvercategoryHomEquiv (SSet.const y) T ((k ≫ f) ≫ pullback.fst _ _)).val = _
  rw [Category.assoc, fatOvercategoryHomEquiv_naturality]
  rfl

private abbrev fatOverFiberReorder (K T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ (K ⊗ T) ≅ (T ⊗ K) ⊗ (Δ[1] : SSet.{u}) :=
  (β_ (Δ[1] : SSet.{u}) (K ⊗ T)) ≪≫ ((β_ K T) ⊗ᵢ Iso.refl _)

private theorem fatOverFiberReorder_endpoint (K T : SSet.{u}) (i : Fin 2) :
    leftCylinderEndpoint i (K ⊗ T) ≫ (fatOverFiberReorder K T).hom =
      (β_ K T).hom ≫
        CartesianMonoidalCategory.lift (𝟙 (T ⊗ K))
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [fatOverFiberReorder, Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
      tensorHom_id, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.braiding_hom_fst_assoc, leftCylinderEndpoint,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
      CartesianMonoidalCategory.lift_fst, Category.comp_id]
  · simp only [fatOverFiberReorder, Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
      tensorHom_id, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
      CartesianMonoidalCategory.braiding_hom_snd, leftCylinderEndpoint,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private def constantFatOverCylinderHomEquiv {C K : SSet.{u}} (x y : C _⦋0⦌) (T : SSet.{u}) :
    (T ⟶ fatOvercategoryFiber (SSet.const y : K ⟶ C) (SSet.const x)) ≃
      (K ⊗ T ⟶ cylinderMappingFiber x y) := by
  refine (constantFatOverFiberHomEquiv x y T).trans (Equiv.trans ?_
    (cylinderMappingFiberHomEquiv x y).symm)
  let e := fatOverFiberReorder K T
  have h₀ : leftCylinderEndpoint 0 (K ⊗ T) ≫ e.hom =
      (β_ K T).hom ≫ (SSet.ι₀ : T ⊗ K ⟶ (T ⊗ K) ⊗ Δ[1]) :=
    fatOverFiberReorder_endpoint K T 0
  have h₁ : leftCylinderEndpoint 1 (K ⊗ T) ≫ e.hom =
      (β_ K T).hom ≫ (SSet.ι₁ : T ⊗ K ⟶ (T ⊗ K) ⊗ Δ[1]) :=
    fatOverFiberReorder_endpoint K T 1
  refine
    { toFun := fun f ↦ ⟨e.hom ≫ fatJoinCylinder T K ≫ f.val, ?_, ?_⟩
      invFun := fun g ↦ ?_
      left_inv := ?_
      right_inv := ?_ }
  · rw [← Category.assoc, h₀, Category.assoc, ι₀_fatJoinCylinder_assoc, f.property.1,
      SSet.comp_const, SSet.comp_const]
  · rw [← Category.assoc, h₁, Category.assoc, ι₁_fatJoinCylinder_assoc, f.property.2,
      SSet.comp_const, SSet.comp_const]
  · have h₀' : SSet.ι₀ ≫ e.inv ≫ g.val = fst T K ≫ SSet.const x := by
      rw [← cancel_epi (β_ K T).hom, ← Category.assoc, ← h₀, Category.assoc,
        Iso.hom_inv_id_assoc, g.property.1, SSet.comp_const, SSet.comp_const]
    have h₁' : SSet.ι₁ ≫ e.inv ≫ g.val = snd T K ≫ SSet.const y := by
      rw [← cancel_epi (β_ K T).hom, ← Category.assoc, ← h₁, Category.assoc,
        Iso.hom_inv_id_assoc, g.property.2, SSet.comp_const, SSet.comp_const]
    exact ⟨fatJoin.desc (SSet.const x) (e.inv ≫ g.val) (SSet.const y) h₀' h₁',
      fatJoin.inl_desc _ _ _ _ _, fatJoin.inr_desc _ _ _ _ _⟩
  · intro f
    apply Subtype.ext
    apply fatJoin.hom_ext
    · rw [fatJoin.inl_desc, f.property.1]
    · rw [fatJoin.cylinder_desc, Iso.inv_hom_id_assoc]
    · rw [fatJoin.inr_desc, f.property.2]
  · intro g
    apply Subtype.ext
    change e.hom ≫ fatJoinCylinder T K ≫
      fatJoin.desc (SSet.const x) (e.inv ≫ g.val) (SSet.const y) _ _ = g.val
    rw [fatJoin.cylinder_desc, Iso.hom_inv_id_assoc]

private theorem constantFatOverCylinderHomEquiv_value {C K T : SSet.{u}} (x y : C _⦋0⦌)
    (f : T ⟶ fatOvercategoryFiber (SSet.const y : K ⟶ C) (SSet.const x)) :
    (cylinderMappingFiberHomEquiv x y (constantFatOverCylinderHomEquiv x y T f)).val =
      (fatOverFiberReorder K T).hom ≫ fatJoinCylinder T K ≫
        (constantFatOverFiberHomEquiv x y T f).val := by
  unfold constantFatOverCylinderHomEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private theorem constantFatOverCylinderHomEquiv_natural {C K T U : SSet.{u}}
    (x y : C _⦋0⦌) (k : T ⟶ U)
    (f : U ⟶ fatOvercategoryFiber (SSet.const y : K ⟶ C) (SSet.const x)) :
    constantFatOverCylinderHomEquiv x y T (k ≫ f) =
      (K ◁ k) ≫ constantFatOverCylinderHomEquiv x y U f := by
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  rw [constantFatOverCylinderHomEquiv_value, cylinderMappingFiberHomEquiv_naturality,
    constantFatOverCylinderHomEquiv_value, constantFatOverFiberHomEquiv_naturality,
    fatJoin.cylinder_map_assoc, tensorHom_id]
  rfl

private abbrev constantFatOverFiberTests {C K : SSet.{u}} (x y : C _⦋0⦌) (T : SSet.{u}) :=
  (constantFatOverCylinderHomEquiv (K := K) x y T).trans ((ihom.adjunction K).homEquiv T _)

private theorem constantFatOverFiberTests_natural {C K T U : SSet.{u}} (x y : C _⦋0⦌)
    (k : T ⟶ U) (f : U ⟶ fatOvercategoryFiber (SSet.const y : K ⟶ C) (SSet.const x)) :
    constantFatOverFiberTests x y T (k ≫ f) = k ≫ constantFatOverFiberTests x y U f := by
  change curry (constantFatOverCylinderHomEquiv x y T (k ≫ f)) =
    k ≫ curry (constantFatOverCylinderHomEquiv x y U f)
  rw [constantFatOverCylinderHomEquiv_natural, curry_natural_left]

/-- The actual fiber of the fat overcategory over a probe is the exponential
of the fixed-endpoint cylinder towards the constant diagram's value. -/
def constantFatOverFiberIso {C K : SSet.{u}} (x y : C _⦋0⦌) :
    fatOvercategoryFiber (SSet.const y : K ⟶ C) (SSet.const x) ≅
      (ihom K).obj (cylinderMappingFiber x y) := by
  let A := fatOvercategoryFiber (SSet.const y : K ⟶ C) (SSet.const x)
  let B := (ihom K).obj (cylinderMappingFiber x y)
  let e := constantFatOverFiberTests (K := K) x y
  let g := (e B).symm (𝟙 B)
  have hg : e B g = 𝟙 B := (e B).apply_symm_apply _
  refine ⟨e A (𝟙 A), g, ?_, ?_⟩
  · apply (e A).injective
    rw [constantFatOverFiberTests_natural, hg, Category.comp_id]
  · rw [← constantFatOverFiberTests_natural, Category.comp_id, hg]

/-- Reading the exponential at any parameter gives the literal cylinder of
the original fat cone family. -/
theorem constantFatOverFiberIso_cylinder {C K T : SSet.{u}} (x y : C _⦋0⦌)
    (f : T ⟶ fatOvercategoryFiber (SSet.const y : K ⟶ C) (SSet.const x)) :
    (cylinderMappingFiberHomEquiv x y
        (uncurry (f ≫ (constantFatOverFiberIso x y).hom))).val =
      (fatOverFiberReorder K T).hom ≫ fatJoinCylinder T K ≫
        (fatOvercategoryHomEquiv (SSet.const y) T (f ≫ pullback.fst _ _)).val := by
  change (cylinderMappingFiberHomEquiv x y
    (uncurry (f ≫ constantFatOverFiberTests x y _ (𝟙 _)))).val = _
  rw [← constantFatOverFiberTests_natural, Category.comp_id]
  change (cylinderMappingFiberHomEquiv x y
    (uncurry (curry (constantFatOverCylinderHomEquiv x y T f)))).val = _
  rw [uncurry_curry, constantFatOverCylinderHomEquiv_value]
  rfl


private abbrev constantFatOverChange {C A K : SSet.{u}} (k : A ⟶ K) (y : C _⦋0⦌) :=
  fatOvercategoryChange (SSet.const y : K ⟶ C) (r := SSet.const y)
    k (𝟙 C) (by rw [Category.comp_id, SSet.comp_const])

/-- Restriction of the actual fat cone fiber along the specified shape map,
retaining the fixed apex. -/
def constantFatOverFiberRestrict {C A K : SSet.{u}} (k : A ⟶ K) (x y : C _⦋0⦌) :
    fatOvercategoryFiber (SSet.const y : K ⟶ C) (SSet.const x) ⟶
      fatOvercategoryFiber (SSet.const y : A ⟶ C) (SSet.const x) :=
  kanPullbackMapOver (constantFatOverChange k y)
    ((fatOvercategoryChange_projection _ k (𝟙 C) _).trans (Category.comp_id _)) (SSet.const x)

/-- The actual fat cone restriction along the supplied shape map reads as
precomposition in the same exponential, at every simplicial parameter. -/
theorem constantFatOverFiberIso_restrict {C A K : SSet.{u}} (k : A ⟶ K) (x y : C _⦋0⦌) :
    constantFatOverFiberRestrict k x y ≫ (constantFatOverFiberIso x y).hom =
      (constantFatOverFiberIso x y).hom ≫ (pre k).app (cylinderMappingFiber x y) := by
  apply uncurry_injective
  rw [uncurry_pre_app]
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  rw [constantFatOverFiberIso_cylinder, cylinderMappingFiberHomEquiv_naturality]
  conv_rhs =>
    rw [← Category.id_comp (constantFatOverFiberIso (K := K) x y).hom,
      constantFatOverFiberIso_cylinder, Category.id_comp]
  change (fatOverFiberReorder A _).hom ≫ fatJoinCylinder _ A ≫
      (fatOvercategoryHomEquiv _ _ (_ ≫ _)).val = _
  rw [show constantFatOverFiberRestrict k x y ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ constantFatOverChange k y from pullback.lift_fst _ _ _]
  rw [fatOvercategoryHomEquiv_change, Category.comp_id, fatJoin.cylinder_map_assoc]
  rfl

end

end HigherToposTheory
