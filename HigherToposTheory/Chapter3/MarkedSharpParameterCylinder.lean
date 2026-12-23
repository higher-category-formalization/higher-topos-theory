module

public import HigherToposTheory.Chapter3.MarkedSharpParametrizedHomotopyCriterion
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.Homotopy
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import all Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import all LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MorphismProperty MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private theorem mono_parameterCylinderBoundary (K : SSet.{u}) :
    Mono (coprod.desc (ι₀ : K ⟶ K ⊗ Δ[1]) ι₁) := by
  let f := coprod.desc (ι₀ : K ⟶ K ⊗ Δ[1]) ι₁
  apply (NatTrans.mono_iff_mono_app f).2
  intro k
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj k
  let a := Types.binaryCoproductIso (K.obj k) (K.obj k)
  let e := a.symm ≪≫ (PreservesColimitPair.iso E K K)
  have hf₀ : (↾Sum.inl : K.obj k ⟶ K.obj k ⊕ K.obj k) ≫ e.hom ≫ f.app k = (ι₀ : K ⟶ _).app k := by
    change (↾Sum.inl : K.obj k ⟶ K.obj k ⊕ K.obj k) ≫ a.inv ≫ coprodComparison E K K ≫ E.map f = _
    rw [← Category.assoc (↾Sum.inl), Types.binaryCoproductIso_inl_comp_inv]
    change coprod.inl ≫ coprod.desc (E.map coprod.inl) (E.map coprod.inr) ≫ E.map f = _
    rw [coprod.inl_desc_assoc, ← E.map_comp, coprod.inl_desc]
    rfl
  have hf₁ : (↾Sum.inr : K.obj k ⟶ K.obj k ⊕ K.obj k) ≫ e.hom ≫ f.app k = (ι₁ : K ⟶ _).app k := by
    change (↾Sum.inr : K.obj k ⟶ K.obj k ⊕ K.obj k) ≫ a.inv ≫ coprodComparison E K K ≫ E.map f = _
    rw [← Category.assoc (↾Sum.inr), Types.binaryCoproductIso_inr_comp_inv]
    change coprod.inr ≫ coprod.desc (E.map coprod.inl) (E.map coprod.inr) ≫ E.map f = _
    rw [coprod.inr_desc_assoc, ← E.map_comp, coprod.inr_desc]
    rfl
  have h₀ (x : K.obj k) : (e.hom ≫ f.app k) (Sum.inl x) = (ι₀ : K ⟶ _).app k x :=
    congrFun (congrArg (fun g : K.obj k ⟶ (K ⊗ Δ[1]).obj k ↦ ⇑g) hf₀) x
  have h₁ (x : K.obj k) : (e.hom ≫ f.app k) (Sum.inr x) = (ι₁ : K ⟶ _).app k x :=
    congrFun (congrArg (fun g : K.obj k ⟶ (K ⊗ Δ[1]).obj k ↦ ⇑g) hf₁) x
  have hne (x y : K.obj k) : (ι₀ : K ⟶ _).app k x ≠ (ι₁ : K ⟶ _).app k y := by
    have hk : k = op ⦋k.unop.len⦌ := rfl
    let n := k.unop.len
    change k = op ⦋n⦌ at hk
    revert x y
    rw [hk]
    intro x y h
    have hh := congrArg (fun z : (K ⊗ Δ[1]).obj (op ⦋n⦌) ↦ z.2 0) h
    exact Fin.zero_ne_one (show (0 : Fin 2) = 1 from hh)
  have hmono : Mono (e.hom ≫ f.app k) := (mono_iff_injective _).2 (by
    rintro (x | x) (y | y) h
    · rw [h₀, h₀] at h
      exact congrArg Sum.inl (congrArg Prod.fst h)
    · rw [h₀, h₁] at h
      exact (hne x y h).elim
    · rw [h₁, h₀] at h
      exact (hne y x h.symm).elim
    · rw [h₁, h₁] at h
      exact congrArg Sum.inr (congrArg Prod.fst h))
  let : Mono (e.hom ≫ f.app k) := hmono
  have he : e.inv ≫ e.hom ≫ f.app k = f.app k := e.inv_hom_id_assoc _
  rw [← he]
  infer_instance

section

variable {C : Type*} [Category C] [ModelCategory C] (T : SSet.{u} ⥤ C)

private def parameterCylinder (K : SSet.{u}) (h : WeakEquivalence (T.map (fst K Δ[1]))) :
    Cylinder (T.obj K) where
  I := T.obj (K ⊗ Δ[1])
  i₀ := T.map ι₀
  i₁ := T.map ι₁
  π := T.map (fst K Δ[1])
  i₀_π := (T.map_comp _ _).symm.trans ((T.congr_map (ι₀_fst K)).trans (T.map_id K))
  i₁_π := (T.map_comp _ _).symm.trans ((T.congr_map (ι₁_fst K)).trans (T.map_id K))
  weakEquivalence_π := h

private theorem parameterCylinder_isGood [PreservesColimitsOfShape (Discrete WalkingPair) T]
    (hC : ∀ {A B : SSet.{u}} (f : A ⟶ B), Mono f → cofibrations C (T.map f))
    (K : SSet.{u}) (h : WeakEquivalence (T.map (fst K Δ[1]))) :
    (parameterCylinder T K h).IsGood := by
  let d := coprod.desc (ι₀ : K ⟶ K ⊗ Δ[1]) ι₁
  let e := PreservesColimitPair.iso T K K
  have hd : (parameterCylinder T K h).i = e.hom ≫ T.map d := by
    apply coprod.hom_ext
    · change coprod.inl ≫ coprod.desc (T.map ι₀) (T.map ι₁) = coprod.inl ≫ e.hom ≫ T.map d
      rw [coprod.inl_desc, PreservesColimitPair.iso_hom, coprodComparison, coprod.inl_desc_assoc, ← T.map_comp, coprod.inl_desc]
    · change coprod.inr ≫ coprod.desc (T.map ι₀) (T.map ι₁) = coprod.inr ≫ e.hom ≫ T.map d
      rw [coprod.inr_desc, PreservesColimitPair.iso_hom, coprodComparison, coprod.inr_desc_assoc, ← T.map_comp, coprod.inr_desc]
  refine ⟨(cofibration_iff _).2 ?_⟩
  rw [hd]
  exact (cofibrations C).comp_mem _ _ ((cofibrations C).of_isIso _) (hC d (mono_parameterCylinderBoundary K))

/-- Cylinders on the actual parameter functor identify simplicial Hom
homotopy with the model's left homotopy of the represented families. -/
private theorem parameterHomotopy_iff_leftHomotopy {N : SSet.{u}} {Y : C} [IsFibrant Y]
    (E : (K : SSet.{u}) → (K ⟶ N) ≃ (T.obj K ⟶ Y))
    (hE : ∀ {K L : SSet.{u}} (k : K ⟶ L) (f : L ⟶ N), E K (k ≫ f) = T.map k ≫ E L f)
    (K : SSet.{u}) [IsCofibrant (T.obj K)] (h : WeakEquivalence (T.map (fst K Δ[1])))
    [(parameterCylinder T K h).IsGood] (f g : K ⟶ N) :
    Nonempty (SSet.Homotopy f g) ↔ LeftHomotopyRel (E K f) (E K g) := by
  let P := parameterCylinder T K h
  constructor
  · rintro ⟨a⟩
    refine ⟨P, ⟨⟨E (K ⊗ Δ[1]) a.h, ?_, ?_⟩⟩⟩
    · exact (hE ι₀ a.h).symm.trans (congrArg (E K) a.h₀)
    · exact (hE ι₁ a.h).symm.trans (congrArg (E K) a.h₁)
  · intro a
    let b := a.leftHomotopy P
    let p := (E (K ⊗ Δ[1])).symm b.h
    have hb : E (K ⊗ Δ[1]) p = b.h := (E (K ⊗ Δ[1])).apply_symm_apply _
    refine ⟨homotopyOfCylinder p ?_ ?_⟩
    · apply (E K).injective
      exact (hE ι₀ p).trans ((congrArg (T.map ι₀ ≫ ·) hb).trans b.h₀)
    · apply (E K).injective
      exact (hE ι₁ p).trans ((congrArg (T.map ι₁ ≫ ·) hb).trans b.h₁)

end
end
end HigherToposTheory
